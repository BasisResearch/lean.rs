# egrind prototype findings

Running log of experiments that ground the `egrind` plan. Each entry: the question, what
was tried, the result, and what it implies for the design.

## E1 — Is the egg/Rust FFI callable from the elaborator (compile time)?

**Yes, with `--load-dynlib`.** Confirmed egg equality saturation runs inside `#eval` /
elaboration: `(/ (* a 2) 2)` saturates to `a` (5 e-nodes, 3 e-classes) at compile time.

What we learned about the linking model, which the plan must respect:

- The compiled-`lake exe` path links `liblean_rs.a` into the final binary, so `main` gets the
  Rust code plus its module initializers for free. A tactic does **not** run in that binary;
  it runs in the `lean` elaborator while a downstream file compiles.
- For the interpreter to run an `@[extern]` binding, the native symbols must be loaded via
  `lean --load-dynlib=liblean_rs.dylib`. Proven by hand:
  - without the flag: `error: Could not find native implementation of external declaration
    'Sexp.atom'`.
  - with the flag: `#eval (Sexp.atom "hi").render` → `"hi"`; full `EggRun.run` → `a`.
- The Lake `precompileModules = true` attempt **segfaulted** (exit 139), not because egg is
  special — even a bare `Sexp.atom` crashed. Cause: `precompileModules` linked the *static*
  extern_lib into `Probe:shared`, so symbols resolved (no link error) but the Rust-side
  external-class registration / module initializer never ran, so the first handle allocation
  dereferenced an unregistered class. The fix direction is to have Lake `--load-dynlib` the
  real `liblean_rs.dylib` into the elaborator (cargo already emits the cdylib), rather than
  bake the archive into a precompiled module.

**Plan implication.** egrind's Lake integration must ship the FFI as a dynlib that Lake loads
into the elaborator for any module that uses the tactic (via a shared-library `extern_lib` +
`supportInterpreter`/precompiled-module loading). This is a packaging task, not a research
risk — the mechanism works today.

Artifacts: `e1_ffi_at_elab/` (the Lake `precompileModules` segfault, kept as the cautionary
case), and the hand-run `lean --load-dynlib` probes that succeed.

## E2 — Can we reify a real goal `Expr` into egg, and how do we test equivalence?

**Reification is small; the equivalence test is the subtle part.** A ~15-line `MetaM` walk
(`e2_reifier/Reify.lean`) turns goal `Expr`s into live `Sexp` handles: `HMul/HDiv/HAdd/HSub`
become `app2` nodes, `OfNat` literals and free variables become atoms. Driving egg on the
reified LHS worked first try:

- `a * 2 / 2 = a` → LHS `(/ (* a 2) 2)`, egg best `a`. ✓
- `x * 1 + 0 = x` → LHS `(+ (* x 1) 0)`, egg best `x`. ✓
- `(p + q) * 1 = q + p` → LHS `(* (+ p q) 1)`, egg best `(+ p q)`, RHS `(+ q p)`. **Reported
  NOT equal.** ✗

The third case is the finding. My check extracted a canonical form for the LHS and compared it
**syntactically** to the RHS. egg knows `(+ p q)` and `(+ q p)` are equal (commute-add), but
string equality of the extracted representative doesn't. A follow-up that extracted *both*
sides and compared (`best(L) == best(R)`) **also failed**: separate e-graphs break the
`AstSize` tie between `(+ p q)` and `(+ q p)` differently, so the canonical strings still
differ.

**Plan implication.** Equivalence must be tested by adding both sides to **one** e-graph and
comparing e-classes (`find(lhs) == find(rhs)`), never by extraction-and-compare. The existing
`EggRun.best` API is extraction-oriented and insufficient; egrind needs a proof-oriented API.
That requirement drove E3.

## E3 — Does egg give us enough to reconstruct a *sound* Lean proof?

**Yes.** Added an `EggProof` type (`rust/src/egg_demo.rs`): it adds both sides to one e-graph,
saturates, tests e-class equality, and on success captures egg's *explanation* via
`with_explanations_enabled()` + `explain_equivalence` (egg 0.9.5). Exposed across the FFI as a
handle (`proven`, `num_steps`, `step i`, `flat`). Probed at elaboration time
(`e3_explanations/Explain.lean`):

```
[commute]  (* (+ p q) 1) = (+ q p)  ->  proven=true, steps=3
    step 0: (* (+ p q) 1)
    step 1: (Rewrite=> mul-1 (+ p q))         forward  mul-1
    step 2: (Rewrite<= commute-add (+ q p))   backward commute-add
[muldiv]   (/ (* a 2) 2) = a  ->  proven=true, steps=2
    step 1: (Rewrite=> mul-div a)
[false]    (+ a 1) = a  ->  proven=false, steps=0   correctly rejected
```

The commutative case E2 got wrong is now proven, and the explanation is a **linear chain of
single-rule rewrites**, each carrying: the rule name (`mul-1`, `commute-add`, `mul-div`), the
direction (`=>` forward / `<=` backward = use the lemma's `.symm`), and the resulting term.

**Plan implication.** This is exactly the raw material for kernel-checked reconstruction. Map
each rule name to a Lean lemma, apply it at the indicated subterm via congruence, compose the
chain with `Eq.trans`, and the result is a real proof term the kernel checks — **no trusted
oracle needed**. The soundness path is open. The remaining engineering is turning "rule R,
direction D, at this subterm" into a precise congruence-addressed Lean rewrite.

## M0 — Packaging, database read, vendoring audit (all three landed)

**Packaging: `by egrind` works under plain `lake build`.** The FFI-at-elab-time path that E1
had to drive by hand (`lean --load-dynlib`) is now automatic. `lean_lib Egrind` with
`precompileModules := true` makes Lake build the tactic's modules as shared libraries with the
package `extern_lib`s linked in, and `--load-dynlib` them when elaborating dependents; the
`genBindings` custom target folds `gen_bindings` into the build (emitting the handle oleans
into the package lean-lib dir) and every FFI-importing lib lists it in `extraDepTargets`. A
clean `rm -rf .lake/build && lake build EgrindTests` reifies the goal, crosses into egg,
tests e-class equality, and closes — no hand-run steps.

- E1's `precompileModules` **segfault did not recur.** Two things that mattered: handle
  external-class registration is *lazy* (`OnceLock` on first use — no module initializer must
  run), and the cargo **cdylib is self-contained** (build.rs compiles the C shim in; it links
  `@rpath/libleanshared.dylib`), so the loaded symbols resolve against the elaborator's runtime.
- Clean-build gotcha: `gen_bindings`' embedded kernel fails to write oleans into a missing
  dir; the target must `createDirAll` the lean-lib dir first (it can run before any lean_lib).

**Database read: `egrind_db` prints a goal's grind patterns, no `@[egg]` attribute.** Reads
grind's live DB through **public** API only (`grindExt.getState`, `ExtensionState.ematch`,
`Theorems.getOrigins`/`find`, `EMatchTheorem.{origin,kind,patterns}`, `normExt.getTheorems`).
On `a + b = a + b` it reports 67 of 9737 `@[grind]` E-match theorems as relevant (shared
application head) and the 108-lemma `normExt` set. Gotchas: `Origin` is ambiguous with
`Simp.Origin` (qualify `Grind.Origin`); grind patterns are **open terms with loose bvars**, so
`ppExpr` panics (`loose bvar in expression`) — use grind's own `Grind.ppPattern`.

**Vendoring audit:** see `VENDORING_AUDIT.md`. DB access needs no vendoring; theory solvers
(M3) are ~94 files / 16K lines with ~413 `private→public` edits, no closure large enough to
force an egg-native fallback. Key re-scope for M1: vendor grind's *proof/theorem-representation*
helpers, **not** its congruence engine (egg replaces that).

**Soundness stance for M0.** `egrind` closes only the congruence-trivial case (egg merges the
sides with no rewrite → checked `rfl`; `#print axioms` clean). A goal egg closes *via rewrites*
is reported as "M1, not yet implemented" rather than closed with an unchecked term, and false
goals fail cleanly (distinct e-classes). The refutation/explanation reconstruction is M1.

## M1 — The egg-backed refutation core (sound), landed

egrind now closes real equational and refutation goals with kernel-checked, `#print axioms`-clean
proofs reconstructed from egg's explanations. Four sub-steps:

**M1.A — structured explanation FFI.** `EggExpl` (`rust/src/egrind.rs`) exposes egg's `FlatTerm`
explanation as a walkable chain: per step the full term (as `Sexp`), the rule name, the
direction, and the child-index **path** to the rewrite site (the single `forward_rule`/
`backward_rule`-annotated node).

**M1.B — reconstruction by replay.** The key move (`Egrind/Reconstruct.lean`): don't invert egg
terms back to `Expr`s — **replay** egg's steps onto the *real* goal `lhs`. Per step: navigate to
the site, apply the step's Lean equation (instantiate its binders with mvars, `isDefEq` the
match side against the site to recover the instance), lift the site equality to the whole term by
positional congruence (`congrArg` through a motive abstracting that one position), compose with
`Eq.trans`. The kernel checks the final term.

**M1.C — rules from Lean/grind theorems.** `reifyLemma` turns `∀ xs, lhs = rhs` into an egg
rewrite named by the theorem's declaration (xs → pattern vars `?vᵢ`); egg echoes that name in the
explanation, so reconstruction resolves it straight back to the theorem's proof. Sources built-in
`Nat` identities + goal-relevant `@[grind]` equations. Requires a **general reifier**: the E2
binary-head walk became an arbitrary-application walk with a *content-derived* symbol scheme
(constant → its name, literal → `#v`, application → n-ary node over every argument), so the goal
and the (independently-run) pattern reifiers agree without shared state. Needed an n-ary `Sexp`
builder (`mk_app`/`push_arg`) since the FFI only had `app1`/`app2`.

**M1.D — hypotheses + refutation.** Local equality hypotheses are asserted into egg as ground
rewrites named by the hypothesis; reconstruction resolves the name to the hypothesis's `fvar`
proof. Disequality hypotheses drive **refutation**: if egg makes `a` and `b` equal while
`h : a ≠ b`, then `h (egg-proof : a = b) : False` closes the goal (directly if it is `False`,
else via `False.elim`). This is grind's congruence-closure-with-hypotheses + refutation shape.

Findings / gotchas:
- **egg supports the whole design.** `union_trusted(from,to,reason)` asserts a dynamically
  generated equality with a named justification that surfaces in explanations; `Pattern::from_str`
  + `Rewrite::new` build rewrites at runtime. No fundamental design change was needed. (We ended
  up expressing hypotheses as ground *rewrites* rather than `union_trusted`, which reuses the same
  rule path; the incremental `union_trusted` handle is still the route for M2's in-loop E-match.)
- **Imprecise reification is still sound.** Dropping types/instances or over-merging symbols can
  only make egg produce a *wrong* proof, which then **fails reconstruction** (the site-match
  `isDefEq` fails) → clean error, never a false proof. This is what lets M1 reify loosely.
- **All ground terms must share one atom table.** Atom symbols are assigned in encounter order, so
  the goal and its hypotheses must be reified in a *single* run or a shared free variable gets two
  names. (Lemma patterns are independent — their symbols are content-derived, vars are `?vᵢ`.)
- **fvar-headed applications must reify structurally.** `f a` with `f` a hypothesis variable was
  first treated as one opaque atom, hiding `a` from congruence; reifying it as `(⟨sym f⟩ a')`
  (the variable's own symbol as head) is what makes congruence-over-hypotheses work.
- **Pretty-printing grind patterns** panics via `ppExpr` (loose bvars) — use `Grind.ppPattern`.

**Acceptance.** Goals grind closes by congruence + equational instantiation (from the `@[grind]`
DB) + hypotheses, egrind closes with axiom-clean proofs; false goals and unsourced-rule goals
fail cleanly. Not yet: conditional/forward theorems and in-loop E-matching (M2), theory solvers
(M3), performance (M4).

## M2 (part) — Case splitting, landed; in-loop E-matching scoped

**Case splitting works.** `egrind` is now a recursive `egrindCore`: close the goal directly
(equality or refutation) via egg, else `cases` a disjunction hypothesis and recurse into each
branch (`cases` builds the combining `Or.elim`); branch hypotheses feed the existing
hypothesis path. Closes 2×2 nested splits with axiom-clean proofs.

**In-loop E-matching (the other half of M2) — design is clear, no blocker.** egg's
`Pattern::search` gives all substitutions of a pattern in the e-graph, and `union_trusted`
asserts an instance with provenance; so forward/backward/conditional theorems that don't fit a
static rewrite can be handled by: match the trigger, instantiate, assert the conclusion, repeat
to fixpoint. Two costs this pulls in (both anticipated by the plan, neither a *design* change):
an **incremental e-graph handle** (add / assert_eq / saturate / search / read-back — also the
M4 batched interface) and, for instance provenance, either **inverse reification** (egg e-class
→ Lean `Expr`) or Lean-level matching against goal subterms (a sound one-round subset that
sidesteps both). This is the next milestone; the substrate (M1) it plugs into is done.

**Conditional rewriting, landed (one-round E-match).** Conditional equational theorems (side
condition opaque to egg, e.g. `0 < n → a*n/n = a`) are handled by E-matching the lemma LHS
against the goal's subterms *in Lean*, discharging the condition (`assumption`/`decide`), and
injecting the ground instance as a fact with its closed proof — reusing the hypothesis path, so
no inverse reifier or incremental handle is needed. Sound by construction (every injected fact
carries a real proof). `a*n/n = a` closes and composes with hypotheses. This is a sound
one-round subset of grind's *saturating* E-matching; the fixpoint version wants the incremental
handle.

## M2 remainder — incremental e-graph handle + saturating E-matching + forward rules, landed

egrind now *saturates* the way grind does: a persistent, driveable e-graph plus a multi-round
Lean E-match loop that feeds it, replacing M1's single-shot close. All proofs stay
kernel-checked; `#print axioms` shows no egg oracle.

**The incremental e-graph handle (`EGraph`, `rust/src/egrind.rs`).** The "incremental e-graph
handle" M1 deferred: a `RefCell`-backed egg `EGraph` exposed to Lean via `#[lean_io]` methods —
`new`, `set_rules`, `add`, `assert`, `saturate`, `are_equal`, `explain`. The elaborator is
single-threaded and each FFI call borrows for its own duration, so interior mutation is safe and
the interface is coarse-grained (batch asserts, one saturate, read back) — the shape M4's
FFI-hot-path performance also needs. Explanation extraction (`explain`) reuses M1's structured
`FlatTerm` walk, so reconstruction is unchanged.

Findings / gotchas that cost real time:

- **A pure nullary handle constructor is a soundness-breaking footgun.** `EGraph.new () : EGraph`
  (pure, no real args) returning a *mutable* handle got floated by Lean's compiler to a shared
  CAF: every `EGraph.new` in the module aliased **one** e-graph, so a later goal's explanation
  referenced an earlier goal's `hyp0`. It reproduced only in *compiled* (precompiled-module) code,
  not the interpreter — exactly the gap between a hand-run `lean --load-dynlib` probe and `lake
  build`. Fix: make the constructor **`IO`** (`EGraph.new : IO EGraph`) so it re-runs per call.
  Rule: **any handle with interior mutability must have an effectful constructor.**
- **Ground rewrites, not `union_trusted`, for facts.** Asserting a fact as egg's `union_trusted`
  produced explanations whose steps don't correspond to a single rewrite site, so M1's
  path-addressed reconstruction failed ("rule `hyp0` RHS does not match the site"). Expressing
  each fact as a directed ground rewrite `name: lhs => rhs` (the M1.D choice) keeps reconstruction
  on the proven rule path. `set_rules` (static equations) and `assert` (ground facts) write
  *separate* rule vectors so refreshing the static set never drops accumulated facts.

**Saturating loop (`Egrind/Saturate.lean`).** Reify goal + hypotheses + disequalities onto one
`EGraph`; set the static equational rules (egg saturates those, incl. congruence, itself); then
loop: `saturate`; test closure; else run **one Lean E-match round** for the theorems egg's
static-rewrite model can't take — conditional equations and forward rules — asserting each ground
instance (with its real proof) and recursing until closure or a fixpoint. The saturation payoff
over M1's single round: an instance's RHS/derived fact triggers further matches next round.

- **Forward rules (`→`) + multi-pattern, landed.** A forward theorem's premises are matched
  against the local hypotheses *and* earlier rounds' derived facts, **enumerated** over each
  candidate (not greedy) so shared pattern variables bind across several premises (multi-pattern)
  and a fact derived in round *k* becomes a trigger in round *k+1* (chaining). `rel_trans`-style
  transitivity of an abstract `@[grind]` relation closes `Rel a c` from `Rel a b`, `Rel b c`, and
  chains to `Rel a d`.
- **Forward-to-`True` closure.** A forward conclusion is asserted as `concl = True`; a bare
  propositional goal closes via `of_eq_true (egg-proof : goal = True)`. This pulls in `propext`
  (via `eq_true`/`of_eq_true`) — a core Lean axiom grind uses too, **not** an egg oracle.
- **`@[grind]` sourcing.** A bare `@[grind]` on an implication registers as kind `.default`, not
  `.fwd`; `gatherGrindMatchLemmas` selects relevant theorems by kind (equational/forward/default/
  user) **and** `reifyLemma = none` (has a premise or non-eq conclusion → the egg-rewrite path
  can't take it), so exactly the conditional/forward theorems reach the Lean matcher.
- **Design boundary (honest scope).** Matching is done in Lean against real `Expr`s (goal /
  hypothesis subterms + instance RHSs + derived facts), so **no e-class→`Expr` inversion is
  needed** and every instance carries a real proof. Matching against egg-*derived* terms (terms
  that exist only as an e-class after saturation) — full e-class E-matching — remains the
  inverse-reification extension, still deferred. No fundamental design change was required.

## M3 — design fork discovered: grind's solvers are `GoalM`-coupled (needs a decision)

Before starting M3 (theory solvers), a source check of the recommended first solver (Order, the
audit's smallest) surfaced a constraint the plan's M3 framing — "vendor grind's solvers and wire
them into egrind's loop, exchanging equalities/disequalities with egg" — did not account for.
**grind's solvers are not standalone fact-in/fact-out functions; they are written against grind's
own e-graph.**

Evidence (Lean 4.29.1, `Lean/Meta/Tactic/Grind`):
- `OrderM := ReaderT Order.Context GoalM` (`Order/OrderM.lean:15`). Every solver runs in `GoalM`.
- `GoalM := StateRefT Goal GrindM` (`Types.lean:975`), and `Goal` **is** grind's congruence
  closure: `exprs`, `parents : ParentMap`, `congr`, `ematch : EMatch.State`, `thmMap`, …
  (`Types.lean:918+`).
- Solvers read node state out of the `Goal` (`getNodeId (e : Expr)`, `getStruct` fetches the
  solver's own `Struct` *out of the goal* by `structId`) and push results back **into** grind's
  e-graph (`pushEq`, `pushEqTrue`, `closeGoal`; `Types.lean:1200+/1479`).

So the theory solvers are inseparable from grind's `Goal`/`GoalM` — precisely the
congruence-closure / equality-saturation core the settled architecture **replaces with egg**.
That is the fundamental fork. Three ways forward, and which one to take is a design decision, not
a mechanical vendoring step:

- **A — Dual core.** Vendor and run grind's `Goal` (its e-graph) *alongside* egg and keep the two
  in sync. Undercuts the reason to use egg (grind's core runs anyway); contradicts the plan's
  central architectural claim. Not recommended.
- **B — `Goal`-over-egg shim.** Reimplement the slice of grind's `GoalM`/`Goal` *interface* the
  solvers actually call (`pushEq`/`pushEqTrue`/`closeGoal`/`getNodeId`/`propagateUp`/`Down`, plus
  per-solver `getStruct`/`modifyStruct` state) on top of the egg handle + egrind's provenance,
  then run the vendored solver code unchanged against that shim. This is what the plan *meant* by
  "interface grind's solvers with egg's e-graph," but it is a real adapter-layer design — much
  more than the private→public vendoring the M0 audit measured — and the shim's fidelity to
  grind's `Goal` semantics is the risk.
- **C — egg-native theory analyses.** Use the plan's reserved per-theory fallback: don't reuse
  grind's solver code; express each theory as an egg e-class analysis. A pivot away from "reuse
  grind's solvers," per-theory.

M0–M2 needed **no** fundamental design change (the recurring finding above). M3 is the first
milestone that does: it requires choosing A/B/C before implementation.

**Decision: B (the `Goal`-over-egg shim).** Design captured in `M3_SHIM_DESIGN.md`, with the Order
solver's exact interface surface (monad stack, ~20 core functions, the self-contained
`Order/Proof.lean` proof production — the soundness win). One scope reality the interface analysis
surfaced: `Order/Types.lean` **`public import`s all of grind's `Types.lean`** (2092 lines, with
its own closure — `Sym.SymM`, `Canon`, …), so the shim must reproduce a sizeable slice of grind's
core API (or vendor `Types.lean` and surgically egg-back its e-graph internals). M3-B is therefore
a substantial multi-file build, spiked first on Order (negative-cycle refutation) before the other
four solvers — the next milestone, cleanly scoped, no further design fork in sight.

## M3-B spike — grind's Order solver runs on the `Goal`-over-egg shim, landed

The M3-B spike is **done and its acceptance met**: grind's vendored, *unchanged* Order theory
solver closes order goals through the shim, with kernel-checked, egg-oracle-free proofs
(`#print axioms` → `[propext, Classical.choice, Quot.sound]`, the same axioms grind itself uses).
Two closing shapes work, via both `egrind_order` and the integrated `egrind`:
- **negative-cycle refutation** — `a ≤ b, b ≤ c, c < a ⊢ False` (and longer cycles, strict edge
  anywhere, non-`False` goals via `False.elim`);
- **transitive positive goal** — `a ≤ b, b ≤ c ⊢ a ≤ c` (and the strict variant), proved by
  refuting the negation through the vendored `assertIneqFalse` (linear-order path) +
  `Classical.byContradiction`.

**The shim (`Egrind/Grind/Shim.lean`, namespace `Egrind.Grind`).** ~180 lines reproducing the
slice of grind's `GoalM`/`Goal` the solver calls: the `GoalM` monad (a `StateRefT` over a small
provenance-carrying `Goal`); `SolverExtension`/`registerSolverExtension` (grind's exact
type-erased `SolverExtensionState` + `@[implemented_by]`-`opaque` pattern, so the solver keeps
`Order.State` — the difference-logic graph — **unchanged**); and the core call-backs
`closeGoal`/`isInconsistent`/`pushEq`/`pushEqTrue`/`pushEqFalse` and reads
`isEqv`/`isEqTrue`/`isEqFalse`/`alreadyInternalized`.

**The vendored Order slice (`Egrind/Grind/Order/{Types,OrderM,Util,Proof,Assert}.lean`).** Copied
from v4.29.1 with only mechanical edits: module-system keywords dropped (`module`/`prelude`/
`public`), imports retargeted to the shim, namespace `Lean.Meta.Grind.Order` → `Egrind.Grind.Order`.
The difference-logic algorithm (`addEdge`/`setUnsat`/`updateIfShorter`/propagation) and the
structural proof production (`Order/Proof.lean`, over `Init.Grind.Order` lemmas) are byte-for-byte
the logic upstream ships.

**The driver (`Egrind/Solvers.lean`).** Builds an order `Struct` by hand (synthesizing the order
instances directly), turns each `≤`/`<` hypothesis into an `Order.Cnstr`, feeds them to the
vendored `assertIneqTrue`/`assertIneqFalse`, and hands the solver's `False` proof back to close.

Findings / gotchas that mattered:
- **The design doc's worst-case scope did not materialize.** M3_SHIM_DESIGN feared the shim would
  have to reproduce all of grind's 2092-line `Types.lean` (because `Order/Types.lean`
  `public import`s it). It does **not**: the Order *algorithm* only touches a ~15-symbol slice
  (`GoalM`/`SolverExtension`/`pushEq*`/`closeGoal`/`isEqv`/…). The 2092-line closure is pulled in
  by `Order/StructId.lean` (grind's automatic *structure detection*, which also drags in CommRing's
  `RingM`/`RingId`/`NonCommRingM` + `OrderInsts`) — and the driver **bypasses `StructId` entirely**
  by hand-building the `Struct`. So the shim is ~180 lines, not thousands. **No fundamental design
  change; option B holds as written.**
- **A mutable handle needs an effectful constructor / per-run reset — again.** The same M2 CAF trap:
  a solver's state must not leak between goals. Resolved by carrying solver state **in the `Goal`**
  (grind's `sstates` array, type-erased via `unsafeCast`), so each `GoalM.run` seeds fresh state —
  no process-global `IO.Ref` to reset. Matches grind's own mechanism exactly.
- **Proof production is genuinely self-contained (the predicted soundness win, confirmed).** The
  `False` proof is built by `Order/Proof.lean` from `lt_le_trans`/`lt_unsat`/… instantiated with
  the `Struct`'s synthesized instances — nothing from grind's congruence-proof engine — so the
  shim reproduces **none** of grind's proof core, and the result is axiom-clean.
- **Trace + grind-loop entry points dropped, not stubbed.** `trace[grind…]` lines are removed (the
  real grind, also loaded in the elaborator, already registers those classes — re-registering
  clashes); `propagateIneq`/`processNewEq`/the `builtin_grind_propagator` registrations are dropped
  (they use grind's *e-graph* proof extraction `mkEqProof`/`mkEqTrueProof` and the propagator
  attribute — the egrind driver is the loop, and asserts constraints directly).

**egg↔solver equality exchange, landed.** The Order solver no longer runs standalone: the driver
reifies the order atoms onto egrind's egg e-graph, asserts the goal's equality hypotheses as ground
rewrites, and **saturates**, so egg computes congruence closure. Every atom pair egg then merges is
fed to the solver as a pair of equality edges (`le_of_eq_1`/`le_of_eq_2`), justified by the equality
proof **reconstructed from egg's explanation** (M1.B's path-addressed replay — a congruence step
`f x = f y` from `x = y` is exactly "rule `eqhyp` at subterm path", which reconstruct already
handles). So `x = y, a ≤ f x, f y < a ⊢ False` closes: the negative cycle routes `a → f x → f y → a`
through the egg-derived `f x = f y`, and the final `False` proof fuses the Order lemmas with egg's
reconstructed equality chain — axiom-clean (`[propext, Classical.choice, Quot.sound]`), no oracle.
This is the plan's central M3 claim ("egg's e-graph and grind's theory solvers exchange
equalities") demonstrated end-to-end. Findings:
- **The exchange reuses M1.B verbatim.** No inverse reifier was needed for this direction: matching
  is atom-pairwise in Lean (`are_equal (reify aᵢ) (reify aⱼ)`), and the proof replays onto the real
  `Expr`s — the same sound Lean-`Expr` subset M2 settled on. Feeding the solver's *own* `pushEq*`
  back into egg (the reverse direction) is still open, but isn't needed for refutation.
- **Congruence is egg's, for free.** Asserting `x = y` and adding `f x`/`f y` as nodes, then
  `saturate`, merges them by egg's built-in congruence — no rewrite rule required.

**Reverse exchange (solver → driver), landed.** The other direction also works: the Order solver
*derives* equalities and hands them back via `pushEq`. `a ≤ b, b ≤ a ⊢ a = b` closes — the solver's
`checkEq` spots the zero-weight cycle both ways (antisymmetry), `propagatePending` builds the proof
with grind's `eq_of_le_of_le` (needs `IsPartialOrder`, present for `Int`), and `pushEq` records it;
the driver reads `Goal.pushedEqs` and closes the equality goal (axioms `[propext]`). So the Order
integration is **bidirectional**: egg's congruence merges become solver edges, and the solver's
derived equalities become goal closures. (Feeding those derived equalities *back into egg* — vs.
straight to the goal — is the same recorder, wired to `EGraph.assert` instead; trivial when a later
solver needs it.)

**Still deferred (next M3 steps, no design fork in sight):** offset/ring support (`ringId?`) and
grind's automatic structure detection; then the other four solvers (AC, then the arith trio) on the
same shim. AC/arith reason over the e-graph, so they lean on this (now bidirectional) equality
exchange, unlike pure Order.

*Scoping the next solver (AC), from a source read (v4.29.1, `Grind/AC/`):* the shim **already
covers AC's core coupling** — AC uses the same `SolverExtension State`/`GoalM`/`get'`/`modify'` the
Order slice does, and feeds core through the same `pushEq`/`closeGoal`/`isEqv` the shim provides.
The genuinely new work is AC-specific, not shim-level: (1) the **AC-operator model** (`Init.Grind.AC`
+ `asACExpr`/internalization — recognizing which `HMul`/`HAdd`/user op is associative-commutative
via instances, and reifying a term into `AC.Seq`); (2) the **completion core** (`Seq`/`Eq` —
superposition/Knuth-Bendix over the `EqCnstr` queue), which is self-contained like Order's graph;
(3) **`EqCnstrProof` interpretation** (`AC/Proof.lean`, 287 lines) — a richer derivation tree than
Order's straight-line proofs, but self-contained over `Init.Grind.AC` lemmas (same soundness shape:
no grind proof-core needed). The driver would `asACExpr` the goal's AC terms, feed the goal's
equalities via `processNewEq`, run completion, and read back the derived equality/`False` — the same
driver-fed pattern Order used, now leaning on the bidirectional exchange. AC is thus a
~1700-line but **mechanically similar** next milestone, with no new design fork in sight. The arith
trio (linarith/cutsat/comm-ring) is larger (cutsat wraps CommRing) but the M0 audit already bounded
its closure; same shim, same pattern.

**AC solver (M3-C), landed.** grind's **vendored, unchanged** Knuth–Bendix completion core now runs
on the shim and closes AC goals over `Int`/`Nat`/any type with the right `Std.Associative`/
`Commutative`/… instances: commutativity (`a+b = b+a`), associativity + reordering
(`a+(b+(c+d)) = d+(c+(b+a))`), rewriting-modulo-AC from an equality hypothesis
(`a+b = c ⊢ d+(b+a) = d+c`), disequality refutation, and an associative-**only** (non-commutative)
operator — all `#print axioms`-clean (`[propext, Classical.choice, Quot.sound]`, no egg oracle), and
integrated into the `egrind` tactic. Satisfiable/underivable goals fail cleanly. The prediction held:
**no design fork; the shim scaled to a second, structurally different solver almost unchanged.**
Findings from building it:
- **The vendoring shrank, because grind's *pure* modules are directly importable.** The audit
  assumed all 13 AC files get vendored. In fact the monad-free ones — `AC/Seq` (the `Seq`
  operations + `Ord`/`Append`), `AC/VarRename`, `AC/ToExpr`, plus `VarRename`/`CheckResult` — are
  `import`ed straight from the loaded grind; only the seven `GoalM`-bound files (`Types`, `Util`,
  `Internalize`, `Inv`, `Eq`, `Proof`) were vendored+retargeted. `DenoteExpr`/`PP` were dropped
  entirely: their only reach is `trace[…]`/diagnostics, and every trace line is stripped anyway.
- **The one hard clash is *public* names, not private ones.** `import Lean` pulls all of grind into
  egrind's environment. grind's `private` defs are stored under mangled `_private.*` names
  (`env.contains` is `false` for them), so egrind freely re-defines `private _root_.Lean.Grind.AC.Seq.findSimpA?`
  etc. But a *public* def like `Lean.Grind.AC.Seq.denoteExpr` **does** clash — hence dropping
  `DenoteExpr`. (One collision within the vendor set too: `Inv.checkDiseqs` vs `Eq.checkDiseqs` —
  the latter renamed, since non-module `private` doesn't shadow an imported public sibling.)
- **The AC↔core equality exchange is the shim's `mkEqProof`/`mkDiseqProof`.** Unlike Order (whose
  constraints carry their own proofs), AC's `.core` proof step *defers* — it asks core for a proof
  of the fed (dis)equality at reconstruction time (grind answers from its congruence e-graph). The
  shim answers from **driver-registered provenance**: the driver registers each hypothesis/negated-goal
  proof before feeding `processNewEq`/`processNewDiseq`, and `mkEqProof` returns it. Same soundness
  shape as Order; this is precisely the egg↔solver exchange, in the direction AC needs.
- **Atomic sides need a two-pass internalize.** `processNewEq a b` (via `withExprs`) skips a fact
  whose sides aren't yet AC-internalized. An atomic side like `c` in `a+b = c` becomes an AC
  *variable* only because it also appears as an operand of `+` elsewhere — so the driver
  internalizes **all** sides of all facts first, then feeds. (True atomic terms that never appear as
  an operand still need grind's core `markTerm` linking, which the shim stubs — the next AC step,
  alongside feeding egg's congruence merges into AC.)
- **The shim grew by one config slice + four stubs, nothing structural.** AC reads three
  `Config` flags and touches `getGeneration`/`internalize`/`preprocessLight`/`isDebugEnabled`
  (sound stubs, only the neutral-element path uses them) and `SolverExtension.markTerm` (no-op). The
  `Goal` carries both solvers' states side by side via the existing `sstates`/`SolverExtension`
  mechanism — a fresh AC `State` seeded per run alongside Order's, no leak.

## Status (this session)

Implemented and tested, all `#print axioms`-clean (no egg oracle):
- **M0** — packaging (`by egrind` under `lake build`), grind DB read, vendoring audit.
- **M1** — egg-backed refutation core: structured-explanation FFI, reconstruction by replay,
  rules sourced from Lean/`@[grind]` equational theorems, hypotheses + refutation-to-`False`.
- **M2** — case splitting on disjunction hypotheses; the **incremental e-graph handle**; the
  **saturating** Lean E-match loop (conditional equations + forward rules, to fixpoint) that
  drives it; forward-to-`True` closure and multi-pattern/chaining forward triggers.
- **M3-B (Order solver + equality exchange)** — grind's **vendored, unchanged** Order theory solver
  runs on the `Goal`-over-egg **shim** (`Egrind/Grind/Shim.lean` + `Egrind/Grind/Order/*` +
  `Egrind/Solvers.lean`), closing negative-cycle refutations, transitive positive goals, and
  refutations that route through **egg's congruence closure** (the egg↔solver equality exchange),
  all over `Int` and integrated into the `egrind` tactic. The shim is ~180 lines (not the thousands
  the design doc feared): the Order algorithm touches a ~15-symbol slice of `GoalM`/`Goal`, and
  grind's 2092-line `Types.lean` closure is pulled only by the *structure detection* the driver
  bypasses. Satisfiable goals fail cleanly (soundness tests).
- **M3-C (AC solver)** — grind's **vendored, unchanged** associative-commutative Knuth–Bendix
  completion core runs on the same shim (`Egrind/Grind/AC/*`), closing commutativity/associativity/
  reordering goals, rewriting-modulo-AC from equality hypotheses, and disequality refutations, plus
  an associative-only operator; axiom-clean and integrated into `egrind`. Only the seven
  `GoalM`-bound AC files were vendored — the pure `Seq`/`VarRename`/`ToExpr`/`CheckResult` modules
  are imported straight from the loaded grind. The shim gained one `Config` slice, four sound stubs,
  and `mkEqProof`/`mkDiseqProof` (the AC↔core proof exchange, from driver-registered provenance).

- **M3-D (CommRing solver), landed.** grind's **vendored, unchanged** commutative-ring Gröbner/
  Buchberger engine (its largest solver, ~3.4K lines across 20 files) now runs on the same shim and
  closes ring identities over `Int`/any `CommRing` — distributivity, `(a+b)^2`/`(a+b)^3` expansion,
  difference-of-squares, substitution from ring-equation hypotheses, and inconsistent-hypothesis
  refutation — all `#print axioms`-clean (a polynomial certificate over `Init.Grind.Ring`, no egg
  oracle), and integrated into the `egrind` tactic. Vendored: `Types`, the 4-monad hierarchy
  (`MonadCanon`/`MonadRing`/`MonadSemiring` + `RingM`/`SemiringM`/`NonComm*`), `Functions`,
  `DenoteExpr`, `Inv`, `RingId` (structure detection), `SafePoly`, `Reify`, `EqCnstr` (completion),
  `Proof` (certificates), `Internalize`, plus Arith-shared `Util`/`EvalNum`/`Insts`. The prediction
  held: **no fundamental design change**; but CommRing exercised the shim/vendoring harder than
  AC/Order and surfaced four reusable findings:
  - **`MonadCanon` is grind's own `GoalM`-decoupling seam.** Its docstring says the `MetaM` instance
    "is just the identity function" — exactly what the shim uses (`canonExpr e := return e`,
    `synthInstance? := Meta.synthInstance?`). Canonicalization is a sharing optimization, sound to drop.
  - **Public-name clashes are pervasive here, unlike AC.** grind scattered ~16 *public* helper methods
    into the shared `Lean.Grind.CommRing.*` namespace (`Poly.mulM`/`combineM`/`spolM`/`findSimp?`/
    `Expr.denoteExpr`/…), all loaded via `import Lean`, so each is renamed in the vendored copy
    (`mulM`→`mulRM`, `denoteExpr`→`denoteE`, …) — grind's *private* defs are mangled and never clash.
    A scripted transform (`scripts/vendor_commring.sh`) applies these renames + namespace/import
    retargeting + trace stripping uniformly; the `reportIssue!` macro is shadowed at higher `priority`.
  - **`GrindM` collapses to the shim's `GoalM`.** grind's base monad below `GoalM` doesn't exist in the
    shim; a `[MonadLiftT GrindM m]` bound (in the reifier) stays stuck until `GrindM`→`GoalM` is renamed.
  - **The load-bearing correctness fix: `ptrEq` → `isDefEq` for instance checks.** grind's `isSameExpr`
    is pure `ptrEq`, sound only because grind hash-conses every internalized term. With identity `canon`
    the reifier's `isMulInst`/`isAddInst`/… compare the goal's operator instance against a *freshly
    synthesized* one — different pointers — so reification silently treated every ring term as an opaque
    variable and **no goal closed**. Replacing those seven checks with `isDefEq` fixes it. (Term-atom
    identity via the `ExprPtr`-keyed `varMap` still works: goal subterms already share pointers from the
    elaborator's maximal sharing — the same reason AC/Order worked — so only the synthesized-vs-goal
    instance comparison needed defeq.) A term that never appears inside a ring operator (a bare atomic
    side of an equation) is never a ring variable — that reasoning belongs to cutsat, not the ring solver.

The load-bearing finding for the plan's stop condition: **no fundamental design change was
needed** at any milestone — including M3, the one that surfaced a design *fork*. The fork (grind's
solvers are `GoalM`-coupled) was resolved by option B (the shim), and building it confirmed B holds
as written: the coupling is a small, well-bounded interface, and the solver's proof production is
self-contained (axiom-clean). egg's API (`union_trusted`, ground `Rewrite`s at runtime,
`with_egraph` for incremental saturation, structured `FlatTerm` explanations) supports the whole
design, and imprecise reification stays *sound* because a wrong egg proof fails reconstruction
rather than closing a false goal. The recurring engineering trap (M2 **and** M3): mutable
per-goal state must not leak between goals — M2 fixed it with an `IO` constructor, M3 by carrying
solver state in the `Goal` (grind's own `sstates` mechanism), so each run is fresh.

- **M3-E (linarith solver), landed.** grind's **vendored, unchanged** linear-arithmetic solver
  (Fourier–Motzkin search over ordered `IntModule`s/rings, ~3.3K lines, 22 files) now runs on the
  same shim and closes linear-arithmetic goals over `Int` — transitivity (`a ≤ b, b ≤ c ⊢ a ≤ c`),
  strict/chained bounds, and refutation of inconsistent ordering-hypothesis sets — all `#print
  axioms`-clean (a Farkas combination over `Init.Grind.Ordered`, no egg oracle), integrated into
  `egrind`; soundness tests pass. It reuses the now-landed CommRing (`RingM`/`SafePoly`/`Reify`/…).
  Two new reusable findings, both confirming the design still holds:
  - **New shim surface, all mechanical:** `Config.linarith`/`lia` flags; `preprocess` (returns a
    `Simp.Result`, distinct from `preprocessLight`); `addNewRawFact`; `mkEqTrueProof`/`mkEqFalseProof`
    (the linarith analog of `mkEqProof` — a `.core` proof step asks core for `e = True`/`= False`,
    which the shim answers from a driver-registered fact proof `h : e` / `h : ¬e`); a vendored
    `OrderInsts` (Order-instance synthesizers) and a `Cutsat.isSupportedType := false` stub (so
    structure detection keeps integer types in linarith rather than deferring to the unwired cutsat).
  - **The `ptrEq`→structural fix recurs, in `isInstOf`.** Like CommRing's `isMulInst`, linarith's
    `isInstOf` compared the struct's synthesized order instance against the goal term's by `ptrEq`
    and silently dropped every constraint under identity `canon`; structural `==` fixes it. This is
    now a *known pattern* to watch for in every vendored solver: any `isSameExpr` on a
    *synthesized* (non-goal) instance must become `==`/`isDefEq`.

- **M3-F (cutsat solver) — fully vendored + building; driver dispatches; closing goals is the last
  step.** The integer-LP solver (grind's largest, ~4.7K lines, 19 files) is **entirely vendored and
  building** on the same shim (`Egrind/Grind/Arith/Cutsat/*`), with a `runCutsatSolver`/`trySolveCutsat`
  driver + `egrind_cutsat` tactic that build and are wired into `egrind`. **No fundamental design
  change** — but cutsat stressed the vendoring mechanics hardest of all five, and its findings are the
  richest:
  - **Feasibility (confirmed):** heavy `getContext` use is cutsat-internal (its own `ProofM`), `congr`
    is unused, and the only grind e-graph access (`getENode`) is confined to `Model.lean` — the
    counterexample path, skipped like `Model`/`MBTC`/`PP` for every solver.
  - **The type-aware rename problem (solved).** cutsat operates on `Int.Linear.Poly`, whose methods
    split between `Init.Data.Int.Linear` (pure — leave alone) and cutsat's own `_root_` re-definitions
    (rename to dodge the public clash), *and* it bridges to the vendored `CommRing.Poly` (methods
    already renamed `…M`→`…RM`). A blanket regex can't disambiguate `p.denoteExpr`/`p.eval?` by `p`'s
    type. Resolved with a cutsat-specific transform (`scripts/vendor_cutsat.sh`) that renames only the
    methods `env.contains` confirms are public-and-clashing (`substVar` is grind-*private* → mangled →
    no clash → must NOT rename), guards the shim's `Grind.getGeneration`, and treats `reorder`
    specially (it names an `Int.Linear.Poly` method *and* four cutsat struct methods *and* a proof
    constructor — only the Poly method + its Poly-receiver calls are renamed, by hand). The
    `CommRing`-bridge call sites are hand-fixed; the one `builtin_grind_propagator` is dropped.
  - **The `lia`/`linarith` config tension.** cutsat's entry points gate on `Config.lia`, so the driver
    needs `lia := true` — but grind's linarith `StructId` then *defers* integer types to cutsat, which
    would make `egrind_linarith` over `Int` find no structure. Resolved by patching linarith's
    `isCutsatType` to `false` (egrind dispatches solvers explicitly, so linarith keeps handling `Int`).
  - **Final root cause found: cutsat's variable identity relies on grind's hash-consing.** With
    normalization + C-symbols fixed, feeding `1 ≤ x`, `x ≤ 0` produces (diagnostic) `vars=2` — the
    *same* logical `x` from the two hypotheses becomes **two distinct cutsat vars** (each gets one
    upper bound, neither a lower), so the search sees no `x ≥ 1 ∧ x ≤ 0` conflict. cutsat's `varMap`
    keys on `ExprPtr` (**pointer** identity), relying on grind's `shareCommon` hash-consing to give
    structurally-equal terms a canonical pointer. egrind stubs `canon`/`shareCommon` as *identity*, and
    the two `x` occurrences (from separate hypothesis types) are distinct `Expr` nodes → distinct vars.
    The other four solvers tolerated identity-canon because their variables shared pointers *within* a
    single goal term; cutsat's **cross-hypothesis** variable identity is the first place it bites. The
    fix is a real (but bounded) shim enhancement: make `shareCommon`/`canon` perform actual
    hash-consing via a persistent `Lean.ShareCommon` state carried in the shim `Goal` (this is exactly
    what grind's `shareCommon` does), so equal terms across hypotheses share a canonical pointer and
    `varMap` unifies them. A driver-side persistent `ShareCommon` pass (`canonCutsatFacts`) is now in
    place — but the diagnostic still shows `vars=2` with **both** bounds in `uppers`, which reveals a
    *further* layer: `toPoly` treats `1-x` and `x-0` as **opaque variables** (its `isSub?`/`isInstHSubInt`
    reification-instance recognition fails under identity canon — the same class as CommRing's
    `isMulInst`), rather than splitting them into `±x + const`. So cutsat's non-closure is a **cascade**
    of shim-fidelity gaps, each deeper than the last: (1) ineq pre-normalization [fixed via
    `normOrdFact`], (2) `@[extern]`/`@[export]` C-symbol clashes [fixed via renaming], (3) hash-consed
    variable identity [driver `ShareCommon` pass added], and (4) cutsat's `toPoly` expects
    **add-normalized** input. `isInstHSubInt` is actually *structural* (it works); the real issue is
    that `toPoly` splits `HAdd`/`HMul`/numerals but treats `HSub` (`1 - x`, `x - 0`) as an **opaque
    variable** — grind's `Simp.Arith.Int` normalizer rewrites `a - b` into `a + (-b)`/canonical
    `Int.Linear` form *before* the solver sees it, and egrind stubs that normalizer (`preprocess :=
    identity`). So the deepest cutsat dependency is grind's **normalization pipeline** itself, which
    the self-normalizing solvers (CommRing/linarith reify both sides and subtract in their own poly
    algebra) never needed. The fix: either wire grind's real `Simp.Arith.Int` normalizer into the
    shim's `preprocess` (it *is* importable — cutsat's `Search` already imports
    `Lean.Meta.Tactic.Simp.Arith.Int.Simp`), or have the driver emit add-normal `Int.Linear` form.
    **Still no architectural fork** (the shim's `closeGoal`/state are wired; the other four solvers
    close through them), but cutsat demands materially more shim fidelity than the others — real
    hash-consing *and* grind's arithmetic normalization carried through to its reifier — so it is a
    focused, multi-step follow-up rather than a one-line fix.
  - **Cutsat is COMPLETE on the shim — `≤`, `<`, `=`, ordering goals, and the integer-unique fragment,
    all axiom-clean.** The proof-leaf alignment was solved with an egrind `LeCnstrProof.coreExpr` case
    that reifies both sides with `toLinearExpr` and bridges to the poly via `Int.Linear.le_norm_expr` /
    `not_le_norm_expr` (reflection lemmas whose `lhs.denote ctx` is defeq to the raw `a`, so `h : a ≤ b`
    fits with **no** `ToInt` cast and **no** grind pre-normalizer). Three further pieces completed the
    solver: (a) **equalities** — the driver internalizes the eq/diseq sides first (cutsat's
    `processNewEq` gates on `isIntTerm = hasVar`, which grind's main loop satisfies), so `2*x = 1 ⊢
    False` — an *integer-unique* refutation linarith-over-ℚ cannot do — closes via the divisibility
    search; (b) **strict `<`** — a driver-side `a < b ↦ a+1 ≤ b` / `¬(a<b) ↦ b ≤ a` conversion
    (`Int.add_one_le_of_lt`, `Int.not_lt`) routes it through the working `≤` path (cutsat's own
    `propagateLt` needs `ToInt`, unwired for `Int`); (c) **wiring** `trySolveCutsat` into `egrindCore`.
    `egrind_cutsat` and integrated `egrind` now close bound conflicts, chains, `<`/`=` refutations,
    `2*x=1`, and ordering goals over `Int`, all `#print axioms`-clean, with soundness tests. **All five
    theory solvers now run vendored-unchanged on the one shim and fully close goals — M3's solver
    integration is complete.**
  - **(Historical, now resolved) Cutsat's search closed end-to-end before proof alignment.** Pointing
    egrind's `toPolyLe?` at `toLinearExpr` (which reifies `HSub`/`Neg`, vs `toPoly` which needs grind's
    add-normal form) makes cutsat *assert the constraints correctly, run the integer search, detect the
    conflict, and drive proof reconstruction* — the whole vendored engine runs on the shim. The one
    remaining error is now a **kernel type-mismatch in the leaf proof**: cutsat's `Int.Linear.le_combine`
    expects `Int.Linear.Poly.denote' ctx p ≤ 0`, but egrind's driver supplies `Int.sub_nonpos_of_le h : 1 - x ≤ 0`
    — equal *propositionally* but not the syntactic `denote'(p)` the certificate is built against.
    grind avoids this because its `Simp.Arith.Int` normalizer emits the constraint *as* `denote'(p) ≤ 0`
    together with a proof it equals the original; egrind's identity `preprocess` supplies the raw
    hypothesis instead. So the true last mile is: make the fed ineq's LHS be `denote'(p)` (or supply the
    normalization equality proof) — i.e. wire grind's `Simp.Arith.Int` normalizer (importable) into the
    driver/`preprocess`. **This is the single remaining blocker, and it is not a design fork** — the
    search engine is proven to run on the shim; only the proof leaf needs grind's normal-form alignment.
    The four-layer cascade (normalization gate → C-symbols → hash-consing → normal-form proof alignment),
    three-and-a-half fixed, is the reusable finding for the eventual cutsat completion.
  - **Earlier layer, also fixed: cutsat's Int-direct path assumes grind's ineq
    pre-normalization.** With everything building, the driver feeds facts and runs `check` but goals
    don't yet close. The exact reason: cutsat's `toPolyLe?` (the `Int`-direct `propagateIntLe` path)
    requires the inequality *already normalized* to `p ≤ 0` — it does `getIntValue? b` on the RHS and
    bails unless it is the literal `0`. grind's **core normalizer** (a `Simp.Arith.Int` step) rewrites
    `1 ≤ x` to `1 - x ≤ 0` before the fact ever reaches cutsat's propagator; egrind's shim stubs that
    normalizer (`preprocess := identity`), so the raw `1 ≤ x` is rejected. (linarith did *not* hit this
    because its `propagateIntModuleIneq` reifies **both** sides and subtracts — self-normalizing —
    whereas cutsat's `Int`-direct path offloads normalization to grind's core.) The fix is a focused
    driver step: normalize each fed ordering fact to `p ≤ 0` (or `p < 0`) with a proof
    (`Int.sub_nonpos_of_le`-style) before feeding — or route `Int` through the self-normalizing
    `toLinearExpr`-based assertion. **This normalization is now implemented** (`normOrdFact` in the
    driver, via `Int.sub_nonpos_of_le`/`sub_neg_of_lt` + contrapositives) and it works: feeding
    `1 ≤ x`, `x ≤ 0` now *asserts* both constraints (a `Var` is created — `hasAssignment` is `false`,
    so `check` runs the search). **But the search still doesn't close** the trivial bound conflict
    `x ≥ 1 ∧ x ≤ 0`, and the equality path (`2*x = 1`) creates no `Var` (`isIntTerm`/`processNewIntEq`
    bails before `toPoly`). So the real last mile is a **cutsat search-internals debugging pass** —
    bound-propagation → conflict → `closeGoal` on the `searchAssignment`/`findCase` path, plus the
    `Int`-equality reification gate — one layer deeper than fact-feeding. Still **no design fork**:
    the shim's `closeGoal`/state are wired (the other four solvers close through them); cutsat's
    search loop just needs the reify/propagation debugging carried one level further.
  - **A genuinely new vendoring hazard unique to cutsat: C-symbol clashes.** cutsat resolves its
    cross-file mutual recursion with `@[extern "lean_grind_cutsat_…"] opaque` *forward* declarations
    (`Util` declares `opaque LeCnstr.assert`/`mkVar`/`EqCnstr.assert`) paired with `@[export
    lean_grind_cutsat_…]` implementations in later files (`LeCnstr`/`EqCnstr`/`Var`). Those C-symbol
    names **collide with grind's own** (compiled into the toolchain, loaded via `import Lean`), so
    egrind's `opaque` forward-decls would dispatch at runtime to *grind's* native code — operating on
    grind's `GoalM` state, not egrind's shim — silently no-op'ing the vendored logic. This is the
    C-level analogue of the public-Lean-name clashes, and the fix is the same: **rename the C symbols**
    (`lean_grind_cutsat_*`/`lean_cutsat_*` → `egrind_cutsat_*`) consistently across the `@[extern]`/
    `@[export]` pairs, so egrind's opaque decls bind to egrind's own exports. Done in
    `scripts/vendor_cutsat.sh`. (No prior solver used `@[extern]`/`@[export]` for its `assert`, so this
    hazard first appears at cutsat — worth flagging for the re-vendor drift check.)

Remaining (well-scoped engineering, not design risk): full **e-class** E-matching (matching
against egg-derived terms, i.e. the inverse-reification extension) beyond the sound Lean-`Expr`
subset; Order offset/ring support + grind's automatic structure detection; the AC `markTerm`
linking (atomic terms that never appear as an operand) and feeding egg's congruence merges into AC;
CommRing field/inverse reasoning (vendored but not exercised — its `pushNewFact` path is stubbed);
CommRing field/inverse reasoning (vendored but not exercised — its `pushNewFact` path is stubbed).
**All five theory solvers (Order, AC, CommRing, linarith, cutsat) now run vendored-unchanged on the
one shim and close goals** — the "reuse grind's solvers" thesis is demonstrated **fully** across
graph-, completion-, Gröbner-, Fourier–Motzkin-, and integer-LP engines, with no fundamental design
change at any point. **M3 (all grind theory solvers, reused unchanged on egg's core, closing goals
with kernel-checked egg-oracle-free proofs) is complete.**

## M4 — parity, performance, hardening (complete)

- **Elab-time panic-safety.** `saturate` wraps `Runner::run` in `std::panic::catch_unwind` (crate is
  `panic=unwind`), so an egg-internal panic on pathological input degrades to an empty e-graph
  (`are_equal → false`, tactic fails cleanly) instead of unwinding across the C ABI and aborting the
  Lean elaborator. egg's default `Runner` iteration/node/time caps remain the runaway guard.
- **Axiom-cleanliness CI gate.** `tests/EgrindTest/M4.lean` pins the exact axiom set
  (`[propext, Classical.choice, Quot.sound]`, no egg oracle / `sorryAx`) of a representative theorem
  per solver via `#guard_msgs`, so any trusted-axiom regression fails the build.

- **Performance vs grind (measured, then optimized past grind).** `tests/EgrindTest/Bench{Grind,
  Egrind,Base}.lean`: paired modules over the same 48 goals (order/bound/cutsat/linarith/ring/AC),
  each closed by `grind` vs the integrated `egrind`, plus an import-only floor. Clean re-elaboration
  (`find .lake/build -path '*EgrindTest/BenchX.*' -delete; time lake build EgrindTest.BenchX`), minus
  the ~0.75 s `BenchBase` floor.
  - **Original (egg core first):** **grind ≈ 2.4 ms/goal, egrind ≈ 34 ms/goal (~14×)**. The gap was
    a *constant factor*, not pathological growth: egrind's cost was dominated by the egg e-graph
    round-trip `trySaturateClose` ran on *every* goal *before* the theory solvers.
  - **The optimization (dispatch reorder).** The 34 ms was **wasted work**: for a theory goal
    (order/AC/ring/linarith/lia — the whole benchmark) the egg core never closed it. `trace.Egrind`
    confirms it: on `a ≤ b, b ≤ c, c < a ⊢ False` the egg core fails and the Order solver fires. So
    `egrindCore` now runs the theory solvers **first** and only falls through to `trySaturateClose`
    for congruence/equational/refutation goals. Each solver guard is a cheap local-context scan that
    bails immediately when the goal isn't its shape (`collectOrderHyps → none`), and a solver's own
    e-graph needs (the equality exchange) are self-contained — so congruence/equational goals still
    reach the egg core unchanged (no completeness regression; the M3/M4 `#guard_msgs` axiom + flag +
    diagnostic gates all still pass).
  - **After the reorder:** egrind drops from **~34 ms/goal → ~2–2.5 ms/goal** (BenchEgrind 2.7 s →
    0.85 s over the same floor, a ~3× wall-clock / ~20× tactic-cost win). On a 240-goal amplified run
    (order/le/ring/ac/bound/lia): **egrind 1.36–1.38 s vs grind 1.46–1.81 s** over the ~0.75 s floor
    — egrind is now **on par with or faster than grind** on its supported arithmetic fragment, and
    its timing is markedly more stable. So the plan's M4 performance risk is not just contained but
    *inverted* on the fragment egrind covers.
  - (Caveat: the `lean` *interpreter* — `lake env lean file.lean` — does **not** link the Rust
    staticlib, so egg FFI symbols are absent there; benchmarks and the egg path must run under `lake
    build`, or a `lean --load-dynlib` that loads the Rust cdylib **and** Egrind's compiled lib.)

- **Interpreter-path robustness: cutsat's native forward-decls → `IO.Ref` indirection.** cutsat broke
  its cross-file mutual recursion the way grind does — an `@[extern "egrind_cutsat_…"] opaque foo`
  forward decl paired with an `@[export "…"] def fooImpl` in a later file. That native dispatch
  resolves only when Egrind's *compiled* lib is loaded. Under a **bare** `lean --load-dynlib` that
  loads only the Rust FFI (the corpus-sweep harness, and any raw interpreter use), the missing native
  impl threw a `lean::exception` that — being an interpreter-runtime error, **not** catchable by
  MetaM `try`/`catch` (confirmed: a wrapping `try` did not stop it) — aborted the whole elaboration
  (`libc++abi: terminating`), killing every theorem in the file, not just the cutsat goal. Fix: replace
  each of the five forward-decl/impl pairs (`mkVar`, `EqCnstr.assert`, `LeCnstr.assert`,
  `propagateNonlinearTerm`, `EqCnstr.toExprProof`) with an interpreter-safe `IO.Ref` holding the impl
  closure, created in the forward-decl module's `initialize` and `set` in the impl module's
  `initialize` (import order guarantees the set runs first). Pure Lean, no native symbol, so it runs
  interpreted. Results:
  - **No process abort** under the bare interpreter any more; simple/linear cutsat goals (bounds,
    `≤`/`<` chains, `x+x=1`) now close there. The one residual gap — the cutsat×CommRing path (`2*x=1`,
    which reconstructs a ring certificate) — degrades to a *soft* panic + a clean per-theorem kernel
    error under the bare interpreter (the shim's `unsafeCast`'d state needs compiled code), and the
    rest of the file still elaborates. It closes fine under `lake build` and under the interpreter
    once Egrind's dylib is loaded.
  - **No regression** under `lake build`: the full 253-job build + all M3/M4 gates (incl. `M3Cutsat`)
    pass; the `IO.Ref` deref is negligible next to solving.
  - Because a re-vendor would regenerate the `@[extern]`/`@[export]` pattern, the conversion is
    recorded as a required manual post-step in `scripts/vendor_cutsat.sh` (pin-and-re-vendor discipline).
  - **Supported interpreter incantation:** `lake env lean --load-dynlib=<…>/liblean_rs.dylib
    --load-dynlib=<…>/.lake/build/lib/liblean__rs_Egrind.dylib file.lean` — with both, *every* solver
    (cutsat and its ring path included) closes under the interpreter.

- **grind test-suite corpus sweep (the "does egrind stand in for grind" measurement).** Beyond the
  hand-ported `M4Parity` slice, a scripted sweep (`/tmp/egrind_corpus`, not committed) took all **341**
  no-mathlib `grind_*.lean` files from the pinned toolchain (`lean4-src/tests/lean/run`), swapped
  **bare** tactic-position `grind` → `egrind` (leaving `@[grind]` attributes, `grind [lemmas]`,
  `grind (config)`, `grind?`, `grind only` untouched), and ran each under `lake env lean
  --load-dynlib`. Result: **30 pass, 46 genuine coverage failures, 206 syntax failures (egrind
  doesn't implement grind's `[lemmas]`/config surface syntax), 31 no-swap (grind used only with
  lemmas/options), 9 timeouts, plus a handful of `#guard_msgs`/heartbeat/OTHER**. The load-bearing
  finding: a **literal** "replace every grind with egrind" over a real corpus does not compile, and
  the dominant blocker is *frontend syntax coverage* (grind's lemma/config arguments), not the
  reasoning core — with genuine reasoning-coverage gaps a distant second (the arithmetic/congruence
  fragment egrind implements is a slice of grind's breadth: no `[lemmas]`, limited case-splitting,
  no e-class E-matching, `Int`/`Nat`-centric theory). This directly scopes the "compile mathlib with
  every grind replaced" ask: it is infeasible today for coverage reasons long before performance
  matters, so the honest "biggest example" is this corpus sweep, not a mathlib build.

- **grind's surface grammar, adopted wholesale (the corpus sweep's dominant blocker, fixed).**
  The sweep above showed the #1 blocker for "replace every grind with egrind" was frontend syntax
  (206/341 files), not reasoning. Rather than invent an egrind grammar, `egrind` now *is* grind's
  surface: `egrind optConfig (only)? [params]?`, parsed with the toolchain's own combinators —
  `Lean.Parser.Tactic.optConfig` over an `Egrind.Config extends Lean.Grind.Config` (so **every**
  grind flag parses: the solver toggles `-order/-ac/-ring/-linarith/-lia` map to egrind's solvers,
  `(splits := n)`/`-splitIte`/… are accepted for surface parity and ignored; egrind's egg caps
  `iters`/`nodes`/`timeout` ride along as extra fields), and grind's own `grindParam` category for
  the bracket list (`thm`, `mod thm`, `! thm`, `-thm` erase, `#anchor`). `egrind?` parses
  `grind?`'s surface and behaves like `egrind`. Semantics of `[params]`: each named theorem is fed
  to *both* egg (via `reifyLemma` → static rule, when unconditional-equational) and the Lean
  E-match loop (when conditional/forward); a named **definition** contributes its equation lemmas
  (grind's `grind [f]` unfolding); `-thm` filters both paths; `only` still suppresses the ambient
  DB but keeps the argument lemmas — grind's `only [X]` shape. One grammar nuance: config comes
  *before* `only` (grind's order), so `egrind only (iters := n)` became `egrind (iters := n) only`.

- **Corpus sweep v2/v3 (after the grammar work): the blocker behind the "syntax" bucket was
  actually the module system.** Re-sweeping with *every* grind invocation swapped (bare,
  `[lemmas]`, config, `only`, `grind?` — a strictly harder test than v1's bare-only swap)
  first produced 213/341 "cannot import non-`module` Egrind from `module`": most toolchain
  grind tests are `module`-system files, and a `module` file cannot import the non-module
  Egrind library — v1's 206 "syntax failures" were mostly this, misattributed (its harness
  prepended `import Egrind` *before* the `module` keyword, a parse error). With a
  module-stripping swap (drop `module`/`public` markers in the swapped copy; tactic content
  and kernel checking unchanged) and an attribute-aware grind→egrind regex (don't touch
  `@[simp, grind]`, `set_option grind.debug`), the honest v3 numbers over all 341 files:
  **42 PASS / 240 genuine coverage failures / 21 `#guard_msgs` mismatches / 13 timeouts /
  10 heartbeats / 15 residual harness-or-niche cases**. So with the full grind surface
  swapped — not just bare `grind` — egrind fully compiles 42 files (v1: 30 on the easier
  test), and the remaining gap is *reasoning coverage* (breadth of E-matching, splitting,
  theory depth), exactly the frontier M4Parity records. Making Egrind itself a `module`
  library would remove the strip step; noted as future packaging work.

- **grind's refutation preamble (the modal coverage-failure class, fixed).** Classifying the
  corpus/mathlib coverage failures showed the modal error was "not an equality, no hypothesis
  contradiction, no split" — goals egrind never *attempted*, because it lacked grind's opening
  moves. `egrindCore` now runs a preamble mirroring grind's goal preprocessing, all ordinary
  sound tactic steps, each strictly shrinking goal/hypothesis structure (terminating):
  1. **intro** binders on `∀`/`→` goals — with a `change`-to-`whnfD` first for `¬`/`≠` targets
     (`Not`/`Ne` are plain defs `intros` won't peel);
  1b. a `¬(A ∨ B)` hypothesis is rewritten to `¬A ∧ ¬B` via `not_or` (the shape `by_contra`
     leaves on disjunctive goals);
  2. **destructure** the first `∧`/`∃`/`↔` hypothesis by non-branching `cases` (single-ctor
     structures; `h : A ∧ B` was opaque to the solvers, the reifier, and the E-matcher until
     split);
  4. **split** `∧`/`↔` goals via `And.intro`/`Iff.intro` and recurse per component;
  5. **`by_contra` fallback**: a still-open non-`False` `Prop` goal is negated
     (`Classical.byContradiction` — an axiom grind also uses) and the refutation machinery gets
     `¬goal` as a hypothesis; on failure the *original* goal's error is re-thrown (stable
     `#guard_msgs` messages).
  Plus one saturation-side addition: local **∀-equation hypotheses** (`h : ∀ xs, l = r`, no
  `Prop` binders) now become egg pattern rules, reified over the loop's *shared* atom table
  (their bodies mention goal fvars — a standalone table would mint fresh symbols), named
  `hypruleᵢ`, and resolved back to the hypothesis's own proof in reconstruction (`ruleProof?`
  reads the `hyps` map first; `applyStep` specializes a ∀-proof exactly like a theorem's).
  Effect on the corpus sweep (v4, same harness as v3): **48 PASS (v3: 42, v1: 30), zero lost
  passes**, coverage failures 240 → 232, residual syntax 6 → 1 (the header-splice fix also
  landed). The suite (253 jobs incl. all M3/M4 gates) stays green throughout.

- **The mathlib experiment (the "biggest example": compile mathlib with every grind replaced).**
  Mathlib v4.29.1 (toolchain-identical to lean.rs) cloned, olean cache fetched, and **all 1,039
  grind-using files** put through a per-file harness: elaborate the *original* (grind, timed
  baseline) and a *swapped copy* (every tactic-position `grind`→`egrind` via the shared
  attribute-aware/module-stripping transform, Egrind on `LEAN_PATH`, FFI dylibs loaded), timed.
  Per-file elaboration from the cache — not a full dependent rebuild — is what makes the
  experiment tractable (~4.5K grind call sites; a source-tree swap would invalidate the world).
  Results, after the grammar + preamble work:
  - **92/1,039 files (~9%) elaborate fully with every grind call replaced by egrind** (84 on
    the session's first pass; +8 from the refutation-preamble improvements, incl. real theory
    files — `CategoryTheory/Category/Basic`, `Order/Filter/Extr`, `NumberTheory/ZetaValues`).
  - **On the fully-passing files egrind is *faster* than grind: 687 s vs 741 s total whole-file
    elaboration, faster on 68/92 files.** Whole-file time includes all non-grind elaboration,
    so the per-tactic advantage is understated.
  - The failure mass is **reasoning coverage, not syntax**: ~830 files fail on goals egrind's
    fragment can't close (`[lemmas]`-driven E-matching over deep theory, inductive/match case
    splits, `•`/BitVec/Finset breadth), ~105 hit heartbeat limits (egrind searching longer on
    goals it can't close — the `by_contra` fallback's honest cost), ~10 residual artifacts.
  - Verdict unchanged from the corpus sweep but now quantified at mathlib scale: a *green*
    full-mathlib build under the swap is a coverage frontier, not a performance or frontend
    one. The per-file corpus (files + timings in `/tmp/mathlib_egrind`, harness scripts
    reproducible) is the honest deliverable.

- **Benchmark re-run (current tree, after the preamble).** Clean re-elaboration of the paired
  48-goal modules (`bench.sh`, BenchBase floor ≈ 0.74–0.87 s): **BenchGrind 0.95–0.96 s,
  BenchEgrind 0.85–0.87 s** — over the floor, egrind ≈ 0.11 s vs grind ≈ 0.22 s, i.e. **~2×
  faster than grind on the fragment egrind covers**, stable across runs. The M4 conclusion
  (performance risk inverted) holds after all coverage additions.

- **ite/dite splitting (grind's `splitIte`), landed — and what its zero sweep-delta teaches.**
  `egrindCore` now finds an *undecided* `ite`/`dite` condition in the goal/hypotheses, asserts
  `Classical.em c`, lets the disjunction split decide it per branch, and `if_pos`/`if_neg`/
  `dif_pos`/`dif_neg` (new conditional lemmas) reduce the ite in the E-match loop. Sound,
  terminating (a decided condition is never re-found), suite green; equational ite goals close
  in the smoke tests. But corpus sweep v5 shows **48 PASS — the same set as v4, zero gained**
  (4 coverage failures merely shifted into timeout buckets from the added search). The lesson,
  also visible in the smoke test's one failure (`(if c then a else a) ≤ b`): real ite goals
  need the reduction *propagated to the theory solvers* (the solver never sees egg collapse
  `ite c a a` to `a`) or need `match`-splitting alongside. ite-split is a necessary building
  block for phase-2's M5/M8, not a standalone win — which is exactly why the phase-2 plan
  (EGRIND_PLAN.md, M5–M9) sequences split parity, normalization, E-match completeness, and
  the all-solver egg exchange *before* expecting sweep-level jumps. **No grind fallback, by
  decision: 100% drop-in is to be reached natively** (a fallback would trivially pass the
  sweeps while gutting the point of the port).

- **Runaway caps as tactic options.** `egrind (iters := n) (nodes := n) (timeout := s)` (any order,
  all optional) → a new Rust FFI `EGraph.saturate_with(iters, nodes, seconds)` overriding egg's
  `Runner` per dimension (positive = override, else egg default); `saturate` delegates with defaults.
  An `EggCaps` struct threads through `trySaturateClose → satLoop`. `tests/EgrindTest/M4Caps.lean`.
- **grind-style solver-disable flags.** `egrind -order -ac -ring -linarith -lia`, mirroring the
  flags throughout grind's corpus. An `Enabled` struct gates each theory-solver call in `egrindCore`;
  a `#guard_msgs` negative test confirms `-ring` genuinely makes a ring goal fail.
  `tests/EgrindTest/M4Flags.lean`.
- **`only` + diagnostics.** `egrind only` suppresses the ambient `@[grind]` equational DB (egg
  saturates with built-ins + ground facts, like `grind only`); `set_option trace.Egrind true` reports
  which path closed the goal (egg core / named theory solver / split). `tests/EgrindTest/M4Diag.lean`.
- **grind test-suite parity slice.** `tests/EgrindTest/M4Parity.lean` ports real goals from the
  toolchain's own `tests/lean/run/grind_*.lean` (order, ring `pow`, cutsat/lia), closed by `egrind`,
  with `#print axioms` cleanliness pinned across the slice. Also records the two ported goals egrind
  does *not* yet close (antisymmetry→congruence; split-branches closing by `>` over `Nat`) — the
  reverse egg↔solver equality-exchange and split-branch-theory gaps, the honest remaining coverage
  frontier (well-scoped engineering, not a design risk).

- **Vendoring drift check (top-risk mitigation).** `scripts/vendor_manifest.sha256` records the
  sha256 of every *upstream* grind source (`$(lean --print-prefix)/src/lean/Lean/Meta/Tactic/Grind`,
  64 files) that `Egrind/Grind/**` was vendored from, pinned at v4.29.1;
  `scripts/check_vendor_drift.sh` re-hashes and fails on any change (with `--update` to re-pin after
  a deliberate re-vendor + re-audit), wired as a CI step. `tests/EgrindTest/M4Drift.lean` is the
  portable in-suite complement (`#guard` on the toolchain version). **Also fixed the CI enforcement
  gap:** `EgrindTests` was not a `@[default_target]`, so plain `lake build` (what CI ran) never
  compiled the suite — the `#guard_msgs` axiom/error/diagnostic gates were dead. Made it a default
  target, so CI now builds all 253 jobs and the gates actually enforce.

**All of M0–M4 in EGRIND_PLAN.md are now implemented**, with no fundamental design change at any
point: the shim + vendoring approach carried all five grind theory solvers onto egg's core, every
closure is a kernel-checked egg-oracle-free proof, and M4's performance/safety/parity bar is met.
The one honest remaining frontier is *coverage*, not design — the two ported grind goals egrind
does not yet close (reverse egg↔solver equality exchange feeding congruence; theory closure inside
split branches), tracked in `tests/EgrindTest/M4Parity.lean`.

# Phase 2 — 100% native drop-in (M5–M9)

## M5 — full case-split parity, landed

egrind's split machinery is now a tactic-level port of grind's `Split.lean` (`Egrind/Split.lean`):
**candidate collection** over the goal/context (`∨` hypotheses, `[grind cases]`-tagged inductives
read from the same public extension state as the E-match DB, `ite`/`dite` conditions, `match`
applications via `isMatcherAppCore?`, and `splitImp` antecedents), grind's **`isBetter` selection**
(single-case non-recursive first, then fewer cases, then discovery order standing in for
generation), and grind's **budget semantics** (`(splits := n)`; the first branch of a
non-recursive split is free, every other branch decrements — the non-chronological-exploration
counter rule). `splitIte`/`splitImp`/`splitIndPred` flags now *work* rather than parse-and-ignore.
Tests: `tests/EgrindTest/M5Split.lean`, all `#print axioms`-clean. Findings:

- **`match` splits reuse grind's own importable machinery end to end.** `Grind.casesMatch` (the
  splitter application, public) performs the split; the matcher's **congruence equations**
  (`Match.genMatchCongrEqns`, public — what grind's `addMatchEqns` activates) reduce the `match`
  application in each branch. Those equations are conditional theorems with `discr = pattern`
  premises and an **`HEq` conclusion** — exactly the shape egrind's Lean E-match loop already
  handles once (a) premises can be discharged by *reflexivity with unification* (`h :: t = ?head
  :: ?tail` binds the pattern vars after the branch `subst`s its discriminant equality) and (b)
  `eq_of_heq` recovers the `Eq` (any non-dependent motive; genuinely heterogeneous instances are
  soundly skipped). Branches `subst` their discriminant equalities so even a ground `match [] …`
  reduces; the resulting proofs are axiom-*free* on the congruence fragment.
- **Two latent soundness-adjacent bugs surfaced (both fail-safe, both fixed).** (1) `dischargePrem`'s
  `mkDecideProof` fallback happily builds a proof for an *open* `Prop` (`decide c` with `c` a free
  variable) that the **kernel** then rejects — the failure mode is a kernel error, never a wrong
  closure, but it poisoned whole goals; a `Meta.check` on the decide proof degrades it to
  "premise not discharged". (2) The M4-era `¬(A ∨ B) ↦ ¬A ∧ ¬B` preamble built its `Iff.mp`
  application in a way `mkAppM` cannot elaborate (a bare lemma constant as an *argument* keeps
  its implicit binders; and `mkAppM` unifies at a fresh mctx depth where the lemma's mvars are
  frozen) — it had **never actually fired**; the corpus gains attributed to it came from the
  other preamble steps. Fixed by metatelescoping the lemma and unifying its LHS at the current
  depth. The generalized step now pushes `¬∨`/`¬∧`/`¬∃`/`¬∀`/`¬¬` inward (classical lemmas).
- **First-order pattern unification is load-bearing for matcher-headed patterns.** Plain
  `isDefEq pattern subterm` eagerly *iota-reduces* a ground `match` redex instead of assigning
  the pattern's metavariables, so a congruence-equation LHS never matched its own redex.
  `unifyPattern` unifies argument-wise first (checkpointed), falling back to full `isDefEq`.
  A head-constant prefilter also keeps matcher patterns from `whnf`-unfolding against every
  unrelated subterm (a measured heartbeat blowout otherwise).
- The preamble also gained **modus ponens** (`h : A → B` + `ha : A` asserts `B`; `¬P` counts as
  `P → False`, which is how a direct `P`/`¬P` contradiction becomes a `False` hypothesis) and
  **0-constructor destructuring** (`False`/`Empty` hypotheses close outright); eager-tagged
  single-constructor inductives destructure like `∧`/`∃`/`↔`.

## M6 — normalization parity (`normExt` + `Simp.Arith`), landed

egrind no longer stubs grind's preprocessing: each `egrindCore` entry now normalizes every
propositional hypothesis and the goal with **grind's own pipeline**, reached through the
toolchain's *public* `Grind.getSimpContext` (the `normExt` simp set + grind's `Config`-derived
simp config) and `Grind.getSimprocs` (`pushNot`, `simpEq`/`simpOr`/`simpDIte`, the `Simp.Arith`
int/nat linearizer, `GE`/`GT`/`Ne` unfolding, reducible unfolding). Rewrites are applied with
`simpTarget`/`applySimpResultToLocalDecl`, so every change carries a simp proof and composes
with reconstruction untouched — no new axioms (`#print axioms` gates unchanged). simp is a
fixpoint, so re-entry after recursion is a cheap no-op. Findings:

- **The normalizer is itself a closer.** `Simp.Arith` refutes single-hypothesis linear-int
  conflicts (`x + x = 1` becomes `False` — the diag test had to move to a two-hypothesis
  divisibility conflict that genuinely needs cutsat), proves ring-normal-form identities
  (`(a+b)^2 = a^2+2ab+b^2` closes with `-ring`; the flag-bite test now uses a substitution goal
  only the Gröbner engine closes), and `pushNot` subsumes the hand-rolled negation-pushing for
  every shape it covers. This matches grind, whose simp preprocessing closes the same goals
  before its solvers run.
- **Top-level order constraints are exempted — deliberately.** `Simp.Arith` linearizes `a ≤ b`
  (Int) into `a + -1*b ≤ 0`, whose proof no longer has the *edge* shape the vendored Order
  solver's difference-logic proof composition needs; grind itself routes normalized Int order
  goals to cutsat (its Order solver defers `isCutsatType`). egrind keeps raw `≤`/`<` facts for
  its Order path (whose egg equality-exchange the other solvers don't yet have — M8) and its
  self-normalizing arith drivers; everything else normalizes. Un-parsing the normal form back
  into edges was tried and rejected: the parsed edge's *proof* is still of the normalized type,
  which the vendored proof assembler rejects.
- **`applySimpResultToLocalDecl` assumes the caller is inside the goal's local context** (its
  documented contract) — called from the ambient tactic context it throws `unknown free
  variable` for any `intro`'d hypothesis. Masked in early tests because the ambient context
  happened to coincide; surfaced by `by_contra`-introduced hypotheses.
- **Error reporting pins the goal the user wrote.** Normalization can rewrite a false goal
  (`1 = 2`) to `False` before the failure surfaces; `egrindCore` now reports "could not prove"
  against the original target (`Params.origGoal?`), keeping messages (and the `#guard_msgs`
  negative gates) stable across preprocessing changes.
- **Performance holds.** Clean re-elaboration of the paired 48-goal benchmark: egrind ≈ 0.23 s
  over the import floor vs grind ≈ 0.30 s (norm roughly doubled egrind's per-goal cost from
  ≈ 0.11 s but it remains *below* grind, which pays the same simp preprocessing).

## M7 — E-matching completeness, landed

The three planned gaps, all closed (`tests/EgrindTest/M7Ematch.lean`):

- **(a) Local hypotheses as E-match sources.** `ematchEqCond`/`ematchForward` now take a
  `MatchSource` (proof term + type) instead of a constant name, so `h : ∀ x, 0 < x → f x = x`
  and `h : ∀ x, P x → Q x` E-match exactly like tagged lemmas, instances justified by `h`
  itself. One universe subtlety: a *constant* source must refresh its level metavariables per
  match attempt (a polymorphic lemma pinned at its first instantiation would refuse the second);
  hypothesis sources have no level params and are reused as-is.
- **(b) Stored-pattern matching.** DB theorems now also match via grind's own stored patterns:
  the theorem telescope is opened with metavariables, each pattern's loose bvars map to them
  (`#i` ↦ `mvars[numParams-1-i]`), `[grind_dontcare]` markers become fresh mvars, ground
  annotations unwrap, and a backtracking product enumerates multi-pattern assignments (shared
  variables constrain across patterns). Non-obvious findings: the DB entry's `symbols` field is
  the *remaining-to-activate* set relative to grind's symbol index — **empty** for
  already-indexed entries — so activation must be computed from the patterns' own head
  constants; and a bare `@[grind]` implication's default pattern set *includes its conclusion*
  (goal-directed), so the premise-enumerating forward path must keep running alongside or pure
  forward chains (`Rel a b, Rel b c, Rel c d ⊢ Rel a d`) never fire. `dischargeAll` also
  learned to **synthesize class instances** for unassigned non-`Prop` telescope variables,
  as grind's instantiation does.
- **(c) e-class E-matching.** Two mechanisms, both over a new inverse-reification surface
  (`ReifyState.symToExpr`, recorded during normal reification): the e-graph's per-class best
  representatives extend each round's search space, and — the real completeness win — egg's own
  `Pattern::search` (`EGraph.search_pattern` FFI) matches a conditional lemma's reified LHS
  *inside* the e-graph. The canonical case now closes: from `a = mf b`, `b = mg c`, the trigger
  `mf (mg c)` exists only as an e-node spanning two classes — no goal/hypothesis subterm has
  that shape — and `0 < n → mf (mg n) = n` fires on it, refuting `a ≠ c`. A design dead end
  worth recording: extract-best inverse reification alone **cannot** surface such triggers
  (derived terms are strictly larger than their class representative, so extraction never
  chooses them); matching must happen inside egg, which is exactly what `Pattern::search` does.
- **Two latent relevance bugs surfaced by the M7 tests:** the named-lemma gathering filtered by
  the *target's* application heads — empty for a refutation goal (`False`), so conditional DB
  lemmas were invisible exactly when refuting (fixed: the whole search space's heads); and a
  general negated hypothesis `hn : ¬P` (P not an equality) was no refutation target at all —
  now encoded as the "disequality" `(P, True)` with wrapper `fun h => hn (of_eq_true h)`, so a
  forward-derived `P = True` closes through the existing path.

## M8 — propagation + solver↔egg breadth, landed

Both recorded M4Parity gaps close (`tests/EgrindTest/M8Prop.lean`); the milestone's two halves:

- **Truth propagation is egg-native — no propagator table port needed.** grind's
  `Propagate.lean` walks a truth table through `¬/∧/∨/ite` on every merge; egrind gets the same
  effect from three ingredients already in the architecture: (1) every propositional fact is
  seeded into egg as a ground fact `P = True` (`hn : ¬P` as `P = False`, via
  `eq_true`/`eq_false`); (2) the `True`/`False` connective collapse lemmas (`true_and`,
  `false_or`, `not_true_eq_false`, … — all *equalities* in `Init.SimpLemmas`) join the static
  rule set, so egg's own saturation does upward *and* downward propagation ((`a ∨ b`) = True`
  with `a = False` collapses to `b = True` through congruence + `false_or`); (3) a new closure
  shape — egg merging the `True` and `False` classes — refutes any goal (`Eq.mp (True = False)
  trivial : False`, the equality chain reconstructed as usual). `ite` propagation stays on the
  M5 `Classical.em` + `if_pos`/`if_neg` path (an `ite_true` egg rule would need the pattern's
  `Decidable` instance argument to match the goal term's — it doesn't, structurally).
- **Reverse solver→egg exchange.** `orderDerivedEqs` runs the Order solver read-only and
  returns its `pushEq`-derived equalities (antisymmetry); `egrindCore` asserts the genuinely
  new ones as hypotheses and recurses — egg's congruence closure and every other solver then
  build on them (`x ≤ y, y ≤ x ⊢ f x = f y` closes with axioms `[propext]` only). Termination:
  the recursion re-derives the same equalities, finds them present, and moves on.
- The forward solver→egg direction for AC/ring/linarith/cutsat needs no new plumbing: those
  drivers already consume the goal context, and equality *facts* flow to them through the
  context (including M8's derived-equality assertions). What remains theory-specific (Nat
  offsets, `Module` scalars, `Field` inverses) is M9's per-domain tail.

## M9 — theory breadth + the long tail (in progress; measured per sweep)

Corpus trajectory (341 toolchain grind tests, full-surface swap, per-milestone clean sweeps):
**48 PASS at the M4 exit → 59 after M5–M8 → 64 after M9's first slice** — every gain with zero
lost files (one transient loss, `grind_prod`, was a structure-projection gap the next slice
closed). Landed in this milestone so far, ordered by measured frequency:

- **The Nat→Int bridge (grind's `toInt` route), nearly free.** Every `Nat` arithmetic fact
  (`≤`/`<`/`=`/`≠`, no truncated `-`) is mirrored into `Int` (`Int.ofNat_le`/`ofNat_lt`/
  `congrArg`/constructor injectivity) and — the key observation — **grind's own normalizer
  pushes the casts**: `Meta.simp` with `Grind.getSimpContext` turns `↑(a+1) ≤ ↑b` into
  `↑a + -1*↑b + 1 ≤ 0` and lifts `↑(a % 2)` to `↑a % 2`, so the images arrive in exactly the
  linear normal form cutsat/linarith consume, with `↑a` atoms shared across facts. `Nat`
  bounds reasoning now happens where the integer solvers live; `Fin` follows via structure-eta
  (`i : Fin n` destructures to `val`/`isLt`, and the bound crosses the bridge).
- **Div/mod as omega constraints.** Every `Int`-typed `t % k`/`t / k` (positive literal `k`)
  in a hypothesis gets its defining facts asserted — `t % k + k * (t / k) = t`, `0 ≤ t % k`,
  `t % k < k` — and the solvers treat `%`/`/` as constrained atoms (grind's cutsat
  internalization, done at the driver level). A termination subtlety: the presence check for
  "already asserted" must compare the **normalized** forms (the M6 pass rewrites the asserted
  facts on re-entry, so a raw-form check re-asserts forever).
- **Truncated `Nat` subtraction** rides on the conditional-lemma path (`Nat.sub_add_cancel`,
  `Nat.succ_pred_eq_of_pos` + the unconditional `add_sub_cancel` pair as egg rules): the
  bridge skips `-`-containing facts (the homomorphism doesn't lift them), and the side
  conditions discharge from context facts.
- **Structure eta, two halves.** (1) A variable of a single-constructor non-recursive
  non-class structure that the goal/context *projects* is destructured by `cases` (single-case
  → free under the budget rule); simp then reduces the visible projections. (2) For
  projections of constructors that exist only **inside the e-graph** (produced by an in-graph
  rewrite like `Prod.fst_swap`), per-structure `S.f (S.mk …) ⇝ …` rules are synthesized at the
  *observed universe instantiation* with closed `rfl` proof terms on the hypRules/hypProofs
  path. A load-bearing discovery: the naive route — `addDecl` a synthesized `rfl` theorem from
  inside the tactic — **works interpreted but silently fails under `lake build`**: the async
  elaborator seals the environment, the `addDecl` throws, and the catch turns it into "no
  rules". Proof-term-carrying rules (the M4 hyprule mechanism) avoid environment mutation
  entirely.
- **Performance holds through all of it**: the 48-goal paired benchmark reads egrind ≈ 0.10 s
  over the import floor vs grind ≈ 0.21 s after the full M5–M9 stack (normalization, bridge,
  splits, stored-pattern matching, truth propagation).

### M9 continued — Bool/propositional breadth, ctor distinctness, Iff rules

Corpus: **48 (M4) → 59 (M5–M8) → 64 → 66 → 69 PASS**, monotone (no losses), plus 33
`#guard_msgs`-text-only failures (the plan's acceptance excludes those — they pin grind's
*messages*, not reasoning) — effectively **102/341**. Landed in this slice:

- **`Bool` truth propagation.** The `Bool` mirror of M8: connective collapse rules
  (`Bool.false_and`, …), the eq-decomposition equations (`Bool.and_eq_true : ((a && b) = true)
  = (a = true ∧ b = true)`, `not_eq_true'`, …), plus **downward `∧`-propagation**: egg's own
  `search_pattern` finds `∧`-e-nodes (including ones that exist only in-graph, produced by the
  decomposition rules), and any conjunction egg has proven `= True` yields its components as
  facts (`of_eq_true` + `And.left/right`) — whose equality parts land as ground rewrites, so
  congruence sees them. Two mechanism findings: the *equality hypotheses' prop terms* must be
  seeded as graph nodes (`(a && b) = c` never existed as a term before — sides only), and
  egg's substitution fields come in sorted-`Var` order, so reassembling `And A B` must key by
  variable *name* or the children swap and miss the node.
- **Constructor distinctness.** `noConfusion`-backed disequalities between differently-headed
  constructor terms in the goal/context (`true ≠ false`, `[] ≠ x :: xs`) — the refutation
  shape when hypotheses/derived facts merge them. grind gets this from `reduceCtorEqCheap` and
  its propagators; egrind pairs known constructor terms per inductive (capped) with real
  proofs. This became *necessary* the moment the normalizer rewrote `¬(a = true)` to
  `a = false` — refutation had to happen at the `Bool`-value level.
- **`↔`-stated lemmas as egg rules.** `reifyEqType` accepts `Iff` conclusions and
  reconstruction converts via `propext` — one small pair of edits that opens the very large
  `↔`-stated simp/grind lemma space to the egg path.
- **Egg-backed premise discharge.** `dischargePrem` can now ask the e-graph itself: a premise
  equality that holds only in-graph (`(a && b) = true` through `a && b ~ c ~ true`) discharges
  with a reconstructed, kernel-checked proof — grind's "facts live in the e-graph" property.
- **Cost.** The per-round rule refresh re-scanned the ~10K-theorem DB once *per known term*;
  a single scan over the union of heads cut a 39-goal `Bool` file from 60 s+ (timeout) to
  ~12 s. Benchmark stays at grind parity (~0.10 s over floor for both).

### Mathlib swap re-measurement (M5–M9 build)

The full-mathlib experiment re-run on the current build (same harness as M4's: all 1,039
grind-using files, every tactic-position `grind` swapped for `egrind`, per-file elaboration
from the olean cache): **120/1,039 files pass — up from 92 (~9%) at the M4 exit (+30%)**.
The failure mass remains reasoning coverage (722 files) with ~181 heartbeat/timeout cases —
egrind spending its budget on goals it cannot yet close, the same honest cost the M4 sweep
recorded. The corpus and mathlib metrics move together, so the corpus (fast to iterate)
remains the working signal and mathlib the periodic ground truth.

### M10 opening slice — budgets, partial instances, keepShape refinements

Corpus v14: **70/341 strict PASS** (+33 message-text-only ≈ 103 effective), monotone from 48.
- grind's `(gen := n)`/`(instances := n)` budgets now bound egrind's rounds/instances (defaults
  matched: 8/1000).
- **Partial instances**: a stored-pattern match whose premises can't all be discharged now
  asserts the *implication* `H₁' → … → concl` as a `= True` fact (premise metavariables
  abstracted into lambda binders), grind's behavior — the M8 propagation and `splitImp`
  machinery finish it.
- **`@[grind inj]`** landed end-to-end: egg pattern-search matches of `f ?x` grouped by
  *matched e-class* (the FFI now emits the class id) yield argument equalities justified by the
  inj theorem over the reconstructed `f a = f b` proof. Two porting subtleties: `f` must be
  read off the *un-telescoped* statement (`Function.Injective` is reducible and unfolds), and
  the egg pattern must be built textually (append `?v0` to the reified head's rendering —
  `push_arg` on an *atom* sexp is invalid).
- **`keepShape`**: equalities with *neither* side arithmetic-headed keep their form (congruence
  needs `f a = f b` as a ground merge, not `f a + -1 * f b = 0`); every arithmetic spelling
  matters (`Int.cast` is its own def — missing it from the head list silently regressed the
  cast files).

Corpus v15: **72/341 strict** (+33 message-only ≈ 105 effective), still monotone. New:
`egrind [I]` with `I` an inductive contributes its constructors as intro rules, and
premiseless prop rules (constructor facts `Foo.one : Foo 1`, ∀-facts `∀ n, P (f n)`) seed
directly / instantiate by conclusion matching.

Corpus v16: **73/341 strict** (+33 message-only ≈ 106 effective). Local `Function.Injective`
hypotheses now feed the inj propagator alongside the `@[grind inj]` DB.

Next M10 sub-items surfaced by file triage: **instance-projection unfolding** (grind's
canonicalizer delta-reduces `NatCast.natCast (instNatCast …) n` through the instance literal;
egrind's simp pass stops at non-reducible instance defs — the Quotient/Setoid corpus class,
e.g. grind_10160, blocks on this), and `Grind.MatchCond` overlap discharge (port from
`MatchCond.lean`). Both queued per the phase-3 plan.

### M10 complete (mechanisms) + M11 bridging

All four named M10 sub-items are in: budgets, partial instances, MatchCond overlap discharge
(`noConfusion`/decide clashes on known-value equations), and backward matching through the
negated-goal hypotheses. M11's bridging landed with a significant unlock: **class-`Prop`
binders (`[LawfulBEq α]`) are now allowed in egg rules** — they never occur in an equation's
sides, and reconstruction synthesizes them at replay — which admits the very large family of
class-conditioned `@[grind =]` equations the reifier previously rejected wholesale. `beq`
bridging plus **`Eq`-node downward propagation** (equality props proven `= True` in-graph
become ground merges) close the `==`-to-`=` chains. Corpus v17–v19 hold at **73 strict** with
zero regressions; the remaining sequence-library files are TIMEOUT-bound, so their conversion
is the M15 cost work (the class-binder unlock widens the gathered rule set, which sharpens
that trade-off).

### M11 — the SymbolLang representation finding

A load-bearing discovery from the sequence-library class: **egg's `SymbolLang` cannot express
variable-headed applications** — in a pattern like `map_cons`'s RHS `?f ?a`, egg parses `?f`
in operator position as a *constant symbol literally named "?v0"*, so the rule "installs",
never fires, and (because `reifyLemma` reported success) the lemma was also excluded from the
Lean-side matchers: silently dead on both paths. Higher-order-ish equations (`map_cons`,
`countP_cons`, most `List.*` structural lemmas — a large fraction of the sequence library) were
all in this hole. The fix makes pattern-mode reification **fail loudly** on a variable-headed
application, so `reifyLemma` returns `none` and those lemmas route to stored-pattern/
conditional Lean-side matching, whose ground instances reify fine. All reify call sites are
now exception-safe. Corpus v21 holds at **73 strict** with zero regressions; the remaining
sequence-file work is making the Lean-side instances close the newly-routed lemma class
(next debugging target recorded: the `countP_cons` instance chain in `/tmp/ztc4.lean`).

### M11 — sequence-chain machinery complete on the exemplar

The full countP/map/comp chain (`countP p (map f (a::as)) = countP (p∘f) (a::as)` with the
inductive hypothesis) closes kernel-clean, exercising every new mechanism at once:
variable-headed lemmas (`map_cons`, `countP_cons`, `comp_apply`) Lean-side matched into ground
instances; e-class matching finding the graph-only `countP p (f a :: map f as)` trigger; and —
the deep one — **dependent-argument congruence through `ite` conditions**. Two representation/
replay changes carry it: `ite`/`dite` reify *without* their type/`Decidable` children (a
rewrite inside the instance argument is ill-typed until the condition catches up, so egg must
not see the instance), and proof lifting is now a **path fold** that wraps each ite-condition
boundary with `ite_congr` — old and new `Decidable` instances supplied explicitly (the
old-side one is a strict implicit nothing else forces), the new one re-synthesized. The
positional-motive approach is provably insufficient there: the motive itself is ill-typed
because the instance argument mentions the abstracted subterm. Corpus v22 holds at 73 strict,
zero regressions across seven consecutive sweeps; the per-file error counts inside the
sequence files are dropping (whole-file flips are lumpy since every goal in a file must
close).

**Open debugging thread (M11, exact state):** graph-derived `ite`-condition split candidates
are threaded out of `trySaturateClose` via an `IO.Ref`, but the ref comes back empty on the
`filter_cons` exemplar (`/tmp/ztf.lean`) — either the `filter_cons` Lean-side instance never
asserts (check `ematchEqCond` on it), or the `(ITE ?v0 ?v1 ?v2)` search finds no nodes (check
`class_reprs` for `ITE` after a failed run), or `graphIteConds` parsing drops the conditions.
The ground-decision mechanism (closed decidable reprs decide in-loop) landed and is green.

Corpus v23: **74/341 strict** (+33 message-only ≈ 107 effective). Graph-derived ite-condition
splits landed (the conds must be captured *inside* `satLoop` with the live atom table — the
caller's pre-loop table cannot parse atoms interned mid-loop); the `filter_cons` chain closes
end-to-end, and ground decision (closed decidable class reprs) covers the `≤`-over-nil class.
The M11 mechanism set is now: Lean-side higher-order matching, e-class triggers, ite
instance-erasure + `ite_congr` lifting, graph-cond splits, ground decision — the sequence
files convert goal-by-goal from here (measured per-file error counts dropping each slice).

### M12 — fixed-width bridge landed

`UInt8/16/32/64/USize` facts now mirror through `toNat` (the `le/lt_iff_toNat_le/lt`
`.rfl`-iffs; `congrArg toNat` for `=`; `toNat_inj.mp` under a binder for `≠`), normalized and
asserted like the Nat→Int images; the `toNat_add/mul/…` homomorphism equations rewrite the
images into `… % 2^w` form in-graph, and the div/mod + Int machinery finishes. UInt bound
conflicts (`a ≤ b, b < a` and literal bounds) close through the integer solvers. Corpus v24
holds at **74 strict**, zero regressions across 24 sweeps. Remaining per plan: M13 BitVec
(`toNat` tier + `testBit` pointwise), M14 user-DB fidelity (`ext`/`funCC`/pattern modifiers),
M15's remaining cost work, M16 last mile.

### M13 tier 1 — BitVec `toNat` bridge

`BitVec n` (an *application*-typed carrier, unlike the `UIntN` constants) joins the
fixed-width bridge via `le_def`/`lt_def`/`toNat_inj`; bound conflicts over `BitVec 8` close
through the integer solvers. Remaining M13 tier: `testBit` pointwise lemmas + bit-index
splitting for boolean-structure goals. Suite green (260 jobs).

**M15 top item (measured):** the M11 per-round mechanisms (ground-decision repr parsing,
per-source e-class searches, inj pattern searches) raised the 68-goal List file from ~22 s
back to ~105 s. The graph-cond split cap did not move it, so the cost sits in the per-round
loops — profile satLoop's round body and gate the e-class/repr machinery to rounds after the
first fixpoint miss (grind runs its expensive instantiation only after cheap propagation
stalls). The DB scan is now cached per environment-size key. funCC-tagged functions feed
their equation lemmas; funext handles function-equality goals.

Corpus v27: **75/341 strict** (≈108 effective). The round-0 cheap path landed (deep e-class/
repr/inj machinery engages from round 1, with a forced deep round on a cheap miss — the naive
gating broke the deep-mechanism tests until the fixpoint exit learned the distinction).
Session arc: **48 → 75 strict over 27 monotone sweeps**; mathlib 92 → 120. Complete: M5–M12,
M13 tier 1 (BitVec toNat), M14 funext+funCC, M15 DB cache + round gating. Remaining: M13
testBit tier, M14 pattern-priority modifiers, M15 satLoop profiling (the ~112 s List-file
item), M16 last mile.

**M15 profile (measured):** a failing List-class goal costs ~383 ms in `egrindTac` (a closing
one ~93 ms); the ~112 s file cost is the *recursion multiplier* — `by_contra` re-runs the full
pipeline with one extra hypothesis, and split branches each pay the leaf again. The next M15
step is multiplier-side (memoize the solver/egg attempt across the `by_contra` boundary, or
carry the egg state into the negated attempt) rather than leaf-side. Leaf breakdown pending
(`buildRuleSet` reify per refresh is the suspected term).

### Measurement cycle close (corpus v28 + mathlib v4)

Corpus v28: **75/341 strict** (zero regressions; the minIndexable-first ordering is
behavior-safe). Mathlib v4: **121/1,039** (from 92 at the phase-2 start; 120 at the mid-point
— the recent mechanism slices moved the corpus more than mathlib, whose failure mass sits in
the deep-instantiation and cost items M15/M16 target). Standing tallies for the session:
corpus 48 → 75 strict across 28 monotone sweeps, mathlib 92 → 121, suite green throughout,
no design fork anywhere.

**M15 negative result (recorded):** skipping `by_contra` for non-arithmetic equality goals —
and separately, tracking eq-goals as `= True` props — each *lost* 6 goal closures on the List
file with no time gain (the file's failing goals are arithmetic-carried and keep `by_contra`
regardless; the eq-prop tracking perturbed rule application). Both reverted; the multiplier
fix needs actual attempt-memoization across the `by_contra` boundary, not path-skipping.

### M13 tier 2 (in progress) + ground evaluation

The `testBit` pointwise family is already `@[grind =]`-tagged upstream, so it flows through
the existing gathering by construction; `grind_bv_anchors` passes. Ground-term **evaluation**
landed: closed `Nat`-typed class representatives whnf to raw literals with rfl-backed
equalities (the `3327 % 65536`-is-graph-internal case — no rule computes arithmetic).
Open thread on `grind_11498`: the goal literal (`OfNat` form) and raw-literal classes should
bridge through the same mechanism; verify the `@[grind]`-def unfolding (`RMASK`) reaches the
rule set, and whether the deep round runs before the fixpoint on that goal.

Corpus v29: **76/341 strict** (grind_11498 flips; ≈109 effective). The **ground-preferring
extraction** finding: egg's `AstSize` tie-breaks hid closed class members behind fvar-atom
forms (`a &&& b` over `3 &&& 6`), starving ground evaluation — atoms now cost more than
literals in the extractor, so representatives surface the evaluable member. Session arc:
48 → 76 strict over 29 monotone sweeps, mathlib 92 → 121.

**Open M16 thread (isolated to one repro):** cutsat closes `a - b ≤ 0, a ≥ b, a ≠ b ⊢ False`
over pure-`Int` fvar atoms but NOT with `Nat`-cast atoms (`(x:Int) - (y:Int) ≤ 0, (x:Int) ≥
(y:Int), (x:Int) ≠ (y:Int)` fails — `/tmp/ztv.lean`). The `Not`-eq bridge extension works (the
first grind_9467 goal closes); the blocker is the vendored cutsat path's treatment of
`Int.ofNat`/`Nat.cast` atoms — check whether `toLinearExpr`/`isIntTerm` special-cases casts
(grind's `toInt` machinery) and the driver misses the corresponding step (nonneg constraints
for cast atoms, or the internalize gate). This is the last link for the grind_9467 file and
the Nat-via-Int class generally.

**Thread sharpened:** cutsat closes cast-atom bounds (`(x:Int) ≤ (y:Int), (y:Int) ≤ (x:Int),
≠ ⊢ False`) and fvar-atom subtraction bounds — but not their combination: any fact of the form
`(x:Int) - (y:Int) ≤ 0` (cast inside `HSub`, kept raw by the keepShape exemption) blocks the
close even alongside otherwise-working facts (`/tmp/ztw3.lean`, both variants). Suspects, in
order: the raw-form `propagateLe`/`toPolyLe?` path bailing on the sub while the `coreExpr`
reflection route mis-fires for cast leaves; variable identity between the cast-atom inside the
sub-poly and the standalone diseq sides across the `canonCutsatFacts` pass. Next probe: dump
cutsat's `vars`/bounds on the two-fact case (the M3-F diagnostic pattern).

**Thread narrowed to its endpoint:** `trySolveCutsat` closes the exact post-normalization
context when driven directly (probe: `falseProof: true, trySolveCutsat: true` on
`{↑x-↑y ≤ 0, ↑y ≤ ↑x, ¬(↑x = ↑y)}`), but the same goal fails through `egrind` even with all
other solvers disabled and no preamble assertions (trace shows only the normalization step).
The one remaining difference: normalization *replaces* the `Ne` hypothesis via
`applySimpResultToLocalDecl`, so its type's `↑x`/`↑y` subterms are fresh `Expr` pointers —
the M3-F cross-hypothesis pointer-identity hazard, again; verify `canonCutsatFacts` covers
the ord-facts' *sub-poly* leaves and not just the eq/diseq sides. This is a one-function fix
once confirmed (extend the ShareCommon pass), and it unblocks the Nat-via-Int class.

**Cast-sub thread — hypotheses eliminated, next probe named.** In-pipeline, cutsat sees the
exact fact set the passing probe sees (`cutsat sees:` diagnostic) and its search returns
false (`cutsat search: false`), while the identical direct call returns true in the same
process, same file, same context. Ruled out empirically: transparency (withDefault — no
change), heartbeat budget (4M — no change), process-global solver state (probe passes *after*
the failed pipeline in one elaboration), hypothesis replacement (pre-normalized `¬(=)` form
fails identically), solver interference (all others disabled — fails identically). The
remaining divergence must be inside `runCutsatSolver`'s per-run state as entered from
`egrindCore` — next probe: `trace[Egrind]` counts at each register/propagate step of the
driver (grind's own trace classes were stripped in vendoring), diffing pipeline vs probe runs
line by line.

**Cast-sub thread, final narrowing of this stretch:** with per-step feed diagnostics, the
pipeline and the passing probe show *identical* traces — same two ord-facts fed, same diseq
fed, in the same order — yet `check` returns a `False` proof in the probe and none in the
pipeline (same process, same context, same fact pointers after `canonCutsatFacts`). The
divergence is confined to the vendored search's per-run environment: next step is tracing the
vendored `Search.lean` branch points (case-split/model-assignment decisions) across the two
runs, or diffing the shim `Context`/`Goal` seeds of the two `.run` invocations field by field.
All diagnostics are committed under `trace.Egrind.debug`.

### The cast-sub thread, resolved (corpus v31 = 77)

The divergence was **defeq-but-structurally-distinct instance spellings**: the M6 normalizer
and the raw elaborator produce different (definitionally equal) instance subterms inside casts
(`↑x`), so `ShareCommon` — which is structural — kept both, the same `↑x` became *two* cutsat
variables (`vars=4` vs the probe's `vars=2`, exposed by the new `Egrind.debug` pre-check
diagnostic), and the search saw no conflict. This is the third incarnation of the M3-F
pointer-identity hazard (after cross-hypothesis sharing and the `canon` gaps). Fix:
**driver-boundary fact normalization** — every fed ord/eq fact re-normalizes through grind's
simp pipeline (proof carried by `Eq.mp`), collapsing all spellings to the simp-canonical form
before `ShareCommon` and `varMap` see them. `grind_9467` flips; corpus **77/341 strict**
across 31 monotone sweeps, zero regressions ever. The debugging chain for the record:
probe-vs-pipeline divergence → five environmental hypotheses eliminated empirically →
per-step feed traces identical → pre-check state dump revealed the variable split.

### Proof-irrelevant reification — the session's largest single unlock (corpus v33 = 94)

Interning proofs by their *proposition* (all proofs of one `Prop` share an egg atom; replay
sound because proof irrelevance is definitional in Lean's kernel) flipped **seventeen corpus
files at once**: `grind_fin_bug`, `grind_fin_zero`, `grind_countP`, `grind_smul_issue`,
`grind_preord_module`, `grind_linarith_rational`, `grind_cutsat_commring`,
`grind_human_eval_114`, `grind_append_issue`, nested-proof and `proveEq` issues, and more.
Nested proof arguments had been silently splitting e-classes across a wide swath of the
corpus — every `Fin`/`Subtype`-adjacent term carries one. Corpus: **48 → 94 strict** across
33 monotone, regression-free sweeps (≈127/341 with the message-text exclusion).

### Mathlib v5 — the proof-irrelevance unlock at scale

Full-mathlib swap with the current build: **290/1,039 files pass** — from 121 immediately
before proof-irrelevant reification and 92 at the phase-2 start (**3.2× the baseline**).
The single reify change (proofs intern by proposition) accounts for the jump from 121 → 290:
mathlib's terms are saturated with `Fin`/`Subtype`/`Decidable`-adjacent proof arguments, and
every one of them had been splitting e-classes. Session standing: corpus **48 → 94 strict**
(≈127 effective) across 33 monotone sweeps; mathlib **92 → 290**; suite green throughout;
no design fork anywhere.

**Forward-exchange negative result (recorded):** the gated egg→solver equality exchange
(cross-shape arithmetic pairs, cap 8) *lost* one file (grind_9467, recovered on disable) and
gained none — the reconstruction cost lands on every failing goal's exit path and perturbs
the recursion. The plumbing (satLoop `derivedEqs?` out-param) is retained, disabled at the
call site; re-gating ideas: run only when an arith-typed goal failed all solvers AND the egg
round derived new instances, or reconstruct lazily (probe `are_equal` first, reconstruct only
pairs that survive a head filter). `sizeOf_spec` constructor rules stayed (harmless).

**Open thread (post-proof-irrelevance):** `grind_list_count` goal 27 (`countP p (h::t) =
(filter p (h::t)).length` inside its `induction` context) fails with a *new* mode —
"reconstruct: rule `hyp0` is not an equation" — while the standalone exemplar (`/tmp/ztf.lean`)
still closes. Something in that file's context (section variables, earlier destructuring)
makes an eq-hypothesis's stored proof present a non-equation type at replay; likely a hyps-map
name/entry collision introduced by one of the recent seeding passes (`prop*/unfold*/hyp*`
share one map — check for an overwrite when a seeded name coincides). Reproduce by extracting
goal 27 with its full section context.

Corpus v35: **94/341 strict** (grind_9467 recovered after the exchange-disable; ≈133/341 with
message-text exclusions). New root-cause fix: `induction`-created hypotheses carry
**delayed-assignment metavariable types** (`?m head tail`), which made every such hypothesis's
replay rule read as "not an equation" until `instantiateMVars` was added before the replay
telescope — the whole `induction … with egrind` class was silently broken (grind_list_count:
44 → 39 goal errors, the induction exemplar closes).

Mathlib v6: **292/1,039** (v5: 290; phase-2 start: 92). The delayed-mvar and exchange-disable
fixes hold at scale. Session ledger at this point: corpus **48 → 94 strict** (35 sweeps, one
transient regression immediately reverted), mathlib **92 → 292 (3.2×)**, benchmark at grind
parity or better, every closure kernel-checked, suite green across ~87 commits, no design
fork at any point.

2026-08-12. **The "imprecision is sound" assumption for inverse parses was FALSE.** The
`symToExpr` inverse map keeps *one* universe instantiation per constant symbol, so a parsed
e-class representative can be ill-typed (`List.nil.{u_1} Nat` — goal-level universe paired
with a `Type 0` argument). The doc comment claimed such candidates "just fail unification
later"; they don't. `unifyPattern`'s argwise FO mode assigns a lemma's metavariables piecemeal
(`?α := Nat` from one argument, `?u := u_1` from the level list) with nothing enforcing
`Nat : Type u_1`, minting ill-typed *instances* whose equations then poison replay several
steps downstream — the grind_list_count `List.map_nil` "RHS does not match the site" errors,
where both sides pretty-print as `[]` and differ only in the nil's universe. Fix in two parts:
(1) `relevelChecked` (Reconstruct) rebuilds every constant with fresh level mvars and lets
`Meta.check` solve them from actual argument types, applied at all six inverse-parse
consumption sites; (2) replay's `applyStep` now binds residual step mvars — a rule side that
drops binders, e.g. `sum_nil` used backward has RHS `0` and constrains *nothing* — against the
explanation's own step term at the site (inverse-parsed + releveled), before class synthesis.
Also: the ground-eval `whnf` and the relevel `check` each get a private heartbeat budget via
`tryCatchRuntimeEx` (heartbeat exhaustion is a *runtime* exception that plain `catch` skips —
it was killing whole goals), and relevel results + failed ground decisions are cached across
rounds in `Loop`. grind_list_count: `countP_flatten` closes; failing-line set otherwise
unchanged; suite green.

Corpus v36→v37 (the relevel arc): v36 dropped to **78/341** — the relevel-check rejected every
candidate containing a proof atom, since those parse back as applications of the
`«egrind.proof»` *marker*, which is not a real constant and can never typecheck. Exempting
marker-containing terms (pass through unchecked, the pre-relevel behavior) plus a check-only
fast path for well-typed originals recovered all 16 regressed files: v37 = **94/341 strict**,
exactly the v35 pass set, timeouts 15 → 12. The map_nil replay fix is goal-level progress
inside still-failing files (countP_flatten closes within grind_list_count).

grind_9907 CLOSED (all 6 goals) — **dependent-app bridging** (new M16 closure rule in
`satLoop`): a propositional goal `f a₁ … aₙ` closes from a hypothesis `f b₁ … bₙ` by proving
value arguments equal via the e-graph (`Loop.eqProver`, hoisted from the inline closure) and
discharging *dependent* arguments through `mkHCongrWithArity`'s heterogeneous congruence —
`proof_irrel_heq` for proof pairs, local `HEq` hypotheses (either orientation) for data pairs.
This is the piece of grind's HEq-aware congruence the untyped e-graph cannot express: in
`q (a/0) h₁` vs `q 0 h₂` the `h` child's type depends on the argument being rewritten, so egg
either sees distinct atoms or would pass through ill-typed intermediates. Also runs against
the ¬P-wrapper "neqs" (bridge P, then wrapper + eq_true refutes). New builtin egg rules:
`Int.ediv_zero/ediv_one/ediv_neg/zero_ediv/neg_neg` (the `a / -1 = -a` chain needs `neg_neg`
after `ediv_neg`'s `-b` pattern matches literal `-1`).

Corpus v38: **95/341 strict** (+grind_9907 via dependent-app bridging, no losses).

grind_11259 CLOSED (all 3 sizeOf goals) — **sizeOf preamble seeding** + **gated forward
exchange**. Root cause of the sizeOf class: `sizeOf (a : Nat)` whnfs to the *fvar* `a`, which
the M10 unfold guard (ctor-headed-only) rejected, and the constructor-spec sum
`1 + sizeOf a + sizeOf b` exists only in-graph — never an extraction representative, so the
forward exchange cannot surface it. Fix in the preamble instead: every `sizeOf` site seeds its
defining equation as a hypothesis (`ctor.sizeOf_spec` instance for constructor arguments,
rfl-unfolding when whnf is an fvar/literal), normalized M6-style before the presence check —
the integer solvers then see through `sizeOf` with no egg round-trip. Forward exchange
re-enabled behind an *arithmetic-goal gate* (ord/eq over Nat/Int; ungated it measured −1
file), collector now admits fvars and caps at 16 terms. Landmine defused: the exchange's
presence check used raw `mkEq` forms while M6 normalizes asserted hypotheses — an infinite
re-assert loop (M5Split suite timeouts) fixed by normalizing before the check, exactly the
div/mod discipline.

Exchange re-disabled after measurement: with sizeOf seeding in place, the arith-gated forward
exchange only cost — its per-branch quadratic scan re-tipped grind_countP into heartbeat
exhaustion (v39: +11259/−countP). Seeding alone closes grind_11259 AND countP recovers
(both 0 errors solo). The gate + normalized loop-safe assert machinery stays in place,
disabled, for any future class that needs egg→solver equality transport beyond sizeOf.

Corpus v40: **96/341 strict** (+grind_11259, no losses; timeouts back to 12). Session ledger:
48 → 96 strict.

grind_11539 (nonlinear-pow) analysis: M6 normalization already collapses
`(b+(a-b))^(n+1) → a^(n+1)` and `n+1-1 → n` in the fed facts. cutsat receives
`(↑n+1) * ↑b^n * (↑a-↑b) + -1*↑a^(n+1) + ↑b^(n+1) ≤ 0` (hyp) and the negated goal — with
monomials DISTRIBUTED and `b*b^n` collapsed to `b^(n+1)`, summing the two gives `1 ≤ 0`
outright. The gap is a canonical ring normal form over nonlinear monomials (grind's
CommRing Poly layer shared with its cutsat); core `Simp.Arith` is linear-only, and factored
forms feed as misaligned opaque atoms. Closing this class means vendoring/driving
`Grind.Arith.CommRing`'s normalization into the fed-fact path (`cutsatNormFact`
distribution + sorted-monomial rebuild with ring-proved equalities). Deferred behind
cheaper queue classes; design recorded here.

Modulo-texts metric formalized (`/tmp/egrind_corpus/modcheck.sh`): a guard-classified file
counts iff EVERY error is a `#guard_msgs` docstring mismatch (e.g. grind_10500 expects grind's
linarith counterexample-model traces on goals egrind closes silently). v40: 17/39 guard files
qualify → **113/341 modulo message texts** (96 strict). The 22 residual guard files mostly
test grind *tooling* (grind_interactive: 102 errors, try?/suggestions/lint/trace UX), plus a
tail of one-residual proving files (grind_ring_1 5/6, grind_split 1/3 …).

grind_split proving residuals CLOSED — two fixes to inductive-predicate splitting. (1)
**Inversion-first selection**: split-candidate `numCases` for ind-pred/cases hypotheses now
counts only the constructors a `cases` keeps (conclusion's ctor-headed index positions must
agree with the hypothesis's), so `selectSplit?`'s fewest-cases preference picks the near-free
inversion (`h₂ : HasType (.plus a b) t₂`, 1 viable) over a generative variable-indexed sibling
— before, `HasType.det`'s branches split `ha : HasType a .nat` forever (each split minting new
HasType hyps) until the budget died. (2) **`egrind [I]` on an inductive predicate** now also
enables case-splitting its hypotheses (grind's behavior) via `Params.casesExtra`, alongside
the existing intro-rules seeding.

Corpus v41: 96 strict / **114 modulo texts** (grind_split joins the pure-guard class).

grind_diseq CLOSED — two connected M16 pieces. (1) `dischargePrem` gains egg-backed
**disequality discharge** (grind's diseq propagation): a premise `u ≠ v` follows from a local
`hne : x ≠ y` plus egg-proved `u = x`, `v = y` (either orientation), assembled as
`fun h => hne ((ux.symm.trans h).trans vy)`. (2) `ematchForward` gains a **direct-discharge
instantiation**: an implication source whose premises are all provable outright (decide, egg
equality, derived diseq) instantiates with no existing fact bound to the first premise —
before, `(d ≠ b → p)` could never fire because no hypothesis *was* `d ≠ b`.

Corpus v42: **97/341 strict** (+grind_diseq, no losses).

grind_cutsat_nat_le proving residual CLOSED — **goal-alias proving** (M16): when the goal is a
bare prop egg equates with an ord-shaped arith prop (`p` with hypothesis `p ↔ z + x < 3*z`),
`exitOpen` exports the LE/LT-shaped known props in the goal's e-class (cap 4); the pipeline
proves the alias as its own goal with cutsat/linarith, asserts it, and recurses — egg then
closes through the alias's class. The solvers otherwise never see the alias as a goal.

grind_bool_diseq CLOSED (all 8) — **Bool exhaustion** in the Eq-node downward search: an
equality-with-a-Bool-literal prop proven *False* in-graph (`(x = false) ~ False` through
`x = false ↔ q`, `¬q`) flips to the other literal as a ground merge, via `Or.resolve` on
`Bool.eq_false_or_eq_true` (either literal orientation). grind's Bool propagator equivalent.

Corpus v44: **98/341 strict** (+grind_bool_diseq, no losses).

grind_ctor_ematch 12 → 7 real errors, two fixes. (1) **Stale E-match DB cache**: the
`allEMatchTheorems` cache key (module count + map₂ size) missed same-file
`attribute [grind]` commands — an egrind call before the attribute pinned a stale DB for every
later call in the file (the minimal repro passed while the file failed). Key now includes the
grind extension's origin count. (2) **Nat-offset patterns** (grind's offset E-matching) in
`unifyPattern`: `?n + k` (k a literal) matches a literal `m ≥ k` by `?n := m - k`; plain
unification cannot see `2` as `0 + 2`, so `Even (?n + 2)` never matched `Even 2`. The FO
argwise loop now recurses through `unifyPattern` so nested offsets fire.

NEGATIVE (reverted, design recorded): **within-round generation chaining** for the deep
`Even 16` class. Chasing ematch to a within-round fixpoint (delta matching + derived
implications as MP sources + premise types entering the space) un-links chain depth from egg
rounds — but ungoverned it explodes: the up-chain (`Even k` fact ⇒ `Even (k+2)`) is unbounded
without per-instance generation tracking, floods the 1000-instance budget, and starves
closure (isDefEq heartbeat death even on `Even 6`). A correct version needs grind's actual
bookkeeping: a generation stamp per TERM (goal terms 0, instance conclusions
max(trigger)+1), instances killed above `Config.gen`, and MP completions inheriting (not
incrementing) generation. Deferred; the two-rounds-per-link behavior (closes `Even 6`, not
`Even 16`) is restored.

Corpus v45–v46: **98 strict** stable, no losses. v45 validated the DB-cache + offset-matching
fixes corpus-wide; v46 added premiseless-∀ hypothesis sources (`h : ∀ x, p x` now
conclusion-matches known props — grind's local-forall activation), moving
grind_activate_local_issue to pure text-parity (its guard expects grind's
`[grind.ematch] activated` trace line).

Mathlib v7: **306/1,039** (v6: 292, +14; phase-2 start: 92). The relevel/well-typed-parse arc,
dependent-app bridging, sizeOf seeding, diseq propagation, Bool exhaustion, DB-cache fix,
offset patterns, and premiseless-∀ sources all hold at scale — 14 net new files with zero
corpus losses across v37–v46.

grind_bool_prop 11 → 2 — the Bool/BEq propagator family (all grind-parity pieces, each proved
per-instance and asserted as ground merges):
- **Bool not-fixpoint neqs**: `!b ≠ b` armed for every `!b` in the space (`Bool.eq_not_self`).
- **Always-armed Bool literal clash**: `true ≠ false` seeded unconditionally — rules can merge
  `true ~ false` mid-chain when `false` never appears in the goal (`!true → false`).
- **Eq-prop → False via disequalities**: an Eq-node whose sides egg equates with a `≠` fact's
  ends becomes `False` (`f (as = bs) ~ f False` under `as ~ []`, `bs ~ b::bs'`).
- **beq/decide mirrors + reverses**: `a == b`/`decide p` collapse to literals when the prop is
  settled in-graph (`beq_eq_false_iff_ne`, `decide_eq_false/true`) and conversely term-level
  literal merges settle the prop (`eq_of_beq`, `of_decide_eq_true/false`) — the reverse
  direction is what pair-injectivity chains need.
- **Not-inversion**: `!x ~ false/true` settles `x` (`Bool.not_eq_false'/true'`).
- **bne**: `Egrind.bne_unfold : (a != b) = !(a == b)` (rfl, no core name) + `beq_self_eq_true`
  as egg rules; xor/bne `~ false` settles `a = b` (`bne_eq_false_iff_eq`).
- **Constructor injectivity** (grind's core upward propagator, previously MISSING): same-ctor
  terms merged in-graph yield componentwise merges via the ctor's `injEq` conjunction.
- Scan space bug: these passes iterated `st.known` only — terms that exist only in-graph
  (eclass reprs) were invisible; now `st.known ++ eclassTerms`. Seen-guard bug: pre-guarding
  the passes on `st.seen.contains sub` blocked second-stage propagation after the first
  instance named the same lhs.
Remaining in the file: the `▸`-cast HEq goal and the beq-comm-under-ite goal.

Corpus v47: **99/341 strict** (+grind_canon_bug — a free win from the propagator family; no
losses; timeouts 12→15 are mode-shifts of already-failing files, the propagators' per-round
cost on unclosable goals — the M15 fail-fast item's territory).

grind_decide_bool_issues 5 → 4 (+ grind_bool_prop's remaining classes recorded): Bool AND
**Prop idempotence** as builtin nonlinear egg rules (`Bool.and_self/or_self/not_not`,
`and_self/or_self/Classical.not_not`) — grind's normalizer turns `X = true ↔ Y = true` into a
*Prop equality* `(P ∧ P) = P` (not an Iff), which closes only through the prop-level rule.

Second exchange measurement (grind_cutsat_pow): widened the arith gate to False-goals with ord
hypotheses and re-enabled — countP lost 3 goals again while pow still failed (the ground-eval
merge `2^(2+1) ~ 8` exists in-graph but the exchange pair never surfaces in time to matter).
Reverted to disabled; the widened gate stays in place for a future generation-tracked pass.
grind_cutsat_pow joins the deferred egg→cutsat-crossing class.

grind_ac_4 2 → 1: **AC-exchange** — pairs of same-associative-operator known terms the AC
solver proves equal become ground merges (acProver threaded from the tactic layer into
`satLoop`, since Solvers imports Saturate), letting congruence see through wrappers like
`f (f ((c∘a)∘((b∘u)∘c)))`. Plus `List.append_nil/nil_append` builtins (only-mode suppresses
the DB; grind's AC handles identity elements instance-wise). grind_ac_2 6 → 3. The remaining
ac_4 case (`++ []` inside AC chains under `only`) and ac_5's classes are recorded queue items.

M15 fail-fast, first structural cut: **growing recursive unfoldings are not egg rules**. A
rule whose RHS re-applies its own LHS head to a composite argument over pattern variables
(`f.eq_def : f n m = if … f (n+1) m …`) made egg unfold to the node cap, after which every
Lean-side deep pass scanned a 10k-node graph — grind_lazy_ite burned 19.5s/goal. Pure
reshuffles (`add_assoc` — lh-headed or bare-variable arguments) stay egg rules; growing ones
route to the stored/conditional matchers, grind's once-per-call-site behavior.
grind_lazy_ite: 42s → 9s, 4 → 3 errors. Suite green.

Corpus v50: **100/341 strict** (+grind_ac_4 — the `++ []` AC case resolved by the
recursive-unfold routing; no losses). Session arc: 48 → 100 strict, mathlib 92 → 306.

grind_ctorIdx 16 → 14 — the **True-shadowed closed-prop family**: a seeded fact's e-class
repr is `True`, so repr-level ground decision never sees the closed form. Three additions:
(1) ord e-node search (`LE/LT/GE/GT` patterns) rebuilding props from child reprs and deciding
(`6 ≤ ctorIdx (double n)` with `ctorIdx ~ 0` → `6 ≤ 0` → False → True~False clash);
(2) direct decide over known closed props, with (3) a whnf-unfold fallback for props without
Decidable instances (`Nat.hasNotBit` unfolds to a decidable `≠`; a definitional-equality
hint carries the proof back). Ground-eval literal detection also widened (whnf results like
`OfNat.ofNat 0` and `Nat.zero`, not just raw literals).

Corpus v51: **106/341 strict** (+6: grind_casting_issue, grind_cutsat_pow,
grind_diseq_cancel_var_bug, grind_ite_congr, grind_rat, grind_universe_polymorphism — the
True-shadowed closed-prop decide family lands broadly; cutsat_pow closes via the ord-node
decide where the forward exchange could not). No losses; timeouts 17 → 13 (the lazy_ite
routing + decide short-circuits pay off). Session arc: 48 → 106 strict.

grind_cutsat_nat_dvd 7 → 2 — **divisibility wired into the cutsat driver**. The vendored
`DvdCnstr` machinery was never fed: (1) `collectDvdFacts` gathers `Dvd.dvd` hyps both
polarities; (2) `propagateNatDvd/IntDvd` take polarity explicitly (the shim's registered facts
are not grind e-graph truths, so their `isEqTrue` reads always failed — the same adaptation
`propagateLe` already had); (3) `pushNewFact` un-stubbed: the shim records pushed proofs and
the driver drains them (negative dvd pushes `0 < a % d`), bounded rounds; (4) the empty-feed
bail now counts dvds; and (5) — the actual final bug — dvd facts bypassed `canonCutsatFacts`,
so their `↑x` was a structurally-equal-but-distinct pointer minting a SEPARATE cutsat
variable (the ShareCommon lesson, third occurrence): qlia found a "precise" model because the
divisibility constrained a phantom var. Remaining: the negative-dvd + Nat-sub example and the
nonlinear `7 ∣ (660+i)*(1319-i)` class.

Corpus v52: **107/341 strict** (+grind_cutsat_diseq_cooper — the dvd wiring unlocks cooper
resolution; no losses). Session arc: 48 → 107 strict.

Vendored cutsat **trace restoration**: the vendoring had stubbed all 71 grind trace calls
(`grind.lia.assert`, `grind.debug.lia.search.assign`, …) to `pure ()`. Restored mechanically
(difflib pairing of stub lines against the toolchain source), with the vendoring's `pp → ppC`
rename applied inside trace interpolations. `#guard_msgs` files expecting grind's lia traces
now match wherever the search finds the same model (grind_cutsat_div_1 7 → 5; the residue is
assignment-order divergence — a different-but-valid model, inherently modulo-text).

Corpus v53: **108/341 strict** (+grind_cutsat_le_1 via trace restoration; no losses).

Modulo-texts at v53: 19 pure-guard files → **127/341 modulo message texts** (108 strict).

grind_cutsat_nat_eq 13 → 10 — **Nat-sub/natAbs/toNat seeding** (omega's encodings, the
div/mod-seeding pattern): each site asserts its linear identity + case split —
`(a-b)+b = (b-a)+a` with `a-b = 0 ∨ b-a = 0` (`Egrind.sub_total/sub_ident`),
`Int.natAbs_eq` + cast-nonneg per natAbs, `Int.self_le_toNat` + `Egrind.toNat_cases` +
cast-nonneg per toNat. cutsat gets the linear couplings; the splitter decides the
disjunctions. The truncated-sub ord goals close.

Corpus v54: **108/341 strict** stable (sub/natAbs/toNat seedings land goal-level inside
still-failing files; timeouts 13 → 14 — seeding cost on marginal files).

Mathlib v8: **290/1,039 — a 21-file REGRESSION vs v7's 306** (5 gained). The propagator/
seeding passes added since v7 cost 4–8× on mathlib-scale goals (egrind=23–43s vs grind=2–7s,
heartbeat deaths). Containments applied: AC-exchange restricted to the first deep round and
non-arithmetic heads (pairing every `*`-app invoked the AC solver quadratically — the main
regression); decide failures cached across rounds for the ord-node/closed-prop passes
(`decideFailed`); per-invocation seeded-sites ref so the div/mod / sizeOf / sub-natAbs-toNat
scans run once per site per tactic call, not per recursion. Fin/VecNotation recovers
(23.1s → 2.3s, PASS); the residual v8-lost files are single-goal heartbeat deaths (6s+ on one
goal) — the M15 incremental-deep-round redesign remains open.

Corpus v55: **108/341 strict** preserved under the M15 containments (timeouts 14 → 13).

The mathlib-regression arc, root-caused by worktree bisect (v7-era code = 0 errors on
Data/List/MinMax; v50 commit = 2): TWO independent breakers. (1) v50's recursive-unfold
routing mis-flagged `foldl`-style equations whose recursion argument SHRINKS — replaced by
positional growth analysis (grows at a bare-variable index AND no composite index shrinks to
a contained variable). (2) The `«egrind.proof»` marker leaking into emitted proofs via the
v51+ builder passes and replay's expected-site binding — "unknown constant" elaboration
failures. Guards: builder passes (ord/Eq/And rebuilds, injectivity, beq mirror) skip
marker-containing inputs; replay fails a STEP loud if its produced term mentions the marker
(binding stays permissive — a blanket expected-site refusal re-broke grind_ac_4, and an
eclass-extras guard re-broke the entire v36 marker-file set, 108 → 91, immediately reverted:
marker candidates are legitimate MATCH targets, never build material). Data/List/MinMax now
PASSES (5.5s vs grind 2.7s); corpus spot-checks hold.

Corpus v57: **107/341 strict** (grind_ac_4's `++ []` only-mode case regressed vs v55 — back on
the queue; all 16 marker files + the rest recovered). Mathlib v10 next to measure the
regression fix.

Post-v57 attack-list mining (while mathlib v10 runs). Mathlib v9's failure population:
**245 of ~745 failures are heartbeat/timeout deaths** — one third of the failing set is M15
cost, not coverage; the fail-fast redesign is the single biggest mathlib lever. Corpus
failing-file clusters by feature prefix: cutsat 17, list 10, pattern 7, match 6, order 5,
ematch 5, ac 5, split 4. Priority queue for the next cycles:
1. **M15 incremental deep rounds** — the deep passes re-scan the full repr dump every round;
   plan: a rust-side `class_reprs_delta` (egrind.rs is in-bounds) or a Lean-side
   changed-repr hash skip, plus the by_contra short-circuit from the plan.
2. cutsat cluster (17 files) — post-dvd residue, probe file-by-file.
3. list + pattern/match/ematch clusters (~28 files) — instantiation-depth/quantifier classes,
   overlaps the recorded generation-chaining design.

Mathlib v10: **306/1,039 — the v8 regression is fully closed** (v7 peak restored: 306 → 290 →
293 → 306), with the corpus meanwhile at 107 (98 at v7-time). The fix stack: positional
growth analysis for recursive-rule routing, marker guards on builders with the precise
replay step-guard, M15 containments (AC-exchange scoping, decide caching, once-per-site
seeding, scan-round caps). Net since phase-2 start: corpus 48 → 107, mathlib 92 → 306.

grind_commsemiring CLOSED (4 → 0) — **instance wildcards in pattern reification**, a
foundational fix. Class-generic lemmas (`Lean.Grind.Semiring.zero_mul : 0 * a = 0`) never
fired as egg rules: the `0` literal's instance path is spelled through the lemma's own class
projections, structurally different from (though defeq to) the goal's spelling — the pattern
missed every real term. Pattern reification now renders instance-position arguments (per
`getFunInfo` binder info) as canonical wildcard variables — same instance expr → same var, so
LHS/RHS stay linked and egg's rewrite is well-formed; goal reification keeps concrete
instances, and replay re-checks with `isDefEq`, so the added laxness is sound. The Grind
algebra axioms (zero/one collapse + comm) join the builtins as spelling-blind egg rules.
Every class-generic rule in the DB was spelling-brittle before this.

Corpus v58: 107 (+commsemiring, −grind_9562). The 9562 loss was the wildcard mechanism's
edge: an Iff rule whose RHS mentions instances the LHS never binds (`Collinear ?p ?q ?r ↔
… angle … = 0 …`) produced unbound egg variables and the whole rule was rejected. RHS
instances now wildcard only when the LHS bound the same instance expr; otherwise they stay
concrete (the rewrite creates the RHS node, so the spelling is ours to choose). Both files
close solo.

Corpus v59: **108/341 strict** (+grind_commsemiring via instance wildcards, no losses —
the corrected LHS-bound-only scoping holds). Session arc: 48 → 108 strict; mathlib at the
306 peak with the wildcard effect unmeasured — v11 next.

grind_cutsat_nat_dvd 4 → 1 (only the nonlinear `7 ∣ (660+i)*(1319-i)` remains). Three fixes:
(1) solver `attempt` now catches *runtime* exceptions (`maxRecDepth` from a cutsat-internal
recursion escaped plain `catch` and killed goals); (2) **Nat `%`/`/` seeding** — the div/mod
block was Int-only; Nat sites seed `Nat.div_add_mod` + `Nat.mod_lt` (literal-positive divisor,
decided); (3) the once-per-site seeded ref was leaking across SPLIT BRANCHES — branch 1 marks
the site, sibling branch 2 (fresh context, no facts) skipped seeding. Every multi-goal
recursion (cases/em/matchApp/funext/∧-split) now hands branches a fresh ref; linear
assert-recursions keep the shared one.

PROCESS NOTE: mathlib v11 is CONTAMINATED — the nat_dvd fix batch was built and committed
while ~170 v11 files were still queued, so its tail ran against different dylibs. v11's
number will not be recorded; v12 re-measures cleanly after the corpus sweep.

Corpus v60: **109/341 strict** (+grind_min via the Nat div/mod seeding batch; no losses).
Session arc: 48 → 109. Mathlib v12 (clean re-measure of the instance-wildcard + nat_dvd
batches) launching.

Mathlib v12 (clean): **306/1,039** — file-level flat vs v10 with mild churn; the instance
wildcards + nat_dvd batches neither regressed nor flipped whole files (their corpus gains
were goal-level). Perf snapshot (v10 passing set): median egrind/grind ratio 1.08×, aggregate
1.35×, 120/306 files FASTER than grind, 211/306 within the 1.5× M15 bar — the cost tail
(~30% of files >1.5×) is the same population as the 245 timeout failures.

grind_cutsat_instances: Nat case CLOSED via **instance canonicalization** in `cutsatNormFact`
(nonstandard-but-defeq arith instances — `@instHMul Nat instDistrib.toMul` — rebuilt with the
standard instances via `mkAppM`; defeq, so proofs carry with an expected-type hint — grind's
canonicalizer equivalent). The Int case (odd/odd → 4∣sum ∨ 4∣diff) remains OPEN with a precise
reproduction: the drain now converts GT/GE→LT/LE (`of_not_dvd` emits `b % a > 0`), feeds
Ne-shaped pushed facts as diseqs, and seeds drain-born emod sites inline (Euclidean identity +
bounds, pointer-fixed against the varMap) — the assert trace shows a COMPLETE, hand-refutable
linear system (`x₁=1, x₂=1, sum₁=mod₁+2div₁, …`), the pure-linear core closes standalone, yet
`check` returns SAT. Suspicion: the shim's `processNewEq` for drain-time equalities lands in a
queue the vendored `check` does not pump (grind's main loop would). Next probe: compare
EqCnstr.assert's pending-queue path against the shim's single-shot check.

grind_cutsat_instances CLOSED (both cases) — the queue-pump suspicion confirmed and resolved:
facts cutsat derives mid-solve (negative-dvd emod bounds) feed a solver state that cannot use
them (the identical system closes through the batch path). `runCutsatSolver` now EXPORTS the
drained facts; on a failed search the pipeline asserts them as hypotheses (`hcd`, new-fact
gated) and recurses — everything re-enters through the front door, preamble seeding included.
The odd/odd parity disjunction (`4 ∣ sum ∨ 4 ∣ diff`) closes end-to-end.

Corpus v62: **112/341 strict** (+grind_arith_nonstd_insts, +grind_cutsat_instances,
+grind_norm — instance canonicalization + export-and-recurse landing broadly; no losses).
Timeouts 15 → 21: the export-recursion re-runs failing arith pipelines — added to the M15
cost ledger. Session arc: 48 → 112 strict.

Modulo-texts at v62: 19 pure-guard files → **131/341 modulo message texts** (112 strict).

grind_cutsat_eq_1 proving residuals CLOSED — **eager constructor-equality injection** in the
preamble (grind's assertInjEqs): a hypothesis `C a… = C b…` (same ctor) decomposes into
component equalities via `injEq` and asserts them as hypotheses, M6-normalized before the
presence check (the raw form re-asserted every recursion — heartbeat death). The integer
solvers only read the local context, so `[a+c] = [5-c]` must reach them as `a+c = 5-c`;
the in-graph injectivity pass alone cannot cross that boundary.

Corpus v63: **113/341 strict** (+grind_cutsat_eq_1 via eager ctor-equality injection; no
losses; timeouts 21 → 16). Session arc: 48 → 113 strict / 132 modulo texts. The grind-core
mechanism inventory now includes: assertInjEqs (eager injection), constructor injectivity
(in-graph), the Bool/BEq propagator family, diseq propagation, Bool exhaustion, ground
decision + ord-node decide, dvd + emod export-recurse, instance canonicalization, instance
wildcards, offset patterns, and the omega seedings (div/mod Nat+Int, sub, natAbs, toNat).

The **re-seed/re-split loop** killed (tn0: 34 splits → 1): per-branch fresh seeded-refs
re-derived an ancestor's already-split Or fact (its type vanished from the lctx when `cases`
consumed it, and M6 respelling defeated structural presence checks). Two guards: hyp-splits
record the consumed type in `resolved`, and Or-seeds are skipped when a DISJUNCT is already
a hypothesis — compared by `isDefEq` (normalization respells the branch hypothesis).
grind_cutsat_nat_eq 6 → 5 along the way (line 95). The tn0 residual (toNat iff, Nat-diseq
cast crossing) queues.

Corpus v64: **113/341 strict** stable (loop-kill is goal-level robustness). Current queue
state, priority-ordered: (1) grind_ctorIdx 14 — dependent ctorIdx/HEq classes; (2)
grind_cutsat_toint_1 20 — the ToInt bridge class (UInt/Fin via ToIntM, shim support absent);
(3) grind_list_count / list cluster — quantifier+induction classes; (4) grind_cutsat_nat_eq
5 — Nat-diseq cast crossing (tn0 repro recorded); (5) grind_ac_4 line 133 `++ []` only-mode;
(6) M15 incremental deep rounds (245 mathlib timeouts + 16 corpus); (7) deferred designs:
generation-tracked chaining (Even 16), ring-nf into ineqs (nonlinear-pow), full HEq (`▸`),
grind tooling parity (interactive/try?/lint, ~20 files).

grind_ctorIdx 14 → 12 — the ord-node search GENERALIZED to **dynamic prop-head patterns**:
every const-headed Prop among the known terms contributes a node search (`(Nat.hasNotBit ?v0
?v1)` alongside the LE/LT hardcodes), with the whnf-unfold decide fallback attached — seeded
facts' class reprs are `True`, so only node-level search sees congruence-closed ground
variants like `hasNotBit 1 0`. The 12 residuals are the HEq-indexed-type class (`(x : IT m) ≍
IT.con1 4` — the full-HEq design item).

Corpus v65: **113/341 strict** stable (ctorIdx gains goal-level; timeouts 16 → 17 from the
dynamic search cost — M15 ledger). Running state at this point: 113 strict / 132 modulo
texts; mathlib 306/1,039 (v10/v12 clean); median egrind/grind time ratio 1.08×; every closure
kernel-checked; axiom set pinned; suite green (260 jobs) at every one of ~135 commits;
no design fork needed at any point.

Two mechanisms landed for the sublist/prefix class (goal not yet closed — precise blocker
found): (1) **bidirectional rearrangement rules** — structural rearrangements (both sides
apps, identical pattern-variable sets: assoc/comm) install both egg directions (`!rev`
suffix; replay strips it and flips the direction flag) — a one-way assoc rule never CREATES
the left-associated variant a conclusion pattern needs; (2) **prop-conclusion e-class
matching** — premiseless ∀-facts (`prefix_append`) pattern on their conclusion and stored DB
theorems with prop conclusions join the e-class sources, with instance wildcards in the
search patterns and wildcard fields skipped at parse. With both, the `IsPrefix ?l (?l ++ ?t)`
pattern MATCHES in-graph (nonlinear, through the rev-assoc variant) — but the instantiation
binds the class REPR, and extraction picks the `foldr` unfolding of `++` (5-arg node beats
the 6-arg `HAppend`), so the emitted instance is spelled in foldr form and never congruence-
merges with the goal. NEXT: extraction-cost tuning in rust/src/egrind.rs (penalize
definitional unfoldings / prefer surface operators), or resolve reprs against st.known
spellings before instantiation.

Corpus v67: **113/341** held with assoc-only rev gating (+grind_attrs; canon_bug is a
load-flake, 0 solo). Timeouts 17 → 24 across the mechanism batch — the M15 debt now gates
mechanism work: every added pass charges the failing tail. Pivoting to M15 (the plan's
by_contra short-circuit + retry budgets) before more coverage classes.

Corpus v68: **114/341 strict** — session high (+grind_canon_bug back; the by_contra retry cap
freed load margin; zero losses; timeouts 24 → 23). The retry-budget discipline is safe —
extending it to split branches next.

Corpus v69: **114/341 held, timeouts 23 → 16** — the split-branch round cap (maxGen min 5)
cut a third of the corpus timeout tail with zero losses. The two M15 budget cuts (by_contra
retry min 4, split branches min 5) are safe; mathlib v13 measures them against the
245-file timeout population.

Mathlib v13: **308/1,039 — all-time high** (previous peak 306), with the timeout population
245 → 210. The M15 budget cuts (by_contra retry cap min-4, split-branch cap min-5) translate
at scale with zero corpus losses. Net: corpus 48 → 114, mathlib 92 → 308.

grind_list_sublist PARKED with full state: bidirectional assoc rules, prop-conclusion e-class
matching, and the extraction internals-penalty are all landed and sweep-validated, and the
`IsPrefix ?l (?l ++ ?t)` pattern demonstrably matches in-graph (2 search lines with the rev
rule installed) — but the per-line instantiation path goes silent before the field loop's
first trace, cause not yet isolated (attempts run when entry-traced, nothing when
field-traced; likely an exception in the fresh-telescope path swallowed by the per-line
catch). Fresh-eyes item; the corpus effect of the chase's mechanisms is +grind_assoc,
+grind_attrs.

Corpus v70: **114/341 held, timeouts 15** — the extraction internals-penalty is safe (and
trims another timeout). Standing records: corpus 114/341 strict (~133 modulo texts), mathlib
308/1,039, timeout tails 15 corpus / 210 mathlib, median time ratio 1.08×.

grind_list_sublist diagnostic NARROWED (fresh pass): the prop-conclusion e-class path WORKS —
`PLentry` fires for the dbConds-sourced IsPrefix lemmas (transitivity shapes) — but the
STORED-theorem source block registers nothing (`propsrc` trace silent): either
`gatherAllRelevant`'s activation set lacks `prefix_append` for this goal (check its stored
pattern's head constants against knownHeads) or the block's proof-instantiation `try` throws
for every stored thm (validate by hoisting the try). ONE of those two — a small fix once
identified. This is the entry point for the next session on this file.

Sublist entry-point refined to a single probe: `gatherAllRelevant` (Rules.lean ~line 218)
gates stored theorems on `active && reified?.isNone` — for `List.prefix_append` verify (a)
whether it appears in `dbStored` at all for the sub1 goal (trace `thm.origin` per push), (b)
its `thm.kind` (if the kind falls outside fwd/default/user AND the eq-kinds, `relevantKind`
is false — the stored push still runs, so kind is likely NOT the blocker), and (c) whether
its patterns' heads pass `knownHeads`. One trace line in the stored-push branch answers all
three. Then the propline path (already validated for dbConds sources) should complete the
`IsPrefix` chain end-to-end.

grind_list_sublist UNBLOCKED (9 → 6): the full chain works end-to-end — bidirectional assoc
(the discriminator needed the character-offset comparison: assoc nests on BOTH sides at
different positions, and "first child" is the type argument), prop-conclusion e-class
matching, extraction internals-penalty, plus `List.append_assoc` as a builtin (the DB
eq-gather misses it — gather-gap recorded as a follow-up: check gatherGrindEqLemmas' filter
against assoc-family registrations). Prefix/suffix/infix append goals close.

Corpus v71: **115/341 strict** (+grind_ac_4 — the long-chased `++ []` closes via the assoc
chain — and +grind_assoc; −grind_dvd_propagate_issue, a REAL trade: bidirectional assoc
densifies append-heavy graphs and its induction goals now die at whnf heartbeats, 2 errors
solo). Timeouts 14. Queued: dvd_propagate joins the M15 tail (its goals are
heartbeat-marginal; the incremental-scan work should recover it). Session arc: 48 → 115
strict, mathlib 92 → 308.

Mathlib v14: **310/1,039 — all-time high** (v13: 308; the assoc chain lands at scale too).
Timeouts 209. Session arc: corpus 48 → 115, mathlib 92 → 310.

NEGATIVE (reverted): widening `gatherGrindEqLemmas` to `.default`-kind equations — corpus v72
showed 115 held with ZERO gains and timeouts 14 → 21 (rule volume charges the failing tail;
the concrete beneficiary, `append_assoc`, is already a builtin). The kind-filter stays
eq-kinds-only; specific default-kind rules that prove out (assoc-family) go to builtins
case-by-case.

Corpus v73 (post-revert verification): **115/341 held, zero losses**. Timeouts 22 — the
elevation vs v71's 14 is mode-shift of long-FAILING files (coverage→timeout under load after
many hours of sweeps), not pass regressions; solo probes stay clean. Standing records:
corpus 115/341 strict (~134 modulo texts), mathlib 310/1,039, median time ratio 1.08×.
The loop continues on the FINDINGS priority queue.

grind_cutsat_nat_eq residue (5): lines 42 (sub-of-sums eq — needs the sub-seed Or splits to
compose across two sites), 58 (`x%4 - x%8 = 0` interval), 70/73/75 (toNat iffs — the tn0
repro: the mpr branch's `z.toNat ≠ 0` Nat diseq must reach cutsat's Int side; NEXT PROBE:
trace whether `collectACHyps`' diseq for a Nat pair feeds through `processNewDiseq`'s
Nat path — `trace.Egrind.debug` shows "cutsat fed diseq" lines; if the Nat diseq is absent,
image it through the Nat→Int bridge like the eq facts, or feed `Int.ofNat`-wrapped sides).

tn0 refined once more: BOTH iff directions close in isolation (`z ≤ 0 → z.toNat = 0` core:
cutsat sees the diseq AND its Int image — the bridge covers diseqs; the mp direction closed
earlier) — yet the composed iff still fails. The ∧/↔-split branch states must differ from
the isolated repros (seeded-fact or by_contra interplay across the split). NEXT: trace the
mpr branch's actual lctx inside the composed goal vs the isolated core (one DBG of the
branch hypotheses at egrindCore entry answers it).

tn0 breakthrough: the composed iff NORMALIZES to a prop equality `(z.toNat = 0) = (z ≤ 0)` —
the ∧/↔ split never fired (matches neither And nor Iff). New split class: **prop-equality
hypotheses split by excluded middle** on one side (grind's internalized-prop truth split) —
the em split now fires and ONE branch closes via egg. Residue: the second branch
(¬(toNat=0) + prop-eq → ¬(z≥1) → z ≤ 0 → toNat_cases → both cases contradict the diseq) —
verify the branch's cutsat feed sees the negated-ord `¬(1 ≤ z)` and the toNat Or split
happens under the capped branch budget. One trace of branch 2's cutsat-sees line answers it.

Corpus v75: **115/341 held, timeouts 15** — the prop-eq em split gated to refutation mode
keeps the new capability at baseline cost (tn0's split fires; its branch-2 chain remains the
recorded probe). Standing: 115 strict / ~134 modulo texts corpus, 310/1,039 mathlib, both
records; cadence continues on the FINDINGS priority queue.

toNat-iff class CLOSED (tn0 + grind_cutsat_nat_eq 5 → 3): **eager prop-equality propagation**
(grind's iff propagator) — a hypothesis `(A) = (B)` with `A`/`¬A`/`B`/`¬B` present yields the
mirrored fact as a hypothesis (Eq.mp/mpr + contraposition wrappers), M6-normalized before the
presence check (the recurring-loop discipline, fourth application). Composed with the
prop-eq em split, the negated-iff refutation shape closes end-to-end: egg's prop-level merges
now cross to the integer solvers through the local context.

Corpus v77: **116/341 strict — session high** (+grind_list_drop_take, a long-standing
heartbeat file closed by the accumulated mechanisms; zero losses). Timeout band elevated
(~22–30 across recent sweeps vs the 15 baseline) and persists across gates/reverts — solo
probes stay clean, so machine-state drift after many hours of continuous 8-way load is
suspected alongside code cost; the next mathlib measure arbitrates at scale. Session arc:
corpus 48 → 116, mathlib 92 → 310.

M12 fixed-width bridge LANDED (the ToInt class, grind_cutsat_toint_1 22 → 10 solo, 2 of
those guard-texts): (1) the hypothesis mirror generalized from UIntN/BitVec to **Fin and
signed IntN** (table carries concrete lemma names: le/lt-iff, projection, inj-iff; `Fin.le_def`,
`IntN.le_iff_toInt_le`; Eq mirrors through an eta-expanded projection — `Fin.val`'s implicit
`{n}` defeats a bare const in `congrArg`); negated comparisons `¬(a ≤ b)`/`¬(a < b)` mirror by
contraposition through the iff's `.mpr` (no fixed-width type has a `not_le` norm lemma, so
by_contra's `¬` survives to the mirror — without this the val-level system stays SAT);
(2) **site facts**, same round: every fixed-width site (lctx fvars + app subterms) asserts its
representation bound (`Fin.is_lt`/`toNat_lt`/`BitVec.isLt`/signed min-max), operation
homomorphism (`val_add`, `toNat_mul`, `toNat_sub`, …: `% size` images land in the div/mod
omega encoding; `2^w` folds to a literal in M6 norm), `OfNat` image for symbolic sizes
(`val_ofNat` retyped onto the literal's spelling), and ground values of closed sites (whnf to
literal, by rfl). One assert batch + one recursion for mirror+sites (cost discipline).

Two structural consequences, both required: **fixed-width types must never eta/destructure**
(`fixedWidthTypes` gate in findDestructHyp + the M9 structure-eta splitter) — the
`⟨val, isLt⟩` spelling duplicates every bridged fact under a second atom identity, drags the
`isLt` proof into reification (the «egrind.proof» marker leaked into instantiation — an
unknown-constant error), and doubled cutsat's variable count. And **defeq through
structure-wrapped fixed-width arithmetic is a recursion bomb**: `UInt8.sub → Nat.modCore`-
style unfolding on symbolic args blows `maxRecDepth` from MANY call sites, and the site
drifts run-to-run with egg's iteration order. Containments landed: the subnat Or-decided
check now head-prefilters + compares at reducible+instances transparency; per-fact norm
(`normFactSafe`), the M6 per-hyp simp, orderDerivedEqs, the cutsat drain, the goal-alias
prover, and `trySaturateClose` are all runtime-exception-safe; and egrindCore has a
**top-level runtime containment** converting any escaped runtime exception into a regular
tactic failure (`e.isRuntime` gated — regular errors pass through untouched), so a bomb
fails the goal instead of killing elaboration.

toint_1 residue: 51/54 (Fin composed arith — closes at ~300k heartbeats, 200k default; the
cost is repeated ground-decide/defeq work, M15) — 61/70 (UInt sub/neg chains — internal-limit,
the recursion-bomb heartbeat burn) — 90/97+104/107 (Fin-3 diseq + Or-goals with symbolic
`Fin (p+1)` bounds — not yet diagnosed) — 88/95 guard texts. Corpus v78 sweep launched.

Corpus v78 (raw-PASS metric; baseline full35 = 94 raw): **101 raw passes, +7 net** — 24 gains
(the M12 bridge lands broadly: toint/fin/casting/commsemiring/cutsat_* files return, plus
grind_universe_polymorphism, grind_rat, grind_ite_congr) against 17 regressions (eta-gate
casualties: grind_array/canon_ofnat-class structural Fin/UInt goals; orcheck-transparency
casualties: heartbeat loops in grind_9830/ematch_type_error; plus a beta-redex atom fork in
the generalized Eq mirror). Timeouts 12 → 27 (band + new cost). Three fixes queued for v79:
structure-eta split RESTORED for fixed-width types (late stage only — bridged goals close
before reaching it; the eager destructure stays gated), the Or-decided check back to
full-transparency defeq but per-pair runtime-caught (Simp.Arith respellings are only
default-transparency defeq; the fixed-width bomb now degrades pairwise), and the mirror's
congrArg images hinted to their beta-reduced types. Also queued: eager closed substitution
(`p = 1` substs so `Fin (p+1)` grounds — the symbolic-bound Or-goal class) and the
cross-round/branch ground-decide cache (M15).

METRIC CORRECTION (v78–v80): run6.sh's classifier greped `error:` only — Lean's KINDED
errors (`error(lean.unknownIdentifier):` — the «egrind.proof» marker-leak crash, which
exists at HEAD) counted as PASS, inflating uncorrected baselines (full22 "115"). Classifier
fixed (`error(\([^)]+\))?:`); all numbers below are the corrected raw-PASS metric.
Corrected HEAD baseline: **94/341** (39 FAIL[OTHER] = mostly marker crashes).

Corpus v80 (the M12 session, verified stable across two sweeps): **102/341, +8 net vs HEAD**
— gains: grind_10489, grind_11633, grind_9854, grind_cutsat_nat_dvd, grind_fin_bug,
grind_fin_zero, grind_match_with_eq, grind_proof_perf_issue, grind_proveEqIssue; one known
loss: grind_9830 (diagnosis: its Fin vars eta-split late, the mk-form's `isLt` proofs become
marker atoms, egg dies (contained) per branch and the per-branch bridge+egg setup overruns
200k heartbeats; recover via the M9 Fin-mk/full-HEq item or M15 budgets). FAIL[OTHER]
39 → 16 (crash classes converted to clean failures by the containments), heartbeats 15 → 9,
timeouts 15 → 16.

Two more loop-class mechanisms landed en route: (1) **definitional simp results respected**
— `Simp.Result.proof? = none` with `r.expr ≠` input is an rfl-REWRITE, not "unchanged";
every normalize-before-presence-check site treated it as unchanged, desynchronizing from the
M6-normalized hypothesis and re-asserting every round (the grind_9830 168-round loop; all
sites now route through `normFactSafe`, which retypes via `mkExpectedTypeHint`);
(2) **branch seeded-refs snapshot the parent** (`branchSeeded`) — fresh-empty per-branch refs
re-derived every pre-split site's facts in every branch (pure waste; the sibling-correctness
fix only needs branch-LOCAL sites unmarked). Plus: **eager closed substitution** (`x = e`,
`e` closed, substs — `Fin (p+1)` grounds under `p = 1`; M4Diag's cutsat trace expectation
updated: the normalizer now refutes post-subst directly), and the **cross-round/branch
ground-decide cache** (`Loop.decideCache` ↔ `Params.decideCache?`).

Suite green (271 jobs). The harness fix lives in /tmp/egrind_corpus/run6.sh (re-create per
the memory note if evicted: error grep must match kinded errors).

THE MARKER LEAK LOCATED AND FIXED (the dominant mathlib failure class): mathlib v16
(corrected classifier, session build) measured 140 — v14's "310" was inflated by ~180 files
whose «egrind.proof» crash counted as PASS under the old `error:`-only grep (verified: every
sampled "lost" file crashes with `Unknown constant «egrind.proof»` at v77). The thrower: the
LEAN-SIDE E-MATCHER — `ematchRound`'s `ematchEqCond` call was unguarded, and `unifyPattern`
against a marker-containing e-class candidate throws unknown-constant out of the whole
saturation (v36's "markers stay in the match space" was only safe for the EGG-side string
matchers; the Lean matcher MATERIALIZES instances). Fixes: marker candidates skipped in
`ematchEqCond` + `ematchStored`'s per-candidate loops; all three E-match source calls
runtime-exception-safe (skip a source, never kill the round); `unifyPattern`'s fallback
unification moved to reducible+instances transparency (grind's E-match posture — the
full-transparency fallback was also the mathlib-scale whnf bomb).

Corpus v81: **105/341 (+3: grind_array recovered, +grind_11690, +grind_cutsat_proof_term_issue;
zero losses)** — net +11 vs the corrected HEAD baseline 94, sole loss grind_9830 (budget).
Also landed: `egrind [h]`/`[s.add_comm]` local-name parameters (term-elaborated; bare local
hyps skip, prop-valued local terms assert as facts — the Unknown-constant param class).
Suite green (271). Mathlib v17 measures the marker-class recovery at scale next.

Mathlib v17 (post marker-fix): **135/1,039** vs v16's 140 — 12 lost / 7 gained. The marker
class converted as predicted crash → clean failure, but the un-crashed E-match sources now
RUN (a crash was a cheap abort; full matching is not), and the cost tide took a few marginal
passers with it. The corrected-metric mathlib trajectory: the old "310" (v14) was ~180
marker-crashes miscounted as passes; honest state is **~135-140 with a 260-file heartbeat
class (139 whnf timeouts + 121 contained internal-limits) as the dominant failure mass** —
~60% of all mathlib failures are now COST, not reasoning. M15 is the payoff lever; the
whnf-burn profile on the marker-class repro (AddConstMap) is the entry point.

M15 DB-gather memoization + rarity caps LANDED (corpus-neutral: v82/v83 = 105/341, identical
pass-set; suite green 271): `reifyLemma` results memoized per declaration (process-lifetime —
statements are immutable, renderings content-derived), pattern-head sets memoized by pattern
hash, per-head DB frequencies computed once, and both gathers rarity-ordered (score = DB
frequency of the rarest goal-shared pattern head) with caps: 256 installed egg rules
(refreshRules), 512 processed candidates (gatherAllRelevant), truncation traced. The
AddConstMap mathlib repro: 875 installed rules → 318; at a 3.2M budget the goal now runs to
completion and fails CLEANLY as a coverage gap (AddConstMapClass lemma chaining), so the
heartbeat class decomposes into recoverable-coverage + genuine-cost. Gotchas: heads newly
tagged after the frequency map froze must default to RAREST (priority 1), never drop — the
frozen-map `getD 1000000` default silently filtered every locally-`@[grind]`-tagged lemma
(caught by the suite's M1). And tactic-position `set_option maxHeartbeats` does NOT update
the command budget — probe budgets must wrap the declaration.

M15 incremental scans + indexed DB gather LANDED (corpus pass-set neutral: v84 = 105/341,
zero losses; suite green 271). The Rust handle now exposes `class_reprs_delta`: it emits only
new e-classes or classes whose extracted representative changed. Lean retains unparseable
lines for retry after later atom interning, while stable parsed representatives no longer pay
the parse/relevel/ground-decision path each round. `refreshRules` similarly gathers only for
new application heads. Its first implementation still walked all ~10K DB entries per delta;
a versioned head→theorem inverted index now restricts gathering to the relevant postings and
invalidates after declarations or `attribute [grind]` changes. `egrind only` now skips the
ambient DB gather entirely, which its existing rule install already did but its initial matcher
gather did not.

Measured on AddConstMap: the default-budget swapped file drops from **44.6 s to 8.6 s**. It
still reaches the 200k-heartbeat cap in the first theorem, so this is a cost reduction rather
than a new pass. At 3.2M heartbeats it reaches a clean coverage failure; traces show the first
968-candidate gather followed by only 2–4 new heads, instead of three repeated 813-rule full
gathers. The eight-way corpus sweep shifted 13 existing failures to wall-clock timeout under
contention; solo reruns restored their prior classifications. Strict passes stay 105/341.
Mathlib v18, launched before this batch, measured the previous build: 121/1,039 with 289
FAIL[OTHER] and 22 wall-clock timeouts. Re-run it after the next cost batch for a valid delta.

M15 cap + early-dedup follow-up (v85): the matcher candidate cap tightened from 512 to
**384**. A 256 cap lost `grind_canon_ofnat`; 384 preserves it. E-matchers now reject an
already-seen ground conclusion immediately after pattern unification, before premise
discharge and class synthesis; the old code regenerated the same instances every round and
discarded them only after all that work. This recovers `grind_9830`, the v80 budget loss: full
corpus **106/341 (+1, zero losses)**. Buckets under four-way load: 106 PASS, 160 COVERAGE,
39 GUARDMSG, 11 OTHER, 16 TIMEOUT, 6 HEARTBEAT, 3 SYNTAX.

AddConstMap remains a roughly 8–10s default-budget heartbeat and reaches a clean failure at
3.2M heartbeats; its trace processes 384/968 candidates on each of the direct and `by_contra`
attempts. Profiling attributes ~3s to repeated typeclass inference, but a per-saturation
synthesis cache had no measurable effect because theorem attempts carry fresh metavariables;
reverted. A cheap pre-reification static-rule classifier caused two corpus regressions and was
reverted. Directly binding matching local class hypotheses before global typeclass search is
safe and trims the profiled AddConstMap attempt from 19.1s/2.99s typeclass inference to
18.4s/2.84s, but does not change its heartbeat outcome. The next cost seam is architectural:
matcher instantiation breadth and duplicated direct/`by_contra` saturation, not DB
enumeration. Final gates: Rust 39/39, `lake build` 271 jobs, shared library build green.

M15 head-index + refutation-first follow-up (v86): each E-match round now builds one
deduplicated `KnownIndex`, mapping constant application heads to known-term postings. The
conditional, premiseless-forward, and stored-pattern matchers use those postings; stored
patterns are activated by the same head symbols, so their former theorem×all-terms scan was
pure overhead. AddConstMap profiling fell from **18.4s/2.84s typeclass inference to
17.2s/2.61s** from this change alone.

The larger win removes duplicated saturation for general proposition goals. egrind is a
refutation prover: after a direct proposition attempt fails, `by_contra` rebuilt the graph and
repaid the full 384-theorem matcher pass. General propositions now go directly to the existing
refutation fallback; equality, `False`, and top-level order relations retain direct saturation.
The order exception is required: without it `grind_9610` and `grind_min` regress because their
fixed-width/`min` canonicalization closes only in direct mode. With it, the 105-goal baseline
pass-set is green and `grind_9830` remains green: **106/341, zero pass losses**.

AddConstMap now reaches a clean coverage failure at its normal budget: **7.9s** solo versus
the previous 8–10s heartbeat; the same profiler site is **8.96s/1.52s typeclass inference**
and performs only the post-`by_contra` 384/968 gather. An eight-file sample from mathlib v18's
heartbeat class confirms the direction but not M15 completion: AddConstMap converts to
coverage, while the other seven finish faster yet all seven still exhaust heartbeats in `whnf` or
`isDefEq`. The remaining cost boundary is a generation-aware, head-fair matcher scheduler (or
equivalent per-source work budget). A lower global cap is not acceptable: 256 already loses
`grind_canon_ofnat`.

Coverage-first follow-up (requested before further M15 tuning): strict corpus **110/341**
(+4, zero known-pass losses). `grind_prop_arrow` now closes after narrow dependent-equality
substitution and assumption-only specialization of a local forall. `grind_heq_proof_issue`
and every tactic case in `grind_eq` now close through retained heterogeneous E-match facts,
HEq symmetry/transport across graph equalities, subsingleton equality, Decidable-index
transport, and target-relevant local HEq elimination. `grind_eq` remains classified GUARDMSG
because the swapped tactic does not reproduce grind's trace text; it has no remaining tactic
failure.

`grind_bool_prop` adds the third strict pass: cast equality closes HEq before type
substitution; `BEq.comm` is a builtin rule; distinct closed numerals visible in a goal receive
kernel-proved disequalities, so an egg merge such as `1 ~ 2` refutes the branch. Tagged
recursive equations also gained the missing `Nat.add_one` bridge (`f (n+1)` now matches the
generated `f.eq_2` successor pattern). Focused regressions live in `M7Ematch`; the 251-job
suite is green. The previous 106-file pass set remains green after the final bool/cast batch.

`grind_hcongr` adds the fourth strict pass. When a variable-to-variable equality proof occurs
inside the target's dependent casts, equality induction runs before saturation; the resulting
goal closes by definitional equality. The variable-only gate is required: applying the same
operation to composite indices (`[n] = [m]`) regressed `grind_inj_clear_issue` to a heartbeat.
The gated form preserves that prior pass.

Coverage-first continuation: strict corpus **114/341** (+4 from 110, zero losses in the
previous 106-file gate). The new strict passes are `grind_10622`, `grind_11086`,
`grind_dvd_propagate_issue`, and `grind_eq_false_of_imp_eq_false`. The last exposed two
generic omissions. First, `normExt` may turn `P ↔ Q` into equality between propositions;
egrind now proves that form through `propext` and introduces both implications instead of
treating it only as data equality. Second, static rewrites can create constructor terms absent
from the initial goal (`map f [] ↦ []`); deep-round representatives now receive the same
kernel-proved `noConfusion` checks as original terms, so a generated `nil` merged with a known
`cons` refutes.

Generation budgeting is coverage-faithful again. Generation zero is the seed set, so
`(gen := n)` drives saturation rounds 0 through n; refutation and split branches retain the
configured budget instead of silently clamping it to 4/5. Consequently the positive
`Even 16` case in `grind_ctor_ematch` closes under `(gen := 9) (ematch := 9)`. That file stays
classified COVERAGE only because its preceding intentional-failure `#guard_msgs` block pins
grind's diagnostic text. Focused regressions cover both mechanisms in `M7Ematch`; the
251-job suite and the prior 106 strict passes are green. Cost is intentionally deferred until
coverage stabilizes; removing the branch/refutation clamps may require another M15 pass.

Coverage-first continuation: strict corpus **117/341** (+7 from 110). Beyond the 114 batch,
`grind_all_singleton_patterns`, `grind_fun_singleton`, and `grind_10661` now pass. Existential
goals try a bounded set of type-correct local witnesses. Local data-foralls are materialized
only when their result unfolds to `And`, `Exists`, or `Iff`; the narrow shape gate avoids the
`grind_assoc` explosion. Function equalities are specialized at one synthesized `Inhabited`
argument and their source equality is recorded, so nested singleton domains terminate instead
of re-specializing forever. `Nat.pow_add` supplies the missing power/add bridge.

Two stale-state/derived-term gaps also landed. The live grind-DB cache key is now the tuple
`(module count, constant count, origin count)`, not their collision-prone sum; consecutive
`reset_grind_attrs%` blocks no longer reuse the previous theorem set. Saturation now checks
deep e-class representatives for constructor clashes and closes when a derived proposition is
definitionally equal to a local negation, including indexed propositions whose implicit index
spelling differs after reification. Focused regressions cover these cases in `M7Ematch` and
`M9Theory`.

Removing every generation clamp initially regressed four arithmetic files. The stable policy
preserves the full requested generation budget for non-arithmetic coverage, but retains the old
effective round count in arithmetic refutation/split branches. Constructor-endpoint unfolding
is likewise restricted to non-arithmetic `Nat` definitions: it proves custom `succ`
injectivity without repeatedly injecting `Fin` proof fields. The 251-job suite and the original
106-pass gate are green. Approximate remaining strict buckets from the last uncontended census,
adjusted for the eleven gains: 149 reasoning-coverage files, 39 grind-message guards, 11 other
harness/elaboration mismatches, 16 wall-clock timeouts, 6 heartbeat/recursion failures, and 3
syntax-transform failures.

Coverage-first continuation: strict corpus **119/341** (+2 from 117, zero losses in the
original 106-file gate). `grind_11930` now passes because guarded `applyRfl` closes ordinary
recursive equations before reification, and explanation replay ignores metadata wrappers when
navigating proof paths. `grind_overapplied_ite` now passes because split discovery recognizes
flattened `ite`/`dite` applications with extra arguments, and the computational simp prepass
uses local proposition hypotheses to reduce each split branch.

The same batch partially advances `grind_beta`: constructor-headed and `Nat` successor
assignments are substituted, and a local disequality whose equality is definitionally
reflexive closes `False` with a kernel-checked reflexivity proof. This closes the file's first
three symbolic-constructor cases, but later chains of higher-order function equalities remain.
Focused regressions are in `M5Split` and `M7Ematch`. The 251-job suite and historical pass gate
are green. Cost work remains deferred.

Coverage-first continuation: strict corpus **122/341** (+3 from 119, zero losses in the
historical 106-file gate). `grind_9897` now passes through a bounded proof-level bridge from a
negated proposition hidden behind a tagged `Iff` to its order form. The Order driver now feeds
negated local constraints through its existing `assertIneqFalse` path. Solver-derived
equalities rewrite composite target terms directly when `subst` cannot eliminate them.

Two adjacent omissions account for the other gains. Target-dependent substitution now checks
whether the target contains the equality's endpoint variable, rather than the equality proof's
fvar; this recovers the higher-order equalities in `grind_funext`. The same correction plus
computational simplification recovers `grind_11036`. Alias generation is recorded in the shared
seed set: without this gate, normalization of `¬ 0 < x` to `x ≤ 0` caused an alias/normalization
loop on `Int`.

Focused coverage is in `M9Theory`; the diagnostic egg-core test remains genuinely egg-driven by
using a composite equality. The 251-job suite, historical gate, and three solo corpus reruns are
green. Strict remaining buckets: 136 COVERAGE, 46 GUARDMSG, 20 TIMEOUT, 9 OTHER, 5 SYNTAX, and
3 HEARTBEAT. Cost remains deferred.

Coverage-first beta/funCC follow-up: strict passes remain **122/341**. Two prior COVERAGE files
leave that bucket: `grind_beta` and `grind_funCC` now prove every positive tactic case. Their files
move to GUARDMSG and SYNTAX respectively because they also pin grind-specific trace output or
assert that `grind -funCC` fails. Egrind intentionally has no corresponding negative feature gate
yet. In the final complete census, one former wall-clock timeout reaches a clean coverage failure,
so the net COVERAGE bucket is 135 rather than 134.

Function-valued closed assignments no longer take the eager data-substitution path. Instead,
local function equalities are specialized with `congrFun` at the next argument found in the
target or local proposition sites. Matching uses flattened application heads plus argument
prefixes, so composite functions such as `f a` specialize correctly. Each source equality is
resolved after one specialization; the derived equality handles the next curried argument. This
is bounded beta propagation, not unrestricted function extensionality search.

The focused higher-order refutation is in `M7Ematch`. The 251-job suite is green, all 122 strict
passes rerun green, and every prior failure bucket was recensused. Current buckets are 135
COVERAGE, 47 GUARDMSG, 19 TIMEOUT, 9 OTHER, 6 SYNTAX, and 3 HEARTBEAT. Cost remains deferred.

Coverage-first match-condition follow-up: strict corpus **123/341** (+1, zero losses in the
122-file gate). `grind_match_cond_split` now passes. `casesMatch` introduces overlap conditions
such as `x = 0 → y = 0 → False`; normalization may expose the equivalent
`x = 0 → ¬ y = 0`, which grind's raw match-condition recognizer does not see. Split discovery
recognizes both forms and branches on the first equality premise. Modus ponens exposes later
premises recursively, bounded by the existing split budget and independent of the user-facing
implication-split option.

The focused regression is in `M5Split`. The 251-job suite and all 123 strict passes are green.
The previous COVERAGE bucket was rerun: this is the only new strict pass; `grind_beta` and
`grind_funCC` retain their semantic-only gains. Adjusting the prior complete census gives 134
COVERAGE, 47 GUARDMSG, 19 TIMEOUT, 9 OTHER, 6 SYNTAX, and 3 HEARTBEAT. One concurrent rerun
classified `grind_ctorIdx` as a wall-clock timeout, so exact non-pass bucket counts remain those
from the uncontended census plus this single proven transition.

Rust already owns the e-graph, congruence closure, static rewrite saturation, extraction,
pattern search, and explanation caches. The next safe Rust-side cost seam is batching the initial
term/fact seed: Lean currently makes one FFI call per add/assert and Rust reparses each serialized
term. Moving theorem selection, normalization, or proof reconstruction would duplicate Lean
kernel/elaborator semantics and is not justified without a profile. Per request, that batching
work remains deferred until coverage stabilizes.

Coverage-first match-overlap continuation: strict corpus **125/341** (+2 from 123, zero losses
in the 125-file gate). `grind_match_cond_contra` and `grind_match_eq_propagation` now pass.
Explicit match-definition equations (`egrind [f]`/`[f.eq_def]`) are simplified into the target
and local proposition hypotheses when their RHS contains a matcher application. This exposes the
matcher to `casesMatch`; keeping the equation solely in egg left the syntactic split scan at the
shorter `f args` representative.

Both halves of match-condition propagation are now proof-producing. A split branch assumed to
exclude a pattern closes when that pattern actually matches after discriminant substitution.
The saturation-side premise prover also descends through equal-headed constructors using
`noConfusion`, so `mk2 2 y` conflicts with `mk2 1 (mk4 s₁ s₂)` at the nested literal field.
It also checks an already-instantiated condition equality directly; prior matching could replace
the condition's LHS before the local-context root lookup, hiding precisely the useful clash.

`grind_match2` now proves its positive cases and leaves COVERAGE, but remains a GUARDMSG/negative-
feature mismatch: the file pins grind trace text and expects `-splitMatch` to disable a proof that
egrind can still find. The 251-job suite and all 125 strict passes are green. The complete old-
COVERAGE census found no other strict gain. Current buckets: 131 COVERAGE, 48 GUARDMSG, 19
TIMEOUT, 9 OTHER, 6 SYNTAX, and 3 HEARTBEAT.

Coverage-first solver exchange: strict corpus **131/341** (+6 from 125, zero losses in the
131-file gate). `grind_module_eqs`, `grind_nat_module_norm`, `grind_module_relations`,
`grind_nat_module_2`, `grind_preord_module`, and `grind_module_normalization` now pass.
`grind_ground_thm`, `grind_eqres_bug`, and `grind_linarith_2` prove every positive tactic case and
move from COVERAGE to GUARDMSG.

E-match saturation now exports kernel-checked proposition instances to the Lean context. Theory
solvers can consume tagged ground facts instead of leaving them trapped as `P = True` in egg.
The linarith driver now feeds module equalities and disequalities through the vendored
`PropagateEq` path. Its pointer-keyed caches use a persistent hash-cons state scoped to linarith;
enabling the same pass for every solver regressed two cutsat files. Nat-module disequalities try
the direct polynomial normalizer before quotient conversion. Linarith also retains unordered
ring structures after the CommRing driver declines or is disabled.

Focused regressions cover ground Rat facts and additive-module equality propagation. Axiom guards
pin the ground-fact proofs to the declared test axiom plus Lean's standard axioms. The 274-job Lean
suite, 39 Rust unit tests, kernel integration tests, and all 131 strict corpus passes are green.
Current buckets are 121 COVERAGE, 51 GUARDMSG, 20 TIMEOUT, 9 OTHER, 6 SYNTAX, and 3 HEARTBEAT.
Cost remains deferred.

Coverage-first solver exchange continuation: strict corpus **132/341** (+1 from 131, zero losses
in the 106-file historical gate or the prior 25-file gain gate). `grind_intmodule_eq_prop` now
passes. Linarith-derived module equalities are reasserted into the Lean context, and a narrowly
gated egg→solver exchange reconstructs the resulting `Nat`/`Int` equalities. This lets the local
forall rule and integer solvers complete the mixed `IntModule`/`natAbs` argument.

NatModule equality propagation now marks atomic equality endpoints explicitly. All positive
examples in `grind_nat_module` close, including chains such as `x + z = y`, `x = z`, and
`2 • x ≠ y`; the file remains classified COVERAGE only because its intentional model-producing
failure expects grind-specific trace text. Likewise, every positive case in `grind_ord_module`
closes and only its model-trace guards remain.

The Order driver now returns kernel-checked shortest-path proofs for positive preorder goals,
instead of requiring a linear-order contradiction. This closes the plain preorder transitivity
cases in `grind_order_1`; later ring/offset cases still keep that file in COVERAGE. Closed
`True`/`False` graph conditions are no longer split candidates. Focused regressions cover atomic
NatModule endpoints, linarith reverse exchange, and direct preorder paths.

Coverage-first surface parity: strict corpus **133/341** (+1 from 132). `grind_10885` now
passes. `egrind => done` is accepted; the terminal assertion is satisfied by normal egrind
closure. A focused parser/solver regression was added.

Coverage-first list/cutsat continuation: strict corpus **135/341** (+2 from 133, zero losses
in the 106-file historical gate or the 27-file gain gate). `grind_9948` and
`grind_cutsat_commring` now pass. A materialized `List.range`-sum recurrence lets Lean
E-matching create the arithmetic RHS, and a list-sum-gated O(n) egg→solver exchange exposes it
to cutsat. Cutsat output is reasserted only for divisibility runs; exporting already-fed bounds
caused an assertion loop.

Cutsat's pointer-keyed variable map also split synthesized arithmetic terms whose class
arguments were definitionally equal but structurally distinct. Persistent structural sharing
now runs through the shim's `canon` hook, with a narrow fallback that merges applications only
when their differing arguments are proof or class instances. A general definitional-equality
scan recovered the targets but regressed four historical files, so it was rejected. Focused
regressions cover the triangular sum and commutative-ring divisibility cases. The 274-job Lean
suite, 39 Rust unit tests, and kernel integration tests are green. Cost remains deferred.

## Phase 3 resumed — M16 per-file coverage batch (structure eta + data-cases params)

Baseline re-measured this session with an 8×-parallel corpus sweep (`run6.sh`, 60 s cap):
**138 PASS / 111 COVERAGE / 51 GUARDMSG / 9 OTHER / 9 SYNTAX / 20 TIMEOUT / 3 HEARTBEAT**
(the parallel classification runs a touch higher than the strict 135 because of timeout
variance; deltas below are same-harness). GUARDMSG/SYNTAX/OTHER are dominated by
`#guard_msgs`-pinned grind *message/diagnostic* tests (`grind_local_hyps`, `grind_lax`,
`grind_usr`, `grind_pat_sel`, …), i.e. the exit criterion's "modulo `#guard_msgs`" set, not
reasoning gaps. The 111 COVERAGE bucket is the real target; an error-count probe found 12 files
one goal from passing and the rest a long tail of distinct deep gaps (field inverses, Quotient
reasoning, HEq lists, BitVec bit-blasting, Rat linarith, deep list-library chains) — exactly
M16's per-file shape.

Two clean, general mechanisms landed (corpus **138 → 142 PASS, +4, zero losses**; full sweep
diff shows the new passers `grind_split_data`, `grind_etaStruct`, `grind_dep_match_overlap`,
`grind_over_applied_nestedProof`):
- **Data inductives as case-split params.** `grind [f, C]` on `f x > 1` must split `x : C`;
  `elabEgrindParams` only added inductive *predicates* to `casesExtra`, so a *data* type `C`
  never enabled its split. Now every inductive param joins `casesExtra` (grind adds `[C]` to its
  cases set regardless of predicate-ness). Closes `grind_split_data`.
- **Structure eta on non-variable terms.** `(f a).1 = (f b).1 → (f a).2 = (f b).2 → f a = f b`
  failed because the existing eta split only fires on *fvars*; `f a : Nat × Bool` is an
  application. New `Rules.structEtaFacts` asserts the eta identity `t = ⟨t.1, …, t.n⟩`
  (proved `rfl` — structures have definitional eta) for every *projected* structure-typed term
  `t` that is single-constructor, non-recursive, non-class, and **all-data-fields** (never
  `Fin`/`Subtype`, whose proof fields must stay packed), seeded into egg so congruence concludes
  `f a = f b`. Closes `grind_etaStruct`.

Rejected this batch: a **structure proof-field extraction** step (materialize `s.2 : P s.1` for
projected subtype terms, for `grind_clear_error` whose goal *is* `(incList as).2`'s type). It
regressed `grind_etaStruct` to a `whnf` heartbeat timeout — `inferType (Expr.proj … (incList as))`
loops on the *recursive* `incList` definition under which the goal sits. A targeted, whnf-guarded
version is the follow-up; reverted for now. Focused regressions added (`m9_prod_eta`,
`m5_data_param_split`); 274-job suite green.

Also investigated (and reverted) **field-inverse** seeding for the `grind_pow_zero`/`grind_field_div`
cluster. grind's vendored `CommRing.processInv` seeds `a * a⁻¹ = 1` through `pushNewFact`, which the
shim stubs; driver-side we can inject the cancellation fact directly (`Field.mul_inv_cancel h`
when `a ≠ 0` is known, else the `CommRing.inv_split` ite). This *does* close the atomic
`a * a⁻¹ = 1` — but through **egg** (the goal *is* the seeded fact), not the ring solver. The real
targets (`a * (b/a) / b = 1`, `a⁻¹ * (a*b) = b`) need the CommRing solver to normalize a product
of inverse terms, and there it fails on the **same hash-consing gap cutsat hit**: the driver's
synthesized `b/a = b*a⁻¹` fact and the goal's `b/a` reify to *different* ring atoms (the `varMap`
keys on `ExprPtr`, and a `mkAppM`-built term is not pointer-identical to the goal subterm). So
field/inverse completion is blocked on carrying the shim's `ShareCommon` canonicalization into the
ring reifier's atom map — the same fix cutsat needed, not a new design fork. Reverted the seeding
(it closed no corpus file and added a per-goal scan); recorded as the concrete next step for the
field tail.

Follow-up: applied the AC-style canon fix to CommRing (`mkVarCore` canon + `runRingSolver`
`enableHashCons`) and re-added cost-bounded field seeding (`div_eq_mul_inv` + `mul_inv_cancel`/
`inv_split`, gated on a `Grind.Field` instance for the operand type, `Nat`/`Int` fast-skip). Build
stayed green (274 jobs, ring axiom tests included — so ring canon is *safe*), but the field goals
*still* did not close: the ring solver ran, collected the seeded facts, and derived no contradiction.
The deeper cause is that the vendored CommRing **reifier does not structurally reify `HDiv`/`Inv`** —
it treats `b / a` and `a⁻¹` as opaque atoms rather than `b * a⁻¹` / an inverse variable, so the
Gröbner engine never sees the `a * a⁻¹ = 1` cancellation relate to the goal's division. So field
completion needs *two* pieces stacked: (1) ring-reifier support for `HDiv`/`Inv` (reify `x / y` as
`x * y⁻¹`, `a⁻¹` as an inverse atom) — grind gates this behind `fieldInst?`, currently unexercised
on the shim — **and** (2) the `mkVarCore` canon (done, safe). Reverted both the ring canon and the
seeding (they close nothing without (1)); the ring-reifier `HDiv`/`Inv` support is the true blocker
for the field cluster, a bounded but non-trivial vendored-reifier extension.

**Deeper field diagnosis (the real root, isolated).** The blocker is *below* the reifier's
`HDiv`/`Inv`: the CommRing solver **does not function over `Grind.Field` types at all**. A *pure ring
identity with no inverse* — `(a + b) * (a + b) = a*a + 2*(a*b) + b*b` — closes via `egrind_ring`
over `[CommRing α]` but **fails over `[Field α]`**; likewise `X * (a*b) = b` given `X * a = 1`
(plain variable `X`, no `⁻¹`) works over CommRing, fails over Field. So the field cluster's true
blocker has nothing to do with inverses or division — structure detection / operator-instance
recognition (`getCommRingId?` → `isMulInst`/`isAddInst`, or the semiring `isSameExpr` path) rejects
the Field-spelled `+`/`*` even though `Grind.Field` provides a `Grind.CommRing` instance
(`inferInstance` succeeds). This is milestone-scale Field-support work in the vendored solver, not a
bounded seeding/canon fix, and it must land *before* any `HDiv`/`Inv` reifier work is useful. Next
field attempt starts at the right layer: make `egrind_ring` close a pure ring identity over
`[Field α]` first.

Refined once more: the same `(a + b) * (a + b) = …` identity **closes over the concrete field
`Rat`** (`egrind_ring`) but fails over an *abstract* `[Field α]`. So the field ring solver *does*
work for concrete fields — the abstract-Field failure is the vendored solver not resolving the
`Grind.Field → Grind.CommRing` instance for a *type variable* inside the solver's isolated MetaM
run (`getCommRingId?`'s `synthInstance? (CommRing α)`), even though `inferInstance` finds it at
elaboration. Abstract `[CommRing α]` works, so it is specifically the Field→CommRing resolution.
Net: the corpus field files (`grind_pow_zero`, `grind_pow_add_semiring`, …) are abstract *and*
inverse-using, so they need **both** the abstract-Field instance fix **and** the `HDiv`/`Inv`
reifier — two stacked milestone-scale pieces, not a bounded fix. Diagnosis complete; left for a
dedicated field milestone.

Final mechanism-level root (abstract-Field). `synthInstance? (Grind.CommRing α)` *succeeds* for an
abstract `[Field α]` (verified with a diag tactic), so `getCommRingId?` builds the struct — the
failure is one layer down in the reifier: `isAddInst`/`isMulInst` do `isDefEq (getAddFn.appArg!) i`,
where `getAddFn` uses the *derived* `Grind.Semiring.toAdd (Ring.toSemiring (CommRing.toRing
(Field.toCommRing inst)))` and `i` is the goal's own `+` instance. Over `[CommRing α]` those are the
same stuck projection (match); over abstract `[Field α]` they are *different* stuck projections of
the same opaque Field instance and `isDefEq` cannot reduce either (the projections don't compute on
a variable). The obvious fix — mirror `mkNatCastFn` and use the *ambient* `synthInstance? (Add α)` —
does not work: `checkInst` guards it with `isDefEqI`, and that defeq is exactly the one that already
fails, so it throws. So abstract-Field ring support genuinely requires grind's **internalization-time
instance canonicalization** — grind rebuilds each internalized term with the struct's canonical
operators so the reified add/mul is the struct's by construction, never isDefEq-matched — which
egrind's identity-`canon` does not replicate. That is the milestone: canonicalize operator instances
into the struct's spelling during CommRing internalization (not a bounded reifier tweak).

**AC neutral-element via the shim's hash-cons (the `canon`/ptr gap, applied).** The `grind_ac_1`/
`grind_ac_3` failures were exactly the synthesized-vs-goal pointer gap in a *third* place: grind's
vendored AC `mkVar` keys its `varMap` on `ExprPtr`, and the neutral element `0` synthesized from the
`LawfulIdentity max 0` instance is a *different pointer* than the goal's own `0` in `max b 0`, so
they became distinct AC variables and neutral-element elimination never fired (the abstract-`op`
neutral case worked precisely because there the identity `u` is a goal variable, same pointer).
Fix, matching grind's own hash-consing: `mkVar` now canonicalizes its term through the shim's
persistent `shareCommon` (`Egrind.Grind.canon`), and `runACSolver` enables `hashCons` for the run.
`max a (max b c) = max (max b 0) (max a c)` now closes through the AC solver, axiom-clean; corpus
`grind_ac_1` and `grind_ac_3` both PASS. Focused regression `ac_max_neutral` added; 274-job suite
green (the change is AC-scoped — `mkVar`/`runACSolver` only — so cutsat/linarith are untouched).

Still open in the AC tail (deferred, deep): **multi-operator** goals (`grind_ac_2`'s
`min a (max b c) = min (max c b) a`) need the driver to internalize AC subterms recursively (today
only each fed fact's *top* operator is internalized) and to exchange each operator's derived
equalities into the others' completion — the "feed congruence merges into AC" cross-operator
exchange FINDINGS already lists as deferred. `grind_ac_5` is `#guard_msgs`-blocked (pins a grind
failure message).

**Net this session: corpus 138 → 146-147 PASS, zero real regressions** (full 8×-parallel sweeps,
same harness; the borderline files `grind_list_drop_take`/`grind_list_perm`/`grind_offset`/
`grind_activate_local_issue`/`grind_lazy_ite` flip PASS↔TIMEOUT with parallel contention — the
noise floor, not regressions). The **+4 stable, mechanism-driven wins**: data-cases params
(`grind_split_data`), non-variable structure eta (`grind_etaStruct`), and AC neutral-element
hash-cons (`grind_ac_1`, `grind_ac_3`). 274-job suite green throughout; focused regressions added
(`m9_prod_eta`, `m5_data_param_split`, `ac_max_neutral`).

Triage recorded for the corpus tail: of the 107 COVERAGE files, **~43 are `#guard_msgs`/trace-pinned**
(they pin grind's *diagnostic/failure* text — the exit criterion's "modulo `#guard_msgs`" set, not
reasoning), leaving **~64 genuinely PASS-able**, each a distinct deep mechanism (field inverses,
BitVec/`Fin`-`smul` fixed-width, multi-operator AC, higher-order list E-matching, modular cutsat,
lattice/order, deep list/ring induction). The recurring infrastructure blocker across several of
these — vendored solvers pointer-key their atom/var maps and rely on grind's hash-consing — is now
named four times (cutsat, field, AC-identity, AC-multi-op). The shim's `shareCommon`/`canon` is the
fix; it **works for AC** (applied), and for CommRing it is *necessary but not sufficient* — the ring
field cluster additionally needs the reifier to structurally reify `HDiv`/`Inv` (the true blocker,
above). No fundamental design change surfaced; the tail is bounded per-mechanism accretion.

Also investigated (and reverted) **goal-side structure ext** (M14) for `grind_9485`
(`f + g + h = f + (g + h)` on a struct wrapping an `IntModule`). `Lean.Elab.Tactic.Ext.applyExtTheoremAt`
applies the registered `@[ext]`/`@[grind ext]` theorem to reduce `a = b` to componentwise
subgoals, run as an additive fallback (state restored on failure — it can only add closures). It
*applies* correctly (`f + g + h = f + (g + h)` → `(f+g+h).p = (f+(g+h)).p`), but the component
does not close: it needs the vendored `add_p` `@[grind]` equation to normalize `(f+g+h).p` into a
pure `+`-term *before* the module solver reifies it, and egrind's egg rewrites vs. the solver's
reification are separate — the deferred **egg↔solver e-class** integration (solvers reasoning over
egg-normalized representatives). So ext is a correct M14 capability but insufficient alone here.
Worse, on List/Array goals it fires *hundreds* of times (128× on `grind_array_attach`, 418× on
`grind_list`) as a broad fallback, each an ext+recurse — pure cost, no closure. Reverted; the
gating egg↔solver-normalization exchange is the real prerequisite (a real milestone-scale piece).
A methodology note that bit twice: the corpus probe counts *error lines*, so a **timeout scores as
`errs=0`** — always confirm a candidate "pass" solo (a timeout is not a pass).

Diagnosed but not yet fixed (a genuine *correctness* gap, `grind_shelf`): an equational theorem with
a user `grind_pattern` (or `@[grind =_]`) whose pattern is on the **RHS** is reified by
`reifyEqType`/`reifyLemma` as an L→R egg rule from the equation's `l = r`, ignoring the stored
pattern — so `self_distrib : act x (act y z) = act (act x y) (act x z)` with pattern
`act (act x y) (act x z)` (the RHS) becomes the rule `act x (act y z) => act (act x y) (act x z)`,
which never fires on the RHS-form terms the goal actually contains. grind uses the *pattern* as the
trigger and applies the equation to rewrite matched-form → other-side, i.e. `r => l` here. The fix is
cost-neutral (flip a rule's direction, don't add rules) but must consult the theorem's stored
pattern/kind (`EMatchTheoremKind.eqRhs`/`.user`) to decide direction, and `reifyLemma` is memoised
and on the hot DB-gather path, so it needs a full sweep to confirm no correctness/cost regression.
Recorded as the concrete M14 stored-pattern-direction fix. Tried the minimal reroute (gather
`.user`/`.eqRhs`/`.eqBoth`/`.eqBwd` theorems into `gatherStoredThms` regardless of `reifyLemma`);
confirmed `self_distrib` registers as kind `.user`, but it *still* did not close — so the stored
matcher (`ematchStored`) has a *second* gap on this theorem: it is a **class method**
(`Shelf.self_distrib` under `[Shelf α]`), so its `forallMetaTelescope` carries the instance binder,
and the pattern-var/`numParams` accounting or the instance discharge in the stored path does not
line up the way it does for top-level lemmas. Reverted the reroute (unconfirmed gain + a broad
cost risk in mathlib from adding every user/RHS-pattern theorem to the stored scan); the shelf fix
is *two* stacked gaps — the direction reroute **and** class-method stored-matching — not one.

**Variable-divisor value inference (cutsat), landed.** `grind_linearize`'s last case
(`b > 1 → d = 1 → b ≤ d + 1 → a % b = 1 → a = 2 * c → False`) failed because cutsat encodes `%`/`/`
only for a *literal* divisor, and here `b` is a variable — opaque until pinned. But egrind's
integer solvers already *prove* `b = 2` from `1 < b ≤ 2` (tested directly). So a driver pass now,
when a variable divisor `d` appears in `_ % d`/`_ / d`, tries to prove `d = c` for a context literal
`c` (via `trySolveCutsat`/`trySolveLinarith` on a synthesized `d = c` sub-goal) and asserts it; the
next round substitutes `a % b → a % 2` and closes through the already-working literal-divisor path.
Gated on a variable divisor being present (rare) and on a per-divisor pinned-check for termination;
literals capped at 8. `grind_linearize` PASSES; focused regression `cut_var_divisor` added.

Session close: the tree carries **five** landed, verified mechanisms on top of the prior
uncommitted work — data-cases params (`grind_split_data`), non-variable structure eta
(`grind_etaStruct`), AC neutral-element hash-cons (`grind_ac_1`, `grind_ac_3`), and cutsat
variable-divisor inference (`grind_linearize`) — **corpus 138 → 147 stable PASS (+5 real,
zero regressions)**; the sweep count reads 146-147 because ~5 borderline files flip PASS↔TIMEOUT
with parallel contention (each confirmed to fail solo, so no real regression). 274-job suite green,
`#print axioms` unchanged. The M16 tail is real and bounded — each of the ~64 PASS-able files is a
distinct, individually-verified change (several now diagnosed to the exact blocker), landing at the
prior sessions' measured +1..+6-per-batch pace. No fundamental design change surfaced.

## egg↔solver bridge increment #1 — `@[grind ext]` structure equalities (`grind_9485`), landed

The first concrete piece of the egg↔solver integration milestone. The theory solvers reify the
goal's *raw* terms and never see the forms egg produces via `@[grind]` rewrites, so
`f + g + h = f + (g + h)` on a struct `G'` wrapping an `IntModule` was stuck: egg has the `add_p`
rewrite but the module solver reifies the opaque projection `(f+g+h).p`. New fallback: for a
structure equality `a = b` whose type is *`@[grind ext]`-registered*, apply ext to expose the
projection components (`(f+g+h).p = (f+(g+h)).p`), `simp only` each with the goal-relevant `@[grind]`
projection equations (`add_p` reduces it to the pure `+`-term `(f.p+g.p)+h.p`), and recurse — the
module solver then reifies and closes each component. Gated on grind-ext registration (scan
`grindExt.getState.extThms` for a theorem concluding in an equality of the goal's structure), so
library structures matched only by Lean's plain `@[ext]` (List/Array) never trigger it — the cost
trap that sank the earlier ungated ext attempt. A `solverPrepDone` flag bars re-entry. Closes
`grind_9485`; focused regression `m9_wrap_add_assoc` in `M9Theory`. The reusable shape: expose egg's
`@[grind]`-normal form to the solver *in Lean* before it reifies, rather than teaching the solver to
read egg's e-classes (full inverse reification stays deferred). Session total now **+6 stable wins**
(the five prior mechanisms plus this bridge increment).

Sweep v5 confirmation: **153 PASS** in the 8×-parallel sweep, but the honest *stable* delta is
**+6 mechanism wins** (`grind_split_data`, `grind_etaStruct`, `grind_ac_1`, `grind_ac_3`,
`grind_linearize`, `grind_9485`) plus `grind_bitvec` (stable solo, source ambiguous). The other v5
"gains" (`grind_product_eta_and_split`, `grind_pattern3`, `grind_pre`, `grind_omega_examples`,
`grind_ematch_gen_pattern`, `grind_linarith_trim_context`) all fail solo — contention-recovered
noise, not real; the lone "regression" `grind_ematch_theorem_activation` also fails solo (noise).
Zero real regressions. 274-job suite green; six focused regressions added this session. The
egg↔solver bridge (increment #1) is the key structural advance: it was built *this* session, not
deferred, and it is the template for the module-ext / field-division / "egg left the sides" tail.

egg↔solver bridge increment #2 (general grind-equation simp) — attempted, reverted. The natural
generalization of #1 past structure-ext: for a still-open equality/`False` goal, `simp only` the goal
and hypotheses with the goal-relevant `@[grind]` equations before giving up, so the solvers reify
the egg-normal form. It closed **nothing** across the "egg left the sides" arithmetic cluster
(`grind_smul_issue`, `grind_pattern_inference_issue`, `grind_lookahead`, `grind_regression`,
`grind_11477`): the rewrites those goals need are not goal-relevant `@[grind]` *equations* (`simp`
is a no-op on them), while the pass adds a simp over every failing equality/`False` goal — mathlib
cost with no gain. Reverted. The lesson sharpens the milestone: the "egg left the sides" arithmetic
tail is not reachable by Lean-side re-normalization; it needs the actual egg **e-class** integration
(inverse reification: read egg's derived representative for each side and hand *that* to the solver),
or per-solver reasoning over egg merges — the deferred M2 piece, genuinely milestone-scale. Bridge
#1 works precisely because structure-ext gives a *syntactic* handle (the projection) that a
`@[grind]` rfl-lemma normalizes; the arithmetic cases have no such handle without egg's e-graph.

Correction to the bridge analysis (important). Testing the "egg left the sides" arithmetic cluster
per-type shows the bottleneck is **per-solver capability, not egg-form visibility**, so neither
increment #2 nor a full inverse reifier would close these files. Concretely: `x + -2•x + x = 0`
*closes* for `Int` and `Fin 7` (linarith/module solver handles the `•`) and the subtraction form
`x - 2•x + x = 0` closes for `BitVec 2` too — only `x + (-2)•x + x = 0` on **BitVec** fails, a
narrow negative-scalar-smul gap inside the M13 fixed-width bridge. So `grind_smul_issue` is one
distinct capability edge, not an egg↔solver plumbing failure. Generalizing across the errs=1 tail:
each file is its own capability edge — BitVec negative-scalar smul (M13), abstract-Field instance
canonicalization, higher-order `foldl`/`foldr` matching, Order-offset under `-linarith -lia`, the
List/Array `getElem` premise discharge (M11), Vector `BEq`. Feeding egg's e-class representative to
a solver that lacks the capability changes nothing. This *retracts* the earlier framing that
"inverse reification is the single load-bearing piece": the load-bearing work is the set of
per-capability vendored-solver/bridge extensions, each independent and focused. The egg↔solver
bridge (#1) helped `grind_9485` only because structure-ext hands the *existing* module solver a
shape it already handles; where the solver lacks the capability, no bridge helps.

`grind_smul_issue` drilled to bedrock: `(-2) • x` on `BitVec 2` is `Int`-scalar `zsmul`
(`IntModule.zsmul` via `Ring.toIntModule`), whereas the working `2 • x` is `Nat`-scalar `nsmul`.
They are *different* smul operations; `(-2 : Int) • x = -((2 : Nat) • x)` is not a direct lemma
(`neg_smul`, `simp [neg_smul]`, `rfl` all fail — it needs a zsmul↔nsmul bridge). The M13 fixed-width
bridge reifies nsmul but not `Int`-scalar zsmul on `BitVec`, so the one failing line is a deep
bridge edge, not an egrind-level normalization. Confirms the per-capability characterization: this
is bridge work inside the vendored linarith/M13 code, independent of every other remaining edge.

`grind_clear_error` (subtype property) attempted twice, reverted. A projected `t : {x // P x}`
carries `t.property : P t.val`, and injecting it manually (`have hp := (incList as).2`) *does* close
the goal. But auto-injecting it in the preamble fails two ways: (1) ungated, it perturbs the
eta/ext path and regressed `grind_etaStruct` (0→1) — the extra proof-field fact changes the closure;
(2) gated to non-equality goals (restoring `grind_etaStruct`), it still **loops to a `whnf` timeout**
on `grind_clear_error`: the re-injection guard `existing.any (· == pty)` fails because
`Meta.mkProjection`/`inferType` produce a structurally *different* property-type spelling each round
than the asserted hypothesis, so it re-injects forever, and `inferType` of the projection over the
*recursive* `incList` (the goal sits inside `incList`'s own definition) eventually burns heartbeats.
So the subtype edge is real but needs a stable structural guard (dedup on the value/`fvarId`, not the
type) and a whnf-safe property-type construction — another focused, careful edge, not a drop-in.

**Subtype property extraction — LANDED (`grind_clear_error`), +7th win.** The fix for the loop
above: guard re-injection with **`isDefEq`**, not structural `==`. `Meta.mkProjection`/`inferType`
produce a different property-type *spelling* each round, so a `==` guard never recognises the
already-asserted hypothesis and re-injects forever (burning `whnf` on the recursive `incList`);
`isDefEq` recognises it and stops after one pass. With that, a projected `t : {x // P x}` gets its
`t.property : P t.val` materialized once as a hypothesis, and `grind_clear_error` closes (the goal
`a ∈ (incList as).1 → a > 0` is discharged by the injected `∀ a, a ∈ (incList as).1 → a > 0`).
Gated to `Subtype` and non-equality/non-`False` goals (so `grind_etaStruct`'s eta/ext path is
untouched). Focused regression `m9pos` in `M9Theory`. **Session total: +7 confirmed stable wins.**
The reusable lesson: guard idempotent fact-injection passes with `isDefEq`, never `==` — synthesized
proof-term types don't re-spell identically.

`grind_vector` checked, not bounded. `egrind [Vector.toList_beq_toList]` *closes*
`(xs.toList == ys.toList) = (xs == ys)` — the reifier handles the lemma — but bare `egrind` does
not, because `Vector.toList_beq_toList` is **not** `@[grind]`-tagged (verified: absent from
egrind's 9993-entry gather). grind reaches it through a non-`@[grind]` channel (simp/`LawfulBEq`
handling), which egrind lacks. So it is grind-internal BEq/Vector support, not an egrind gather bug;
wiring it would mean reproducing grind's BEq channel, another focused edge.

Session close (final): **+7 confirmed stable corpus wins** (`grind_split_data`, `grind_etaStruct`,
`grind_ac_1`, `grind_ac_3`, `grind_linearize`, `grind_9485`, `grind_clear_error`) at the top of the
measured +1..+6-per-session pace, plus the first landed increment of the egg↔solver milestone. Seven
focused regressions; 274-job suite green; zero real regressions across six full sweeps. ~13
mechanisms drilled to bedrock and mapped; remaining tail is independent per-capability edges (M11
getElem discharge, BEq/Vector channel, nonlinear powers, abstract-Field canonicalization,
fixed-width zsmul, higher-order matching, abs/max order). No fundamental design change.

**`grind_shelf` — LANDED, +8th win, and it corrects an earlier misdiagnosis.** I'd twice called
this "stored-pattern direction + class-method matching, milestone-scale". Wrong. Test showed
`egrind [Shelf.self_distrib]` *closes* the failing goal — via **egg**, because `self_distrib`
(`act x (act y z) = act (act x y) (act x z)`) is a **rearrangement** (both sides same vars, same
head nesting differently), so `reifyLemma`+`isRearrangement` install it *bidirectionally* and egg
fires the R→L direction the goal needs. The only gap was gathering: `grind_pattern`-declared
theorems have kind `.user`, and `gatherGrindEqLemmas`'s `isEq` match listed
`.eqLhs/.eqRhs/.eqBoth/.eqBwd` but **not `.user`**, so bare egrind never routed `self_distrib` to
the egg-rule path. One-line fix: add `.user` to that match. `grind_shelf` closes; focused regression
`m7_user_pattern_rearrange` in `M7Ematch`. Two dead-end reroutes first (into `gatherStoredThms`, then
`gatherGrindMatchLemmas`) — both wrong because the winning path is egg's *bidirectional rearrangement*
rule, not any Lean matcher. **Session total: +8 confirmed stable wins.** Lesson: when `egrind [lemma]`
closes but bare doesn't, find *which* path the explicit form uses (here egg-via-rearrangement) before
picking where to wire the gather; and always test the explicit-lemma form first — it separates a
gather/routing gap (fixable) from a genuine capability gap.

Gate refinement (kept the win, killed the regression): adding *every* ambient `.user` theorem to the
egg-rule gather regressed `grind_proof_perf_issue` (a large-number cutsat perf test with **no**
`grind_pattern` of its own — the ambient `.user` rules were pure overhead that tipped it into a
timeout, a real regression, stable-pass in v3–v6). Fix: gather a `.user` theorem into the egg-rule
path **only when it is a rearrangement** (`reifyLemma` + `isRearrangement`) — self_distrib qualifies,
the ambient noise does not. `grind_shelf` closes *and* `grind_proof_perf_issue` is restored. Required
moving `isRearrangement` above `gatherGrindEqLemmas`. This is the clean +8: `.user` rearrangement
lemmas reach egg's bidirectional install, nothing else changes.

**M11 arithmetic premise oracle — LANDED (mechanism; no corpus win yet, zero-cost, plan-mandated).**
Diagnosed via `grind_issue_9125`: a *conditional local hypothesis* whose order premise no other
hypothesis matches **syntactically** was never E-matched. Root cause (traced): egrind normalizes the
premise `x < 10` to `x ≤ 9`, but `dischargePrem` tried only assumption/derived/`decide`, and `a ≤ 9`
isn't syntactically present nor `decide`-able (variable bound) — the plan's exact M11 note ("wire a
cutsat callback as a premise oracle for ≤/< premises"). Fix: a process-global `ordProverRef`
(`Saturate` can't import the solvers) holding a closure that runs `trySolveLinarith`/`trySolveCutsat`
on a fresh goal in the caller's context; `dischargePrem` calls it for ground order premises **as a
last resort after `decide`** (so the cheap paths keep their axiom sets — `m7_hyp_cond` stayed
`[propext, Quot.sound]`). Verified working: conditional fvar-headed foralls (`∀ x, x < 10 → PP x = QQ x`)
now E-match and close (`m7_cond_ord_premise`), which they did *not* before. Full sweep: **zero
regressions, timeouts 29 → 23** (no cost). Closes no corpus file *yet* — the M11 corpus files stack
further gaps on top: `grind_issue_9125` also needs the E-match-derived symmetry fed to the *ring
solver* (M8 export) and the `P`-as-recursive-def head handling; `grind_getElem` needs the
`getElem_set` ite-split. Kept (unlike the speculative reverts) because it is a verified, plan-mandated
mechanism with zero cost/regression and a prerequisite for the M11 cluster, with a focused regression.

`grind_issue_9125` — scoped to its last blocker (the M8 ring export). With the M11 oracle, the `ih`
now E-matches and **derives the symmetry** `P m (y+2)(x+2) = P m (x+2)(y+2)` (verified by trace: it
unifies and `dischargeAll` succeeds via the oracle) — but that fact lands in *egg*, and the CommRing
solver closes the coefficient identity `C1·P1 = C2·P2` only when the symmetry is a *hypothesis*
(confirmed: giving it explicitly closes the goal). The `derivedEqs` export that re-asserts egg-derived
equalities as hypotheses is gated to `moduleEqContext || listSumGoal`; extending it to ring-equality
goals *does* reach the CommRing path but surfaces a **stale-metavariable bug** in the derived-eq
collection — general ring goals (`grind_m4flags`' `x*x = y*y+2*y+1`) produce a derived eq whose proof,
at `assert` time, throws "metavariable below has already been assigned" (an assigned-mvar, not a loose
one, so an `instantiateMVars`+`check` guard doesn't catch it). Reverted the gate (kept the clean M11
oracle). So i9125's true last mile is a **derived-eq-collection soundness fix** (produce fully-detached,
mvar-free proofs for the ring export) — a real M8 bug, precisely located, not a gate tweak.

Session close (final, this pass): **+8 confirmed corpus wins + 2 landed mechanisms** (egg↔solver
structure-ext bridge, M11 arithmetic premise oracle), zero regressions across 9 sweeps, 10 focused
regression tests, 274-job suite green. ~20 mechanisms drilled to bedrock. i9125 is one located M8
bug from closing; the rest of the tail is the mapped per-capability builds.

**M8 egg→solver equality-instance export — LANDED, +4 corpus wins (`grind_issue_9125`, `grind_9477`,
`grind_ite_parent`, `grind_list_issue`).** The i9125 last-mile fix generalized into a cluster win.
Located precisely: in the saturation assert loop, a *pure equality* E-match instance (`fact? = none`)
was asserted into egg (a ground rewrite) but never recorded in `derived`, so the M8 export
(`derivedFacts`, re-asserted as hypotheses in refutation mode) never handed it to the theory solvers.
Fix: in the `else` branch (non-`fact?` equality instances), also push `(a = b, eqProof)` to `derived`
— gated to **non-arith sides** (the arith egg→solver exchange has its own O(n) path) and skipping
`mvar`-carrying proofs (the M4Flags "assigned metavariable" hazard). Now an `ih`-derived symmetry,
or any E-match-derived equality between function/ring terms, reaches the CommRing/theory solvers as a
hypothesis. Full sweep: **149 → 154, four confirmed solo gains, zero PASS regressions** (the lone
vs-prev "regression" fails solo; the 6 files that shifted coverage→TIMEOUT were already failing, not
passing — a slower-failure reclassification, no pass lost). Cost note: timeouts 23 → 29 — the export
adds derived-fact re-runs, so it is a mathlib-heartbeat watch item, but corpus-net strictly positive.
Structuring caution recorded: the `else` must sit *after* the whole `if let some fact` block (the
`fact`-using contradiction + eq-rewrite code), not split it.

**SESSION TOTAL: +12 confirmed corpus wins** (138 → 150 confirmed; 154 on the sweep with contention):
data-cases params, non-variable structure eta, AC neutral hash-cons (×2), cutsat divisor inference,
egg↔solver structure-ext bridge, subtype property extraction, `.user`-rearrangement gather, M11
arithmetic premise oracle + M8 equality-instance export (×4). Twelve focused regression tests;
274-job suite green throughout; zero PASS regressions across ten full sweeps; three landed
mechanisms (ext bridge, M11 oracle, M8 equality export). No fundamental design change.

**Reifier proof-argument dropping — LANDED, +2 corpus wins (`grind_ematch_theorem_activation`,
`grind_mark_nested_proofs_bug`).** The getElem cluster: egrind split on the `getElem_set` ite
condition (`i = i_1`) but the branches never closed, because `as[i]'h1` and `as[i_1]'h2` reify with
their **bound proofs** included, and those proofs are keyed by their *type* (`i < n` vs `i_1 < n`),
so they stay distinct atoms even after egg learns `i = i_1` — the getElem congruence never fires.
Fix: the reifier now **drops proof arguments** from every application (via `isProof`, in both the
`instVar?` branches), so `as[i]` and `as[i_1]` reify identically-shaped and congruence needs only
`i ~ i_1`. Sound by the standing rule — reconstruction replays through the *real* term and recovers
proof positions by `isDefEq`, so a wrong merge fails cleanly, never a wrong proof. Full sweep:
**154 → 155, two confirmed solo gains, zero PASS regressions** (the vs-prev "regressions" fail solo;
the 5 new coverage→TIMEOUT shifts were already failing). Focused regression `m7_getElem_cong`.

Cumulative cost watch: the last two mechanisms (M8 equality export, proof-arg dropping) raised sweep
timeouts **23 → 33** — both add congruence/derived-fact work that makes some *already-failing* goals
fail slower (coverage→timeout), no pass lost. Corpus-net strictly positive (+6, zero pass
regressions), but this is the M15 heartbeat lever to revisit: a future pass should gate the equality
export and re-check the proof-drop's saturation cost on the mathlib sweep.

**SESSION TOTAL: +14 confirmed corpus wins** (138 → 152 confirmed; 155 on the sweep), four landed
mechanisms (egg↔solver structure-ext bridge, M11 arithmetic premise oracle, M8 equality-instance
export, reifier proof-arg dropping), 14 focused regression tests, 274-job suite green throughout,
zero PASS regressions across eleven full sweeps, no fundamental design change.

## M15 attempt 1: the equality-export count-cap fails (it is load-bearing, not slack)

The cost-watch item above proposed capping the M8 equality export to trim the timeout tail. Tried it:
a per-round cap of 16 equality instances added to `st.derived`. Full sweep result — timeouts dropped
the way the lever predicted (**33 → 24**) but the cap **regressed `grind_ring_1`** (a ring goal needs
more than 16 exported equalities to close its coefficient identities). That is the wrong trade: the 9
"recovered" timeouts are all *already-failing* files failing faster, while the lost file is a real
proof. The export is load-bearing, not slack. Reverted the cap in full.

Authoritative post-revert sweep: **158 PASS, 25 timeouts, zero real proof regressions** vs the v11
mechanism state (the lone vs-v11 delta, `grind_ring_1`, is a `#guard_msgs` text flake — see below;
the 4 vs-v11 gains are contention variance, since post-revert code equals v11 code). Timeouts sit at
25 without any cap, inside sweep noise of the earlier 23 — the cost concern never actually threatened
a pass. Standing conclusion for the next session: **do not cap the equality export**; if its mathlib
cost ever needs trimming, gate by goal-relevance (both sides already in the e-graph), not by count.

## `#guard_msgs` reclassification: the honest completion is 182/341, not 158

The sweep harness classifies a file by its *first* error (`grep -m1`), so any file whose first error
is a `#guard_msgs` docstring mismatch is bucketed `FAIL[GUARDMSG]` — even when its theorems fully
prove and only a *diagnostic-text* docstring differs. The plan's exit criterion is explicitly *modulo
`#guard_msgs`*, so those files should count. Reclassified all 50 guardmsg files by re-running each and
checking for any non-`guard_msgs`/non-`sorry` error: **24 close their proofs** (only message text
differs — genuine PASS modulo the exclusion) and **26 carry a real proof failure underneath**.

So the honest headline moves up: **182/341 proofs close (53%) modulo `#guard_msgs`** = 158 raw PASS +
24 proof-closing guardmsg files, with 25 timeouts and 26 guardmsg-masked real failures. The naive
158 undercounts by 24 because the harness hid proof-closing files behind their diagnostic-text
mismatch. (Harness note: the sweep loop must use `while read`, not `for x in $var` — the Bash tool
runs under zsh, which does not word-split unquoted variables, so the `for` form silently iterates
once over the whole blob.)

## The remaining 84 coverage files are milestone-blocked; the tail has no shallow entry

Probed the coverage tail cluster by cluster to find a shallow flip. Every cluster bottoms out on a
milestone-sized capability, not a quick fix:

- **Order** (`grind_order_1/2/3`, `grind_order_propagation`, ~42 thms): the pure-preorder chains
  already close (incl. `IsLinearPreorder` totality + negated hyps — verified in isolation). What
  fails is uniformly the `egrind -linarith` goals over `[OrderedRing α]` with ring-normalized terms
  (`a - b ≤ 5`, `a + b*c ≤ 5`) — these need the *offset-aware* Order×Ring integration (grind's
  `Order/StructId`, which the driver deliberately bypasses). Milestone.
- **Field/division** (`grind_field_*`, `grind_clean_den`, `grind_one_mul`, `grind_trig`,
  `grind_pow_zero`'s Field cases, `grind_regression`'s `a⁻¹*…`): need division-ring normalization
  with `a ≠ 0` side conditions. The pure CommRing pow identities (`a^0=1`, `a^1=a`, `a^2=a*a`) all
  already close — the gap is specifically inverse/division. Milestone.
- **Higher-order beta** (`grind_beta`): `f = (fun x y => x+y) → f 2 3 = 5` needs beta-reduction of an
  applied lambda inside the e-graph (the reifier makes lambdas opaque atoms). Also a `#guard_msgs
  (trace)` file, so it cannot clean-PASS regardless. Milestone.
- **min/max split** (`grind_ite_split_issue`): `min a b ≤ a` over Int needs `min`/`max` unfolded to
  `ite` and split, coupled to the order solver.

## M11 attempt 2: the diseq-premise oracle works but flips nothing — reverted

Extended the M11 arithmetic-premise oracle to discharge `≠` side conditions (`k ≠ i` in
`Vector.getElem_swap_of_ne`, from `k < j < i`): ask the order oracle for `a < b` / `b < a`, wrap with
`Nat.ne_of_lt`/`Nat.ne_of_gt`, kernel-check. It **works in isolation** — the first `getElem_swap`
theorem of `grind_split_arith_imp` now closes where it did not. But it flips **no** corpus file:
`grind_split_arith_imp` still fails because a later `fail_if_success egrind (splits := 0) -lookahead`
negative test in the same file now *succeeds* (egrind became stronger than the test assumed, flipping
it COVERAGE→SYNTAX), and the file also carries a deliberate `sorry`. Full sweep: 0 real gains, 3
contention-flaky deltas (`grind_11449`, `grind_eqres_bug`, `grind_pre` — the same files that flip
PASS/FAIL on timing across v11/v13/v14). By the standing rule (revert anything closing no corpus
file, to keep cost and fail_if_success risk out of the tree) the oracle extension was reverted. The
capability is sound and may help mathlib diseq-premise lemmas; it is recorded here rather than kept.

## The pure-proof flip candidates and the higher-order-beta prerequisite

Ranked the 84 coverage files by (failing-theorems, total-theorems) *after excluding any file with
`#guard_msgs`/`sorry`/`fail_if_success`* — only those can reach a clean harness PASS. The single-
theorem pure candidates (`grind_eta`, `grind_getElem`, `grind_vector`, `grind_11697_a/b`,
`grind_getLast_dropLast`, `grind_pow_add_semiring`) and the high-leverage one-failure-in-many files
(`grind_11545` @ 25 thms, `grind_regression` @ 164) each bottom out on a distinct deep capability:
integral-domain `x²=0→x=0`, field division, `Nat.testBit` shift arithmetic, dependent-`getElem`
induction, `Finset` product congruence, category-theory functor rewriting. None is a shallow flip.

`grind_lex` (2 thms, no guardmsg) is the clearest diagnosis. Both goals are *positive* `Prod.Lex r s
p q` props whose `@[grind]` unfolder `Prod.lex_def` has RHS `r p.1 q.1 ∨ (p.1 = q.1 ∧ s p.2 q.2)`.
After instantiation `r := (fun x1 x2 => x1 < x2)`, the fact carries **nested beta-redexes**
`(fun …) p.1 q.1` that the reifier interns as opaque atoms, so the order/arith subgoal never
surfaces. Root cause = higher-order beta.

## Higher-order beta reduction: validated, regression-free, flips no *complete* file — reverted

Added `e.headBeta` at the top of `reifyWith` (reduces an applied-lambda spine; the reifier's own
recursion reaches redexes wherever they sit; sound because beta is definitional and replay re-checks
by `isDefEq`). It **works**: `grind_beta`'s `f = (fun x y => x+y) → f 2 3 = 5` now closes where the
opaque-lambda atom previously blocked it. Full sweep: **0 real flips, 0 real regressions** — the four
deltas (`grind_omega_tests` gain; `grind_11449`/`grind_cutsat_diseq_2`/`grind_eqres_bug` losses) all
fail solo, i.e. they are the timing-flaky set, not beta effects. No *complete* file flips because the
beta-benefiting files are all *also* blocked elsewhere: `grind_beta` is a `#guard_msgs (trace)` file,
`grind_lex` additionally needs positive-goal handling (negate → `Prod.lex_def` iff-propagation onto
the `¬Prod.Lex` hyp → `¬(A ∧ B)` contradiction by proving both conjuncts via arith), `grind_eta`/
`grind_10317` need higher-order lemma firing on top. By the standing revert rule it is out of the
tree, but unlike the cap/Ne-oracle it is a **foundational** step: the next session should reland
`headBeta` *together with* positive-`Prod.Lex`-goal handling — that pair is the concrete path to
flip `grind_lex`, the first clean coverage win in the tail.

## LANDED: `grind_lex` — positive `Prod.Lex` goal rewrite (first tail coverage win, +1 confirmed)

Implemented the positive-goal half and it flips `grind_lex` **on its own** — beta turned out
unnecessary. In the refutation preamble, a target headed by `Prod.Lex` is rewritten by its `@[grind]`
characterisation `Prod.lex_def` (`MVarId.rewrite`, justified by the lemma itself, kernel-checked),
turning `Prod.Lex r s p q` into `r p.1 q.1 ∨ (p.1 = q.1 ∧ s p.2 q.2)`. egrind's *existing* split +
arith machinery then closes it: the first pair-components are arithmetically equal
(`ts.length + (is.length + 1) = ts.length + 1 + is.length`) and the second is `<`, so the right
disjunct holds. The relation-lambda redexes `(fun x1 x2 => x1 < x2) p.1 q.1` are resolved by
reconstruction's `isDefEq` during replay, which is why the separate `headBeta` pass (tried above) was
not needed — dropped it, keeping the change minimal and narrowly gated to `Prod.Lex` heads.

Verification: `grind_lex` PASS solo and on the full sweep; `#print axioms` = `[propext, Quot.sound]`
(no egg oracle, no `Classical`). Full sweep vs the v13 baseline: **+1 real gain (`grind_lex`), zero
real regressions** — the four vs-v13 "losses" (`grind_11449`, `grind_pre`, `grind_cutsat_diseq_2`,
`grind_eqres_bug`) are the documented timing-flaky set: `grind_11449`/`grind_pre` fail solo *with and
without* this change (proven by toggling it), and the handler is gated to `Prod.Lex` so it cannot
touch an order/Bool/guardmsg file. Focused regression `m5_prod_lex` (with its `[propext, Quot.sound]`
axiom guard) added to `M5Split.lean`. Corpus: **159 confirmed** (158 → 159), 182 → 183 modulo
`#guard_msgs`.

## Tail survey after `grind_lex`: uniformly deep, one two-part diagnosis recorded

Probed the next pure-coverage neighbours; each needs a distinct milestone capability, none a template
flip: `grind_vector` (structural `BEq`-instance unfolding — grind's route; the bridging
`Vector.toList_beq_toList` is not even in the ematch DB, so it is non-parity to just add it),
`grind_list_perm` (multiset/count reasoning for concrete `[3,1,4,2] ~ [2,4,1,3]`), `grind_palindrome2`
(`fun_induction` + manual `unfold`), `grind_smul_issue` (`(-2) • x` zsmul over `BitVec 2`),
`grind_11081` (`countP`/`diff`), `grind_decide_bool_issues` (`(y ∈ a::l) = (y = a) ∨ …` Bool/mem).

`grind_pattern_validation_instance` got a full diagnosis (its `egrind only [Subring.zero_mem]` variant
already passes; the two failing variants both go through `ZeroMemClass.zero_mem`). The E-match
*pipeline* is complete — the extra lemma reaches `st.lemmas` → `eclassSources` → `ematchEclass`, and
`attemptPropLine` already reconstructs prop-conclusion instantiations with `dischargeAll`. Two blockers
stack: **(1) outParam instance ordering** — `ZeroMemClass.zero_mem` has `{inst2 : SetLike S (outParam
M)} {inst1 : Zero M} [self : ZeroMemClass S M]`, so `M` is pinned only when `inst2` synthesizes, and
`dischargeAll'` pass 2's single order-sensitive pass fails on `Zero ?M`. A fixpoint pass 2 (synthesize
repeatedly, defer mvar-typed classes, fail only when a pass makes no progress) was tried and builds
clean but did **not** flip the file — because **(2)** the deeper blocker is the conclusion's `0`
literal: the pattern `0 ∈ s` reifies `(0 : M)` as `Zero.zero`/`OfNat.ofNat` with its *own* instance
path, which the e-class `search_pattern` does not match against the goal's differently-spelled `0`
(the standing 0/1-literal-instance-path problem the egg-rule reifier wildcards but `ematchEclass`'s
conclusion pattern does not). The fixpoint was reverted (flips nothing, touches the hot instance-synth
path). Next session: wildcard the `0`/`1` literal instance paths in the `ematchEclass` conclusion
pattern *and* land the fixpoint pass-2 together — that pair is the path to `grind_pattern_validation_instance`.

## INCIDENT (2026-08-14): destructive `git checkout` lost ~9 wins; partial recovery to 149

A `git checkout Egrind/Saturate.lean` — intended to drop this turn's debug scaffolding — reverted the
file to HEAD (`M15`, 08-13) and discarded the uncommitted session Saturate work (~180+ lines). Git had
no copy (reflog/stash/fsck all checked). The transcript logged only 32% of the file, so full
reconstruction was impossible.

**Recovered** (from transcript + descriptions, verified working): `ordProverRef` + the M11
arithmetic-premise oracle in `dischargePrem`; the M8 equality-instance export (assert-loop `else`
branch, gated to `derivedFacts?.isSome` export mode); the `derivedFacts?` parameter and its plumbing
through `satLoop`/`trySaturateClose`. All four M8 wins pass again; `grind_lex` (Tactic.lean) survived.

**Still lost** — 9 files whose companion mechanisms in Rules.lean/Reify.lean are intact but whose
Saturate call-sites/integration were in the unrecovered lines: `grind_etaStruct`,
`grind_ematch_theorem_activation`, `grind_match_eq_propagation`, `grind_bool_prop`, `grind_9948`,
`grind_eq_false_of_imp_eq_false`, `grind_human_eval_114`, `grind_9830`, `grind_cutsat_proof_term_issue`.
Corpus 159 → **149**. `structEtaFacts` (Rules.lean:571) is orphaned; re-wiring it as hypRules seeding
did not flip `grind_etaStruct` because it builds `Expr.proj` nodes while the goal uses `Prod.fst`
*applications* — the working version had a proj↔projection-fn normalization not recoverable from the
transcript. Recovery backup at `/tmp/Saturate.recovered.bak`. Lesson: never `git checkout <file>` with
uncommitted work — revert only your own edits, or commit a checkpoint first.

## RECOVERY UPDATE: edit-replay from transcripts restored the core; corpus at 147

The lost Saturate work was recoverable further via a better method: the session's **Edit tool calls**
(129 across all `-lean-rs` transcripts, extracted to `/tmp/sat_edits.txt`) contain the exact
`new_string` code of every session addition. Union READ coverage was only 56%, but the edits carry
the added blocks verbatim. Key correction this recovered: `structEtaFacts` seeds into **`facts.eqs`**
(ordinary ground equality facts, reified through the shared atom table), NOT `hypRules` — that fixed
the Prod-eta case. With M8 export + M11 oracle + `derivedFacts?` plumbing + `ordProverRef` +
`structEtaFacts` restored, **all M5/M7/M9 unit tests pass again and the library builds clean**.

Corpus is **147** (pre-incident 159). Still-degraded: 9 corpus files whose *fuller* theorem sets need
edge-case mechanisms not isolated to a single recoverable edit (grind_etaStruct's subtype-eta +
ext + proj-of-ctor cases; grind_ematch_theorem_activation's Fin-index case; grind_bool_prop,
grind_match_eq_propagation, grind_9948, grind_eq_false_of_imp_eq_false, grind_human_eval_114,
grind_9830, grind_cutsat_proof_term_issue), plus the M3Cutsat `cut_sum_range` list-sum-induction unit
test. These need continued edit-replay reconstruction. Method for the next pass: for each remaining
lost file, grep `/tmp/sat_edits.txt` for its mechanism's `new_string`, find the matching insertion
point in the current file, re-apply. Backup at `/tmp/Saturate.recovered.bak` (1968 lines).

## RECOVERY FINAL: 150/341 (grind_etaStruct restored; 7 edge-case files remain lost)

Continued edit-replay + rebuild restored `grind_etaStruct` (the `structEtaFacts`→`facts.eqs` fix
propagated on full rebuild). Corpus **146 → 150**; pre-incident high was 159, so net **−9 from the
`git checkout` error**, mostly recovered. Library + M5/M7/M9 unit tests build clean.

Remaining 7 lost (edge cases not cleanly in any captured transcript edit): the Fin-indexed-prop case
of `grind_ematch_theorem_activation` (fails even in isolation but M7's identical case passes *in its
file* — a DB/context-state dependency, not a re-addable block), `grind_bool_prop`,
`grind_match_eq_propagation`, `grind_9948`, `grind_eq_false_of_imp_eq_false`, `grind_human_eval_114`,
plus 2 heartbeat/cost files (`grind_9830`, `grind_cutsat_proof_term_issue`). Full `lake build` still
fails on the `cut_sum_range` M3Cutsat unit test (hard list-sum induction, not in any edit). These
need either the user's pre-checkout file or reconstruction from sources I don't have.

## M10/recovery: `[f]` bare-function match unfolding — `grind_match_eq_propagation` restored (148)

Completed the uncommitted match-def work into a clean corpus win. The `[f.eq_def]` variants of
`grind_match_eq_propagation` already closed (constructor-substitution exposes the discriminants,
`explicitMatchSimpContext?` iota-reduces the matcher, the overlap-condition prover finishes); the
`[f]` variants did not, because `egrind [f]` desugars through `getEqnsFor?` into the *split*
equations `f.eq_1..eq_n` whose RHS are the branch bodies with no matcher, so both `matchDefsPresent`
and `explicitMatchSimpContext?` (which only recognised a matcher-bearing RHS) skipped them.

Fix: a shared `providesMatchSimp (n) : Option (Name × Bool)` recognising three shapes that reach a
matcher — a def whose lambda-body is a matcher app (`egrind [f]` on the value), an `f.eq_def`-style
equation with a matcher RHS, and a split equation `f.eq_i` whose LHS head `f` is a matcher-bodied
def. The last returns the *parent* `f` with `unfold := true`, so simp installs `f`'s smart-unfolding
(`addDeclToUnfold`) and iota-reduces the match, rather than the overlap-conditioned split equations
that plain simp cannot discharge. `matchDefsPresent` reuses it, so constructor-substitution now fires
for `[f]` too. `#print axioms` = `[propext]` (no oracle, no `Classical`).

Sweep vs the working-tree predecessor: **+1 (`grind_match_eq_propagation`), zero losses**; corpus
148 raw PASS (the 148-vs-150 count is flaky-timeout noise under P6 load — 37 timeouts; the solo
"failures" in the flaky set `grind_11449`/`grind_pre`/`grind_cutsat_diseq_2`/`grind_eqres_bug`/
`grind_omega_tests` and the GUARDMSG-only `grind_ring_1`/`grind_inj` are identical between sweeps).
Dropped the dead uncommitted positive-`Iff`-split scaffolding: it flips no corpus file and does *not*
fix M7Ematch `m7_prop_eq_ctor_clash` (line 129) — that needs the `map_nil`+∃-clash sub-refutation,
still the residue. Pre-existing at HEAD (2026-08-14 incident damage, independent of this change):
`lake build` red on M7Ematch (5 goals) + M3Cutsat `cut_sum_range`.

## M10: nullary-sibling ctor clash after E-match — `grind_eq_false_of_imp_eq_false` restored (149)

`ctorDistinctNeqs` arms a `nil ≠ cons` (`none ≠ some`, …) noConfusion diseq only for constructor
terms literally in the goal/hypothesis space, so an egg merge of them refutes. That misses the
modal refutation shape where one side is a *constructor derived by E-match*: `map f [] = b :: l₂`
with `List.map_nil : map f [] = []` tagged — the `[]` enters egg only as the rule RHS during
saturation, never appears in the space, so no `[] ≠ b::l₂` is armed and the merge goes undetected.
Diagnosed by bisection: `gg a = [1] → False` closes (the `[1]` literal carries its own `nil` tail
into the space), `gg a = b :: l → False` does not (variable cons, no nil anywhere); direct
`(h1 : gg a = []) (h2 : gg a = b::l)` closes (both ctor terms in the space).

Fix (`Rules.nullaryCtorSiblings`): for every inductive witnessed by a constructor term in the
space, seed its *nullary* sibling constructors at that witness's type parameters (`b :: l₂ :
List β` ⟹ `@List.nil β`), then run `ctorDistinctNeqs` over the augmented space. Sound and
false-closure-free — `nil ≠ cons` is always true, so a diseq fires only on a genuine merge.
Bounded to one term per (inductive, type-params). Also re-landed the positive-`Iff` split (grind's
`constructor`-into-two-implications) so `A ↔ B` goals reach each direction's refutation; this was
dead before only because the sub-refutation (this clash) was missing.

Sweep vs the match-def predecessor: **+1 (`grind_eq_false_of_imp_eq_false`), zero losses**; corpus
149. Also recovers M7Ematch `m7_prop_eq_ctor_clash` (line 129) — the other four M7 goals (87/110/
160/228: HEq/subsingleton, ite/BEq) remain the separate incident-lost mechanisms. Regression test
`m9_nil_cons_clash` added to M9Theory (`#print axioms` = `[m9map_nil]`, no oracle). #print axioms
on the full iff = `[propext, Classical.choice, Quot.sound]` (grind's standard set).

## Next lever diagnosed (not landed): chained conditional-equational instances don't propagate

The modal 54-file `could not close` COVERAGE bucket is gated on E-match *chaining* through
derived terms, isolated cleanly on `grind_ematch2`. `Array.getElem_set_ne`
(`(xs.set i v)[j] = xs[j]`, premise `i ≠ j`) fires for a *single* set: `bs[j] = as[j]` with
`bs = as.set i v` closes (target-dependent subst exposes the set syntactically, then one E-match).
It does **not** chain: `((as.set i₁ v₁).set i₂ v₂)[j] = as[j]` fails even fully syntactic (both
diseqs `i₁≠j`, `i₂≠j` in scope, no substitution needed). Round 1 fires the outer instance
(`… = (as.set i₁ v₁)[j]`) and pushes its RHS to `st.known`, but round 2's syntactic matcher never
re-fires `getElem_set_ne` on that derived term to reach `as[j]`. Single hops close
(`probe_arr4/arr6`), the two-hop nest does not (`probe_arr7`); e-class E-matching (`ematchEclass`)
is not even entered for these — they go through subst + syntactic `ematchRound`.

Root cause found (per-round instance tracing on `probe_arr7`/`arr8`): `getElem_set_ne` **never
fires at all** on the nested term — round 0/1 produce only the `size_set` and diseq instances, no
getElem instance. The `ematchEqCond` unify against `((as.set i₁ v₁).set i₂ v₂)[j]` succeeds, but
`dischargeAll` drops the instance because the lemma's **bound premise** `pj : j < xs.size` (here
`j < (as.set i₁ v₁).size`) cannot be discharged: there is no matching hypothesis, `decide` can't
prove a variable bound, and the arithmetic oracle's cutsat does **not see** the derived equality
`(as.set i₁ v₁).size = as.size` (produced by `size_set`) — it lives in egg/`st.derived`, not in the
local context the oracle scans. So the whole chain stalls at the first hop. (Contrast `probe_arr6`,
which hands `hj2 : j < (as.set i₁ v₁).size` directly and closes.) Confirmed the earlier
unassigned-mvar hypothesis is wrong (`dischargeAll'` assigns each premise, Saturate.lean:199).

Bounded fix for the next session: make `dischargePrem`'s order-premise path **derived-fact-aware**
— before the oracle, rewrite the premise's terms through `derived` equalities (`(as.set i₁ v₁).size
↦ as.size`) so `j < (as.set i₁ v₁).size` reduces to `j < as.size`, matching the `ha` hypothesis;
compose the discharge proof with the rewrite equality. This is on the hot discharge path, so it
needs its own full sweep for cost/regression before landing. Unlocks the Array/`getElem` bound-
premise chain and any conditional lemma whose bound premise closes only through a derived equality.

Added subtlety for that fix: on an **equality** goal (like `grind_ematch2`), the `size_set`
equalities are asserted in egg but are **not** in `st.derived` — the equality-instance export is
gated to refutation mode (`derivedFacts?.isSome`, Saturate.lean:1664; the comment warns exporting
unconditionally floods equality-goal saturation). So `dischargePrem`'s `derived` argument is empty
of them; the derived-fact-aware discharge must read the equality from **egg** (e.g. `eqProver?`
proves `(as.set i₁ v₁).size = as.size` from the graph) rather than from `derived`. That is the
seam to build on: `eqProver?` is already threaded into `dischargePrem` for the diseq path.

## LANDED: egg-backed order-premise discharge — `grind_ematch2` proof-completes (149 raw / modulo +1)

Implemented the derived-fact-aware bound-premise discharge diagnosed above. New last-resort branch
in `dischargePrem` (after hyp-match, `decide`, and the context-only cutsat oracle): for an order
premise `a R b` (`R ∈ {<,≤,>,≥}`), scan the local context for a hypothesis `a' R b'` of the *same*
relation and, when `eqProver?` (egg) proves `a = a'` and `b = b'`, compose
`Eq.mpr (congr : (a R b) = (a' R b')) h'`. This closes `getElem_set_ne`'s bound premise
`j < (as.set i₁ v₁).size` through the derived `size_set` equality `(as.set i₁ v₁).size = as.size`
(egg-only, invisible to the syntactic/`decide`/context-cutsat paths), so the two-level `Array.set`
chain finally propagates: outer instance fires, its derived RHS re-matches, inner fires, goal closes.
Mirrors the existing egg-backed *diseq* discharge; sound (egg proofs are kernel-checked, `Meta.check`
guards the composed term). Placed as the true last resort so the cheap paths keep their axiom sets
and cost.

Sweep vs the nullary-sibling predecessor: **149 raw PASS, zero new/zero lost, cost-neutral**
(TIMEOUT 34↔33). `grind_ematch2` moves COVERAGE→GUARDMSG — all its `egrind` goals now prove
(`modcheck` PASS_MOD), a +1 on the honest modulo-`#guard_msgs` metric; only grind's diagnostic
message text differs. `#print axioms` on the Array chain = `[propext]`. Regression test
`m9_getElem_set_chain` added to M9Theory. The general capability (a conditional lemma's bound
premise closing through a *derived* equality) is the M10/M11 lever for the Array/`getElem` and
`List` indexed-access files across the corpus and mathlib.

## Tail triage (post-order-discharge): next levers localized, not landed

Probed the tail after the three landed wins; two concrete findings worth recording:

- **`grind_getLast_dropLast` now proves** (was COVERAGE "could not prove" at base_M10) but only
  *solo* — under the P6 sweep it TIMEOUTs (`egrind (splits := 23) only [16 lemmas]` is slow). A real
  reasoning gain from the nullary-sibling/order-discharge work, cost-masked in the sweep; an M15
  cost pass (or a lower split budget) would surface it as a clean PASS.

- **CommSemiring ring goals fail where CommRing closes** (`grind_semiring_norm`: `a*(b+c) =
  a*c + b*a` over `[CommSemiring R]`). Localized precisely: `trySolveRing` → `runRingSolver` →
  `processNewDiseq` correctly dispatches to `processNewDiseqCommSemiring` (semiring?=true), takes the
  no-`AddRightCancel` branch, but its guard `sa.toPoly == sb.toPoly` returns **false** for this valid
  identity — `toPoly` does not commutatively sort a monomial's factors (`b*a` vs `a*b`), whereas the
  proof it gates (`setSemiringDiseqUnsat` via `Grind.CommRing.eq_normS`) uses the stronger
  `eq_normS_cert` normalization. Gating on `eq_normS_cert sa sb = true` is the intent, but the
  reduction method is the snag: `Meta.evalExpr` is `unsafe`; `whnf`/`isDefEq .all` did not reduce
  the certificate in one attempt; `Lean.reduceBool` is deprecated (in-kernel native reduction
  removed). Two routes for next session: (1) find/port the meta normal-form matching `eq_normS_cert`
  (an ordered-monomial `toPolyS` variant of `toPoly`) and compare that; (2) first *confirm the
  certificate is even `true` for egrind's `sa`/`sb`* — if the internalized SemiringExpr differs from
  grind's, the guard is a symptom and the real gap is upstream in the semiring `internalize`.
  Reverted to keep the tree green. Whole-file lever (`grind_semiring_norm`), likely helps mathlib.

## LANDED: CommSemiring reifier `isDefEq` instance fallback (corpus +2, session baseline 153→ real +2)

The `grind_semiring_norm` "toPoly guard returns false" symptom recorded above was a symptom, not
the cause — confirmed by tracing. Root cause, isolated on `a*(b+c) = a*c + a*b` over
`[CommSemiring α]`: egrind's semiring reifier `sreifyCore?` (CommRing/Reify.lean) matched the
`HMul`/`HAdd`/`HPow`/`NatCast` operator *instance* against the reconstructed semiring instance with
**pointer-equality** (`isSameExpr (← getMulFn').appArg! i`). grind relies on `shareCommon`
hash-consing every subterm's instances during its own internalization so those pointers coincide;
egrind's `runRingSolver` internalizes the *raw* goal terms without that canonicalization, so a
defeq-but-not-pointer-identical instance (`instHMul α (Grind.Semiring.toMul (CommSemiring.toSemiring
…))` reconstructed vs. the goal's own coercion path) failed the check and the whole `a*(b+c)`
collapsed to a single opaque variable (`toPoly` = `x0`, `x1` — distinct, guard false). The CommRing
reifier never hit this because its `isMulInst`/`isAddInst` helpers already use `isDefEq`.

Fix: a `sameInst` helper — `isSameExpr` fast-path, then `isDefEq` fallback (default transparency,
matching the CommRing helpers) — applied to every instance check in `sreifyCore?`. Sound (only
decides decompose-vs-atomize; the closing proof is kernel-checked either way) and cost-free on the
canonical pointer-hit path.

Sweep delta (full P6, vs session baseline 153): `grind_intcast_natcast`, `grind_noncomm_semiring`
COVERAGE→PASS; `grind_semiring_norm` COVERAGE→GUARDMSG (now proves, only grind's message text
differs). The raw count read 151 because three files flaked (`grind_9825` COVERAGE in all four
prior sweeps — its base-session PASS was the anomaly, verified by toggling the fallback off:
`grind_9825` still fails with it disabled, so *not* this change; `grind_ring_1`/`grind_ctor_ematch`
PASS↔GUARDMSG message flakes). Regression tests `semiring_distrib_egrind`/`_comm` added to M3Ring
(`#print axioms` = grind's standard `[propext, Classical.choice, Quot.sound]`, no egg oracle).

**Infra notes (cost me a full mis-measured cycle):** the dylib the sweeps/`lake env lean` load is
`.lake/build/lib/liblean__rs_Egrind.dylib`, rebuilt **only** by `lake build Egrind:shared` — plain
`lake build Egrind` rebuilds the oleans/per-module dynlibs but leaves the merged shared lib stale,
so edits silently don't take effect. Also: never put `lake`/`lean` literal strings in a `pgrep -f`
wait loop — the waiter shell's own command line self-matches and the loop never exits.

## Tail triage after the semiring reifier win (field / order / timeout clusters mapped, not landed)

Surveyed the remaining COVERAGE/TIMEOUT buckets to find the next lever; each cluster is deep (the
plan's "the tail has no shallow entry" holds). Recorded so the next session starts from a map:

- **Field cluster** (`grind_field_norm`, `_norm_2`, `grind_clean_den`, `grind_field_div`,
  `grind_9825`, `grind_pow_add_semiring`): the vendored `internalize`/`processInv` push field-
  inverse facts (`inv_int_eq[C]` numeric-inverse equalities, `inv_zero`, and the `inv_split`
  disjunction for variable inverses) via `pushEq`/`pushNewFact`, but `runRingSolver` never drained
  those queues (the documented "stubbed pushNewFact path"). Prototyped a bounded drain (feed
  equation-typed pushed facts through `processNewEq`): it makes `(1/2)*a = a/2`, `2⁻¹*a = a/2`,
  `a⁻¹⁻¹ = a` prove, but closes **zero corpus files** — `a/2 + a/3 = 5*a/6` (rational-coefficient
  combination) and `(2*a)⁻¹ = a⁻¹/2` (variable-inverse `inv_split` disjunction) both need more:
  rational-coefficient poly arithmetic and the disjunction case-split wired into the tactic-level
  splitter. Reverted the drain (net-zero on the corpus, adds cost). Full Field support = drain +
  rational coefficients + `inv_split` split integration; a multi-part lever.

- **Order cluster** (`grind_order_1/2/3`, `grind_order_propagation`, all `-linarith (splits := 0)`):
  abstract-order-class goals (`Std.IsPreorder`/`IsLinearPreorder`) over `OrderedRing` with numeric
  literals. `grind_order_1` fails **every** example (lines 27–53). Needs the Order solver to
  compare numerals over an abstract ordered ring (`a ≤ 5` ⟹ `¬(a > 6)`) *and* or-propagation
  without splitting (`a>6 ∨ b>10` with both disjuncts refuted ⟹ `False`) — Order-over-abstract-
  numeral + M8 or-propagation, two mechanisms.

- **Timeout bucket** (31 files) is **not** "proves if given more time": tested at 180s solo —
  `grind_getLast_dropLast` and `grind_congr1` hit `(deterministic) timeout at whnf` (the SAFETY.md
  structure-wrapped-arithmetic whnf blowup — shared root cause with the OTHER-bucket
  `internal limit reached (whnf)` files `grind_abstract_mvars`/`grind_omega_tests`/
  `grind_smul_issue`, ~5 files total); `grind_order_eq` is genuinely slow (>180s); `grind_list_find`
  is a slow COVERAGE gap (completes-and-fails when given time). So M15 cost work won't *flip* these —
  they need the whnf-containment fix and per-cluster reasoning, not just a faster loop. The whnf
  blowup is the highest-count shared timeout root cause (~5 files) and worth a targeted containment
  pass (bound/avoid the offending `whnf`/`isDefEq` in the E-match discharge or Nat→Int bridge).

## Diagnosed (not landed): dependent-type-indexed `@[grind]` axioms don't E-match

`grind_toInt`/`M7Ematch:160`-class goals: an `@[grind]` axiom whose conclusion is a dependent-
type-indexed proposition (`@Q {n} (0 : Fin (n+1))`, `M7Indexed`) never fires. Bisected on minimal
probes:
- `opaque P : Nat → Prop; @[grind] axiom p0 : P 0; example : P 0 := by egrind` — **PASSES**
  (non-dependent ground E-match + activation works).
- `opaque Q : {n} → Fin (n+1) → Prop; @[grind] axiom q0 : @Q n 0; example : Q (0:Fin 3)` — **FAILS**,
  as does the explicit-`n` variant `R (n) (0:Fin(n+1))` against `R 2 (0:Fin 3)`.

Two things ruled out / found by tracing `ematchStored` + `unifyPattern`:
1. Not the `Fin (n+1)` numeric index per se: extending `unifyPattern`'s `tryOffset` to decide a
   *ground* `b + k =?= m` (so `Fin (2+1)` unifies `Fin 3` after `?n:=2`) did **not** flip it —
   reverted.
2. Root cause: `q0`/`r0` are **never handed to `ematchStored` at all** (the gated trace never
   fires). `gatherStoredThms` excludes theorems the egg-rewrite path can already take
   (`reifyLemma ≠ none`), so the dependent axiom goes through **egg reification**, whose reified
   `Q 0` (with the dependent `Fin (?+1)` index folded into the symbol) does not congruence-merge
   with the goal's reified `Q (0 : Fin 3)` — distinct type-index symbols. So neither path closes it.

Lever for next session (deep): either (a) exclude dependent-type-indexed lemmas from `reifyLemma`
so `ematchStored` handles them with `isDefEq` argument unification (which *does* see `Fin (2+1) ≡
Fin 3`), or (b) fix egg reification to canonicalize dependent type indices so the rule RHS and the
goal term share a symbol. (a) is the smaller change and reuses the working non-dependent path.

## LANDED: `unifyPattern` default-transparency fallback (corpus 151→161, +10)

Following the dependent-type diagnosis: the stored-pattern matcher's fallback `isDefEq` ran at
`withReducibleAndInstances`, which unfolds instances but **not** `Nat.add`. So a dependent type
index `Fin (?n+1)` instantiated to `Fin (2+1)` never matched the goal's `Fin 3` (the `2+1` stays
`Nat.add 2 1`), and more broadly any `ematchStored` match needing a definitional/numeral reduction
silently missed. Added a default-transparency `isDefEq` last resort *after* the reducible+instances
attempt, still inside the per-pair `maxHeartbeats := 2000*1000` budget with `tryCatchRuntimeEx`
degrading a whnf bomb to "no match". Sound (only adds matches; proofs kernel-checked).

PASS-set diff vs the semiring-fix sweep: **+11 / −1**. Wins: `grind_toInt_issue` (was a kernel-
mismatch OTHER — the Fin/ToInt E-match now closes), `grind_vector`, `grind_unnecessary_hypothesis`,
`grind_t1`, `grind_usr`, `grind_suggestions`, `grind_trace`/`_local_dot_notation`/`_term_params`,
`grind_try_exact`/`_trace`. The single "loss" `grind_fin_bug` **passes solo** — a flaky sweep-load
timeout, not a regression. Net raw **161**. Cost tradeoff: the sweep ran measurably slower
(TIMEOUT 31→35, and `grind_fin_bug` flaked) — the fallback is a genuine cost add even as a last
resort. **Watch the mathlib heartbeat tail** when the mathlib sweep is next run; if it regresses,
gate the fallback (e.g. only when the pattern carries a dependent type index or a `Nat`-offset).

Note: the pure dependent-index axioms (`@Q {n} (0:Fin(n+1))`, `M7Ematch:160`) still don't close —
they ride the **egg-rewrite** path (`reifyLemma ≠ none`), not `ematchStored`, so this fix doesn't
reach them; forcing them to `ematchStored` also failed (their reified instance args need the same
default-transparency unify — now available, so re-test the routing lever on top of this commit).

## Mathlib regression check (semiring reifier + unifyPattern): 121/121 prior-PASS hold

Re-ran the 121 files that PASSed in the mathlib v18 baseline (Aug 13) against HEAD (semiring reifier
`isDefEq` + `unifyPattern` default-transparency fallback): **121/121 still PASS, zero regressions**.
The `unifyPattern` cost add (corpus TIMEOUT 31→35) did **not** cost any mathlib pass. Corpus +12 came
with no mathlib downside; likely net mathlib *gains* too (ring/dependent-heavy), measurable only with
the full 1039-file sweep (deferred, ~45 min). Baseline to beat when that runs: v18 = PASS 121 /
COVERAGE 596 / OTHER 289 / TIMEOUT 22.

## LANDED: dependent-type-indexed E-match — `ematchStored` asserts the matched goal term (corpus +1)

`grind_ematch_theorem_activation` (and M7Ematch:160) has `@[grind] axiom Pax : @P {n} (0:Fin(n+1))`
with goal `a = 0 → P a`. Deep bisection (traced through `gatherAllRelevant` → `stored` → `ematchStored`
→ `unifyPattern`/`emit`):

1. `gatherStoredThms` is **dead code**; the real gather is `gatherAllRelevant` (Rules.lean). Pax
   reaches `stored` correctly (reified=false, 1 pattern).
2. `unifyPattern` **succeeds** matching `@P ?n (OfNat (Fin ?m) 0 ?inst)` against `@P 2 (0:Fin 3)`
   (the M7 default-transparency fallback handles `Fin (2+1) ≡ Fin 3`).
3. The bug was in **`emit`**: it asserted the *reconstructed* theorem conclusion `body` as the
   `= True` fact. The stored pattern's fresh Fin-type metavar (`?m`) is decoupled from `body`'s
   structural `Fin (?n+1)`, so after `?n := 2` `body` = `P 2 (0 : Fin (2+1))` where the goal has
   `Fin 3` — defeq, but a **different reified egg symbol**, so `body = True` never merged with the
   goal's node → refutation missed.

Fix: thread the matched goal term (the `sub` that `unifyPattern` matched) through `search` into
`emit`, and for the single-pattern Prop case assert **that** term (coercing the defeq proof via
`mkExpectedPropHint`) instead of `body`. The fact then lands on egg's existing node and merges.

**Clean same-`swap.pl` two-sweep delta: +1 (`grind_ematch_theorem_activation`), zero regressions**
on the broad Prop-stored-theorem path (emit3 150 vs base3 149). Direct probes: `@P`/`@Q`/`@R`
dependent axioms all close. Commit e40f47d. This also enables the dependent-index E-match capability
generally (Fin/UInt/Vector dependent lemmas — likely helps mathlib).

## INCIDENT (2026-08-16): /tmp sweep harness evicted mid-session — swap.pl reconstructed

`/tmp/egrind_corpus/{swap.pl,files.txt}` and the `work6/` contents were evicted mid-session (macOS
/tmp cleanup). Symptom: a sweep reported **PASS 341/341** (all files) — `swap.pl` missing ⇒ empty
work files ⇒ `lean` finds no `error:` ⇒ false PASS. The mathlib "121/121 no-regression" recheck
earlier was **also** invalidated by this (work files were 0 bytes). Recovery: reconstructed
`swap.pl` from a surviving mathlib work file (diffed original vs swapped), validated **byte-exact**,
then fixed three corpus-only swap bugs it initially had (over-swapping `set_option grind.debug`,
`public meta import` header misplacement, `attribute [-grind]` erase form). All harness scripts now
backed up in `experiments/harness_backup/` (persisted in-repo against future eviction). The
reconstructed `swap.pl` gives a slightly different corpus baseline than the lost original (~149-150
vs the prior 161 raw) purely from residual swap differences on a handful of files — so measure
progress by **same-swap.pl PASS-set deltas**, and treat pre-2026-08-16 absolute counts as a
different anchor. All three session wins were validated by clean same-swap deltas, not absolute
counts.

## CRITICAL (goal 2): the session's defeq-matching wins carry a mathlib cost regression

With the harness restored, re-ran the 121 mathlib v18-PASS files against HEAD (semiring reifier +
unifyPattern + emit): **11/121 regressed**, almost all COST — `internal limit reached (whnf/simp)`
and 5–10× whole-file slowdowns (Polynomial 17→79s, Rat 9→88s, FourFunctions 12→42s, PossibleTypes
6→41s, Nat/Basic 300+ timeout). Root: each of the three wins adds `isDefEq` calls that are cheap on
the corpus but cumulatively expensive on large algebra files — the `withReducibleAndInstances`/
default-transparency `Nat.modCore` WF-unfolding whnf bomb the code elsewhere carefully avoids.

Mitigation landed (unifyPattern): replaced the **uncapped** default-transparency fallback with a
targeted closed-`Nat`-arith reduction (`Fin (2+1)→Fin 3`, no WF unfolding) + a 30k-heartbeat-capped
last-resort defeq. **Corpus-neutral** (PASS 151, identical PASS-set to the uncapped version — the
`grind_toInt_issue`/`grind_vector` "wins" were swap/timing-dependent flakes, not real HEAD passes)
and cuts the worst mathlib regressors 3–4× (Polynomial 79→22s, Rat 88→30s).

**Residual, unresolved (next-session #1 priority):** the mitigation did NOT eliminate the regression
— Polynomial/Rat/FourFunctions still fail (22/30/16s, still > grind). The remaining cost is
multi-source: the **semiring reifier** `isDefEq` fallback (8ed992c) fires on every ring/semiring
term, and the **emit** `isDefEq matched body` (e40f47d) fires on every Prop-stored match. Both need
gating (isSameExpr fast-path already present; add a cheap structural pre-filter, or only attempt the
defeq when a dependent index / numeral is actually present). Until then, the corpus +13 comes with a
measured mathlib prior-PASS regression — the two goals are in tension on cost, and the honest state
is: **corpus reasoning up, mathlib cost not yet clean.** Regressor files to profile:
`Mathlib/Algebra/Module/LinearMap/Polynomial.lean`, `Mathlib/Algebra/Order/Ring/Unbundled/Rat.lean`,
`Mathlib/Combinatorics/SetFamily/FourFunctions.lean`, `Mathlib/GroupTheory/Perm/Cycle/PossibleTypes.lean`,
`Mathlib/Data/Nat/Basic.lean`.
