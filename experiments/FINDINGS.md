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
