# egrind: grind's engine, egg's e-graph core

`egrind` is a Lean tactic that reaches grind-class power by reusing grind's *knowledge and
solvers* while running its saturation loop on a real Rust e-graph. It reuses the `@[grind]`
annotation database, grind's `normExt` normalization simp set, and grind's theory solvers
(cutsat/linarith, comm-ring, order, AC), but replaces grind's congruence-closure /
equality-saturation core with [egg](https://docs.rs/egg), driven over the lean.rs FFI. Goal
closure and proofs come from egg's explanations, reconstructed as kernel-checked terms.

It lives in user space (in lean.rs), not as a fork of Lean's builtin grind. There is no new
`@[egg]` attribute: egrind reads exactly the theorems the user already tagged for grind.

## Architecture (decided)

- **Loop:** egrind reimplements grind's saturation loop itself, with egg as the e-graph core.
- **Knowledge:** the `@[grind]` database, reused, not re-annotated.
- **Solvers:** grind's theory solvers, wired into egrind's loop from the start (not deferred).
- **Soundness:** every closure is a kernel-checked proof reconstructed from egg's explanation
  (plus the solvers' own proof terms); no trusted oracle.

## How grind actually works (what egrind mirrors)

grind is a *refutation* prover. From the toolchain source (`Lean/Meta/Tactic/Grind`):

1. It negates the goal and introduces hypotheses, normalizing with the `normExt` simp set.
2. It internalizes every subterm into an e-graph (congruence closure), with `True` and `False`
   as interpreted e-nodes (`mkGoalCore` seeds `trueExpr`/`falseExpr`).
3. It **E-matches** the tagged theorems (`EMatchTheorems`, one set per registered extension,
   collected in `mkGoalCore` as `ext.ematch`) against e-graph terms, producing instances that
   are asserted as new facts. The `@[grind]` modifiers select how: `=`/`=_`/`_=_` (equational,
   by LHS/RHS/both), `→` (forward), `←` (backward), `cases`, `ext`, `inj`, `funCC`, `norm`,
   `unfold`, `symbol prio` (see `Grind/Attr.lean`).
4. It **propagates**: congruence closure plus theory solvers (`Arith/Cutsat`, `Arith/Linear`,
   `Arith/CommRing`, `Order`, `AC`) exchange equalities/disequalities and detect contradictions.
5. It **case-splits** on `casesTypes`, disjunctions, and match conditions.
6. It closes when the e-graph is inconsistent (`isInconsistent`) and reconstructs a proof,
   optionally abstracted into an auxiliary theorem (`abstractProof`).

egrind keeps this shape and swaps step 2/4's e-graph for egg.

## What the prototypes already settled (E1–E3, see FINDINGS.md)

- **E1** — the egg/Rust FFI runs *in the elaborator* at compile time, given
  `--load-dynlib liblean_rs.dylib`. A tactic can therefore drive egg.
- **E2** — reifying a Lean `Expr` into egg is a short symbol-table walk; equivalence must be
  tested as *same e-class in one e-graph*, never extract-and-compare.
- **E3** — egg's explanations (`with_explanations_enabled` + `explain_equivalence`) give a
  linear chain of single-rule rewrites, each with rule name + direction + resulting term. That
  is enough to reconstruct a sound, kernel-checked proof. Prototyped as the `EggProof` handle.

**What E1–E3 did _not_ touch, and this scope now requires:** E-matching the grind database into
egg, driving egg from dynamically-generated instances (not a fixed rewrite set), closing by
*inconsistency* (refutation) rather than a single `lhs = rhs`, and interfacing grind's theory
solvers with egg's e-graph. Those are the real unknowns the milestones below attack.

## The reachability constraint, and how we resolve it: vendoring

Reusing grind's *database* is public: `grindExt.getState (← getEnv)` and `getExtensions` expose
the `EMatchTheorems`, `inj` sets, `casesTypes`, and `normExt`. Reusing grind's *solvers and core
e-graph loop* is not: most of `Lean.Meta.Grind` is `private`/`module`-gated and was never
designed as an extension point.

We resolve this by **vendoring**, not by changing Lean. egrind copies the grind source files it
needs (the theory solvers and whatever Core/proof helpers they pull in) out of the toolchain
(`$(lean --print-prefix)/src/lean/Lean/Meta/Tactic/Grind/…`) into lean.rs, and calls them
directly. grind is Apache-2.0, so vendoring with attribution is fine. Two disciplines apply:

- **Pin and re-vendor.** The vendored copies are pinned to the exact Lean toolchain version, and
  re-vendored on a bump — the same pinning discipline the project already uses for the ABI and
  the Verso docs. A drift check belongs in CI.
- **Bound the closure.** grind's solvers transitively import a lot; the M0 vendoring audit
  measures the copy set and adjusts `private`/`module`/`builtin_initialize` visibility as files
  move out of the `Lean` module system. If the closure is unreasonably large for a given theory,
  the fallback for *that* theory is an egg-native e-class analysis — kept in reserve, not the
  default.

No PRs to Lean, ever. Everything egrind needs from grind, it vendors.

## M0 — Feasibility spike, packaging, database access

Three concrete outputs, each a small prototype.

- **Packaging.** Make Lake load `liblean_rs.dylib` into the elaborator (shared-library
  `extern_lib` + `supportInterpreter`/precompiled-module loading) so `by egrind` works under
  plain `lake build`, and fold `gen_bindings` into the build. (Closes the E1 remedy.)
- **Database read.** From a lean.rs tactic, read grind's DB via `grindExt.getState` /
  `getExtensions`, enumerate the `EMatchTheorems` and `normExt` entries relevant to a goal, and
  print the patterns grind would use. Proves the "reuse the annotation database" claim end to
  end, with no new attribute.
- **Vendoring audit.** Trace the grind solver/core files egrind will need and their transitive
  import closure; measure the copy set and the visibility edits required as files leave the
  `Lean` module system. Output: the concrete list of files to vendor into lean.rs and any theory
  whose closure is large enough to prefer an egg-native analysis instead.

**Acceptance.** A downstream project runs a trivial `by egrind` (congruence only) under `lake
build`; the DB-read prototype lists a goal's grind patterns; the vendoring audit yields the
file-copy list.

## M1 — The egg-backed refutation core (congruence + equational E-match), sound

The substrate the solvers plug into. Everything here is fully sound via E3.

- **Reifier**, generalizing E2 to arbitrary Lean terms through an `Expr ↔ egg Symbol` table
  (typed, never string identity — egg's `SymbolLang` is untyped, so overloads/polymorphism must
  map to distinct symbols). Keep the inverse map for reconstruction.
- **Incremental e-graph handle** in Rust, extending E3's one-shot `EggProof` into a driveable
  object: `add_expr`, `assert_eq` (returns a step id), `find`, `saturate`/`rebuild`,
  `is_inconsistent`, and explanation extraction between assertions. This is the interface the
  loop and (later) the solvers talk to over the FFI.
- **Refutation loop:** internalize the negated goal + hypotheses (normalized by grind's
  `normExt`), E-match the DB's *equational* theorems into egg (as instances/rewrites), saturate,
  and detect inconsistency via `True`/`False` collapsing or a merged disequality.
- **Proof reconstruction:** walk egg's explanation to a kernel-checked `False` proof, mapping
  each rewrite step to the grind theorem/lemma that justifies it (forward vs `.symm` per the
  `=>`/`<=` direction). The refutation shape (derive `False`) is more than E3's straight-line
  `a = b`; prototype the `False`-derivation reconstruction here.

**Acceptance.** Goals grind closes by pure congruence + equational instantiation, egrind closes
with `#print axioms`-clean proofs; false goals fail cleanly.

## M2 — Full E-matching and case splitting

Bring egrind's frontend up to grind's, still without theory solvers.

- **All E-match kinds:** forward (`→`), backward (`←`), and multi-pattern theorems
  (`EMatchTheoremKind`). Where a theorem doesn't fit egg's static-rewrite model (conditions,
  forward reasoning), run a grind-style E-match step *in the loop* that produces an instance and
  asserts it into egg, rather than compiling it to a fixed rewrite. Record each instantiation so
  reconstruction can rebuild it.
- **Case splitting:** branch the egg e-graph (clone or push/pop) on `casesTypes`/disjunctions,
  recurse, and combine the per-branch proofs, mirroring grind's split logic.

**Acceptance.** Parity with grind on the E-matching + splitting fragment (no arithmetic yet).

## M3 — Theory solvers wired in (the payoff of "reuse from the start")

Integrate grind's solvers into egrind's loop, using the grind files vendored per the M0 audit.

- Each round, egg's e-graph and grind's theory solvers exchange equalities/disequalities: the
  solvers consume e-graph facts and emit derived equalities or an inconsistency, exactly as they
  do inside grind (`Arith/*`, `Order`, `AC`).
- **Proof:** combine egg's explanation with the solvers' own proof terms (grind's solvers
  already produce proofs) into the final `False` derivation.

**Acceptance.** egrind closes grind's arithmetic/ring/order/AC benchmark goals with checked
proofs.

## M4 — Parity, performance, hardening

- **Performance is a first-class risk.** grind performs thousands of merges; a chatty per-merge
  FFI to egg would dominate. The e-graph handle must be coarse-grained — assert many facts,
  saturate, read back — not a round-trip per operation. Measure against grind on a benchmark
  port.
- **Elab-time safety:** confirm the SAFETY.md panic-catching path holds when egg runs inside the
  compiler (a runaway saturation or panic must return a Lean error, not abort elaboration);
  surface egg's iteration/e-node/time caps as tactic options.
- **CI:** port a slice of grind's test suite; assert `#print axioms` cleanliness (no
  egg-specific axiom) across it; support `grind only`, config flags, and diagnostics parity.

## Risks and open questions

- **Vendoring cost and drift (top risk).** grind's solvers aren't public API, so egrind vendors
  them; the import closure may be large and is pinned to the toolchain version. Mitigation: the
  M0 vendoring audit + a CI drift check against the pinned toolchain; per-theory fallback to an
  egg-native analysis where the closure is unreasonable.
- **FFI hot-path performance.** Needs a batched e-graph interface (M4), designed for from M1.
- **egg static rewrites vs grind dynamic E-matching.** Full coverage requires running E-matching
  in the loop and feeding egg instances (M2), not just compiling patterns to rewrites.
- **Refutation proof reconstruction.** Closing by inconsistency needs a `False` derivation that
  fuses egg's equality chain with disequality/solver facts — beyond E3's straight-line case;
  prototyped in M1.
- **Instance provenance.** Every egg rewrite and every E-match instance must trace back to a
  Lean proof, or reconstruction can't rebuild it; record provenance as instances are generated.

## First step

M0: packaging + the database-read prototype + the vendoring audit. The database-read prototype
(a lean.rs tactic that prints the `@[grind]` patterns for a goal, with no new attribute) is the
smallest thing that proves the reframed design, and the vendoring audit tells us exactly which
grind files M3 must copy in.
