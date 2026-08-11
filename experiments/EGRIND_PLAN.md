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

---

# Phase 2 — 100% native drop-in (M5–M9)

M0–M4 are complete; the corpus/mathlib sweeps quantify the remaining gap: **48/341 toolchain
grind tests and 92/1,039 mathlib grind files pass with every grind call swapped**; the failure
mass is reasoning coverage. The goal of phase 2 is **100% drop-in with egrind's own machinery —
no grind fallback**. Milestones ordered by measured failure frequency; after each, re-run both
sweeps (`/tmp/egrind_corpus/run*.sh`, `/tmp/mathlib_egrind/run_file.sh` — re-create from
FINDINGS if evicted) and record the pass-rate delta in FINDINGS.

## M5 — Full case-split parity

grind's `Split.lean`: split budget, `casesTypes`-tagged inductives, `match` discriminants,
`ite`/`dite` (landed: em-assert + `if_pos`/`if_neg` E-match reduction), `∨`/`∃` in *goals*,
`splitImp`. Port the split-candidate selection (which term to split, generation-bounded) rather
than egrindCore's current "first candidate" scans, and honor `(splits := n)`. Inductive hyp
splits reuse the existing `cases`+recurse machinery; `match` splits need grind's matcher-app
recognition (`Lean.Meta.MatcherApp`, importable). Acceptance: every corpus file whose only gap
is splitting passes; `(splits := n)` semantics match grind's on the ported slice.

## M6 — Normalization parity (`normExt` + `Simp.Arith`)

egrind stubs grind's preprocessing (`preprocess := identity`); grind normalizes every fact with
the `normExt` simp set + `Simp.Arith.Int/Nat` before internalizing — many mathlib goals fail
purely for want of `Nat.succ_eq_add_one`-class normalization. Wire the real simp sets (public
API: `Grind.normExt.getTheorems`, `Simp.Arith` — cutsat's Search already imports it) into a
fact-preprocessing pass whose rewrite proofs compose with reconstruction (each normalized fact
carries `h' : e' ↔/= e`). This also completes the cutsat leaf-alignment story (FINDINGS' "wire
grind's normalizer" note). Acceptance: corpus files failing only on normalization pass; no
axiom-set change.

## M7 — E-matching completeness

Three gaps, in order of payoff: (a) **local conditional/forward hypotheses** — generalize
`ematchEqCond`/`ematchForward` from const names to arbitrary proof terms so `h : x ∈ s → P x`
E-matches like a DB lemma (the ∀-eq case landed; this is its conditional sibling); (b)
**grind-faithful pattern selection** — use the DB theorem's *stored patterns* (multi-pattern,
`symbol prio`, `!` minimal-indexable) instead of egrind's shared-head relevance filter; (c)
**e-class E-matching** — match against egg-*derived* terms via inverse reification (egg
e-class → representative `Expr`), the one deferred M2 extension. (c) unlocks instance chains
grind finds through congruence. Acceptance: parity on the corpus's `grind [lemmas]`-driven
files; instance counts within grind's `(instances := n)` default on the slice.

## M8 — Propagation + solver↔egg breadth

grind's upward/downward **propagators** (`Propagate.lean`: truth-table propagation through
`¬/∧/∨/↔/ite`, `eq_true`/`eq_false` of subformulas) are absent — egrind's ite-split session
exposed it (a solver never sees `ite c a a` collapse to `a`). Port the propagator table onto
the egg handle (egg merges ↦ propagator firings ↦ new asserts), and extend the M3 equality
exchange from Order-only to **all five solvers** (solver `pushEq` → egg assert; egg merge →
solver `processNewEq`), closing the reverse-exchange gap M4Parity records (antisymmetry→
congruence). Acceptance: the two recorded M4Parity gaps close; mixed theory+congruence corpus
files pass.

## M9 — Theory breadth + the long tail

The per-domain remainder, measured from the sweeps: `•`/`Module` goals (wire linarith's
`IntModule` structure detection instead of the hand-built `Struct`), `Field` inverses
(CommRing's vendored-but-stubbed `pushNewFact` path), `Nat`-specific offset reasoning (Order's
`ringId?`/offset edges), BitVec/`Fin`/`UInt` via grind's `toInt` bridge, `inj`/`ext`/`funCC`
attribute kinds, and structure-eta/projection handling. Each is a bounded vendored-solver
extension on the existing shim; order by corpus frequency after M5–M8 land, since those
milestones will re-classify much of today's tail. Acceptance: 341/341 corpus (modulo
`#guard_msgs` texts, which pin grind-specific *messages*, not reasoning) and a green
full-mathlib swap build — the phase-2 exit criterion.

Standing constraints for every milestone: kernel-checked proofs only (no oracle, no grind
fallback), `#print axioms` pinned to the standard set, vendoring pinned + drift-checked, suite
green (`lake build`, 253+ jobs) after each step.

---

# Phase 3 — the road to 100% (M10–M16)

Standing: M5–M8 complete; M9 has landed its integer/Bool/structure slice. Measured now:
**69/341 strict corpus passes (+33 message-text-only) and 120/1,039 mathlib files**, from
48 and 92 at the phase-2 start. The remaining coverage mass, by census of the 203 corpus
coverage failures: ~105 mixed propositional/equational goals needing deeper instantiation,
~42 List/Array/Vector library reasoning, ~17 user-`@[grind]`-driven files, ~14 match-heavy,
~11 `Fin`, ~9 `UInt*`, ~5 `BitVec`. The phase-2 exit criterion is unchanged and **not
downscoped**: 341/341 (modulo `#guard_msgs` texts, which pin grind's *messages*) and a green
full-mathlib swap. Each milestone below names its mechanism, its measured target class, and
its acceptance; after each, re-run the corpus sweep and record the delta in FINDINGS, with the
mathlib sweep re-run every second milestone.

## M10 — Instantiation depth parity (the ~105-file mixed class)

The modal remaining failure is not a missing theory: it is grind finding an instance chain
egrind's matcher does not. Close the four measured gaps between egrind's E-matcher and grind's:

- **Conditional instances with undischargeable premises.** grind asserts a *partially*
  instantiated theorem (`H' → concl`) as a fact and lets truth propagation/splitting finish it;
  egrind requires full discharge and silently drops the instance. Assert the partial instance:
  abstract the undischarged premise metavariables into a lambda (`fun h : H' => proof … h …`),
  seed `(H' → concl) = True`, and let the M8 propagation + `splitImp` machinery work on it.
- **Instance budget + generation tracking.** grind bounds instantiation by generation
  (`gen(instance) = 1 + max gen(trigger)`) and `Config.instances`/`Config.gen`; egrind's
  fixpoint rounds are budget-blind, which is where the 18 corpus timeouts and the ~181 mathlib
  heartbeat cases come from. Track generations on `MatchInst`, honor `(instances := n)`
  `(gen := n)`, and default-match grind's budgets. Acceptance: timeout/heartbeat buckets ≤
  grind's own on the same files.
- **`Grind.MatchCond` semantics.** grind wraps match-overlap conditions in `MatchCond` and has
  dedicated propagators proving them false-by-`noConfusion` per branch; egrind treats them as
  ordinary premises. Port the `MatchCond` discharge (the constructor-conflict prover over the
  branch's discriminant equalities) into `dischargePrem`.
- **Backward (`←`) theorems on goals.** egrind refutes, so `←` theorems should E-match against
  the *negated goal* hypothesis with conclusion-first triggering. Wire `.bwd` kinds through the
  stored-pattern path with the by_contra hypothesis as the match target.

Acceptance: the MISC census bucket halves (≥ 50 of the ~105 close); no timeout regressions.

## M11 — Sequence library reasoning (List/Array/Vector, ~42 files)

These fail on chains through the List/Array `@[grind]` lemma space (`getElem`, `append`,
`map`, `count`, `Sublist`, …). Mechanism work, in order:

- **Indexed-access triggers**: `xs[i]`/`getElem` patterns carry `Decidable`/bound side
  conditions — extend premise discharge to bound facts from the Nat→Int bridge (the bound is
  usually a hypothesis or derivable by cutsat; wire a cutsat callback as an `eqProver`-style
  premise oracle for `≤`/`<` premises, not just equalities).
- **Structural induction avoidance**: grind does not induct, and neither will egrind — the
  target list files all close by instantiation + splitting on `casesTypes`-tagged list shapes.
  Verify the M5 splitter accepts `List`-typed hypotheses when tagged, and that `cons`/`nil`
  branch facts reach the matcher (they do for `match` splits; add for plain `cases`).
- **BEq/LawfulBEq bridging**: `(as == bs) = true ↔ as = bs` under `LawfulBEq` — admit the
  `beq_iff_eq` family as conditional rules with instance-synthesis discharge (works after M7's
  `trySynthInstance` pass; verify and add the `==`-normalization lemmas to the builtin set).

Acceptance: ≥ 30 of the 42 SEQ files close; `grind_list*.lean` all strict-pass.

## M12 — Fixed-width integers via `toNat`/`toInt` homomorphisms (Fin/UInt/Char, ~20 files)

The M9 structure-eta + Nat→Int bridge already carries `Fin` bounds; what remains is the
*operation* homomorphisms: `(a + b).toNat = (a.toNat + b.toNat) % 2^w` and friends for
`UInt8/16/32/64/USize/Char/Fin n`. Mechanism: a per-type fact generator (like the div/mod
step) that, for every `UIntW`-typed operation term in the context, asserts its `toNat` image
with the core `UIntW.toNat_add/mul/sub/…` lemmas; the `% 2^w` lands in the (already working)
div/mod omega encoding, and cutsat finishes. `Fin n` uses `Fin.val_add` (mod `n`) identically.
Acceptance: the UINT + FIN census buckets close except files needing bit-level reasoning
(those move to M13).

## M13 — BitVec (bit-blasting floor, ~5 corpus files + the mathlib BitVec tail)

grind's BitVec power is `toInt`/`toNat` bridging plus `bv_decide`-adjacent normalization; the
corpus files in this bucket use shifts/testBit/masks. Two tiers, both needed for 100%:
(1) the `BitVec.toNat` homomorphism generator (same shape as M12; `toNat_shiftLeft`,
`toNat_and`, … with `% 2^w`), which closes arithmetic-flavored BitVec goals through cutsat;
(2) for genuinely boolean-structure goals (`testBit`, masks), admit the `testBit`
pointwise lemmas as conditional rules and split on bit indices under the M5 budget — the
corpus files are small-width, so this is bounded. Acceptance: the BITVEC bucket closes.

## M14 — User-DB fidelity (the ~17 `@[grind]`-annotation-driven files)

Files that tag their own theorems exercise modifier semantics egrind still approximates:
`ext` (extensionality: admit tagged ext lemmas as goal-side ∧-splitting rules the way grind's
`Ext.lean` does), `funCC` (function-congruence-up-to-unfolding: reify tagged functions'
equation lemmas into egg), `symbol prio`/`!` pattern modifiers (respect stored-pattern
priority order in the match loop), and `grind_pattern` user patterns (already stored — verify
end-to-end). Acceptance: every corpus file whose only egrind-relevant tags are these closes.

## M15 — Cost parity at scale (the mathlib heartbeat tail, ~181 files)

egrind must *fail fast* on goals it cannot close, like grind does. Mechanisms: the M10
budgets; memoize the DB gathering per environment fingerprint (one scan per module, not per
goal); cap `search_pattern`/e-class scans per round; short-circuit the by_contra retry when
the negated attempt made no progress (no new facts/instances — currently it re-runs the whole
pipeline). Acceptance: mathlib sweep with zero egrind-side heartbeat failures on files grind
elaborates, and whole-file elaboration time within 1.5× grind's on the passing set.

## M16 — The last mile to 341/341 + green mathlib

Whatever the M10–M15 sweeps leave: fix per-file, in corpus order, keeping the standing
constraints (kernel-checked proofs only, no grind fallback, axiom set pinned, suite green,
vendoring drift-checked). Re-run the full mathlib swap after each batch; the phase ends when
the corpus is 341/341 modulo `#guard_msgs` texts and the mathlib swap builds green. Track the
per-batch deltas in FINDINGS so the trajectory stays measured, monotone, and honest.

Risks carried forward (none are design forks): instance-budget tuning is behavior-sensitive
(every budget change re-runs both sweeps); partial-instance assertion grows the e-graph
(guard with the M10 budgets); `MatchCond` discharge must reproduce grind's overlap semantics
exactly (port it from `MatchCond.lean` rather than re-deriving). The M3 shim and the egg core
have absorbed five solvers, three propagator families, and two bridges without a fundamental
design change — the remaining work is breadth on those same seams.
