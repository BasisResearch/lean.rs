# M3 design — the `Goal`-over-egg shim (option B)

egrind's M3 wires grind's **theory solvers** into egrind's egg-backed loop. The M3 spike
(FINDINGS "M3 — design fork") established that grind's solvers are not fact-in/fact-out: each runs
in `GoalM := StateRefT Goal GrindM`, over grind's `Goal` — grind's *own* congruence e-graph — the
core egrind replaced with egg. The chosen resolution (option **B**) is a **shim**: reimplement the
slice of grind's `GoalM`/`Goal` interface the solvers call, backed by egg + egrind's provenance,
then run the vendored solver code unchanged against it.

This doc records the interface surface (from the Order spike) and the shim architecture. Order is
the first solver (7 files, the audit's smallest); the shim generalizes to the other four.

## What the Order solver actually needs from grind core

Monad stack (toolchain v4.29.1, `Lean/Meta/Tactic/Grind`):
- `OrderM := ReaderT Order.Context GoalM` (`Order/OrderM.lean:15`)
- `GoalM := StateRefT Goal GrindM` (`Types.lean:975`)
- `GrindM := ReaderT MethodsRef $ ReaderT Context $ StateRefT State Sym.SymM` (`Types.lean:243`)

The solver's **own** state (`Order.State`/`Struct` — the difference-logic graph) lives *inside*
grind's `Goal.sstates`, fetched via a `SolverExtension` (`orderExt.getState`/`modifyState`,
`Order/Types.lean:151`). So the shim must provide `Goal.sstates` + the `SolverExtension`
registration machinery, but the theory state itself is carried unchanged.

Core surface the Order solver invokes (all backed by the shim):

- **Equality propagation (solver → core):** `pushEq`, `pushEqTrue`, `pushEqFalse`, `closeGoal`
  (`Types.lean:1226/1234/1238/1479`). These are how the solver feeds derived equalities and the
  final `False` back. In the shim: `pushEq lhs rhs proof` → `EGraph.assert` a ground fact (+
  record `proof` in provenance, reusing M1's reconstruction path); `closeGoal falseProof` →
  assign the goal (egrind's existing close).
- **E-graph reads (core → solver):** `getENode?`, `getRoot?`, `isEqv`, `isEqTrue`, `isEqFalse`,
  `alreadyInternalized`, `getGeneration` (`Types.lean:1073–1186`). Backed by the egg handle
  (`are_equal`) + a shim e-node table. For a pure-order goal the "is this inequality true" signal
  comes from the *hypotheses*, so this coupling is thin at first; egg↔solver equality exchange
  (feed egg's merges to `processNewEq`, feed the solver's `pushEq` to egg) is the deeper step.
- **Inconsistency:** `isInconsistent`, `markAsInconsistent` (`Types.lean:1351/1438`).
- **Config / canon:** `getConfig` (`Types.lean:287`), `canon`/`shareCommon` (term normalization).
- **Driver hooks:** `internalize` (registered via `orderExt.setMethods`, `Order.lean:29`) is
  called by grind's loop as terms are internalized; `builtin_grind_propagator propagateLE/LT`
  (`Order/Assert.lean:366`) fire when an inequality is proven true/false; `processNewEq`
  (`Order.lean:30`) fires on a new core equality. The shim must **drive** these: internalize the
  goal's order terms, fire the propagator when a hypothesis asserts an inequality, route egg
  merges to `processNewEq`.

**Proof production is self-contained (the soundness win).** `Order/Proof.lean` builds proofs
structurally — `mkApp`/`mkTrans`/`mkConst` over `Init.Grind.Order` lemmas (`le_trans`,
`le_of_eq_*`, unsat-from-negative-cycle), instantiated with the `Struct`'s type-class instances —
**not** through grind's congruence-proof machinery. So the shim need not reproduce grind's proof
engine; the vendored `Proof.lean` yields a kernel-checkable `Expr` the egrind close consumes.

## Shim architecture

```
Egrind/Grind/                     -- vendored grind core slice + shim, namespace Egrind.Grind
  Shim.lean        -- Goal, GoalState, ENode, SolverExtension, GoalM/GrindM, the core fns
                   --   (pushEq/closeGoal/getENode?/isEqv/… ) backed by the egg EGraph handle
  Order/           -- vendored Order solver, imports retargeted to Egrind.Grind.Shim
    Types, OrderM, Proof, StructId, Internalize, Assert, Util
Egrind/Solvers.lean -- the driver: build a Goal from the egrind goal, internalize order terms,
                    --   fire propagators from hypotheses, run to closeGoal, hand the proof back
```

Boundary discipline:
- **Carry unchanged from Order/**: `Types` (State/Struct/NodeId/Weight/Cnstr/ProofInfo), `OrderM`,
  `Proof` (pure proof building), `Util`, most of `Assert`/`Internalize`/`StructId`.
- **Shim (hand-written, egg-backed)**: `Goal`/`GoalState`/`ENode`/`SolverExtension` types, the
  `GoalM`/`GrindM` monads, and the ~20 core functions above. Where a function is pure plumbing
  (state get/modify, config) it is trivial; where it touches the e-graph (`pushEq`, `isEqv`,
  `getENode?`) it delegates to the `EGraph` handle + a shim e-node table.
- **Pinned + drift-checked** like the other vendored copies (v4.29.1).

## Spike acceptance (before vendoring all five solvers)

Close one order goal with a kernel-checked, egg-oracle-free proof driven through the vendored
Order solver on the shim — e.g. a negative cycle `(a ≤ b) (b ≤ c) (c < a) ⊢ False`, or transitive
`(a ≤ b) (b ≤ c) ⊢ a ≤ c`. If the shim carries the Order solver end-to-end, generalize to AC,
then the arith trio (per the audit order); if the shim's fidelity to grind's `Goal` semantics
proves too costly for a theory, fall back to that theory's egg-native analysis (the plan's
reserved per-theory escape).

## Risk

The shim's fidelity to grind's `Goal` semantics is the risk (and the work): the solvers assume
subtle invariants of grind's e-graph (generations, root canonicalization, the propagator firing
order). The spike exists to find where those bite before committing to all five solvers.
