import Lean

/-!
# M3 shim — the slice of grind's `GoalM`/`Goal` interface the theory solvers call

egrind's M3 (see `experiments/M3_SHIM_DESIGN.md`) runs grind's **theory solvers** — written
against grind's own `Goal`/`GoalM` (its congruence e-graph, the core egrind replaced with egg) —
by reimplementing the *slice* of that interface the solvers actually invoke, then running the
vendored solver code unchanged against this shim.

This file is that slice, in namespace `Egrind.Grind` (distinct from `Lean.Meta.Grind`, so it never
collides with the real grind the elaborator also loads). It provides:

- the `GoalM` monad (a `StateRefT` over a small provenance-carrying `Goal`);
- `SolverExtension`/`registerSolverExtension`, so a solver keeps its own state (`Order.State`, the
  difference-logic graph) exactly as it does inside grind — carried unchanged, in an `IO.Ref`;
- the core functions the solvers call to feed results back to and read facts from the core:
  `closeGoal`, `isInconsistent`, `pushEq`/`pushEqTrue`/`pushEqFalse`, `isEqv`/`isEqTrue`/
  `isEqFalse`/`alreadyInternalized`.

**Spike scope (Order, negative-cycle refutation).** The solver's *proof production* is
self-contained (grind's `Order/Proof.lean` builds terms from `Init.Grind.Order` lemmas, not from
grind's congruence-proof engine), so the closing `False` proof is kernel-checked with **no egg
oracle**. The e-graph **read** functions (`isEqv`/`isEqTrue`/…) gate only theory *propagation*
(extra derived equalities), not the refutation, so the spike backs them with sound conservative
stubs; wiring egg's merges into them (the egg↔solver equality exchange) is the next step, per the
design doc. Every fact the solver hands back via `pushEq*`/`closeGoal` carries a real proof term,
so reconstruction stays on egrind's kernel-checked path.
-/

open Lean Meta
open Lean.Meta.Sym (isSameExpr ExprPtr)

namespace Egrind.Grind

/-- Type-erased solver state slot (grind's `SolverExtensionState` trick): the goal carries each
solver's state in one `Array`, `unsafeCast` in and out. This is what lets the shim `Goal` hold
`Order.State` without depending on the `Order` module (which imports the shim). -/
opaque SolverExtensionStateSpec : (α : Type) × Inhabited α := ⟨Unit, ⟨()⟩⟩
def SolverExtensionState : Type := SolverExtensionStateSpec.fst
instance : Inhabited SolverExtensionState := SolverExtensionStateSpec.snd

/-- The provenance the shim collects while a solver runs: the derived equalities/truths the solver
pushed back to "core" (each with its proof), and — the payoff — the refutation proof when the
solver closes the goal. The egrind driver consumes these after the solver returns. -/
structure Goal where
  /-- Set once the solver derives a contradiction (`closeGoal`). -/
  inconsistent : Bool := false
  /-- The solver's proof of `False`, produced structurally from `Init.Grind.*` lemmas. -/
  falseProof?  : Option Expr := none
  /-- Equalities the solver propagated back: `(a, b, proof : a = b)`. -/
  pushedEqs      : Array (Expr × Expr × Expr) := #[]
  /-- Truths the solver propagated back: `(e, proof : e = True)`. -/
  pushedEqTrues  : Array (Expr × Expr) := #[]
  /-- Falsehoods the solver propagated back: `(e, proof : e = False)`. -/
  pushedEqFalses : Array (Expr × Expr) := #[]
  /-- Per-solver state, indexed by `SolverExtension.id`. Lives in the goal, so each `GoalM.run`
  starts fresh — no process-global leak between goals. -/
  sstates        : Array SolverExtensionState := #[]
  deriving Inhabited

/-- grind's `GoalM` is `StateRefT Goal GrindM`; the shim collapses `GrindM` to `MetaM` (the solver
slice needs no more), so `GoalM` is a `StateRefT` over the shim `Goal`, itself in `MetaM`. -/
abbrev GoalM := StateRefT Goal MetaM

/-! ## Solver extension — the solver keeps its own state, exactly as in grind

grind stores each solver's state (`Order.State`, …) inside `Goal.sstates`, reached through a
`SolverExtension` allocated at registration. The shim reproduces that indirection with an
`IO.Ref`: the state type and all the solver's `get'`/`modify'` calls are carried **unchanged**.
Because the ref is process-global (allocated once at `initialize`), the driver must `reset` it at
the start of each run — the same discipline as any grind-style global. -/

/-- A registered solver: a stable `id` (index into `Goal.sstates`) and its initial-state action.
Mirrors grind's `SolverExtension`; the state itself is carried in the goal. -/
structure SolverExtension (σ : Type) where
  id        : Nat
  mkInitial : IO σ
  deriving Inhabited

instance : Nonempty (IO σ) := ⟨throw (IO.userError "")⟩
instance : Inhabited (GoalM σ) where
  default := throwError "<GoalM action default value>"

/-- Global registry of the solvers registered at `initialize` (type-erased), so `mkInitialStates`
can seed a fresh goal with every solver's initial state — grind's exact mechanism. -/
initialize solverExtensionsRef : IO.Ref (Array (SolverExtension SolverExtensionState)) ← IO.mkRef #[]

/-- Register a solver extension (once, at `initialize`), allocating its `id`. -/
def registerSolverExtension {σ : Type} (mkInitial : IO σ) : IO (SolverExtension σ) := do
  let exts ← solverExtensionsRef.get
  let id := exts.size
  let ext : SolverExtension σ := { id, mkInitial }
  solverExtensionsRef.modify fun exts => exts.push (unsafe unsafeCast ext)
  return ext

/-- The initial `sstates` array for a fresh goal: each registered solver's `mkInitial`, in id
order (so `sstates[ext.id]` is `ext`'s state). -/
def Solvers.mkInitialStates : IO (Array SolverExtensionState) := do
  let exts ← solverExtensionsRef.get
  exts.mapM fun ext => ext.mkInitial

private unsafe def SolverExtension.modifyStateImpl (ext : SolverExtension σ) (f : σ → σ) : GoalM Unit := do
  modify fun s => { s with
    sstates := s.sstates.modify ext.id fun solverState => unsafeCast (f (unsafeCast solverState))
  }

@[implemented_by SolverExtension.modifyStateImpl]
opaque SolverExtension.modifyState (ext : SolverExtension σ) (f : σ → σ) : GoalM Unit

private unsafe def SolverExtension.getStateCoreImpl (ext : SolverExtension σ) (goal : Goal) : IO σ :=
  return unsafeCast goal.sstates[ext.id]!

@[implemented_by SolverExtension.getStateCoreImpl]
opaque SolverExtension.getStateCore (ext : SolverExtension σ) (goal : Goal) : IO σ

def SolverExtension.getState (ext : SolverExtension σ) : GoalM σ := do
  ext.getStateCore (← get)

/-- Run a `GoalM` computation from a fresh goal state (with every registered solver's initial
state seeded), returning the result and the final goal (whose `falseProof?`/`pushed*` the driver
reads). Each run is independent — no state leaks between goals. -/
def GoalM.run (x : GoalM α) : MetaM (α × Goal) := do
  let sstates ← Solvers.mkInitialStates
  StateRefT'.run x { sstates }

/-! ## Core functions the solver calls back into -/

/-- The solver derived `False` (a negative cycle, an unsatisfiable constraint). Record its proof
and mark the goal inconsistent; the driver turns this into the goal-closing term. -/
def closeGoal (h : Expr) : GoalM Unit :=
  modify fun g => { g with inconsistent := true, falseProof? := some h }

/-- Has the goal already been closed? (Solvers guard their work on this.) -/
def isInconsistent : GoalM Bool :=
  return (← get).inconsistent

/-- The solver derived `a = b` (with proof `h`). Record it for the driver. -/
def pushEq (a b h : Expr) : GoalM Unit :=
  modify fun g => { g with pushedEqs := g.pushedEqs.push (a, b, h) }

/-- The solver derived `e = True` (with proof `h`). -/
def pushEqTrue (e h : Expr) : GoalM Unit :=
  modify fun g => { g with pushedEqTrues := g.pushedEqTrues.push (e, h) }

/-- The solver derived `e = False` (with proof `h`). -/
def pushEqFalse (e h : Expr) : GoalM Unit :=
  modify fun g => { g with pushedEqFalses := g.pushedEqFalses.push (e, h) }

/-- Is `e` a term the core has seen? (Gates propagation only.) The spike treats every term the
solver asks about as internalized; egg-backing this is the deeper equality-exchange step. -/
def alreadyInternalized (_e : Expr) : GoalM Bool :=
  return true

/-- Are `a` and `b` in the same e-class? (Gates equality propagation only.) Conservative sound
stub for the spike: syntactic identity. The egg-backed version reads `EGraph.are_equal`. -/
def isEqv (a b : Expr) : GoalM Bool :=
  return isSameExpr a b

/-- Is `e` known `True` in the core? (Gates propagation only.) -/
def isEqTrue (_e : Expr) : GoalM Bool :=
  return false

/-- Is `e` known `False` in the core? (Gates propagation only.) -/
def isEqFalse (_e : Expr) : GoalM Bool :=
  return false

/-- The `Int` type expression (the solver asks whether its order type is `Int` to pick the
offset-aware lemmas; irrelevant for a pure preorder, but referenced by the vendored code). -/
def getIntExpr : GoalM Expr :=
  return mkConst ``Int

end Egrind.Grind
