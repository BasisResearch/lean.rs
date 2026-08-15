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
  pushedFacts : Array Expr := #[]
  /-- Persistent expression hash-consing state. Vendored solvers use pointer-keyed maps and assume
  grind has maximally shared every expression before internalization. -/
  shareState : Lean.Meta.Sym.AlphaShareCommon.State := {}
  /-- Enable persistent sharing for drivers that feed expressions not already hash-consed. -/
  hashCons : Bool := false
  /-- Per-solver state, indexed by `SolverExtension.id`. Lives in the goal, so each `GoalM.run`
  starts fresh — no process-global leak between goals. -/
  sstates        : Array SolverExtensionState := #[]
  /-- Equality proofs the driver registered for the terms it hands to a solver: `(a, b, h : a = b)`.
  A solver's proof core asks for these back via `mkEqProof`; this is the egg/hypothesis provenance
  the shim substitutes for grind's congruence-proof engine (the AC equality exchange). -/
  eqProofReg     : Array (Expr × Expr × Expr) := #[]
  /-- Disequality proofs the driver registered: `(a, b, h : a ≠ b)`. Read back by `mkDiseqProof`. -/
  diseqProofReg  : Array (Expr × Expr × Expr) := #[]
  /-- Proofs of *facts* the driver registered as true: `(e, h : e)`. Read back by `mkEqTrueProof`
  (the linarith solver's `.core` proof step asks core for `e = True`). -/
  factTrueReg    : Array (Expr × Expr) := #[]
  /-- Proofs of facts registered as false: `(e, h : ¬e)`. Read back by `mkEqFalseProof`. -/
  factFalseReg   : Array (Expr × Expr) := #[]

instance : Inhabited Goal := ⟨{}⟩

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

/-- In grind, `markTerm` links a term into core's e-graph so cross-solver equalities/disequalities
propagate to this solver automatically. The egrind driver feeds those facts explicitly instead, so
the shim's `markTerm` is a sound no-op. -/
def SolverExtension.markTerm (_ext : SolverExtension σ) (_e : Expr) : GoalM Unit :=
  return ()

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

/-- grind's `pushNewFact`: hand a freshly-derived fact (a proof of some `Prop`) back to the
core loop. egrind's driver IS the loop: the shim records the proof and the driver drains the
queue after its feed phase (negative divisibility pushes `0 < a % d` this way). -/
def pushNewFact (h : Expr) : GoalM Unit :=
  modify fun g => { g with pushedFacts := g.pushedFacts.push h }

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

/-! ## AC-solver interface additions

The vendored AC solver (`Egrind.Grind.AC`) reaches a few more corners of grind's `GoalM` than the
Order solver did. This section supplies that slice over the shim:

- a `Config` slice with the three flags AC reads (`ac`/`ring`/`acSteps`);
- `getGeneration`/`internalize`/`preprocessLight`/`isDebugEnabled` — core hooks AC touches while
  internalizing operators (only the neutral-element path uses them; sound stubs suffice, since the
  egrind driver internalizes and feeds facts itself);
- `mkEqProof`/`mkDiseqProof` — the payoff: AC's proof core (`AC/Proof.lean`) closes a `.core` step by
  asking core for a proof of the fed (dis)equality. grind answers from its congruence e-graph; the
  shim answers from the **driver-registered provenance** (`eqProofReg`/`diseqProofReg`) — the
  hypothesis or egg-reconstructed proof — so the closing term is kernel-checked with no egg oracle;
- `mkLetOfMap` — a tiny grind proof helper (`ProofUtil.lean`), vendored here to avoid pulling
  grind's `Types` module transitively. -/

/-- The slice of grind's `Grind.Config` the AC solver reads. -/
structure Config where
  /-- Is the AC solver enabled? (Always yes in egrind's AC driver.) -/
  ac      : Bool := true
  /-- Is the ring solver enabled? Enabled: the CommRing driver's `internalize` gates on it. AC's
  "is this op already owned by an arith module?" filter also reads it but egrind stubs that to
  `false` regardless, so enabling `ring` does not perturb the AC slice. -/
  ring    : Bool := true
  /-- Completion-step budget (grind's `acSteps`). Large enough that the tests never hit it. -/
  acSteps : Nat := 100000
  /-- Buchberger-step budget (grind's `ringSteps`). Large enough that the tests never hit it. -/
  ringSteps : Nat := 100000
  /-- Exponent threshold for numeric evaluation (grind's `exp`). -/
  exp : Nat := 256
  /-- Is the linear-arithmetic (linarith) solver enabled? Enabled: linarith's `StructId` gates on it. -/
  linarith : Bool := true
  /-- Is the linear-integer-arithmetic (cutsat/`lia`) solver enabled? Enabled: the cutsat driver's
  `propagateLe`/`processNewEq`/… gate on it. (egrind dispatches solvers explicitly, so linarith's
  `StructId` is patched not to defer integer types to cutsat despite this being `true`.) -/
  lia : Bool := true
  /-- Accept rational models in cutsat's search (grind's `qlia`). egrind's cutsat driver leaves this
  `false` (integer models only). -/
  qlia : Bool := false

def getConfig : GoalM Config :=
  return {}

/-- No-op stand-in for grind's `reportIssue!`/`reportDbgIssue!` (which log a non-fatal diagnostic
gated on `Config.verbose`). egrind does not surface those diagnostics, so the message is discarded.
Higher `priority` so these win the parse over grind's identically-named macros (also in scope via
`import Lean`) — otherwise the two produce an ambiguous `choice` do-element in the vendored code. -/
macro (priority := high) "reportIssue!" _s:(interpolatedStr(term) <|> term) : doElem =>
  `(doElem| pure ())

macro (priority := high) "reportDbgIssue!" _s:(interpolatedStr(term) <|> term) : doElem =>
  `(doElem| pure ())

/-- Core term generation. AC only reads it to stamp the neutral element; `0` is sound. -/
def getGeneration (_e : Expr) : GoalM Nat :=
  return 0

/-- Core internalization (grind's `internalize (e) (generation) (parent? := none)`). AC and CommRing
call this on newly-built terms (neutral elements, ring inverses, …) to register them with core; the
egrind driver internalizes the terms it cares about itself, so a no-op is sound. -/
def internalize (_e : Expr) (_generation : Nat) (_parent? : Option Expr := none) : GoalM Unit :=
  return ()

/-- grind's light preprocessing of a term before internalizing. AC applies it to the neutral
element; identity is sound for the spike (the neutral is already a normal form in our tests). -/
def preprocessLight (e : Expr) : GoalM Expr :=
  return e

/-- grind's full `simp`-preprocessing of a term (core, returns a `Simp.Result`). linarith's
`OfNatModule` applies it while building auxiliary terms; the identity result (`{ expr := e }`, no
rewrite proof) is a sound approximation for the spike (it can only reduce normalization). -/
def preprocess (e : Expr) : GoalM Meta.Simp.Result :=
  return { expr := e }

/-- grind's `addNewRawFact`: hand a freshly-derived fact (proof + prop) to the core loop with a
generation and split source. egrind's driver is the loop; the shim records nothing (only linarith's
`OfNatModule`/`Reify` auxiliary-fact paths call it, which the linarith slice does not exercise). -/
def addNewRawFact (_proof _prop : Expr) (_generation : Nat)
    (_splitSource : Lean.Meta.Grind.SplitSource) : GoalM Unit :=
  return ()

/-- Debug-invariant checks are off in egrind. -/
def isDebugEnabled : GoalM Bool :=
  return false

/-- Maximally share expressions through one state for the lifetime of the solver goal. -/
def shareCommon (e : Expr) : GoalM Expr := do
  unless (← get).hashCons do return e
  let (e, shareState) :=
    (Lean.Meta.Sym.shareCommonAlpha e).run (← get).shareState
  modify fun g => { g with shareState }
  return e

/-- Grind canonicalizes every synthesized solver term before using pointer-keyed caches. The shim
has no e-graph here, but persistent structural sharing restores the required pointer identity. -/
def canon (e : Expr) : GoalM Expr :=
  shareCommon e

/-- Enable persistent hash-consing for the current solver run. -/
def enableHashCons : GoalM Unit :=
  modify fun g => { g with hashCons := true }

/-- Register the proof of an equality `a = b` the driver is about to feed a solver. -/
def registerEqProof (a b h : Expr) : GoalM Unit :=
  modify fun g => { g with eqProofReg := g.eqProofReg.push (a, b, h) }

/-- Register the proof of a disequality `a ≠ b` (`h : a ≠ b`) the driver is about to feed a solver. -/
def registerDiseqProof (a b h : Expr) : GoalM Unit :=
  modify fun g => { g with diseqProofReg := g.diseqProofReg.push (a, b, h) }

/-- A proof of `a = b`, from the driver-registered provenance (see `registerEqProof`). This is what
grind's congruence-proof engine would return; the shim returns the hypothesis/egg proof instead. -/
def mkEqProof (a b : Expr) : GoalM Expr := do
  for (x, y, h) in (← get).eqProofReg do
    if x == a && y == b then return h
    if x == b && y == a then return (← mkEqSymm h)
  throwError "egrind AC shim: no registered equality proof for{indentExpr a}\nand{indentExpr b}"

/-- A proof of `a ≠ b`, from the driver-registered provenance (see `registerDiseqProof`). -/
def mkDiseqProof (a b : Expr) : GoalM Expr := do
  for (x, y, h) in (← get).diseqProofReg do
    if x == a && y == b then return h
    if x == b && y == a then return (← mkAppM ``Ne.symm #[h])
  throwError "egrind AC shim: no registered disequality proof for{indentExpr a}\nand{indentExpr b}"

/-- Register the proof `h : e` of a fact the driver feeds as true (e.g. an ordering hypothesis). -/
def registerFactTrue (e h : Expr) : GoalM Unit :=
  modify fun g => { g with factTrueReg := g.factTrueReg.push (e, h) }

/-- Register the proof `h : ¬e` of a fact the driver feeds as false (e.g. a negated goal). -/
def registerFactFalse (e h : Expr) : GoalM Unit :=
  modify fun g => { g with factFalseReg := g.factFalseReg.push (e, h) }

/-- A proof of `e = True`, from the driver-registered fact proof `h : e` (see `registerFactTrue`).
This is what grind's core returns from its e-graph; the shim answers from the hypothesis. -/
def mkEqTrueProof (e : Expr) : GoalM Expr := do
  for (x, h) in (← get).factTrueReg do
    if x == e then return (← mkEqTrue h)
  throwError "egrind shim: no registered true-fact proof for{indentExpr e}"

/-- A proof of `e = False`, from the driver-registered fact proof `h : ¬e` (see `registerFactFalse`). -/
def mkEqFalseProof (e : Expr) : GoalM Expr := do
  for (x, h) in (← get).factFalseReg do
    if x == e then return (← mkEqFalse h)
  throwError "egrind shim: no registered false-fact proof for{indentExpr e}"

/-- Vendored verbatim from grind's `ProofUtil.lean` (`mkLetOfMap`): wraps `e` in `let`-bindings for
each `(key, fvar)` in `m`, abstracting the fvars. Used by AC's proof-context builder. -/
def mkLetOfMap {_ : Hashable α} {_ : BEq α} (m : Std.HashMap α Expr) (e : Expr)
    (varPrefix : Name) (varType : Expr) (toExpr : α → Expr) : Expr := Id.run do
  if m.isEmpty then
    return e
  else
    let as := m.toArray
    let mut e := e.abstract <| as.map (·.2)
    let mut i := as.size
    for (p, _) in as.reverse do
      e := mkLet (varPrefix.appendIndexAfter i) varType (toExpr p) e
      i := i - 1
    return e

end Egrind.Grind
