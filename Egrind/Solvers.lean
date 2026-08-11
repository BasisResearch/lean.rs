import Egrind.Grind.Order.Assert
import Lean.Elab.Tactic

/-!
# M3 driver — running grind's vendored Order solver on the shim

This is the **M3 spike driver** (`experiments/M3_SHIM_DESIGN.md`): it builds an order `Struct` by
hand for the goal's order type, turns each `≤`/`<` hypothesis into an `Order.Cnstr`, feeds them to
grind's *vendored, unchanged* `assertIneqTrue` (which runs the difference-logic core: adds edges,
detects a negative cycle, and calls `closeGoal` with a structurally-built `False` proof), then
hands that proof back to close the goal.

**What this proves for M3-B.** grind's theory-solver code runs verbatim against the shim's
`GoalM`/`Goal` — the interface reimplemented over egg + egrind's provenance — and produces a
kernel-checked, egg-oracle-free refutation. The proof comes entirely from `Init.Grind.Order`
lemmas (via the vendored `Order/Proof.lean`), so `#print axioms` shows no egg axiom.

**Scope (spike).** Pure preorders/partial/linear orders with **no offsets** (`ringId? := none`):
the difference-logic graph closes negative cycles like `a ≤ b, b ≤ c, c < a ⊢ False` and
transitive chains. grind's automatic structure detection (`Order/StructId.lean`, which pulls in
CommRing) is bypassed — the driver synthesizes the order instances directly. Offset/ring support
and the egg↔solver equality exchange (feeding egg's merges to the solver, and its `pushEq*` back
to egg) are the next steps, per the design doc.
-/

open Lean Meta
open Lean.Meta.Sym (ExprPtr)
open Egrind.Grind (GoalM Goal closeGoal)
open Egrind.Grind.Order

namespace Egrind

/-- Recognize an order constraint `a ≤ b` / `a < b` in a hypothesis type. -/
def parseOrderCnstr? (ty : Expr) : Option (CnstrKind × Expr × Expr) :=
  match ty.getAppFnArgs with
  | (``LE.le, #[_, _, a, b]) => some (.le, a, b)
  | (``LT.lt, #[_, _, a, b]) => some (.lt, a, b)
  | _ => none

/-- One parsed order hypothesis: the constraint kind, its two sides, the hypothesis type (the
constraint's denoting `Expr`), and the hypothesis proof. -/
structure OrderHyp where
  kind : CnstrKind
  a    : Expr
  b    : Expr
  e    : Expr          -- the hypothesis type `a ⋈ b`
  pf   : Expr          -- proof of `e`

/-- Collect the order hypotheses from the local context, and their common carrier type (all must
share it — a single `Struct`). Returns `none` if there are no order hypotheses. -/
def collectOrderHyps : MetaM (Option (Expr × Array OrderHyp)) := do
  let mut type? : Option Expr := none
  let mut hyps : Array OrderHyp := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let some (kind, a, b) := parseOrderCnstr? ty | continue
    let aty ← inferType a
    match type? with
    | some t => unless ← isDefEq t aty do continue
    | none   => type? := some aty
    hyps := hyps.push { kind, a, b, e := ty, pf := ldecl.toExpr }
  match type? with
  | some t => return some (t, hyps)
  | none   => return none

/-- Build an order `Struct` for `type` over the given atoms (its nodes), synthesizing the order
instances directly (bypassing grind's CommRing-coupled structure detection). Pure preorder: no
offsets/ring. Also returns the atom→`NodeId` map (structural), used to place constraints. -/
def buildStruct (type : Expr) (atoms : Array Expr) : GoalM (Nat × Std.HashMap Expr NodeId) := do
  let u ← getDecLevel type
  let leInst ← synthInstance (mkApp (mkConst ``LE [u]) type)
  let isPreorderInst ← synthInstance (mkApp2 (mkConst ``Std.IsPreorder [u]) type leInst)
  let ltInst? ← synthInstance? (mkApp (mkConst ``LT [u]) type)
  let lawfulOrderLTInst? ← match ltInst? with
    | some lt => synthInstance? (mkApp3 (mkConst ``Std.LawfulOrderLT [u]) type lt leInst)
    | none    => pure none
  let isPartialInst? ← synthInstance? (mkApp2 (mkConst ``Std.IsPartialOrder [u]) type leInst)
  let isLinearPreInst? ← synthInstance? (mkApp2 (mkConst ``Std.IsLinearPreorder [u]) type leInst)
  let leFn := mkApp2 (mkConst ``LE.le [u]) type leInst
  let ltFn? := ltInst?.map fun lt => mkApp2 (mkConst ``LT.lt [u]) type lt
  -- Nodes and the structural atom→id map; edges start empty.
  let mut nodes    : PArray Expr := {}
  let mut nodeMap  : PHashMap ExprPtr NodeId := {}
  let mut sources  : PArray (AssocList NodeId Weight) := {}
  let mut targets  : PArray (AssocList NodeId Weight) := {}
  let mut proofs   : PArray (AssocList NodeId ProofInfo) := {}
  let mut idOf     : Std.HashMap Expr NodeId := {}
  for h : i in [0:atoms.size] do
    let a := atoms[i]
    nodes   := nodes.push a
    nodeMap := nodeMap.insert { expr := a } i
    sources := sources.push .nil
    targets := targets.push .nil
    proofs  := proofs.push .nil
    idOf    := idOf.insert a i
  let s ← get'
  let id := s.structs.size
  let struct : Struct := {
    id, type, u, isPreorderInst, leInst, ltInst?, isPartialInst?, isLinearPreInst?,
    lawfulOrderLTInst?, ringId? := none, isCommRing := false, ringInst? := none,
    orderedRingInst? := none, leFn, ltFn?, nodes, nodeMap, sources, targets, proofs }
  modify' fun s => { s with structs := s.structs.push struct }
  return (id, idOf)

/-- The full solver run in `GoalM`: build the struct over all mentioned atoms, assert every
`trueHyps` constraint through grind's vendored `assertIneqTrue` (with `pf : e`) and every
`falseHyps` constraint through `assertIneqFalse` (with `pf : ¬e`, for goal negation), and return
the solver's `False` proof if it closed the goal. -/
def runOrderSolver (type : Expr) (trueHyps falseHyps : Array OrderHyp) : GoalM (Option Expr) := do
  -- Distinct atoms (structural), in first-seen order, over both constraint sets.
  let mut atoms : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  for h in trueHyps ++ falseHyps do
    for e in #[h.a, h.b] do
      unless seen.contains e do seen := seen.insert e; atoms := atoms.push e
  let (structId, idOf) ← buildStruct type atoms
  for h in trueHyps do
    let some cu := idOf[h.a]? | continue
    let some cv := idOf[h.b]? | continue
    let c : Cnstr NodeId := { kind := h.kind, u := cu, v := cv, k := 0, e := h.e, h? := none }
    let he ← mkEqTrue h.pf            -- `he : (a ⋈ b) = True`
    OrderM.run structId (assertIneqTrue c h.e he)
  for h in falseHyps do
    let some cu := idOf[h.a]? | continue
    let some cv := idOf[h.b]? | continue
    let c : Cnstr NodeId := { kind := h.kind, u := cu, v := cv, k := 0, e := h.e, h? := none }
    let he ← mkEqFalse h.pf           -- `he : (a ⋈ b) = False`  (from `h.pf : ¬ (a ⋈ b)`)
    OrderM.run structId (assertIneqFalse c h.e he)
  return (← getThe Goal).falseProof?

/-- Try to close `goal` with grind's vendored Order solver on the shim. Two shapes:
- the goal is `False` (or unrelated): assert the hypotheses and refute directly;
- the goal is itself an order constraint `a ⋈ c`: prove it by **contradiction** — assume `¬(a ⋈ c)`
  (fed to `assertIneqFalse`, which the linear-order solver turns into the reversed strict edge),
  derive `False`, and close via `Classical.byContradiction`.
Returns `true` (and assigns the goal) on success; `false` if the solver derived no contradiction. -/
def trySolveOrder (goal : MVarId) : MetaM Bool := goal.withContext do
  let some (type, hyps) ← collectOrderHyps | return false
  if hyps.isEmpty then return false
  let target ← instantiateMVars (← goal.getType)
  -- Goal is an order constraint of the same carrier: prove by refuting its negation.
  if let some (kind, a, b) := parseOrderCnstr? target then
    if ← isDefEq (← inferType a) type then
      let notP := mkNot target
      let lam? ← withLocalDeclD `hneg notP fun hfv => do
        let falseHyp : OrderHyp := { kind, a, b, e := target, pf := hfv }
        let (fp?, _) ← (runOrderSolver type hyps #[falseHyp]).run
        match fp? with
        | some fp => return some (← mkLambdaFVars #[hfv] fp)   -- `: ¬P → False`
        | none    => return none
      let some lam := lam? | return false
      goal.assign (← mkAppOptM ``Classical.byContradiction #[some target, some lam])
      return true
  -- Otherwise: refute directly (goal is `False`, or closed via `False.elim`).
  let (fp?, _) ← (runOrderSolver type hyps #[]).run
  let some falseProof := fp? | return false
  if ← isDefEq target (mkConst ``False) then
    goal.assign (← mkExpectedTypeHint falseProof target)
  else
    goal.assign (← mkAppOptM ``False.elim #[target, falseProof])
  return true

/-- Spike tactic: close a goal with grind's vendored Order theory solver on the egg-backed shim. -/
elab "egrind_order" : tactic => do
  let goal ← Elab.Tactic.getMainGoal
  unless ← trySolveOrder goal do
    throwError "egrind_order: the Order solver derived no contradiction"

end Egrind
