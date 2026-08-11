import Egrind.Grind.Order.Assert
import Egrind.Reify
import Egrind.Reconstruct
import EGraph
import EggExpl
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

**egg↔solver equality exchange (implemented).** The solver does not just run standalone: the
driver reifies the order atoms onto egrind's egg e-graph, asserts the goal's equality hypotheses,
and **saturates**, so egg computes congruence closure (e.g. `x = y ⊢ f x = f y`). Every atom pair
egg then merges is fed to the Order solver as a pair of equality edges (`le_of_eq_1`/`le_of_eq_2`),
justified by the equality proof **reconstructed from egg's explanation** (M1.B). So a refutation can
route through an egg-derived equality, and the final `False` proof fuses the Order lemmas with
egg's reconstructed equality chain — still kernel-checked, still no oracle.

**Scope (spike).** Pure preorders/partial/linear orders with **no offsets** (`ringId? := none`):
the difference-logic graph closes negative cycles like `a ≤ b, b ≤ c, c < a ⊢ False`, transitive
chains, and cycles that need an egg-derived equality. grind's automatic structure detection
(`Order/StructId.lean`, which pulls in CommRing) is bypassed — the driver synthesizes the order
instances directly. Offset/ring support and feeding the solver's own `pushEq*` back into egg (the
reverse direction) remain the next steps, per the design doc.
-/

open Lean Meta
open Lean.Meta.Sym (ExprPtr)
open Egrind.Grind (GoalM Goal closeGoal)
open Egrind.Grind.Order

namespace Egrind

/-- A default `Sexp` handle, so `Array Sexp` supports `!`-indexing (the fallback is never reached —
every index is in bounds). -/
instance : Inhabited Sexp := ⟨Sexp.atom "_"⟩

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

/-- Collect the equality hypotheses `a = b` from the local context, as `(a, b, proof)`. These
seed egg's congruence closure for the equality exchange. -/
def collectEqHyps : MetaM (Array (Expr × Expr × Expr)) := do
  let mut out : Array (Expr × Expr × Expr) := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, a, b) := ty.eq? then
      out := out.push (a, b, ldecl.toExpr)
  return out

/-- The egg↔solver equality exchange. Reify the order `atoms` onto one egg e-graph, assert the
equality hypotheses as ground rewrites, saturate (egg computes congruence closure), then for every
atom pair egg has merged, reconstruct the equality proof from egg's explanation (M1.B). Returns,
per merged pair, `(i, j, atoms[i], atoms[j], proof : atoms[i] = atoms[j])` with `i`/`j` the atoms'
indices (which are their `NodeId`s in the struct built over the same array). No egg oracle: the
proof is replayed onto the real terms and kernel-checked. -/
def eggEqualAtomPairs (atoms : Array Expr) (eqHyps : Array (Expr × Expr × Expr)) :
    MetaM (Array (Nat × Nat × Expr × Expr × Expr)) := do
  if atoms.size < 2 then return #[]
  let eg ← EGraph.new
  -- Reify atoms and the equality-hypothesis sides on one shared atom table.
  let ((atomS, hypS), _) ← ReifyM.run do
    let atomS ← atoms.mapM Egrind.reify
    let hypS ← eqHyps.mapM fun (a, b, _) => do pure (← Egrind.reify a, ← Egrind.reify b)
    pure (atomS, hypS)
  for s in atomS do eg.add s
  -- Assert each equality hypothesis as a named ground rewrite; record its proof for reconstruction.
  let mut hypProofs : Std.HashMap String Expr := {}
  for h : k in [0:eqHyps.size] do
    let (_, _, pf) := eqHyps[k]
    let (sa, sb) := hypS[k]!
    let nm := s!"eqhyp{k}"
    eg.add sa; eg.add sb; eg.assert nm sa sb
    hypProofs := hypProofs.insert nm pf
  eg.saturate
  -- Every atom pair egg merged becomes an equality edge for the solver.
  let mut out : Array (Nat × Nat × Expr × Expr × Expr) := #[]
  for i in [0:atoms.size] do
    for j in [i+1:atoms.size] do
      if ← eg.are_equal atomS[i]! atomS[j]! then
        let expl ← eg.explain atomS[i]! atomS[j]!
        let (cur, proof) ← reconstruct atoms[i]! expl hypProofs   -- proof : atoms[i] = cur
        if ← isDefEq cur atoms[j]! then
          out := out.push (i, j, atoms[i]!, atoms[j]!, ← mkExpectedTypeHint proof (← mkEq atoms[i]! atoms[j]!))
  return out

/-- Feed an egg-derived equality `a = b` (with `u`/`v` their `NodeId`s) to the Order solver as the
pair of edges `a ≤ b` and `b ≤ a` (grind's `processNewEq` core, non-ring branch). -/
def assertEqEdges (u v : NodeId) (a b h : Expr) : OrderM Unit := do
  let h₁ := mkApp3 (← mkLePreorderPrefix ``Grind.Order.le_of_eq_1) a b h
  let h₂ := mkApp3 (← mkLePreorderPrefix ``Grind.Order.le_of_eq_2) a b h
  addEdge u v {} h₁
  addEdge v u {} h₂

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
`falseHyps` constraint through `assertIneqFalse` (with `pf : ¬e`, for goal negation), then run the
**egg↔solver equality exchange** — feed every atom pair egg merges (given the equality hypotheses
`eqHyps`) to the solver as equality edges — and return the solver's `False` proof if it closed. -/
def runOrderSolver (type : Expr) (trueHyps falseHyps : Array OrderHyp)
    (eqHyps : Array (Expr × Expr × Expr)) : GoalM (Option Expr) := do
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
  -- Equality exchange: egg's congruence merges become order equality edges (indices are NodeIds).
  for (i, j, a, b, proof) in ← eggEqualAtomPairs atoms eqHyps do
    OrderM.run structId (assertEqEdges i j a b proof)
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
  let eqHyps ← collectEqHyps
  let target ← instantiateMVars (← goal.getType)
  -- Goal is an equality `a = b` of the carrier: the solver may *derive* it (antisymmetry,
  -- `a ≤ b, b ≤ a ⊢ a = b`) and hand it back via `pushEq` — the reverse exchange direction.
  if let some (_, a, b) := target.eq? then
    if ← isDefEq (← inferType a) type then
      let (_, gst) ← (runOrderSolver type hyps #[] eqHyps).run
      for (x, y, pf) in gst.pushedEqs do
        if (← isDefEq x a) && (← isDefEq y b) then
          goal.assign (← mkExpectedTypeHint pf target); return true
        if (← isDefEq x b) && (← isDefEq y a) then
          goal.assign (← mkExpectedTypeHint (← mkEqSymm pf) target); return true
      return false
  -- Goal is an order constraint of the same carrier: prove by refuting its negation.
  if let some (kind, a, b) := parseOrderCnstr? target then
    if ← isDefEq (← inferType a) type then
      let notP := mkNot target
      let lam? ← withLocalDeclD `hneg notP fun hfv => do
        let falseHyp : OrderHyp := { kind, a, b, e := target, pf := hfv }
        let (fp?, _) ← (runOrderSolver type hyps #[falseHyp] eqHyps).run
        match fp? with
        | some fp => return some (← mkLambdaFVars #[hfv] fp)   -- `: ¬P → False`
        | none    => return none
      let some lam := lam? | return false
      goal.assign (← mkAppOptM ``Classical.byContradiction #[some target, some lam])
      return true
  -- Otherwise: refute directly (goal is `False`, or closed via `False.elim`).
  let (fp?, _) ← (runOrderSolver type hyps #[] eqHyps).run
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
