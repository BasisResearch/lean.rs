import Egrind.Grind.Order.Assert
import Egrind.Grind.AC.Eq
import Egrind.Grind.AC.Internalize
import Egrind.Grind.Arith.CommRing.EqCnstr
import Egrind.Grind.Arith.CommRing.Internalize
import Egrind.Grind.Arith.Linear.Search
import Egrind.Grind.Arith.Linear.IneqCnstr
import Egrind.Grind.Arith.Linear.Internalize
import Egrind.Grind.Arith.Linear.PropagateEq
import Egrind.Grind.Arith.Cutsat.Search
import Egrind.Grind.Arith.Cutsat.EqCnstr
import Egrind.Grind.Arith.Cutsat.LeCnstr
import Egrind.Reify
import Egrind.Reconstruct
import Egrind.Rules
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

/-- Collect positive and negated order hypotheses from the local context, and their common carrier
type (all must share it — a single `Struct`). -/
def collectOrderHyps : MetaM (Option (Expr × Array OrderHyp × Array OrderHyp)) := do
  let mut type? : Option Expr := none
  let mut trueHyps : Array OrderHyp := #[]
  let mut falseHyps : Array OrderHyp := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let (eqTrue, e, kind, a, b) ← match parseOrderCnstr? ty with
      | some (kind, a, b) => pure (true, ty, kind, a, b)
      | none =>
        let some inner := ty.not? | continue
        let some (kind, a, b) := parseOrderCnstr? inner | continue
        pure (false, inner, kind, a, b)
    let aty ← inferType a
    match type? with
    | some t => unless ← isDefEq t aty do continue
    | none   => type? := some aty
    let hyp : OrderHyp := { kind, a, b, e, pf := ldecl.toExpr }
    if eqTrue then trueHyps := trueHyps.push hyp else falseHyps := falseHyps.push hyp
  match type? with
  | some t => return some (t, trueHyps, falseHyps)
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
    (eqHyps : Array (Expr × Expr × Expr)) (provePath? : Option (Expr × Expr) := none) :
    GoalM (Option Expr × Option Expr) := do
  -- Distinct atoms (structural), in first-seen order, over both constraint sets.
  let mut atoms : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  for h in trueHyps ++ falseHyps do
    for e in #[h.a, h.b] do
      unless seen.contains e do seen := seen.insert e; atoms := atoms.push e
  if let some (a, b) := provePath? then
    for e in #[a, b] do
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
  let pathProof? ← match provePath? with
    | some (a, b) =>
      let some u := idOf[a]? | pure none
      let some v := idOf[b]? | pure none
      OrderM.run structId do
        if (← getProof? u v).isSome then pure (some (← mkProofForPath u v))
        else pure none
    | none => pure none
  return ((← getThe Goal).falseProof?, pathProof?)

/-- Try to close `goal` with grind's vendored Order solver on the shim. Two shapes:
- the goal is `False` (or unrelated): assert the hypotheses and refute directly;
- the goal is itself an order constraint `a ⋈ c`: prove it by **contradiction** — assume `¬(a ⋈ c)`
  (fed to `assertIneqFalse`, which the linear-order solver turns into the reversed strict edge),
  derive `False`, and close via `Classical.byContradiction`.
Returns `true` (and assigns the goal) on success; `false` if the solver derived no contradiction. -/
def trySolveOrder (goal : MVarId) : MetaM Bool := goal.withContext do
  let some (type, trueHyps, falseHyps) ← collectOrderHyps | return false
  if trueHyps.isEmpty && falseHyps.isEmpty then return false
  let eqHyps ← collectEqHyps
  let target ← instantiateMVars (← goal.getType)
  -- Goal is an equality `a = b` of the carrier: the solver may *derive* it (antisymmetry,
  -- `a ≤ b, b ≤ a ⊢ a = b`) and hand it back via `pushEq` — the reverse exchange direction.
  if let some (_, a, b) := target.eq? then
    if ← isDefEq (← inferType a) type then
      let ((_, _), gst) ← (runOrderSolver type trueHyps falseHyps eqHyps).run
      for (x, y, pf) in gst.pushedEqs do
        if (← isDefEq x a) && (← isDefEq y b) then
          goal.assign (← mkExpectedTypeHint pf target); return true
        if (← isDefEq x b) && (← isDefEq y a) then
          goal.assign (← mkExpectedTypeHint (← mkEqSymm pf) target); return true
      return false
  -- Goal is an order constraint of the same carrier: prove by refuting its negation.
  if let some (kind, a, b) := parseOrderCnstr? target then
    if ← isDefEq (← inferType a) type then
      let ((_, pathProof?), _) ←
        (runOrderSolver type trueHyps falseHyps eqHyps (some (a, b))).run
      if let some pf := pathProof? then
        if ← isDefEq (← inferType pf) target then
          goal.assign (← mkExpectedTypeHint pf target)
          return true
      let notP := mkNot target
      let lam? ← withLocalDeclD `hneg notP fun hfv => do
        let falseHyp : OrderHyp := { kind, a, b, e := target, pf := hfv }
        let ((fp?, _), _) ←
          (runOrderSolver type trueHyps (falseHyps.push falseHyp) eqHyps).run
        match fp? with
        | some fp => return some (← mkLambdaFVars #[hfv] fp)   -- `: ¬P → False`
        | none    => return none
      let some lam := lam? | return false
      goal.assign (← mkAppOptM ``Classical.byContradiction #[some target, some lam])
      return true
  -- Otherwise: refute directly (goal is `False`, or closed via `False.elim`).
  let ((fp?, _), _) ← (runOrderSolver type trueHyps falseHyps eqHyps).run
  let some falseProof := fp? | return false
  if ← isDefEq target (mkConst ``False) then
    goal.assign (← mkExpectedTypeHint falseProof target)
  else
    goal.assign (← mkAppOptM ``False.elim #[target, falseProof])
  return true

/-- The equalities grind's Order solver **derives** from the current context (antisymmetry via
`pushEq`), with their proofs — the reverse solver→egg exchange direction (M8). `egrindCore`
asserts them as hypotheses, so egg's congruence closure (and every other solver) builds on them:
`x ≤ y, y ≤ x ⊢ f x = f y` closes by deriving `x = y` here and congruence in egg. -/
def orderDerivedEqs (goal : MVarId) : MetaM (Array (Expr × Expr × Expr)) := goal.withContext do
  let some (type, trueHyps, falseHyps) ← collectOrderHyps | return #[]
  if trueHyps.isEmpty && falseHyps.isEmpty then return #[]
  let eqHyps ← collectEqHyps
  let ((_, _), gst) ← (runOrderSolver type trueHyps falseHyps eqHyps).run
  return gst.pushedEqs

/-- Spike tactic: close a goal with grind's vendored Order theory solver on the egg-backed shim. -/
elab "egrind_order" : tactic => do
  let goal ← Elab.Tactic.getMainGoal
  unless ← trySolveOrder goal do
    throwError "egrind_order: the Order solver derived no contradiction"

/-!
## M3 AC driver — grind's vendored AC (associative-commutative) solver on the shim

The AC slice (`Egrind.Grind.AC.*`) runs grind's **vendored, unchanged** Knuth–Bendix completion
core against the shim. The driver mirrors the Order one, adapted to AC's driver-fed API:

- **internalize** each side of the equalities/disequalities it feeds, so AC recognizes the operator
  (`getOpId?` synthesizes the `Std.Associative`/`Commutative`/… instances) and reifies terms into
  `AC.Seq`;
- **register the proof** of each fed (dis)equality in the shim, then feed it via
  `processNewEq`/`processNewDiseq`. When AC's proof core later closes on a `.core` step it asks the
  shim for that proof back (`mkEqProof`/`mkDiseqProof`) — the hypothesis or negated-goal term — so
  the closing `False`/equality proof is built from `Init.Grind.AC` lemmas with **no egg oracle**;
- **`check`** runs completion to fixpoint: it orients equations into a basis by superposition,
  simplifies disequalities against it, and calls `closeGoal` when a disequality's two sides
  normalize to the same `AC.Seq` (or propagates a derived equality).

**Scope (spike).** Goals whose relevant (dis)equalities have both sides built from a single AC
operator — commutativity, associativity, and rewriting-modulo-AC from equality hypotheses. Feeding
atomic-sided equations (where one side is an operand, not an operator application) needs grind's
core `markTerm` linking, which the shim stubs; that is the next step, alongside the egg↔AC exchange.
-/

/-- One AC equality/disequality fed to the solver: the two sides and a proof (`h : a = b` for the
equality collector, `h : a ≠ b` for the disequality collector). -/
structure ACHyp where
  a : Expr
  b : Expr
  h : Expr

/-- Recognize a disequality hypothesis type `a ≠ b` (either `Ne a b` or `¬ (a = b)`). -/
def parseDiseq? (ty : Expr) : Option (Expr × Expr) :=
  match ty.getAppFnArgs with
  | (``Ne, #[_, a, b]) => some (a, b)
  | (``Not, #[p]) => match p.eq? with
    | some (_, a, b) => some (a, b)
    | none => none
  | _ => none

/-- Collect the equality (`a = b`) and disequality (`a ≠ b`) hypotheses from the local context, each
with its proof term — the facts the AC solver consumes. -/
def collectACHyps : MetaM (Array ACHyp × Array ACHyp) := do
  let mut eqs : Array ACHyp := #[]
  let mut diseqs : Array ACHyp := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, a, b) := ty.eq? then
      eqs := eqs.push { a, b, h := ldecl.toExpr }
    else if let some (a, b) := parseDiseq? ty then
      diseqs := diseqs.push { a, b, h := ldecl.toExpr }
  return (eqs, diseqs)

open Egrind.Grind.AC (internalize processNewEq processNewDiseq check)
open Egrind.Grind (registerEqProof registerDiseqProof registerFactTrue registerFactFalse)

/-- Run grind's vendored AC completion in `GoalM`: internalize + feed every equality and
disequality (registering each proof), then run `check` to fixpoint. Returns the solver's `False`
proof if a disequality collapsed (the goal is closed by refutation). -/
def runACSolver (eqs diseqs : Array ACHyp) : GoalM (Option Expr) := do
  -- Persistent hash-consing so `mkVar` unifies structurally-equal terms across sources (the
  -- neutral element `0` from the `LawfulIdentity` instance vs. the goal's `0`).
  Egrind.Grind.enableHashCons
  -- Pass 1: internalize every side of every fact first, so each AC operator is detected and every
  -- operand — including an atomic side like `c` in `a + b = c`, which becomes an AC variable only
  -- because it also appears as an operand of `+` in another fact — is a known variable before any
  -- equation is fed (`processNewEq`/`withExprs` skips a fact whose sides aren't yet internalized).
  for p in eqs ++ diseqs do
    internalize p.a none; internalize p.b none
  -- Pass 2: register each proof, then feed the fact to completion.
  for e in eqs do
    registerEqProof e.a e.b e.h
    processNewEq e.a e.b
  for d in diseqs do
    registerDiseqProof d.a d.b d.h
    processNewDiseq d.a d.b
  discard <| check
  return (← get).falseProof?

/-- Try to close `goal` with grind's vendored AC solver on the shim.
- An **equality** goal `a = b` (of an AC type) is proved by refuting `¬(a = b)`: feed it as an extra
  disequality, let completion collapse it, and close via `Classical.byContradiction`.
- Otherwise (goal is `False`, or unrelated) refute directly from the context's (dis)equalities. -/
def trySolveAC (goal : MVarId) : MetaM Bool := goal.withContext do
  let (eqs, diseqs) ← collectACHyps
  let target ← instantiateMVars (← goal.getType)
  if let some (_, a, b) := target.eq? then
    let notP := mkNot target
    let lam? ← withLocalDeclD `hneg notP fun hfv => do
      let diseqs' := diseqs.push { a, b, h := hfv }
      let (fp?, _) ← (runACSolver eqs diseqs').run
      match fp? with
      | some fp => return some (← mkLambdaFVars #[hfv] fp)   -- `: ¬(a = b) → False`
      | none    => return none
    let some lam := lam? | return false
    goal.assign (← mkAppOptM ``Classical.byContradiction #[some target, some lam])
    return true
  let (fp?, _) ← (runACSolver eqs diseqs).run
  let some falseProof := fp? | return false
  if ← isDefEq target (mkConst ``False) then
    goal.assign (← mkExpectedTypeHint falseProof target)
  else
    goal.assign (← mkAppOptM ``False.elim #[target, falseProof])
  return true

/-- Spike tactic: close a goal with grind's vendored AC theory solver on the egg-backed shim. -/
elab "egrind_ac" : tactic => do
  let goal ← Elab.Tactic.getMainGoal
  unless ← trySolveAC goal do
    throwError "egrind_ac: the AC solver derived no contradiction"

/-!
## M3 CommRing driver — grind's vendored commutative-ring solver on the shim

The ring slice (`Egrind.Grind.Arith.CommRing.*`) runs grind's **vendored, unchanged** Gröbner/
Buchberger completion core against the shim. The driver is the AC one, adapted to the ring API:

- **internalize** each side of the fed (dis)equalities. CommRing's `internalize` runs grind's own
  structure detection (`RingId`): it synthesizes the `CommRing`/`Ring`/`Semiring`/`IsCharP`/… instances
  for the operand type (`Int`, `Rat`, any `CommRing`) and reifies the term into a `Poly`. (Unlike
  Order, the driver does *not* hand-build the structure — the vendored detection works over the shim.)
- **register the proof** of each fed fact, then feed it via `processNewEq`/`processNewDiseq`. The
  proof-certificate core (`Proof`) closes a `.core` step by asking the shim for that fed proof back
  (`mkEqProof`/`mkDiseqProof`), so the final `False` term is built from `Init.Grind.Ring` lemmas +
  the polynomial certificate — **no egg oracle**.
- **`check`** runs completion to fixpoint (orient equations into a Gröbner basis by superposition,
  reduce disequalities against it) and calls `closeGoal` when a disequality's `lhs - rhs` polynomial
  reduces to `0`.

**Scope (spike).** Commutative-ring equalities provable by polynomial identity — distributivity,
factoring, `(a+b)^2 = a^2+2ab+b^2`, and rewriting from ring-equation hypotheses — over `Int` (and any
`CommRing`). Field/inverse reasoning is vendored but not exercised (its `pushNewFact` path is stubbed). -/

/-- Run grind's vendored CommRing completion in `GoalM`: internalize + feed every equality and
disequality (registering each proof), then run `check` to fixpoint. Returns the solver's `False`
proof if the goal closed by refutation. -/
def runRingSolver (eqs diseqs : Array ACHyp) : GoalM (Option Expr) := do
  for p in eqs ++ diseqs do
    Egrind.Grind.Arith.CommRing.internalize p.a none
    Egrind.Grind.Arith.CommRing.internalize p.b none
  for e in eqs do
    registerEqProof e.a e.b e.h
    Egrind.Grind.Arith.CommRing.processNewEq e.a e.b
  for d in diseqs do
    registerDiseqProof d.a d.b d.h
    Egrind.Grind.Arith.CommRing.processNewDiseq d.a d.b
  discard <| Egrind.Grind.Arith.CommRing.check
  return (← get).falseProof?

/-- Try to close `goal` with grind's vendored CommRing solver on the shim (same two shapes as the AC
driver: an equality goal is proved by refuting its negation; otherwise refute directly). -/
def trySolveRing (goal : MVarId) : MetaM Bool := goal.withContext do
  let (eqs, diseqs) ← collectACHyps
  let target ← instantiateMVars (← goal.getType)
  if let some (_, a, b) := target.eq? then
    let notP := mkNot target
    let lam? ← withLocalDeclD `hneg notP fun hfv => do
      let (fp?, _) ← (runRingSolver eqs (diseqs.push { a, b, h := hfv })).run
      match fp? with
      | some fp => return some (← mkLambdaFVars #[hfv] fp)
      | none    => return none
    let some lam := lam? | return false
    goal.assign (← mkAppOptM ``Classical.byContradiction #[some target, some lam])
    return true
  let (fp?, _) ← (runRingSolver eqs diseqs).run
  let some falseProof := fp? | return false
  if ← isDefEq target (mkConst ``False) then
    goal.assign (← mkExpectedTypeHint falseProof target)
  else
    goal.assign (← mkAppOptM ``False.elim #[target, falseProof])
  return true

/-- Spike tactic: close a goal with grind's vendored CommRing theory solver on the egg-backed shim. -/
elab "egrind_ring" : tactic => do
  let goal ← Elab.Tactic.getMainGoal
  unless ← trySolveRing goal do
    throwError "egrind_ring: the CommRing solver derived no contradiction"

/-!
## M3 linarith driver — grind's vendored linear-arithmetic solver on the shim

The linarith slice (`Egrind.Grind.Arith.Linear.*`) runs grind's **vendored, unchanged**
Fourier–Motzkin search over ordered `IntModule`s/rings against the shim. The driver feeds ordering
facts and refutes:

- each ordering fact `a ≤ b` / `a < b` (or a negated one `¬(a ≤ b)`) is fed via `propagateIneq`,
  which runs grind's own structure detection (`StructId` synthesizes the `OrderedAdd`/`IsPreorder`/…
  instances for the operand type) and asserts the (reified) linear constraint;
- **register the proof** of each fed fact — `h : e` for a true fact, `h : ¬e` for a false one — so
  the search's proof core can read it back (`mkEqTrueProof`/`mkEqFalseProof`); the closing `False`
  term is a Farkas-style nonnegative combination over `Init.Grind.Ordered` lemmas — no egg oracle;
- **`check`** runs the search; on an unsatisfiable constraint set it calls `closeGoal`.

**Scope (spike).** Linear-arithmetic goals over `Int` (and ordered comm rings): transitivity, bound
combination, and refutation of an inconsistent ordering-hypothesis set. -/

/-- One ordering fact fed to linarith: the ordering term `e` (`a ≤ b`/`a < b`), whether it is fed as
true (`eqTrue`) or false, and its proof (`h : e` if `eqTrue`, else `h : ¬e`). -/
structure OrdFact where
  e      : Expr
  eqTrue : Bool
  h      : Expr

/-- Collect `Dvd.dvd` facts (both polarities) for the cutsat feed — the vendored
`propagateNatDvd`/`propagateIntDvd` read polarity off `isEqTrue/isEqFalse`. -/
def collectDvdFacts : MetaM (Array OrdFact) := do
  let mut out : Array OrdFact := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``Dvd.dvd 4 then
      out := out.push { e := ty, eqTrue := true, h := ldecl.toExpr }
    else if ty.isAppOfArity ``Not 1 && ty.appArg!.isAppOfArity ``Dvd.dvd 4 then
      out := out.push { e := ty.appArg!, eqTrue := false, h := ldecl.toExpr }
  return out

/-- Collect ordering facts from the local context: `a ≤ b`/`a < b` hypotheses (true) and their
negations `¬(a ≤ b)` (false). -/
def collectOrdFacts : MetaM (Array OrdFact) := do
  let mut out : Array OrdFact := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if (parseOrderCnstr? ty).isSome then
      out := out.push { e := ty, eqTrue := true, h := ldecl.toExpr }
    else if ty.isAppOfArity ``Not 1 then
      let inner := ty.appArg!
      if (parseOrderCnstr? inner).isSome then
        out := out.push { e := inner, eqTrue := false, h := ldecl.toExpr }
  return out

open Egrind.Grind.Arith.Linear (propagateIneq) in
/-- Run grind's vendored linarith search in `GoalM`: feed ordering and module equality facts, then
run `check`. Returns the search's `False` proof if the set was unsatisfiable. -/
def runLinarithSolver (facts : Array OrdFact) (eqs diseqs : Array ACHyp := #[]) :
    GoalM (Option Expr) := do
  Egrind.Grind.enableHashCons
  -- grind hash-conses the complete goal before the pointer-keyed solver sees it. Recreate that
  -- invariant in one persistent pass over the feed; per-variable structural scans are quadratic.
  let facts ← facts.mapM fun f =>
    return { f with e := (← Egrind.Grind.shareCommon f.e) }
  let eqs ← eqs.mapM fun c => do
    let a ← Egrind.Grind.shareCommon c.a
    let b ← Egrind.Grind.shareCommon c.b
    return { c with a, b }
  let diseqs ← diseqs.mapM fun c => do
    let a ← Egrind.Grind.shareCommon c.a
    let b ← Egrind.Grind.shareCommon c.b
    return { c with a, b }
  for f in facts do
    if f.eqTrue then registerFactTrue f.e f.h else registerFactFalse f.e f.h
    propagateIneq f.e f.eqTrue
  for c in eqs ++ diseqs do
    -- Linear internalization ignores arithmetic terms with no enclosing proposition. Supply
    -- their actual equality as the non-arithmetic parent, as grind's core traversal does.
    let parent ← mkEq c.a c.b
    Egrind.Grind.Arith.Linear.internalize c.a (some parent)
    Egrind.Grind.Arith.Linear.internalize c.b (some parent)
  let hasNatModule ← (eqs ++ diseqs).anyM fun c => do
    return (← Egrind.Grind.Arith.Linear.getTermNatStructId? c.a).isSome ||
      (← Egrind.Grind.Arith.Linear.getTermNatStructId? c.b).isSome
  if hasNatModule then
    for c in eqs ++ diseqs do
      Egrind.Grind.Arith.Linear.internalizeNatModuleTerm c.a
      Egrind.Grind.Arith.Linear.internalizeNatModuleTerm c.b
    for d in diseqs do
      for e in eqs do
        if ← Egrind.Grind.isInconsistent then break
        if let some h₁ ← Egrind.Grind.Arith.Linear.proveNatModuleEq? d.a e.a then
          if let some h₂ ← Egrind.Grind.Arith.Linear.proveNatModuleEq? e.b d.b then
            Egrind.Grind.closeGoal <| mkApp d.h (← mkEqTrans h₁ (← mkEqTrans e.h h₂))
            break
        if let some h₁ ← Egrind.Grind.Arith.Linear.proveNatModuleEq? d.a e.b then
          if let some h₂ ← Egrind.Grind.Arith.Linear.proveNatModuleEq? e.a d.b then
            Egrind.Grind.closeGoal <| mkApp d.h
              (← mkEqTrans h₁ (← mkEqTrans (← mkEqSymm e.h) h₂))
            break
  if ← Egrind.Grind.isInconsistent then return (← get).falseProof?
  for e in eqs do
    registerEqProof e.a e.b e.h
    Egrind.Grind.Arith.Linear.processNewEq e.a e.b
  for d in diseqs do
    registerDiseqProof d.a d.b d.h
    Egrind.Grind.Arith.Linear.processNewDiseq d.a d.b
  discard <| Egrind.Grind.Arith.Linear.check
  return (← get).falseProof?

/-- Try to close `goal` with grind's vendored linarith solver on the shim. An ordering goal `a ⋈ b`
is proved by refuting its negation (fed as a false fact); otherwise the context's ordering facts are
refuted directly. -/
def trySolveLinarith (goal : MVarId) : MetaM Bool := goal.withContext do
  let facts ← collectOrdFacts
  let (eqs, diseqs) ← collectACHyps
  let target ← instantiateMVars (← goal.getType)
  if (parseOrderCnstr? target).isSome then
    let notP := mkNot target
    let lam? ← withLocalDeclD `hneg notP fun hfv => do
      let facts' := facts.push { e := target, eqTrue := false, h := hfv }
      let (fp?, _) ← (runLinarithSolver facts' eqs diseqs).run
      match fp? with
      | some fp => return some (← mkLambdaFVars #[hfv] fp)
      | none    => return none
    let some lam := lam? | return false
    goal.assign (← mkAppOptM ``Classical.byContradiction #[some target, some lam])
    return true
  if let some (_, a, b) := target.eq? then
    let notP := mkNot target
    let lam? ← withLocalDeclD `hneg notP fun hfv => do
      let (fp?, _) ← (runLinarithSolver facts eqs (diseqs.push { a, b, h := hfv })).run
      match fp? with
      | some fp => return some (← mkLambdaFVars #[hfv] fp)
      | none => return none
    let some lam := lam? | return false
    goal.assign (← mkAppOptM ``Classical.byContradiction #[some target, some lam])
    return true
  if facts.isEmpty && eqs.isEmpty && diseqs.isEmpty then return false
  let (fp?, _) ← (runLinarithSolver facts eqs diseqs).run
  let some falseProof := fp? | return false
  if ← isDefEq target (mkConst ``False) then
    goal.assign (← mkExpectedTypeHint falseProof target)
  else
    goal.assign (← mkAppOptM ``False.elim #[target, falseProof])
  return true

/-- Equalities derived by linarith without closing the goal. These are fed back to egg and the
other solvers by `egrindCore`. -/
def linarithDerivedEqs (goal : MVarId) : MetaM (Array (Expr × Expr × Expr)) := goal.withContext do
  let facts ← collectOrdFacts
  let (eqs, diseqs) ← collectACHyps
  if facts.isEmpty && eqs.isEmpty && diseqs.isEmpty then return #[]
  let (_, gst) ← (runLinarithSolver facts eqs diseqs).run
  return gst.pushedEqs

/-- Spike tactic: close a goal with grind's vendored linarith theory solver on the egg-backed shim. -/
elab "egrind_linarith" : tactic => do
  let goal ← Elab.Tactic.getMainGoal
  unless ← trySolveLinarith goal do
    throwError "egrind_linarith: the linarith solver derived no contradiction"

/-!
## M3 cutsat driver — grind's vendored integer-linear-arithmetic solver on the shim

The cutsat slice (`Egrind.Grind.Arith.Cutsat.*`) runs grind's **vendored, unchanged** integer
decision procedure (Omega-style: tight bounds, divisibility, branch/resolve) against the shim.
Unlike linarith (rational Fourier–Motzkin), cutsat is complete for `Int`: it refutes goals like
`2*x = 1` that have no *integer* solution. The driver feeds ordering + equality/disequality facts
(registering each proof for `mkEqTrueProof`/`mkEqFalseProof`/`mkEqProof`), then runs `check`. -/

/-- Normalize an `Int` ordering fact `a ⋈ b` to cutsat's expected `(a - b) ⋈ 0` form, carrying the
proof through (`Int.sub_nonpos_of_le`/`sub_neg_of_lt` for a true fact; the contrapositive via
`Int.le_of_sub_nonpos`/`lt_of_sub_neg` for a false one). grind's core normalizer does this before a
fact reaches cutsat's `Int`-direct propagator (`toPolyLe?` requires the RHS to be the literal `0`);
egrind's shim stubs that normalizer, so the driver does it. Non-`Int` facts pass through unchanged. -/
def normOrdFact (o : OrdFact) : MetaM OrdFact := do
  let some (kind, a, b) := parseOrderCnstr? o.e | return o
  unless ← isDefEq (← inferType a) (mkConst ``Int) do return o
  let ab ← mkAppM ``HSub.hSub #[a, b]
  let zero := mkIntLit 0
  let e' ← match kind with
    | .le => mkAppM ``LE.le #[ab, zero]
    | .lt => mkAppM ``LT.lt #[ab, zero]
  let h' ← if o.eqTrue then
    match kind with
    | .le => mkAppM ``Int.sub_nonpos_of_le #[o.h]
    | .lt => mkAppM ``Int.sub_neg_of_lt #[o.h]
  else
    withLocalDeclD `hn e' fun hn => do
      let back ← match kind with
        | .le => mkAppM ``Int.le_of_sub_nonpos #[hn]
        | .lt => mkAppM ``Int.lt_of_sub_neg #[hn]
      mkLambdaFVars #[hn] (mkApp o.h back)
  return { e := e', eqTrue := o.eqTrue, h := h' }

/-- Hash-cons the fed fact **terms** through one persistent `ShareCommon` pass, so a variable that
occurs in several hypotheses (e.g. `x` in both `1 ≤ x` and `x ≤ 0`) becomes a single canonical
`Expr` **pointer**. cutsat's `mkVar` keys `varMap` on pointer identity (relying on grind's
`shareCommon`, which egrind's identity `canon` omits) and does *not* canonicalize itself — so without
this, the same logical variable from different hypotheses would get distinct cutsat vars and the
search would miss the conflict. Proofs are left as-is: a shared term is *structurally equal* to the
original, so a proof of `a ⋈ b` still checks against the canonicalized `a ⋈ b` (defeq). -/
def canonCutsatFacts (ords : Array OrdFact) (eqs diseqs : Array ACHyp)
    (dvds : Array OrdFact := #[]) :
    Array OrdFact × Array ACHyp × Array ACHyp × Array OrdFact := Id.run do
  let sc (e : Expr) : Lean.ShareCommon.PShareCommonM Expr :=
    Lean.ShareCommon.PShareCommonT.withShareCommon e
  let go : Lean.ShareCommon.PShareCommonM
      (Array OrdFact × Array ACHyp × Array ACHyp × Array OrdFact) := do
    let ords ← ords.mapM fun (o : OrdFact) => do
      return { o with e := (← sc o.e) }
    let eqs ← eqs.mapM fun (c : ACHyp) => do
      let a ← sc c.a; let b ← sc c.b
      return { c with a, b }
    let diseqs ← diseqs.mapM fun (c : ACHyp) => do
      let a ← sc c.a; let b ← sc c.b
      return { c with a, b }
    let dvds ← dvds.mapM fun (o : OrdFact) => do
      return { o with e := (← sc o.e) }
    return (ords, eqs, diseqs, dvds)
  go.run

/-- Convert an `Int` strict `<` ordering fact to an equivalent non-strict `≤` fact, so cutsat's
`Int`-direct `≤` path (`propagateIntLe`, which egrind wired to close on the shim) handles it —
cutsat's own `propagateLt` routes through the `ToInt` machinery, which egrind does not provide for
`Int`. `a < b ↦ a + 1 ≤ b` (true), `¬(a < b) ↦ b ≤ a` (also a true `≤` fact). Non-`Int`/non-`<`
facts pass through. -/
def cutsatConvertLt (o : OrdFact) : MetaM OrdFact := do
  let some (.lt, a, b) := parseOrderCnstr? o.e | return o
  unless ← isDefEq (← inferType a) (mkConst ``Int) do return o
  if o.eqTrue then
    let a1 ← mkAppM ``HAdd.hAdd #[a, mkIntLit 1]
    return { e := (← mkAppM ``LE.le #[a1, b]), eqTrue := true, h := (← mkAppM ``Int.add_one_le_of_lt #[o.h]) }
  else
    let iff ← mkAppOptM ``Int.not_lt #[some a, some b]
    return { e := (← mkAppM ``LE.le #[b, a]), eqTrue := true, h := (← mkAppM ``Iff.mp #[iff, o.h]) }

/-- Run grind's vendored cutsat search in `GoalM`: feed ordering facts (`propagateLe`/`propagateLt`),
equalities/disequalities (`processNewEq`/`processNewDiseq`), each with its registered proof, then
run `check`. Returns the search's `False` proof if the integer constraint set was unsatisfiable. -/
def runCutsatSolver (ords1 : Array OrdFact) (eqs1 diseqs1 : Array ACHyp)
    (dvds : Array OrdFact := #[]) : GoalM (Option Expr × Array Expr) := do
  Egrind.Grind.enableHashCons
  -- Convert `Int` strict `<` facts to `≤` (cutsat's `<` path needs `ToInt`; the `≤` path closes on
  -- the shim), then hash-cons fed terms so a variable shared across hypotheses is one canonical
  -- pointer (cutsat's ptr-keyed `varMap`). No ineq pre-normalization is needed: `propagateIntLe`
  -- reifies raw `a ≤ b` via `toLinearExpr` + the `.coreExpr` (`le_norm_expr`) reflection bridge.
  let ords2 ← ords1.mapM fun o => cutsatConvertLt o
  let (ords0, eqs0, diseqs0, dvds0) := canonCutsatFacts ords2 eqs1 diseqs1 dvds
  -- Seed the persistent sharing state with the complete feed. Cutsat constructs more terms
  -- while normalizing nonlinear polynomials; those must share pointers with these inputs too.
  let ords : Array OrdFact ← ords0.mapM fun (o : OrdFact) =>
    return { o with e := (← Egrind.Grind.shareCommon o.e) }
  let eqs : Array ACHyp ← eqs0.mapM fun (c : ACHyp) => do
    let a ← Egrind.Grind.shareCommon c.a
    let b ← Egrind.Grind.shareCommon c.b
    return { c with a, b }
  let diseqs : Array ACHyp ← diseqs0.mapM fun (c : ACHyp) => do
    let a ← Egrind.Grind.shareCommon c.a
    let b ← Egrind.Grind.shareCommon c.b
    return { c with a, b }
  let dvds : Array OrdFact ← dvds0.mapM fun (o : OrdFact) =>
    return { o with e := (← Egrind.Grind.shareCommon o.e) }
  for o in ords do
    if o.eqTrue then registerFactTrue o.e o.h else registerFactFalse o.e o.h
    if (parseOrderCnstr? o.e).any (·.1 matches .lt) then
      Egrind.Grind.Arith.Cutsat.propagateLt o.e o.eqTrue
    else
      Egrind.Grind.Arith.Cutsat.propagateLe o.e o.eqTrue
    trace[Egrind.debug] "cutsat fed ord {o.e} (eqTrue={o.eqTrue})"
  -- cutsat's `processNewEq`/`processNewDiseq` gate on `isIntTerm` = `hasVar` (grind internalizes
  -- terms in its main loop first); the egrind driver internalizes the equality/disequality sides here
  -- so they have cutsat variables before being fed.
  for c in eqs ++ diseqs do
    Egrind.Grind.Arith.Cutsat.internalize c.a none
    Egrind.Grind.Arith.Cutsat.internalize c.b none
  for e in eqs do
    registerEqProof e.a e.b e.h
    Egrind.Grind.Arith.Cutsat.processNewEq e.a e.b
  for d in diseqs do
    registerDiseqProof d.a d.b d.h
    Egrind.Grind.Arith.Cutsat.processNewDiseq d.a d.b
    trace[Egrind.debug] "cutsat fed diseq {d.a} ≠ {d.b}"
  for f in dvds do
    if f.eqTrue then registerFactTrue f.e f.h else registerFactFalse f.e f.h
    let dty := f.e.getAppArgs[0]!
    if dty.isConstOf ``Nat then
      Egrind.Grind.Arith.Cutsat.propagateNatDvd f.e f.eqTrue
    else if dty.isConstOf ``Int then
      Egrind.Grind.Arith.Cutsat.propagateIntDvd f.e f.eqTrue
    trace[Egrind.debug] "cutsat fed dvd {f.e} (eqTrue={f.eqTrue})"
  -- Drain `pushNewFact` (grind's core loop would re-assert these): negative divisibility
  -- pushes `0 < a % d`-style ord facts. A drained fact can push more — bounded rounds.
  let mut exports : Array Expr := #[]
  for _ in [0:4] do
    let pushed := (← get).pushedFacts
    if pushed.isEmpty then break
    modify fun g => { g with pushedFacts := #[] }
    exports := exports ++ pushed
    for h in pushed do
      let mut h := h
      let mut hty ← inferType h
      -- `GT`/`GE` facts (Int's `of_not_dvd` emits `b % a > 0`) convert defeq-wise to `LT`/`LE`.
      match hty.getAppFnArgs with
      | (``GT.gt, #[_, _, a, b]) =>
        hty ← mkAppM ``LT.lt #[b, a]
        h ← mkExpectedTypeHint h hty
      | (``GE.ge, #[_, _, a, b]) =>
        hty ← mkAppM ``LE.le #[b, a]
        h ← mkExpectedTypeHint h hty
      | _ => pure ()
      if (parseOrderCnstr? hty).isSome then
        -- Same conversion as the main ord feed: Int strict `<` must become `≤` before
        -- `propagateLe` (cutsat's own `<` path needs the ToInt machinery the shim lacks).
        let o ← cutsatConvertLt { e := hty, eqTrue := true, h }
        registerFactTrue o.e o.h
        if (parseOrderCnstr? o.e).any (·.1 matches .lt) then
          Egrind.Grind.Arith.Cutsat.propagateLt o.e true
        else
          Egrind.Grind.Arith.Cutsat.propagateLe o.e true
        trace[Egrind.debug] "cutsat drained pushed fact {o.e}"
        -- Emod sites born inside the drain (`(m+n+1) % 2` from `of_not_dvd`) have no
        -- defining facts — the preamble's div/mod seeding never saw them. Feed the
        -- omega triple inline: Euclidean identity + both mod bounds.
        for sub in collectSubterms #[o.e] do
          if sub.isAppOfArity ``HMod.hMod 6 then
            let t := sub.getAppArgs[4]!
            let k := sub.getAppArgs[5]!
            let tyInt ← pure ((← inferType t).isConstOf ``Int)
            if tyInt then
              let fed? ← try
                let pf1 ← mkAppM ``Int.emod_add_ediv #[t, k]
                let hkNe ← mkDecideProof (← mkAppM ``Ne #[k, mkIntLit 0])
                let pf2 ← mkAppM ``Int.emod_nonneg #[t, hkNe]
                let hkPos ← mkDecideProof (← mkAppM ``LT.lt #[mkIntLit 0, k])
                let pf3 ← mkAppM ``Int.emod_lt_of_pos #[t, hkPos]
                pure (some (pf1, pf2, pf3))
              catch _ => pure none
              if let some (pf1, pf2, pf3) := fed? then
                -- Swap the drained fact's own `%`-subterm pointer back into the fed types:
                -- `mkAppM` minted a fresh (defeq, pointer-distinct) app, and the pointer-keyed
                -- varMap would give it a SEPARATE variable (the ShareCommon lesson, again).
                let fix (ty : Expr) : Expr := ty.replace fun x =>
                  if x != sub && x.isAppOfArity ``HMod.hMod 6
                      && x.getAppArgs[4]! == t && x.getAppArgs[5]! == k then some sub
                  else none
                let ty1 := fix (← inferType pf1)
                let pf1 ← mkExpectedTypeHint pf1 ty1
                if let some (_, l, r) := ty1.eq? then
                  Egrind.Grind.Arith.Cutsat.internalize l none
                  Egrind.Grind.Arith.Cutsat.internalize r none
                  registerEqProof l r pf1
                  Egrind.Grind.Arith.Cutsat.processNewEq l r
                for pf in [pf2, pf3] do
                  let ty := fix (← inferType pf)
                  let pf ← mkExpectedTypeHint pf ty
                  let o2 ← cutsatConvertLt { e := ty, eqTrue := true, h := pf }
                  registerFactTrue o2.e o2.h
                  Egrind.Grind.Arith.Cutsat.propagateLe o2.e true
      else
        -- `Ne`-shaped pushed facts (Int's `of_not_dvd` emits `p % d ≠ 0`) feed as diseqs.
        let ne? : Option (Expr × Expr) :=
          match hty.getAppFnArgs with
          | (``Ne, #[_, a, b]) => some (a, b)
          | (``Not, #[p]) => p.eq?.map fun (_, a, b) => (a, b)
          | _ => none
        if let some (a, b) := ne? then
          Egrind.Grind.Arith.Cutsat.internalize a none
          Egrind.Grind.Arith.Cutsat.internalize b none
          registerDiseqProof a b h
          Egrind.Grind.Arith.Cutsat.processNewDiseq a b
          trace[Egrind.debug] "cutsat drained pushed diseq {a} ≠ {b}"
  let st ← Egrind.Grind.Arith.Cutsat.get'
  trace[Egrind.debug] "cutsat pre-check: vars={st.vars.size} le={st.lowers.size}+{st.uppers.size} diseqs-int={st.diseqs.size} dvds={st.dvds.toList.filterMap id |>.length}"
  discard <| Egrind.Grind.Arith.Cutsat.check
  return ((← get).falseProof?, exports)

/-- Re-normalize a fed fact with grind's simp pipeline so every fact's subterm *spelling* is
canonical: the M6 normalizer and the raw elaborator produce structurally different (defeq)
instance subterms inside casts (`↑x`), which defeats the `ShareCommon` pass — the same `↑x`
became **two** cutsat variables and the search missed the conflict (the measured `vars=4`
vs `vars=2` divergence). -/
def cutsatNormFact (e : Expr) (h : Expr) : MetaM (Expr × Expr) := do
  try
    let ctx ← Lean.Meta.Grind.getSimpContext {}
    let procs ← Lean.Meta.Grind.getSimprocs
    let (r, _) ← Meta.simp e ctx procs
    let (e', h') ← match r.proof? with
      | some rp =>
        if r.expr == e then pure (e, h)
        else pure (r.expr, ← mkAppM ``Eq.mp #[rp, h])
      | none => pure (e, h)
    -- **Instance canonicalization** (grind's canonicalizer): a nonstandard-but-defeq
    -- arithmetic instance (`@instHMul Nat instDistrib.toMul`) defeats cutsat's structural
    -- instance checks and the pointer-keyed varMap. Rebuild arith-op applications over
    -- Nat/Int with the standard instances (`mkAppM` synthesizes them); the result is defeq,
    -- so the fact's proof carries over with an expected-type hint.
    let canonOps : List Name :=
      [``HMul.hMul, ``HAdd.hAdd, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow]
    let e'' ← Core.transform e' (post := fun sub => do
      if sub.isApp && sub.getAppNumArgs == 6 then
        if let .const n _ := sub.getAppFn then
          if canonOps.contains n then
            let ty := sub.getAppArgs[0]!
            if ty.isConstOf ``Nat || ty.isConstOf ``Int then
              let a := sub.getAppArgs[4]!
              let b := sub.getAppArgs[5]!
              let canon? ← try
                let c ← mkAppM n #[a, b]
                pure (if c == sub then none else some c)
              catch _ => pure none
              if let some c := canon? then
                return .done c
      return .continue)
    if e'' == e' then pure (e', h')
    else pure (e'', ← mkExpectedTypeHint h' e'')
  catch _ => pure (e, h)

/-- Try to close `goal` with grind's vendored cutsat solver on the shim (same shapes as the other
arith drivers: an ordering/equality goal is proved by refuting its negation; else refute directly). -/
def trySolveCutsat (goal : MVarId)
    (pushedOut? : Option (IO.Ref (Array Expr)) := none) : MetaM Bool :=
    goal.withContext do withDefault do
  let ords0 ← collectOrdFacts
  let dvds ← collectDvdFacts
  let (eqs0, diseqs0) ← collectACHyps
  let ords ← ords0.mapM fun o => do
    if o.eqTrue then
      let (e, h) ← cutsatNormFact o.e o.h
      pure { o with e, h }
    else pure o
  let eqs ← eqs0.mapM fun c => do
    let (ty, h) ← cutsatNormFact (← mkEq c.a c.b) c.h
    match ty.eq? with
    | some (_, a, b) => pure { c with a, b, h }
    | none => pure c
  let diseqs := diseqs0
  trace[Egrind.debug] "cutsat sees: ords={ords.map (·.e)} eqs={eqs.size} diseqs={diseqs.map (·.a)}"
  let target ← instantiateMVars (← goal.getType)
  if (parseOrderCnstr? target).isSome then
    let notP := mkNot target
    let lam? ← withLocalDeclD `hneg notP fun hfv => do
      let ((fp?, _), _) ← (runCutsatSolver (ords.push { e := target, eqTrue := false, h := hfv }) eqs diseqs dvds).run
      match fp? with
      | some fp => return some (← mkLambdaFVars #[hfv] fp)
      | none    => return none
    let some lam := lam? | return false
    goal.assign (← mkAppOptM ``Classical.byContradiction #[some target, some lam])
    return true
  if let some (_, a, b) := target.eq? then
    let notP := mkNot target
    let lam? ← withLocalDeclD `hneg notP fun hfv => do
      let ((fp?, _), _) ← (runCutsatSolver ords eqs (diseqs.push { a, b, h := hfv }) dvds).run
      match fp? with
      | some fp => return some (← mkLambdaFVars #[hfv] fp)
      | none    => return none
    let some lam := lam? | return false
    goal.assign (← mkAppOptM ``Classical.byContradiction #[some target, some lam])
    return true
  if ords.isEmpty && eqs.isEmpty && diseqs.isEmpty && dvds.isEmpty then return false
  let ((fp?, exports), _) ← (runCutsatSolver ords eqs diseqs dvds).run
  trace[Egrind.debug] "cutsat search: {fp?.isSome}"
  -- Only divisibility propagation creates genuinely new facts here. Other pushes repeat
  -- already-fed normalized equalities and bounds with fresh instance syntax.
  if fp?.isNone && !dvds.isEmpty then
    if let some ref := pushedOut? then ref.set exports
  let some falseProof := fp? | return false
  if ← isDefEq target (mkConst ``False) then
    goal.assign (← mkExpectedTypeHint falseProof target)
  else
    goal.assign (← mkAppOptM ``False.elim #[target, falseProof])
  return true

/-- Spike tactic: close a goal with grind's vendored cutsat theory solver on the egg-backed shim. -/
elab "egrind_cutsat" : tactic => do
  let goal ← Elab.Tactic.getMainGoal
  unless ← trySolveCutsat goal do
    throwError "egrind_cutsat: the cutsat solver derived no contradiction"

end Egrind
