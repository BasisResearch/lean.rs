import Lean
import Sexp
import EGraph
import EggExpl
import Egrind.Reify
import Egrind.Rules
import Egrind.Reconstruct
import Egrind.Split

/-!
# M2 remainder: saturating in-loop E-matching on the incremental e-graph

M1 closed a goal in **one shot**: assemble every rule/fact, hand both sides to a fresh egg
e-graph, read the answer. This module makes egrind *saturate* — the shape grind actually has —
driving the persistent `EGraph` handle (`rust/src/egrind.rs`) across rounds:

1. reify the goal, hypotheses, and disequalities onto **one** e-graph (shared atom table);
2. set the static **equational** rules (grind's unconditional equations, reified) — egg applies
   these to fixpoint itself, including congruence, on every `saturate`;
3. loop: `saturate`; check closure (goal equality, or a disequality egg has contradicted); if
   open, run **one round of Lean-level E-matching** for the theorems egg's static-rewrite model
   can't take — *conditional equations* (`H → l = r`) and *forward* rules (`→`) — producing
   ground instances, each backed by a **real Lean proof**, and assert them into the e-graph;
4. stop at closure, at a fixpoint (a round adds nothing new), or at a round cap.

The saturation payoff over M1's single round: an instance derived in round *k* introduces new
terms (its RHS) and new facts (a forward conclusion), which trigger further matches in round
*k+1* — conditional/forward rules chaining off each other and off egg's derived equalities.

**Soundness is unchanged from M1.** Every asserted fact carries a closed Lean proof; the assert
name resolves back to it during reconstruction, which replays egg's explanation onto the real
goal term and lets the kernel check the result. Matching happens in Lean against real `Expr`s
(goal/hypothesis subterms + instance RHSs), so no e-class→`Expr` inversion is needed; matching
against egg-*derived* terms (full e-class E-matching) remains the inverse-reification extension.
-/

open Lean Meta

namespace Egrind

/-- One E-match instance: an equation `lhs = rhs` with its closed Lean proof, plus — for a
forward rule whose conclusion is a general proposition — the underlying `(prop, proof)` fact, so
later rounds can discharge premises against it (forward chaining). -/
structure MatchInst where
  lhs     : Expr
  rhs     : Expr
  eqProof : Expr                    -- proof of `lhs = rhs`
  fact?   : Option (Expr × Expr) := none  -- (prop, proof) for forward-derived facts

/-- Unify a theorem's LHS pattern with a goal subterm. When both sides are applications of the
same constant, unify **argument-wise first**: plain `isDefEq` eagerly *reduces* a ground redex
(e.g. a `match` application whose discriminant is a constructor collapses by iota) instead of
assigning the pattern's metavariables, so a matcher-headed pattern would never match its own
redex. Falls back to full `isDefEq`. Both attempts are checkpointed (no partial assignments
leak on failure). -/
def unifyPattern (pat sub : Expr) : MetaM Bool := do
  let tryFO : MetaM Bool := do
    let .const pn plvls := pat.getAppFn | return false
    let .const sn slvls := sub.getAppFn | return false
    unless pn == sn && pat.getAppNumArgs == sub.getAppNumArgs do return false
    for pl in plvls, sl in slvls do
      unless ← isLevelDefEq pl sl do return false
    for pa in pat.getAppArgs, sa in sub.getAppArgs do
      unless ← isDefEq pa sa do return false
    return true
  if ← checkpointDefEq tryFO then return true
  checkpointDefEq <| isDefEq pat sub

/-- Discharge a premise `ty` (which may still carry pattern metavariables — unification binds
them): a matching local hypothesis, a matching **derived** fact from an earlier round, a
reflexivity-provable equation (`a = b` with the sides unifiable — how a `match` congruence
premise `h :: t = ?head :: ?tail` binds its pattern variables after `subst`), or a decidable
ground truth. Returns the proof, or `none`. -/
def dischargePrem (ty : Expr) (derived : Array (Expr × Expr)) : MetaM (Option Expr) := do
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if ← isDefEq ldecl.type ty then return some ldecl.toExpr
  for (dty, dpf) in derived do
    if ← isDefEq dty ty then return some dpf
  if let some (_, a, b) := ty.eq? then
    if ← checkpointDefEq (isDefEq a b) then
      return some (← mkEqRefl (← instantiateMVars a))
  if !(← instantiateMVars ty).hasExprMVar then
    try
      -- `mkDecideProof` does not itself verify that `decide ty` evaluates to `true` (an open
      -- `Prop` yields a proof the kernel rejects); `check` validates it here, so a failed
      -- decide degrades to "premise not discharged" instead of poisoning an instance.
      let pf ← mkDecideProof (← instantiateMVars ty)
      Meta.check pf
      return some pf
    catch _ => pure ()
  return none

/-- Discharge every `Prop` premise among `mvars` (binding pattern variables by unification), then
require every non-`Prop` pattern variable to be assigned. `false` if any premise can't be
discharged or a pattern variable stays free (the instance would be too general). -/
def dischargeAll (mvars : Array Expr) (derived : Array (Expr × Expr)) : MetaM Bool := do
  -- Pass 1: discharge premises; matching a premise against a fact binds its pattern variables.
  for mv in mvars do
    let mid := mv.mvarId!
    if ← mid.isAssigned then continue
    let ty ← instantiateMVars (← inferType mv)
    if ← isProp ty then
      match ← dischargePrem ty derived with
      | some p => mid.assign p
      | none   => return false
  -- Pass 2: every non-`Prop` pattern variable must now be pinned down.
  for mv in mvars do
    let mid := mv.mvarId!
    unless ← mid.isAssigned do
      unless ← isProp (← instantiateMVars (← inferType mv)) do return false
  return true

/-- E-match a **conditional equational** theorem `∀ xs, H → l = r` by unifying its LHS against
each known term, then discharging the premises. Each success is a ground `l[σ] = r[σ]`. -/
def ematchEqCond (thmName : Name) (known : Array Expr) (derived : Array (Expr × Expr)) :
    MetaM (Array MatchInst) := do
  -- Head prefilter: a constant-headed LHS pattern can only match a subterm with the same head
  -- (up to reducible unfolding, which we deliberately forgo). This keeps `isDefEq` from
  -- unfolding e.g. a `match` auxiliary against every unrelated subterm — pattern matching cost
  -- grows with the theorem count, and the congruence equations (M5) made it bite.
  let headConst? : Option Name ← do
    let c ← mkConstWithFreshMVarLevels thmName
    let (_, _, body) ← forallMetaTelescope (← inferType c)
    let lhs? : Option Expr := match body.eq? with
      | some (_, l, _) => some l
      | none => match body.heq? with
        | some (_, l, _, _) => some l
        | none => none
    pure <| lhs?.bind fun l => l.getAppFn.constName?
  let mut out : Array MatchInst := #[]
  for sub in known do
    unless sub.isApp do continue
    if let some h := headConst? then
      unless sub.isAppOf h do continue
    let c ← mkConstWithFreshMVarLevels thmName
    let (mvars, _, body) ← forallMetaTelescope (← inferType c)
    -- Equational conclusion: `l = r`, or `HEq l r` (the `match` congruence equations conclude
    -- in `HEq`; when the instantiated sides' types agree — every non-dependent motive —
    -- `eq_of_heq` recovers the `Eq`, else the instance is skipped, which is sound).
    let (isHEq, lhsPat, rhsPat) ← match body.eq? with
      | some (_, l, r) => pure (false, l, r)
      | none => match body.heq? with
        | some (_, l, _, r) => pure (true, l, r)
        | none => return out   -- not equational: nothing to do
    unless ← unifyPattern lhsPat sub do continue
    unless ← dischargeAll mvars derived do continue
    let pf := mkAppN c mvars
    let pf? ← if isHEq then
        try pure (some (← mkAppM ``eq_of_heq #[← instantiateMVars pf]))
        catch _ => pure none   -- genuinely heterogeneous: skip
      else pure (some pf)
    let some pf := pf? | continue
    -- `headBeta` the RHS: a congruence-equation RHS instantiates to `(fun … => …) args`,
    -- which would reify as an opaque redex; the beta-reduced form is defeq, so the proof
    -- still applies at reconstruction.
    out := out.push {
      lhs := ← instantiateMVars lhsPat, rhs := (← instantiateMVars rhsPat).headBeta,
      eqProof := ← instantiateMVars pf }
  return out

/-- The local propositional hypotheses as `(type, proof)` facts — trigger sources for forward
rules, alongside the derived facts from earlier rounds. -/
def propHyps : MetaM (Array (Expr × Expr)) := do
  let mut out : Array (Expr × Expr) := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if ← isProp ldecl.type then out := out.push (ldecl.type, ldecl.toExpr)
  return out

/-- E-match a **forward** theorem `∀ xs, H₁ → … → concl` (non-equational conclusion). We
*enumerate* the first premise over every candidate fact (local hypotheses **and** earlier
rounds' derived facts) — binding pattern variables per choice — then discharge the remaining
premises. Enumerating (rather than greedily taking the first match) is what lets a forward rule
chain: a fact derived in round *k* becomes a trigger source in round *k+1*. On success the
conclusion is proved and asserted to the e-graph as `concl = True` (forward-to-`True`), with the
underlying `(concl, proof)` recorded for the next round. -/
def ematchForward (thmName : Name) (derived : Array (Expr × Expr)) : MetaM (Array MatchInst) := do
  let c0 ← mkConstWithFreshMVarLevels thmName
  let (mvars0, _, body0) ← forallMetaTelescope (← inferType c0)
  if body0.eq?.isSome || body0.heq?.isSome then return #[]  -- equational: `ematchEqCond`'s
  unless ← isProp body0 do return #[]
  unless (← mvars0.anyM fun mv => do isProp (← inferType mv)) do return #[]  -- needs a premise
  let sources := (← propHyps) ++ derived
  let mut out : Array MatchInst := #[]
  for (srcTy, srcPf) in sources do
    let c ← mkConstWithFreshMVarLevels thmName
    let (mvars, _, body) ← forallMetaTelescope (← inferType c)
    -- Bind the first premise to this source, then discharge the rest.
    let mut firstPrem? : Option MVarId := none
    for mv in mvars do
      if firstPrem?.isNone then
        if ← isProp (← inferType mv) then firstPrem? := some mv.mvarId!
    let some fp := firstPrem? | continue
    unless ← isDefEq (← fp.getType) srcTy do continue
    fp.assign srcPf
    unless ← dischargeAll mvars derived do continue
    let concl ← instantiateMVars body
    let pf ← instantiateMVars (mkAppN c mvars)   -- : concl
    out := out.push {
      lhs := concl, rhs := mkConst ``True, eqProof := ← mkEqTrue pf, fact? := some (concl, pf) }
  return out

/-- One round of Lean-level E-matching: every candidate theorem, both match kinds. -/
def ematchRound (thms : List Name) (known : Array Expr) (derived : Array (Expr × Expr)) :
    MetaM (Array MatchInst) := do
  let mut out : Array MatchInst := #[]
  for thm in thms do
    out := out ++ (← ematchEqCond thm known derived)
    out := out ++ (← ematchForward thm derived)
  return out

/-- egg runaway caps, surfaced as `egrind` tactic options (M4). Each dimension overrides egg's
`Runner` default only when **positive**; `0` keeps egg's default. Tighter caps are always sound
(egg saturates less → egrind proves fewer goals, never a wrong one). -/
structure EggCaps where
  iters   : Int64 := 0
  nodes   : Int64 := 0
  seconds : Int64 := 0
  deriving Inhabited, Repr

/-- Everything the loop threads between rounds. -/
structure Loop where
  eg        : EGraph
  rstate    : ReifyState                        -- shared atom table (persists across rounds)
  hypProofs : Std.HashMap String Expr           -- assert name → its Lean proof
  known     : Array Expr                        -- E-match search space (grows with instance RHSs)
  derived   : Array (Expr × Expr)               -- forward-derived (prop, proof) facts
  seen      : Std.HashSet Expr                  -- dedup instances by LHS
  lemmas    : List Name                         -- candidate theorems for the Lean matcher
  ruleNames : NameSet                           -- egg static rules already installed
  count     : Nat                               -- fresh assert-name counter
  onlyLocal : Bool := false                     -- `only`: suppress the ambient `@[grind]` DB
  extras    : List Name := []                   -- tactic-argument lemmas (`egrind [thm, …]`)
  erased    : NameSet := {}                     -- tactic-argument erasures (`egrind [-thm]`)
  hypRules  : Array (String × String × String) := #[]  -- local ∀-equation hyps as egg rules

/-- Reify `e` (goal mode) in the loop's shared atom table, returning the loop with the table
advanced. -/
def Loop.reify (st : Loop) (e : Expr) : MetaM (Sexp × Loop) := do
  let (s, rstate) ← ReifyM.run (Egrind.reify e) st.rstate
  return (s, { st with rstate })

/-- Refresh the egg static rule set: gather goal/known-relevant unconditional `@[grind]`
equations (plus built-ins), and re-install if any are new. Under `only` the ambient `@[grind]`
equational database is suppressed — egg saturates with just the built-ins and the ground facts
(hypotheses), mirroring grind's `only` mode. -/
def Loop.refreshRules (st : Loop) : MetaM Loop := do
  let mut lemmaNames : Array Name := builtinLemmas.toArray ++ st.extras.toArray
  unless st.onlyLocal do
    for e in st.known do
      for n in (← gatherGrindEqLemmas e) do lemmaNames := lemmaNames.push n
  let mut names := st.ruleNames
  let mut changed := false
  for n in lemmaNames do
    if st.erased.contains n then continue
    unless names.contains n do names := names.insert n; changed := true
  if changed then
    let mut rs ← buildRuleSet names.toList
    -- Local ∀-equation hypotheses ride along on every install (`set_rules` replaces the set).
    for (n, l, r) in st.hypRules do
      rs := rs.push n l r
    st.eg.set_rules rs
  return { st with ruleNames := names }

/-- Try to reconstruct a kernel-checked proof that egg's derivation closes the goal, given egg
now equates the sides. Returns the goal-closing proof term, or `none` if reconstruction/`isDefEq`
rejects it (a wrong egg proof from loose reification fails here — never closes a false goal). -/
def closeEquality (lhs rhs : Expr) (sl sr : Sexp) (target : Expr) (st : Loop) :
    MetaM (Option Expr) := do
  unless ← st.eg.are_equal sl sr do return none
  let expl ← st.eg.explain sl sr
  let (cur, proof) ← reconstruct lhs expl st.hypProofs
  unless ← isDefEq cur rhs do return none
  return some (← mkExpectedTypeHint proof target)

/-- Try to close by refuting a disequality egg has contradicted: `h : a ≠ b` but egg makes
`a = b`, so `h (egg-proof) : False` closes the goal. -/
def closeRefutation (a b hproof : Expr) (sa sb : Sexp) (target : Expr) (st : Loop) :
    MetaM (Option Expr) := do
  unless ← st.eg.are_equal sa sb do return none
  let expl ← st.eg.explain sa sb
  let (cur, proof) ← reconstruct a expl st.hypProofs
  unless ← isDefEq cur b do return none
  let eqAB ← mkEq a b
  let falseProof := mkApp hproof (← mkExpectedTypeHint proof eqAB)
  if ← isDefEq target (mkConst ``False) then return some (← mkExpectedTypeHint falseProof target)
  return some (← mkExpectedTypeHint (← mkAppOptM ``False.elim #[target, falseProof]) target)

/-- Try to close a **propositional** goal by forward-to-`True`: if a forward rule has established
`target = True` in the e-graph, `of_eq_true (egg-proof : target = True) : target` closes it. This
is what lets forward reasoning discharge a bare `Prop` goal (e.g. `Rel a c` from transitivity),
not just feed equalities. -/
def closeProp (target : Expr) (starget sTrue : Sexp) (st : Loop) : MetaM (Option Expr) := do
  unless ← st.eg.are_equal starget sTrue do return none
  let expl ← st.eg.explain starget sTrue
  let (cur, proof) ← reconstruct target expl st.hypProofs   -- proof : target = cur
  unless ← isDefEq cur (mkConst ``True) do return none
  let proofTrue ← mkExpectedTypeHint proof (← mkEq target (mkConst ``True))
  return some (← mkAppM ``of_eq_true #[proofTrue])

/-- The saturation loop: saturate, test closure, else E-match one round and recurse. Assigns
`goal` and returns `true` on closure; `false` at a fixpoint or the round cap. -/
partial def satLoop (goal : MVarId) (target : Expr)
    (goalEq? : Option (Expr × Expr × Sexp × Sexp))
    (goalProp? : Option (Expr × Sexp)) (sTrue : Sexp)
    (neqs : Array (Expr × Expr × Expr × Sexp × Sexp))
    (maxRounds : Nat) (caps : EggCaps) (st : Loop) (round : Nat) : MetaM Bool := do
  st.eg.saturate_with caps.iters caps.nodes caps.seconds
  if let some (lhs, rhs, sl, sr) := goalEq? then
    if let some pf ← closeEquality lhs rhs sl sr target st then
      goal.assign pf; return true
  if let some (prop, sprop) := goalProp? then
    if let some pf ← closeProp prop sprop sTrue st then
      goal.assign pf; return true
  for (a, b, hproof, sa, sb) in neqs do
    if let some pf ← closeRefutation a b hproof sa sb target st then
      goal.assign pf; return true
  if round ≥ maxRounds then return false
  -- One Lean E-match round: fresh ground instances, each with a real proof.
  let insts ← ematchRound st.lemmas st.known st.derived
  let mut st := st
  let mut newAny := false
  for inst in insts do
    if st.seen.contains inst.lhs then continue
    st := { st with seen := st.seen.insert inst.lhs, count := st.count + 1 }
    newAny := true
    let nm := s!"inst{st.count}"
    let (sl, st1) ← st.reify inst.lhs; st := st1
    let (sr, st2) ← st.reify inst.rhs; st := st2
    st.eg.add sl; st.eg.add sr; st.eg.assert nm sl sr
    st := { st with
      hypProofs := st.hypProofs.insert nm inst.eqProof
      known := (st.known.push inst.lhs).push inst.rhs }
    if let some fact := inst.fact? then st := { st with derived := st.derived.push fact }
  unless newAny do return false
  let stNext ← st.refreshRules
  satLoop goal target goalEq? goalProp? sTrue neqs maxRounds caps stNext (round + 1)

/-- Close `goal` directly (equality or refutation) by saturating the incremental e-graph with
grind's equational rules and in-loop conditional/forward E-matching. Assigns the goal and returns
`true` on success. -/
def trySaturateClose (goal : MVarId) (maxRounds : Nat := 8) (caps : EggCaps := {})
    (onlyLocal : Bool := false) (extras : List Name := []) (erased : NameSet := {}) :
    MetaM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let facts ← gatherLocalFacts
  let eg ← EGraph.new
  -- Reify the goal, hypotheses, and disequalities on one shared atom table. A non-equational
  -- goal is also reified as a bare proposition, for forward-to-`True` closure.
  let ((goalEq?, goalProp?, sTrue, hypInfos, neqs), rstate) ← ReifyM.run do
    let sTrue ← Egrind.reify (mkConst ``True)
    let goalEq? ← match target.eq? with
      | some (_, l, r) => do pure (some (l, r, ← Egrind.reify l, ← Egrind.reify r))
      | none => pure none
    let goalProp? ← if goalEq?.isSome then pure none else pure (some (target, ← Egrind.reify target))
    let hypInfos ← facts.eqs.mapM fun (nm, a, b, pf) => do
      pure (nm, a, b, pf, ← Egrind.reify a, ← Egrind.reify b)
    let neqs ← facts.neqs.mapM fun (a, b, pf) => do
      pure (a, b, pf, ← Egrind.reify a, ← Egrind.reify b)
    pure (goalEq?, goalProp?, sTrue, hypInfos, neqs)
  -- Local **∀-equation hypotheses** (`h : ∀ xs, l = r`, no `Prop` binders) become egg pattern
  -- rules, exactly like DB lemmas — reified over the *shared* atom table (their bodies mention
  -- goal fvars), named per-hypothesis, and resolved back to the hypothesis's own proof during
  -- reconstruction (`ruleProof?` checks the `hyps` map first; `applyStep` specializes the
  -- ∀-proof at the rewrite site like any theorem).
  let mut rstate := rstate
  let mut hypRules : Array (String × String × String) := #[]
  let mut hypRuleProofs : Array (String × Expr) := #[]
  let mut hri := 0
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isForall then
      let nm := s!"hyprule{hri}"
      let (rule?, rstate') ← reifyEqType nm ty rstate
      rstate := rstate'
      if let some r := rule? then
        hypRules := hypRules.push r
        hypRuleProofs := hypRuleProofs.push (nm, ldecl.toExpr)
        hri := hri + 1
  -- Seed the e-graph and assemble the loop's provenance.
  let mut hypProofs : Std.HashMap String Expr := {}
  for (nm, pf) in hypRuleProofs do
    hypProofs := hypProofs.insert nm pf
  if let some (_, _, sl, sr) := goalEq? then eg.add sl; eg.add sr
  if let some (_, sprop) := goalProp? then eg.add sprop
  for (nm, _, _, pf, sa, sb) in hypInfos do
    eg.add sa; eg.add sb; eg.assert nm sa sb
    hypProofs := hypProofs.insert nm pf
  for (_, _, _, sa, sb) in neqs do eg.add sa; eg.add sb
  -- Initial E-match search space and candidate theorems.
  let mut searchSpace : Array Expr := #[target]
  for (_, a, b, _, _, _) in hypInfos do searchSpace := (searchSpace.push a).push b
  for (a, b, _, _, _) in neqs do searchSpace := (searchSpace.push a).push b
  let known := collectSubterms searchSpace
  -- `match` applications contribute their congruence equations (grind's `addMatchEqns`):
  -- conditional lemmas whose `discr = pattern` premises a split branch's equalities discharge,
  -- reducing the `match` to the selected alternative (M5).
  let lemmas := (conditionalLemmas ++ extras ++ (← gatherGrindMatchLemmas (appHeads target))
      ++ (← gatherMatchEqns known))
    |>.filter (fun n => !erased.contains n)
  let st : Loop := {
    eg, rstate, hypProofs, known,
    derived := #[], seen := {}, lemmas, ruleNames := {}, count := 0, onlyLocal, extras, erased,
    hypRules }
  let st ← st.refreshRules
  satLoop goal target goalEq? goalProp? sTrue neqs maxRounds caps st 0

end Egrind
