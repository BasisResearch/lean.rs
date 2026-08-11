import Lean
import Sexp
import EggExpl
import Egrind.Reify
import Egrind.Reconstruct
import Egrind.Rules

/-!
# `egrind` tactic

`egrind` reifies the goal and its hypotheses onto **one** egg e-graph at elaboration time,
saturates with rules sourced from Lean/`@[grind]` equational theorems plus the local equality
hypotheses (asserted as ground rewrites), and — when egg proves the sides equal — reconstructs a
**kernel-checked** proof from egg's explanation by replaying the rewrite chain onto the real
goal term (see `Egrind.Reconstruct`). No trusted oracle: the kernel checks the result.

Three closing shapes, mirroring grind:
- an **equality** goal `lhs = rhs` closed directly by egg's derivation;
- any goal closed by **refutation** — a disequality hypothesis `a ≠ b` contradicted because egg
  makes `a` and `b` equal, yielding `False`;
- a **case split** on a disjunction hypothesis `A ∨ B`, recursing into each branch and combining
  the per-branch proofs (grind's split logic).

All ground terms are reified in one shared run, so a free variable reifies to the same egg symbol
everywhere (atom names are assigned in encounter order, so separate runs would disagree).
-/

open Lean Meta Elab Tactic

namespace Egrind

/-- Everything reified onto the shared e-graph. -/
structure Reified where
  goalEq?   : Option (Expr × Expr × Sexp × Sexp)          -- (lhs, rhs, reified lhs/rhs)
  rules     : RuleSet
  hypProofs : Std.HashMap String Expr                     -- rule name → hypothesis proof term
  neqs      : Array (Expr × Expr × Expr × Sexp × Sexp)    -- (a, b, proof:a≠b, reified a/b)

/-- Reify the goal + local facts and assemble the rule set + provenance, sharing one atom table
across every ground term. Global lemma rules use pattern variables and content-derived symbols,
so they are reified independently (they never reference goal atoms). -/
def reifyGoal (target : Expr) : MetaM Reified := do
  let facts ← gatherLocalFacts
  -- One round of conditional-lemma E-matching against the goal + hypothesis subterms; each
  -- match yields a ground equational fact, handled just like an equality hypothesis.
  let mut searchSpace : Array Expr := #[target]
  for (_, a, b, _) in facts.eqs do searchSpace := (searchSpace.push a).push b
  for (a, b, _) in facts.neqs do searchSpace := (searchSpace.push a).push b
  let condInsts ← gatherConditionalInstances (collectSubterms searchSpace)
  let eqFacts := facts.eqs ++ condInsts
  -- Candidate global lemmas: built-ins + goal/hypothesis-relevant `@[grind]` equations.
  let mut relevantOn : Array Expr := #[target]
  for (_, a, b, _) in eqFacts do relevantOn := (relevantOn.push a).push b
  let mut lemmas := builtinLemmas
  for e in relevantOn do lemmas := lemmas ++ (← gatherGrindEqLemmas e)
  let rules0 ← buildRuleSet lemmas.eraseDups
  -- One shared reification of every ground term.
  let ((goalEq?, rules, neqs), _) ← ReifyM.run do
    let goalEq? ← match target.eq? with
      | some (_, l, r) => do pure (some (l, r, ← reify l, ← reify r))
      | none => pure none
    let mut rules := rules0
    for (nm, a, b, _) in eqFacts do
      rules := rules.push nm (← reify a).render (← reify b).render
    let neqs ← facts.neqs.mapM fun (a, b, pf) => do pure (a, b, pf, ← reify a, ← reify b)
    pure (goalEq?, rules, neqs)
  let hypProofs : Std.HashMap String Expr :=
    eqFacts.foldl (fun m (nm, _, _, pf) => m.insert nm pf) {}
  return { goalEq?, rules, hypProofs, neqs }

/-- The first local hypothesis whose type is a disjunction `A ∨ B`, for case splitting. -/
def findOrHyp (goal : MVarId) : MetaM (Option FVarId) := goal.withContext do
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    if (← instantiateMVars ldecl.type).isAppOfArity ``Or 2 then
      return some ldecl.fvarId
  return none

/-- Try to close `goal` directly (equality or refutation) via egg. Returns whether it closed. -/
def tryCloseDirect (goal : MVarId) : MetaM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let r ← reifyGoal target
  -- Path 1: an equality goal, closed directly by egg's derivation.
  if let some (lhs, rhs, sl, sr) := r.goalEq? then
    let expl := EggExpl.prove_with sl sr r.rules
    if expl.proven then
      let (cur, proof) ← reconstruct lhs expl r.hypProofs
      if ← isDefEq cur rhs then
        goal.assign (← mkExpectedTypeHint proof target)
        return true
  -- Path 2: refutation — a disequality hypothesis contradicted by egg (`a ≠ b` but `a = b`).
  for (a, b, hproof, sa, sb) in r.neqs do
    let expl := EggExpl.prove_with sa sb r.rules
    if expl.proven then
      let (cur, proof) ← reconstruct a expl r.hypProofs
      if ← isDefEq cur b then
        let eqAB ← mkEq a b
        let falseProof := mkApp hproof (← mkExpectedTypeHint proof eqAB)
        let pf ← if ← isDefEq target (mkConst ``False) then pure falseProof
                 else mkAppOptM ``False.elim #[target, falseProof]
        goal.assign (← mkExpectedTypeHint pf target)
        return true
  return false

/-- Close `goal`: try egg directly; else split on a disjunction hypothesis and recurse into each
branch, combining the per-branch proofs (`cases` builds the `Or.elim`). -/
partial def egrindCore (goal : MVarId) : TacticM Unit := do
  if ← tryCloseDirect goal then return
  if let some fvarId ← findOrHyp goal then
    let subs ← goal.cases fvarId
    for s in subs do
      egrindCore s.mvarId
    return
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    match target.eq? with
    | some (_, lhs, rhs) =>
      throwError "egrind: could not prove `{lhs} = {rhs}` (egg's e-graph left the sides in distinct e-classes)"
    | none =>
      throwError "egrind: could not close goal (not an equality, no hypothesis contradiction, no split)\n  goal: {target}"

/-- The `egrind` tactic. -/
elab "egrind" : tactic => do
  egrindCore (← getMainGoal)
  replaceMainGoal []

initialize registerTraceClass `Egrind

end Egrind
