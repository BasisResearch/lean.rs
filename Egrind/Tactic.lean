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

Two closing shapes, mirroring grind:
- an **equality** goal `lhs = rhs` closed directly by egg's derivation;
- any goal closed by **refutation** — a disequality hypothesis `a ≠ b` contradicted because egg
  makes `a` and `b` equal, yielding `False`.

All ground terms (goal sides, hypothesis sides) are reified in one shared run, so a free variable
reifies to the same egg symbol everywhere (atom names are assigned in encounter order, so
separate runs would disagree).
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
  -- Candidate global lemmas: built-ins + goal/hypothesis-relevant `@[grind]` equations.
  let mut relevantOn : Array Expr := #[target]
  for (_, a, b, _) in facts.eqs do relevantOn := (relevantOn.push a).push b
  let mut lemmas := builtinLemmas
  for e in relevantOn do lemmas := lemmas ++ (← gatherGrindEqLemmas e)
  let rules0 ← buildRuleSet lemmas.eraseDups
  -- One shared reification of every ground term.
  let ((goalEq?, rules, neqs), _) ← ReifyM.run do
    let goalEq? ← match target.eq? with
      | some (_, l, r) => do pure (some (l, r, ← reify l, ← reify r))
      | none => pure none
    let mut rules := rules0
    for (nm, a, b, _) in facts.eqs do
      rules := rules.push nm (← reify a).render (← reify b).render
    let neqs ← facts.neqs.mapM fun (a, b, pf) => do pure (a, b, pf, ← reify a, ← reify b)
    pure (goalEq?, rules, neqs)
  let hypProofs : Std.HashMap String Expr :=
    facts.eqs.foldl (fun m (nm, _, _, pf) => m.insert nm pf) {}
  return { goalEq?, rules, hypProofs, neqs }

/-- The `egrind` tactic. -/
elab "egrind" : tactic => do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let r ← reifyGoal target
  -- Path 1: an equality goal, closed directly by egg's derivation.
  if let some (lhs, rhs, sl, sr) := r.goalEq? then
    let expl := EggExpl.prove_with sl sr r.rules
    trace[Egrind] "eq goal: {r.rules.len} rules, proven={expl.proven} steps={expl.num_steps}"
    if expl.proven then
      let (cur, proof) ← reconstruct lhs expl r.hypProofs
      unless (← isDefEq cur rhs) do
        throwError "egrind: reconstructed term does not match the goal RHS\n  got: {cur}\n  rhs: {rhs}"
      goal.assign (← mkExpectedTypeHint proof target)
      return
  -- Path 2: refutation — a disequality hypothesis contradicted by egg (`a ≠ b` but `a = b`).
  for (a, b, hproof, sa, sb) in r.neqs do
    let expl := EggExpl.prove_with sa sb r.rules
    if expl.proven then
      let (cur, proof) ← reconstruct a expl r.hypProofs
      unless (← isDefEq cur b) do continue
      -- `hproof : a ≠ b` i.e. `(a = b) → False`; apply it to egg's proof of `a = b`.
      let eqAB ← mkEq a b
      let falseProof := mkApp hproof (← mkExpectedTypeHint proof eqAB)
      trace[Egrind] "refuted `{a} ≠ {b}` via egg ({expl.num_steps} steps)"
      if ← isDefEq target (mkConst ``False) then
        goal.assign falseProof
      else
        goal.assign (← mkAppOptM ``False.elim #[target, falseProof])
      return
  -- Nothing closed the goal.
  match r.goalEq? with
  | some (lhs, rhs, _, _) =>
    throwError "egrind: could not prove `{lhs} = {rhs}` (egg's e-graph left the sides in distinct e-classes)"
  | none =>
    throwError "egrind: goal is not an equality and no hypothesis contradiction was found\n  goal: {target}"

initialize registerTraceClass `Egrind

end Egrind
