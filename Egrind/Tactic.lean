import Lean
import Sexp
import EggExpl
import Egrind.Reify
import Egrind.Reconstruct

/-!
# `egrind` tactic

`egrind` reifies an equality goal, drives egg on one shared e-graph at elaboration time, and —
when egg proves the sides equal — reconstructs a **kernel-checked** proof from egg's structured
explanation by replaying the rewrite chain onto the real goal term (see `Egrind.Reconstruct`).
No trusted oracle: the kernel checks the final term.

M1 status: the congruence-trivial case and equational rewrites backed by *unconditional* Lean
lemmas close with real proofs; conditional/DB-sourced rules and the refutation (`False`) framing
are the next M1 steps. A rule egrind can't yet justify is reported cleanly, never faked.
-/

open Lean Meta Elab Tactic

namespace Egrind

/-- Reify both sides of the goal onto one egg e-graph and ask egg for a structured proof. -/
def proveEq (lhs rhs : Expr) : MetaM (EggExpl × Sexp × Sexp) := do
  let ((sl, sr), _st) ← ReifyM.run do
    let sl ← reify lhs
    let sr ← reify rhs
    pure (sl, sr)
  return (EggExpl.prove sl sr, sl, sr)

/-- The `egrind` tactic. Expects an equality goal, drives egg, and closes with a proof
reconstructed from egg's explanation and checked by the kernel. -/
elab "egrind" : tactic => do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := target.eq?
    | throwError "egrind: goal is not an equality `a = b`\n  goal: {target}"
  let (expl, sl, sr) ← proveEq lhs rhs
  trace[Egrind] "reified  LHS = {sl.render}   RHS = {sr.render}"
  trace[Egrind] "egg: proven={expl.proven} steps={expl.num_steps}"
  unless expl.proven do
    throwError "egrind: egg could not prove the sides equal (distinct e-classes)\n  LHS = {sl.render}\n  RHS = {sr.render}"
  -- Replay egg's explanation onto the real `lhs` to get a checked proof `lhs = cur`.
  let (cur, proof) ← reconstruct lhs expl
  unless (← isDefEq cur rhs) do
    throwError "egrind: reconstructed term does not match the goal RHS\n  got: {cur}\n  rhs: {rhs}"
  goal.assign (← mkExpectedTypeHint proof target)

initialize registerTraceClass `Egrind

end Egrind
