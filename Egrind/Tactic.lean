import Lean
import Sexp
import EggProof
import Egrind.Reify

/-!
# `egrind` tactic — M0 skeleton

M0's job is *packaging*: prove that a tactic which drives the real Rust/egg FFI **at
elaboration time** works under a plain `lake build` (see `experiments/EGRIND_PLAN.md`, M0).
So this tactic really does reify the goal, cross the FFI into egg, saturate an e-graph, and
test e-class equality — the whole machine end to end — but only *closes* the goal in the
congruence-trivial case, where the sound proof is `Eq.refl` and the kernel checks it.

Equational-rewrite reconstruction (mapping egg's explanation chain to a checked proof) is M1;
until it lands, a goal that egg closes only *via rewrites* is reported as out of M0 scope
rather than closed with an unchecked term. That keeps M0 honest: every goal `egrind` closes
here is closed by a kernel-checked `rfl`.
-/

open Lean Meta Elab Tactic

namespace Egrind

/-- Result of asking egg whether two reified sides are equal, with enough detail for the M0
close decision. `steps` is the length of egg's explanation chain: `≤ 1` means the two terms
were already in one e-class with no rewrite applied (pure congruence). -/
structure EggVerdict where
  proven : Bool
  steps  : Nat
  flat   : String

/-- Reify both sides of the goal and run egg on one shared e-graph (the only correct
equivalence test — see FINDINGS E2). Returns egg's verdict plus the reified sides for logging
and (later) reconstruction. -/
def runEgg (lhs rhs : Expr) : MetaM (EggVerdict × Sexp × Sexp) := do
  let ((sl, sr), _st) ← ReifyM.run do
    let sl ← reify lhs
    let sr ← reify rhs
    pure (sl, sr)
  let p := EggProof.run sl sr
  let verdict : EggVerdict :=
    { proven := p.proven, steps := p.num_steps.toNatClampNeg, flat := p.flat }
  return (verdict, sl, sr)

/-- The `egrind` tactic (M0). Expects an equality goal, drives egg, and closes by `rfl` when
egg proves the sides congruent with no rewrite step. -/
elab "egrind" : tactic => do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := target.eq?
    | throwError "egrind: goal is not an equality `a = b`\n  goal: {target}"
  let (verdict, sl, sr) ← runEgg lhs rhs
  trace[Egrind] "reified  LHS = {sl.render}   RHS = {sr.render}"
  trace[Egrind] "egg: proven={verdict.proven} steps={verdict.steps}"
  unless verdict.proven do
    throwError "egrind: egg could not prove the sides equal (distinct e-classes)\n  LHS = {sl.render}\n  RHS = {sr.render}"
  if verdict.steps ≤ 1 then
    -- Pure congruence: the sides share an e-class with no rewrite. The sound proof is `rfl`;
    -- the kernel checks `lhs =?= rhs` when we close, so this cannot close a false goal.
    goal.refl
  else
    throwError "egrind: goal needs equational rewriting ({verdict.steps}-step egg proof); \
      proof reconstruction from egg explanations is M1 and not yet implemented.\n\
      egg explanation:\n{verdict.flat}"

initialize registerTraceClass `Egrind

end Egrind
