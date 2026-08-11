import Lean
import Sexp
import EggExpl
import Egrind.Reify
import Egrind.Reconstruct
import Egrind.Rules
import Egrind.Saturate
import Egrind.Solvers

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

/-- The first local hypothesis whose type is a disjunction `A ∨ B`, for case splitting. -/
def findOrHyp (goal : MVarId) : MetaM (Option FVarId) := goal.withContext do
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    if (← instantiateMVars ldecl.type).isAppOfArity ``Or 2 then
      return some ldecl.fvarId
  return none

/-- Close `goal`: saturate the incremental e-graph (equality or refutation, with in-loop
conditional/forward E-matching); else split on a disjunction hypothesis and recurse into each
branch, combining the per-branch proofs (`cases` builds the `Or.elim`). -/
partial def egrindCore (goal : MVarId) (caps : EggCaps := {}) : TacticM Unit := do
  if ← trySaturateClose goal (caps := caps) then return
  -- M3: grind's vendored theory solvers on the egg-backed shim (Order, AC, CommRing, linarith, cutsat).
  if ← trySolveOrder goal then return
  if ← trySolveAC goal then return
  if ← trySolveRing goal then return
  if ← trySolveLinarith goal then return
  if ← trySolveCutsat goal then return
  if let some fvarId ← findOrHyp goal then
    let subs ← goal.cases fvarId
    for s in subs do
      egrindCore s.mvarId caps
    return
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    match target.eq? with
    | some (_, lhs, rhs) =>
      throwError "egrind: could not prove `{lhs} = {rhs}` (egg's e-graph left the sides in distinct e-classes)"
    | none =>
      throwError "egrind: could not close goal (not an equality, no hypothesis contradiction, no split)\n  goal: {target}"

/-- egg runaway-cap options for `egrind` (M4): `(iters := n)`, `(nodes := n)`, `(timeout := s)`,
in any order. Each caps a dimension of egg's saturation `Runner`; omitting one keeps egg's default.
Tighter caps only ever prove *fewer* goals (sound). -/
declare_syntax_cat egrindOpt
syntax "(" &"iters"   " := " num ")" : egrindOpt
syntax "(" &"nodes"   " := " num ")" : egrindOpt
syntax "(" &"timeout" " := " num ")" : egrindOpt

/-- The `egrind` tactic, with optional egg runaway caps: `egrind (iters := 100) (timeout := 5)`. -/
elab "egrind" opts:egrindOpt* : tactic => do
  let mut caps : EggCaps := {}
  for o in opts do
    let v : Int64 := Int64.ofNat (TSyntax.getNat ⟨o.raw[3]⟩)
    match o.raw[1].getAtomVal with
    | "iters"   => caps := { caps with iters := v }
    | "nodes"   => caps := { caps with nodes := v }
    | "timeout" => caps := { caps with seconds := v }
    | _         => pure ()
  egrindCore (← getMainGoal) caps
  replaceMainGoal []

initialize registerTraceClass `Egrind

end Egrind
