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

/-- Which vendored theory solvers `egrind` may use. Mirrors grind's `-order`/`-ac`/`-ring`/
`-linarith`/`-lia` disable flags: a flag turns the corresponding solver off (all on by default). -/
structure Enabled where
  order    : Bool := true
  ac       : Bool := true
  ring     : Bool := true
  linarith : Bool := true
  lia      : Bool := true
  deriving Inhabited, Repr

/-- Close `goal`: saturate the incremental e-graph (equality or refutation, with in-loop
conditional/forward E-matching); else split on a disjunction hypothesis and recurse into each
branch, combining the per-branch proofs (`cases` builds the `Or.elim`). -/
partial def egrindCore (goal : MVarId) (caps : EggCaps := {}) (en : Enabled := {})
    (onlyLocal : Bool := false) : TacticM Unit := do
  if ← trySaturateClose goal (caps := caps) (onlyLocal := onlyLocal) then
    trace[Egrind] "closed via the egg saturation core"; return
  -- M3: grind's vendored theory solvers on the egg-backed shim (Order, AC, CommRing, linarith, cutsat).
  -- Each is gated by an `Enabled` flag (grind's `-order`/`-ac`/`-ring`/`-linarith`/`-lia` parity).
  if en.order    then if ← trySolveOrder goal    then trace[Egrind] "closed by the Order solver"; return
  if en.ac       then if ← trySolveAC goal        then trace[Egrind] "closed by the AC solver"; return
  if en.ring     then if ← trySolveRing goal      then trace[Egrind] "closed by the CommRing solver"; return
  if en.linarith then if ← trySolveLinarith goal  then trace[Egrind] "closed by the linarith solver"; return
  if en.lia      then if ← trySolveCutsat goal     then trace[Egrind] "closed by the cutsat (lia) solver"; return
  if let some fvarId ← findOrHyp goal then
    trace[Egrind] "case-splitting on a disjunction hypothesis"
    let subs ← goal.cases fvarId
    for s in subs do
      egrindCore s.mvarId caps en onlyLocal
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
-- grind-style per-solver disable flags.
syntax "-" &"order"    : egrindOpt
syntax "-" &"ac"       : egrindOpt
syntax "-" &"ring"     : egrindOpt
syntax "-" &"linarith" : egrindOpt
syntax "-" &"lia"      : egrindOpt
-- grind-style `only`: suppress the ambient `@[grind]` equational database.
syntax "only" : egrindOpt

/-- The `egrind` tactic, with optional egg runaway caps, grind-style solver-disable flags, and
`only`: `egrind only (iters := 100) (timeout := 5) -ring -linarith`. Set `trace.Egrind` to see
which path closed the goal. -/
elab "egrind" opts:egrindOpt* : tactic => do
  let mut caps : EggCaps := {}
  let mut en : Enabled := {}
  let mut onlyLocal := false
  for o in opts do
    match o.raw[0].getAtomVal with
    | "only" => onlyLocal := true
    | "-" =>
      match o.raw[1].getAtomVal with
      | "order"    => en := { en with order := false }
      | "ac"       => en := { en with ac := false }
      | "ring"     => en := { en with ring := false }
      | "linarith" => en := { en with linarith := false }
      | "lia"      => en := { en with lia := false }
      | _          => pure ()
    | _ =>  -- a `(dim := n)` cap
      let v : Int64 := Int64.ofNat (TSyntax.getNat ⟨o.raw[3]⟩)
      match o.raw[1].getAtomVal with
      | "iters"   => caps := { caps with iters := v }
      | "nodes"   => caps := { caps with nodes := v }
      | "timeout" => caps := { caps with seconds := v }
      | _         => pure ()
  egrindCore (← getMainGoal) caps en onlyLocal
  replaceMainGoal []

initialize registerTraceClass `Egrind

end Egrind
