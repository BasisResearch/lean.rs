import Lean
import Egrind.Reify
import EggExpl

/-!
# M1: reconstructing a kernel-checked proof from egg's explanation

egg proves `lhs = rhs` and hands back a **structured explanation** (`EggExpl`): an ordered
chain of single-rule rewrites, each carrying its rule name, direction, and the *path* to the
rewrite site (see `rust/src/egrind.rs`). This module turns that chain into a real Lean proof
term the kernel checks — the soundness path FINDINGS/E3 anticipated.

The key move avoids inverting egg terms back into Lean `Expr`s: we start from the *real* goal
`lhs : Expr` and **replay** egg's steps on it. For each step we navigate `lhs` to the rewrite
site, apply the step's Lean lemma there (unifying to recover the instance), and lift the site
equality to the whole term by positional congruence (`congrArg` through an abstracted motive).
Composing the steps with `Eq.trans` yields `lhs = rhs`, checked by the kernel — no oracle.

M1 covers the rules backed by *unconditional* Lean equations; conditional rules (e.g. `mul-div`,
which needs `b ≠ 0`) and DB-sourced rules come in M1.C.
-/

open Lean Meta

namespace Egrind

/-- Provenance for reconstruction: how each egg rule name maps back to a Lean **proof term** of
its equation. `hyps` covers local hypotheses asserted into egg (rule name → the hypothesis's
`fvar`); any other name is a global theorem (rule name = its declaration), resolved to a constant
with fresh universe metavariables. The proof term is then specialized to the rewrite site. -/
def ruleProof? (rule : String) (hyps : Std.HashMap String Expr) : MetaM (Option Expr) := do
  if let some h := hyps[rule]? then
    return some h
  let n := rule.toName
  if n.isAnonymous then return none
  if (← getEnv).contains n then
    return some (← mkConstWithFreshMVarLevels n)
  else
    return none

/-- egg-child `i` is Lean app-arg `i` (the reifier maps `f a₀ … aₙ` → `(f a₀' … aₙ')` over
*every* argument), so navigation and positional replacement are uniform over `getAppArgs`. -/
def childAt? (e : Expr) (i : Nat) : Option Expr :=
  e.getAppArgs[i]?

/-- Replace the `i`-th argument of an application. -/
def setChild (e : Expr) (i : Nat) (c : Expr) : Expr :=
  mkAppN e.getAppFn (e.getAppArgs.set! i c)

/-- Navigate `e` down `path` (egg child indices) to the subterm at the rewrite site. -/
def navigate (e : Expr) : List Nat → MetaM Expr
  | [] => return e
  | i :: rest => do
    let some c := childAt? e i
      | throwError "egrind reconstruct: path index {i} out of range at{indentExpr e}"
    navigate c rest

/-- Rebuild `e` with the subterm at `path` replaced by `repl` (positional — exactly the one
occurrence egg rewrote, never all occurrences). -/
partial def replaceAtPath (e : Expr) (path : List Nat) (repl : Expr) : MetaM Expr := do
  match path with
  | [] => return repl
  | i :: rest => do
    let some c := childAt? e i
      | throwError "egrind reconstruct: bad path at{indentExpr e}"
    return setChild e i (← replaceAtPath c rest repl)

/-- Parse `"0/1/2"` (egg's `/`-joined child path) into `[0,1,2]`; `""` → `[]` (the root). -/
def parsePath (s : String) : List Nat :=
  if s.isEmpty then [] else (s.splitOn "/").filterMap (·.toNat?)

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

/-- Apply one explanation step to `cur`: at `path`, use `rule` (forward/backward) to rewrite the
site, and lift the site equality to the whole term. Returns the rewritten term and a proof
`cur = next`. -/
def applyStep (cur : Expr) (rule : String) (fwd : Bool) (path : List Nat)
    (hyps : Std.HashMap String Expr) : MetaM (Expr × Expr) := do
  let some lem ← ruleProof? rule hyps
    | throwError "egrind reconstruct: no Lean proof for egg rule `{rule}`"
  -- Synthesized projection rules are closed, universe-*parametric* lambdas, but egg patterns
  -- are level-erased — one pattern (and so one rule name) serves every instantiation the goal
  -- mentions (`Prod.{u,v}` and `Prod.{v,u}` both occur around `Prod.swap`). Generalize the
  -- stored proof's level params to fresh metavariables so the site match picks the right one.
  let lem ← if rule.startsWith "projrule" then do
      let lvlParams := (collectLevelParams {} lem).params
      if lvlParams.isEmpty then pure lem
      else do
        let fresh ← lvlParams.toList.mapM fun _ => mkFreshLevelMVar
        pure (lem.instantiateLevelParams lvlParams.toList fresh)
    else pure lem
  let site ← navigate cur path
  -- Instantiate the equation's binders with metavariables; `L = R` is its equation.
  let (mvars, _, body) ← forallMetaTelescope (← inferType lem)
  -- An `↔`-stated rule converts to an equation via `propext` (matching `reifyEqType`).
  let (lhs, rhs, lemApp) ← match body.eq? with
    | some (_, l, r) => pure (l, r, mkAppN lem mvars)
    | none => match body.iff? with
      | some (l, r) => pure (l, r, mkApp3 (mkConst ``propext) l r (mkAppN lem mvars))
      | none => throwError "egrind reconstruct: rule `{rule}` is not an equation"
  let lemSymm ← mkEqSymm lemApp
  -- Forward: the site matches the lemma LHS and rewrites to the RHS; backward: the reverse.
  let (matchSide, otherSide, siteProof) :=
    if fwd then (lhs, rhs, lemApp) else (rhs, lhs, lemSymm)
  -- FO-first matching (`unifyPattern`): plain `isDefEq` eagerly iota-reduces a ground
  -- proj-of-ctor / match redex at the site instead of assigning the lemma's metavariables.
  unless (← unifyPattern matchSide site) do
    throwError "egrind reconstruct: rule `{rule}` {if fwd then "LHS" else "RHS"} \
      {indentExpr matchSide}\ndoes not match the site{indentExpr site}"
  -- Class binders the site match left unassigned (`[LawfulBEq α]` never occurs in the
  -- equation's sides) are synthesized here.
  for mv in mvars do
    unless ← mv.mvarId!.isAssigned do
      let mty ← instantiateMVars (← inferType mv)
      if (← isClass? mty).isSome then
        if let .some inst ← trySynthInstance mty then
          mv.mvarId!.assign inst
  let nextSite ← instantiateMVars otherSide
  let siteEq ← instantiateMVars siteProof  -- : site = nextSite
  let next ← replaceAtPath cur path nextSite
  -- Lift `siteEq` to `cur = next` by congruence through the motive `fun x => cur[path ← x]`.
  let ty ← inferType site
  let motiveBody ← replaceAtPath cur path (mkBVar 0)
  let motive := mkLambda `x .default ty motiveBody
  let stepProof ← mkCongrArg motive siteEq
  return (next, stepProof)

/-- Reconstruct a kernel-checked proof of `lhs = <egg's final term>` by replaying every step of
egg's explanation onto the real `lhs : Expr`. `hyps` gives the proof term for each rule that is
a local hypothesis. Returns `(finalExpr, proof : lhs = finalExpr)`. -/
def reconstruct (lhs : Expr) (expl : EggExpl) (hyps : Std.HashMap String Expr := {}) :
    MetaM (Expr × Expr) := do
  let n := expl.num_steps.toNatClampNeg
  let mut cur := lhs
  let mut proof ← mkEqRefl lhs
  for i in [1:n] do
    let rule := expl.step_rule (Int64.ofNat i)
    let fwd  := expl.step_forward (Int64.ofNat i)
    let path := parsePath (expl.step_path (Int64.ofNat i))
    let (next, stepProof) ← applyStep cur rule fwd path hyps
    proof ← mkEqTrans proof stepProof
    cur := next
  return (cur, proof)

end Egrind
