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

/-- Map an egg rule name (from `arith_rules` in `rust/src/egg_demo.rs`) to the Lean lemma that
justifies it. Only *unconditional* equations belong here; conditional rules are handled later.
Goals are over `Nat` for M1's first slice, so we use the `Nat.*` lemmas. -/
def ruleLemma? : String → Option Name
  | "commute-mul" => some ``Nat.mul_comm
  | "commute-add" => some ``Nat.add_comm
  | "mul-1"       => some ``Nat.mul_one
  | "add-0"       => some ``Nat.add_zero
  | _             => none

/-- The interpreted binary heads egg descends through (must match `Egrind.binHeads`); each is a
6-argument application `H α α α inst x y`, so its two *explicit* children are the last two
arguments. `interpChild? e i` returns the `i`-th such child (`i ∈ {0,1}`). -/
def interpChild? (e : Expr) (i : Nat) : Option Expr := do
  let n := e.getAppNumArgs
  guard (n ≥ 2 && i < 2)
  return e.getAppArgs[n - 2 + i]!

/-- Replace the `i`-th explicit child of an interpreted binary application. -/
def interpSetChild (e : Expr) (i : Nat) (c : Expr) : Expr :=
  let args := e.getAppArgs
  let n := args.size
  mkAppN e.getAppFn (args.set! (n - 2 + i) c)

/-- Navigate `e` down `path` (egg child indices) to the subterm at the rewrite site. -/
def navigate (e : Expr) : List Nat → MetaM Expr
  | [] => return e
  | i :: rest => do
    let some c := interpChild? e i
      | throwError "egrind reconstruct: path index {i} does not point at an interpreted child of{indentExpr e}"
    navigate c rest

/-- Rebuild `e` with the subterm at `path` replaced by `repl` (positional — exactly the one
occurrence egg rewrote, never all occurrences). -/
partial def replaceAtPath (e : Expr) (path : List Nat) (repl : Expr) : MetaM Expr := do
  match path with
  | [] => return repl
  | i :: rest => do
    let some c := interpChild? e i
      | throwError "egrind reconstruct: bad path at{indentExpr e}"
    return interpSetChild e i (← replaceAtPath c rest repl)

/-- Parse `"0/1/2"` (egg's `/`-joined child path) into `[0,1,2]`; `""` → `[]` (the root). -/
def parsePath (s : String) : List Nat :=
  if s.isEmpty then [] else (s.splitOn "/").filterMap (·.toNat?)

/-- Apply one explanation step to `cur`: at `path`, use `rule` (forward/backward) to rewrite the
site, and lift the site equality to the whole term. Returns the rewritten term and a proof
`cur = next`. -/
def applyStep (cur : Expr) (rule : String) (fwd : Bool) (path : List Nat) :
    MetaM (Expr × Expr) := do
  let some lemName := ruleLemma? rule
    | throwError "egrind reconstruct: no Lean lemma for egg rule `{rule}` (conditional/DB rules are M1.C)"
  let site ← navigate cur path
  -- Instantiate the lemma's binders with metavariables; `L = R` is its equation.
  let lem ← mkConstWithFreshMVarLevels lemName
  let (mvars, _, body) ← forallMetaTelescope (← inferType lem)
  let some (_, lhs, rhs) := body.eq?
    | throwError "egrind reconstruct: lemma `{lemName}` is not an equation"
  let lemApp := mkAppN lem mvars
  let lemSymm ← mkEqSymm lemApp
  -- Forward: the site matches the lemma LHS and rewrites to the RHS; backward: the reverse.
  let (matchSide, otherSide, siteProof) :=
    if fwd then (lhs, rhs, lemApp) else (rhs, lhs, lemSymm)
  unless (← isDefEq matchSide site) do
    throwError "egrind reconstruct: rule `{rule}` {if fwd then "LHS" else "RHS"} \
      {indentExpr matchSide}\ndoes not match the site{indentExpr site}"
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
egg's explanation onto the real `lhs : Expr`. Returns `(finalExpr, proof : lhs = finalExpr)`. -/
def reconstruct (lhs : Expr) (expl : EggExpl) : MetaM (Expr × Expr) := do
  let n := expl.num_steps.toNatClampNeg
  let mut cur := lhs
  let mut proof ← mkEqRefl lhs
  for i in [1:n] do
    let rule := expl.step_rule (Int64.ofNat i)
    let fwd  := expl.step_forward (Int64.ofNat i)
    let path := parsePath (expl.step_path (Int64.ofNat i))
    let (next, stepProof) ← applyStep cur rule fwd path
    proof ← mkEqTrans proof stepProof
    cur := next
  return (cur, proof)

end Egrind
