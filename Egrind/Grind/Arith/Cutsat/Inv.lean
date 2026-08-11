/-
Vendored from Lean toolchain v4.29.1: Lean/Meta/Tactic/Grind/Arith/Cutsat/Inv.lean
Copyright (c) 2025 Amazon.com, Inc. All Rights Reserved. Apache 2.0. Authors: Leonardo de Moura.
egrind M3 vendoring (cutsat). cutsat Inv.
-/
import Egrind.Grind.Arith.Cutsat.Types
import Egrind.Grind.Arith.Cutsat.Util
namespace Int.Linear
/-- Returns `true` if all coefficients are not `0`. -/
def Poly.checkCoeffsCC : Poly → Bool
  | .num _ => true
  | .add k _ p => k != 0 && checkCoeffsCC p

end Int.Linear

open Lean Meta
open Lean.Meta.Sym (isSameExpr ExprPtr)
namespace Egrind.Grind.Arith.Cutsat

def _root_.Int.Linear.Poly.checkNoElimVarsC (p : Poly) : GoalM Unit := do
  let .add _ x p := p | return ()
  assert! !(← eliminated x)
  checkNoElimVarsC p

def _root_.Int.Linear.Poly.checkOccsC (p : Poly) : GoalM Unit := do
  let .add _ y p := p | return ()
  let rec go (p : Poly) : GoalM Unit := do
    let .add _ x p := p | return ()
    assert! (← getOccursOf x).contains y
    go p
  go p

def _root_.Int.Linear.Poly.checkCnstrOfC (p : Poly) (x : Var) : GoalM Unit := do
  assert! p.isSortedCC
  assert! p.checkCoeffsCC
  unless (← inconsistent) do
    p.checkNoElimVarsC
    p.checkOccsC
  let .add _ y _ := p | unreachable!
  assert! x == y

def checkLeCnstrs (css : PArray (PArray LeCnstr)) (isLower : Bool) : GoalM Unit := do
  let mut x := 0
  for cs in css do
    for c in cs do
      c.p.checkCnstrOfC x
      let .add a _ _ := c.p | unreachable!
      assert! isLower == (a < 0)
    x := x + 1
  return ()

def checkLowers : GoalM Unit := do
  let s ← get'
  assert! s.lowers.size == s.vars.size
  checkLeCnstrs s.lowers (isLower := true)

def checkUppers : GoalM Unit := do
  let s ← get'
  assert! s.uppers.size == s.vars.size
  checkLeCnstrs s.uppers (isLower := false)

def checkDvds : GoalM Unit := do
  let s ← get'
  assert! s.vars.size == s.dvds.size
  let mut x := 0
  for c? in s.dvds do
    if let some c := c? then
      c.p.checkCnstrOfC x
      assert! c.d > 1
    x := x + 1

def checkVars : GoalM Unit := do
  let s ← get'
  let mut num := 0
  for ({ expr }, var) in s.varMap do
    if h : var < s.vars.size then
      let expr' := s.vars[var]
      assert! isSameExpr expr expr'
    else
      unreachable!
    num := num + 1
  assert! s.vars.size == num

def checkElimEqs : GoalM Unit := do
  let s ← get'
  assert! s.elimEqs.size == s.vars.size
  let mut x := 0
  for c? in s.elimEqs do
    if let some c := c? then
      assert! c.p.isSortedCC
      assert! c.p.checkCoeffsCC
      assert! s.elimStack.contains x
      assert! c.p.coeff x != 0
    x := x + 1

def checkElimStack : GoalM Unit := do
  for x in (← get').elimStack do
    assert! (← eliminated x)

def checkDiseqCnstrs : GoalM Unit := do
  let s ← get'
  assert! s.vars.size == s.diseqs.size
  let mut x := 0
  for cs in s.diseqs do
    for c in cs do
      c.p.checkCnstrOfC x
    x := x + 1
  return ()

def checkInvariants : GoalM Unit := do
  checkVars
  checkDvds
  checkLowers
  checkUppers
  checkElimEqs
  checkElimStack
  checkDiseqCnstrs

end Egrind.Grind.Arith.Cutsat
