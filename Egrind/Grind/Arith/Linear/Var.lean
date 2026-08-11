/-
Vendored from Lean toolchain v4.29.1: Lean/Meta/Tactic/Grind/Arith/Linear/Var.lean
Copyright (c) 2025 Amazon.com, Inc. All Rights Reserved. Apache 2.0. Authors: Leonardo de Moura.
egrind M3 vendoring (linarith). vendored; namespace -> Egrind.Grind.Arith.Linear; traces -> pure (); clashing methods renamed; shim core hooks.
-/
import Egrind.Grind.Arith.Linear.LinearM
import Egrind.Grind.Arith.Linear.Util
open Lean Meta
open Lean.Meta.Sym (isSameExpr ExprPtr)
namespace Egrind.Grind.Arith.Linear

def mkVar (e : Expr) (mark := true) : LinearM Var := do
  let s ← getStruct
  if let some var := s.varMap.find? { expr := e } then
    return var
  let var : Var := s.vars.size
  modifyStruct fun s => { s with
    vars       := s.vars.push e
    varMap     := s.varMap.insert { expr := e } var
    lowers     := s.lowers.push {}
    uppers     := s.uppers.push {}
    diseqs     := s.diseqs.push {}
    occurs     := s.occurs.push {}
    elimEqs    := s.elimEqs.push none
  }
  setTermStructId e
  if mark then
    linearExt.markTerm e
  return var

end Egrind.Grind.Arith.Linear
