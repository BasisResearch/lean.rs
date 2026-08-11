/-
Vendored from Lean toolchain v4.29.1: Lean/Meta/Tactic/Grind/Arith/Linear/SearchM.lean
Copyright (c) 2025 Amazon.com, Inc. All Rights Reserved. Apache 2.0. Authors: Leonardo de Moura.
egrind M3 vendoring (linarith). vendored; namespace -> Egrind.Grind.Arith.Linear; traces -> pure (); clashing methods renamed; shim core hooks.
-/
import Egrind.Grind.Arith.Linear.LinearM
open Lean Meta
open Lean.Meta.Sym (isSameExpr ExprPtr)
namespace Egrind.Grind.Arith.Linear

structure Case where
  c : DiseqCnstr
  /--
  Decision variable used to represent the case-split.
  For example, suppose we are splitting on `p ≠ 0`. Then,
  we create a decision variable `h : p < 0`
  -/
  fvarId : FVarId
  /--
  Snapshot of the state for backtracking purposes.
  We do not use a trail stack.
  -/
  saved  : Struct
  deriving Inhabited

/--
State of the model search procedure.
-/
structure Search.State where
  /-- Decision stack (aka case-split stack) -/
  cases   : PArray Case := {}
  /-- Set of decision variables in `cases`. -/
  decVars : FVarIdSet := {}

abbrev SearchM := StateRefT Search.State LinearM

def mkCase (c : DiseqCnstr) : SearchM FVarId := do
  let fvarId ← mkFreshFVarId
  let saved ← getStruct
  modify fun s => { s with
    cases   := s.cases.push { saved, fvarId, c }
    decVars := s.decVars.insert fvarId
  }
  modifyStruct fun s => { s with caseSplits := true }
  return fvarId

end Egrind.Grind.Arith.Linear
