/-
Vendored from Lean toolchain v4.29.1: Lean/Meta/Tactic/Grind/Arith/Linear/OfNatModule.lean
Copyright (c) 2025 Amazon.com, Inc. All Rights Reserved. Apache 2.0. Authors: Leonardo de Moura.
egrind M3 vendoring (linarith). vendored; namespace -> Egrind.Grind.Arith.Linear; traces -> pure (); clashing methods renamed; shim core hooks.
-/
import Egrind.Grind.Arith.Linear.LinearM
import Init.Grind.Module.OfNatModule
import Init.Grind.Module.NatModuleNorm
import Lean.Meta.Tactic.Grind.Arith.Linear.ToExpr
import Init.Data.Nat.Order
import Init.Data.Order.Lemmas
import Lean.Data.RArray
open Lean Meta
open Lean.Meta.Sym (isSameExpr ExprPtr)
namespace Egrind.Grind.Arith.Linear

structure OfNatModuleM.Context where
  natStructId : Nat

abbrev OfNatModuleM := ReaderT OfNatModuleM.Context GoalM

abbrev OfNatModuleM.run (natStructId : Nat) (x : OfNatModuleM α) : GoalM α :=
  x { natStructId }

abbrev getNatStructId : OfNatModuleM Nat :=
  return (← read).natStructId

def getNatStruct : OfNatModuleM NatStruct := do
  let s ← get'
  let natStructId ← getNatStructId
  if h : natStructId < s.natStructs.size then
    return s.natStructs[natStructId]
  else
    throwError "`grind` internal error, invalid natStructId"

protected def OfNatModuleM.getStruct : OfNatModuleM Struct := do
  let ns ← getNatStruct
  LinearM.run ns.structId getStruct

instance : MonadGetStruct OfNatModuleM where
  getStruct := OfNatModuleM.getStruct

@[inline] def modifyNatStruct (f : NatStruct → NatStruct) : OfNatModuleM Unit := do
  let id ← getNatStructId
  modify' fun s => { s with natStructs := s.natStructs.modify id f }

def getTermNatStructId? (e : Expr) : GoalM (Option Nat) := do
  return (← get').exprToNatStructId.find? { expr := e }

/-- Returns `some natStructId` if `a` and `b` are elements of the same `NatModule` structure. -/
def inSameNatStruct? (a b : Expr) : GoalM (Option Nat) := do
  let some id ← getTermNatStructId? a | return none
  let some id' ← getTermNatStructId? b | return none
  unless id == id' do return none -- This can happen when we have heterogeneous equalities
  return id

def setTermNatStructId (e : Expr) : OfNatModuleM Unit := do
  let id ← getNatStructId
  if let some id' ← getTermNatStructId? e then
    unless id' == id do
      reportIssue! "expression in two different nat module structures in linarith module{indentExpr e}"
    return ()
  modify' fun s => { s with exprToNatStructId := s.exprToNatStructId.insert { expr := e } id }

private def mkOfNatModuleVar (e : Expr) : OfNatModuleM (Expr × Expr) := do
  if let some r := (← getNatStruct).termMap.find? { expr := e } then
    return r
  else
    let s ← getNatStruct
    let toQe ← shareCommon (mkApp s.toQFn e)
    let h    := mkApp s.rfl_q toQe
    let r := (toQe, h)
    modifyNatStruct fun s => { s with termMap := s.termMap.insert { expr := e } r }
    setTermNatStructId e
    linearExt.markTerm e
    return r

private def isAddInst (natStruct : NatStruct) (inst : Expr) : Bool :=
  isSameExpr natStruct.addFn.appArg! inst
private def isZeroInst (natStruct : NatStruct) (inst : Expr) : Bool :=
  isSameExpr natStruct.zero.appArg! inst
private def isSMulInst (natStruct : NatStruct) (inst : Expr) : Bool :=
  isSameExpr natStruct.smulFn.appArg! inst

private partial def ofNatModule' (e : Expr) : OfNatModuleM (Expr × Expr) := do
  let s ← getStruct
  let ns ← getNatStruct
  match_expr e with
  | HAdd.hAdd _ _ _ i a b =>
    if isAddInst ns i then
      let (a', ha) ← ofNatModule' a
      let (b', hb) ← ofNatModule' b
      let e' := mkApp2 s.addFn a' b'
      let h := mkApp8 (mkConst ``Grind.IntModule.OfNatModule.add_congr [ns.u]) ns.type ns.natModuleInst a b a' b' ha hb
      pure (e', h)
    else
      mkOfNatModuleVar e
  | HSMul.hSMul _ _ _ i a b =>
    if isSMulInst ns i then
      let (b', hb) ← ofNatModule' b
      let e' := mkApp2 s.nsmulFn a b'
      let h := mkApp6 (mkConst ``Grind.IntModule.OfNatModule.smul_congr [ns.u]) ns.type ns.natModuleInst a b b' hb
      pure (e', h)
    else
      mkOfNatModuleVar e
  | Zero.zero _ i =>
    if isZeroInst ns i then
      let e' := s.zero
      let h := mkApp2 (mkConst ``Grind.IntModule.OfNatModule.toQ_zero [ns.u]) ns.type ns.natModuleInst
      pure (e', h)
    else
      mkOfNatModuleVar e
  | OfNat.ofNat _ _ _ =>
    if (← isDefEqD e ns.zero) then
      let e' := s.zero
      let h := mkApp2 (mkConst ``Grind.IntModule.OfNatModule.toQ_zero [ns.u]) ns.type ns.natModuleInst
      pure (e', h)
    else
      mkOfNatModuleVar e
  | _ => mkOfNatModuleVar e

def ofNatModule (e : Expr) : OfNatModuleM (Expr × Expr) := do
  if let some r := (← getNatStruct).termMap.find? { expr := e } then
    return r
  else
    let (e', h) ← ofNatModule' e
    let r ← preprocess e'
    let (e', h) ← if let some proof := r.proof? then
      pure (r.expr, (← mkEqTrans h proof))
    else
      pure (r.expr, h)
    setTermNatStructId e
    modifyNatStruct fun s => { s with termMap := s.termMap.insert { expr := e } (e', h) }
    return (e', h)

private structure ReifyM.State where
  varMap : Std.HashMap ExprPtr Var := {}
  vars : Array Expr := #[]

private abbrev ReifyM := StateRefT ReifyM.State OfNatModuleM

private abbrev ReifyM.run (x : ReifyM α) : OfNatModuleM α := do
  StateRefT'.run' x {}

private def reifyVar (e : Expr) : ReifyM Grind.Linarith.Expr := do
  if let some x := (← get).varMap[{ expr := e : ExprPtr}]? then
    return .var x
  else
    let x := (← get).vars.size
    modify fun s => { s with vars := s.vars.push e, varMap := s.varMap.insert { expr := e } x }
    return .var x

private partial def reify (e : Expr) : ReifyM Grind.Linarith.Expr := do
  let ns ← getNatStruct
  match_expr e with
  | HAdd.hAdd _ _ _ i a b =>
    if isAddInst ns i then
      return .add (← reify a) (← reify b)
    else
      reifyVar e
  | HSMul.hSMul _ _ _ i a b =>
    if isSMulInst ns i then
      let some a ← getNatValue? a | reifyVar e
      return .natMul a (← reify b)
    else
      reifyVar e
  | Zero.zero _ i =>
    if isZeroInst ns i then
      return .zero
    else
      reifyVar e
  | OfNat.ofNat _ _ _ =>
    if (← isDefEqD e ns.zero) then
      return .zero
    else
      reifyVar e
  | _ => reifyVar e

private def proveNatModuleEqCore? (a b : Expr) : ReifyM (Option Expr) := do
  let ea ← reify a
  let eb ← reify b
  let pa := ea.toPolyN
  let pb := eb.toPolyN
  unless pa == pb do return none
  let ns ← getNatStruct
  let vars := (← get).vars
  let ctx ← if h : 0 < vars.size then
    RArray.toExpr ns.type id (RArray.ofFn (vars[·]) h)
  else
    RArray.toExpr ns.type id (RArray.leaf ns.zero)
  return some <| mkApp6 (mkConst ``Grind.Linarith.eq_normN [ns.u]) ns.type
    ns.natModuleInst ctx (toExpr ea) (toExpr eb) eagerReflBoolTrue

def proveNatModuleEq? (a b : Expr) : GoalM (Option Expr) := do
  if ← isDefEq a b then return some (← mkEqRefl a)
  let some natStructId ← inSameNatStruct? a b | return none
  OfNatModuleM.run natStructId <| ReifyM.run <| proveNatModuleEqCore? a b

def normNatModuleDiseq (a b : Expr) : OfNatModuleM Unit := do
  let some heq ← ReifyM.run (proveNatModuleEqCore? a b) | return ()
  closeGoal <| mkApp (← mkDiseqProof a b) heq

end Egrind.Grind.Arith.Linear
