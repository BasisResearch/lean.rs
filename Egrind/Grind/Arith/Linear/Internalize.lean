/-
Vendored from Lean toolchain v4.29.1: Lean/Meta/Tactic/Grind/Arith/Linear/Internalize.lean
Copyright (c) 2025 Amazon.com, Inc. All Rights Reserved. Apache 2.0. Authors: Leonardo de Moura.
egrind M3 vendoring (linarith). vendored; namespace -> Egrind.Grind.Arith.Linear; traces -> pure (); clashing methods renamed; shim core hooks.
-/
import Egrind.Grind.Arith.Linear.OfNatModule
import Egrind.Grind.Arith.Util
import Egrind.Grind.Arith.Linear.StructId
import Egrind.Grind.Arith.Linear.Var
import Egrind.Grind.Arith.Linear.Util
import Egrind.Grind.Arith.Linear.Reify
open Lean Meta
open Lean.Meta.Sym (isSameExpr ExprPtr)
namespace Egrind.Grind.Arith.Linear

/-- If `e` is a function application supported by the linarith module, return its type. -/
private def getType? (e : Expr) : Option Expr :=
  match_expr e with
  | HAdd.hAdd _ _ α _ _ _ => some α
  | HSub.hSub _ _ α _ _ _ => some α
  | HMul.hMul _ _ α _ _ _ => some α
  | HSMul.hSMul _ _ α _ _ _ => some α
  | Neg.neg α _ _ => some α
  | Zero.zero α _ => some α
  | One.one α _ => some α
  | OfNat.ofNat α _ _ => some α
  | NatCast.natCast α _ _ => some α
  | IntCast.intCast α _ _ => some α
  | _ => none

private def isForbiddenParent (parent? : Option Expr) : Bool :=
  if let some parent := parent? then
    if getType? parent |>.isSome then
      true
    else
      -- We also ignore the following parents.
      -- Remark: `HDiv` should appear in `getType?` as soon as we add support for `Field`
      match_expr parent with
      | LT.lt _ _ _ _ => true
      | LE.le _ _ _ _ => true
      | HDiv.hDiv _ _ _ _ _ _ => true
      | HMod.hMod _ _ _ _ _ _ => true
      | _ => false
  else
    true

partial def markVars (e : Expr) : LinearM Unit := do
  match_expr e with
  | HAdd.hAdd _ _ _ i a b =>
    if isAddInst (← getStruct) i then markVars a; markVars b else markVar e
  | HSub.hSub _ _ _ i a b => if isSubInst (← getStruct) i then markVars a; markVars b else markVar e
  | HMul.hMul _ _ _ i a b =>
    if isHomoMulInst (← getStruct) i then
      if isNumeral a then
        return (← markVar b)
      else if isNumeral b then
        return (← markVar a)
      else
        markVar a; markVar b; markVar e
        return
    markVar e
  | HSMul.hSMul _ _ _ i a b =>
    if isSMulIntInst (← getStruct) i then
      if (← getIntValue? a).isSome then
        return (← markVar b)
    if isSMulNatInst (← getStruct) i then
      if (← getNatValue? a).isSome then
        return (← markVar b)
    markVar e
  | Neg.neg _ _ a => markVars a
  | Zero.zero _ _ => return ()
  | OfNat.ofNat _ _ _ => return ()
  | _ => markVar e
where
  markVar (e : Expr) : LinearM Unit :=
    discard <| mkVar e
  isNumeral (e : Expr) : Bool :=
    match_expr e with
    | Neg.neg _ _ a => isNumeral a
    | OfNat.ofNat _ n _ => isNatNum n
    | _ => false

def internalize (e : Expr) (parent? : Option Expr) : GoalM Unit := do
  unless (← getConfig).linarith do return ()
  if isIntModuleVirtualParent parent? then
    -- `e` is an auxiliary term used to convert `CommRing` to `IntModule`
    return ()
  let some type := getType? e | return ()
  if isForbiddenParent parent? then return ()
  if let some structId ← getStructId? type then LinearM.run structId do
    pure ()
    setTermStructId e
    linearExt.markTerm e
    markVars e
  else if let some natStructId ← getNatStructId? type then OfNatModuleM.run natStructId do
    let (e', _) ← ofNatModule e
    pure ()
    linearExt.markTerm e

/-- Internalize an equality endpoint even when it is an atomic NatModule term. The core grind
traversal marks such endpoints before invoking the solver; the standalone driver must do so
explicitly. -/
def internalizeNatModuleTerm (e : Expr) : GoalM Unit := do
  let type ← inferType e
  let some natStructId ← getNatStructId? type | return ()
  OfNatModuleM.run natStructId do
    discard <| ofNatModule e

end Egrind.Grind.Arith.Linear
