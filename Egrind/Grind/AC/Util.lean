/-
Vendored from Lean toolchain v4.29.1:
  src/lean/Lean/Meta/Tactic/Grind/AC/Util.lean
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura

egrind M3 vendoring (AC solver). Changes from upstream:
  - module-system keywords dropped; namespace `Lean.Meta.Grind.AC` → `Egrind.Grind.AC`;
  - `ProveEq`/`Simp`/`Arith.CommRing.RingId` imports dropped — the shim (`Egrind.Grind.Shim`)
    supplies `getConfig`/`internalize`/`getGeneration`/`preprocessLight` and stubs
    `Arith.CommRing.getCommRingId?`/`getCommSemiringId?` (never reached: `Config.ring` is `false`);
  - the `trace[grind.debug.ac.op]` line dropped (the real grind, also loaded in the elaborator,
    already owns that trace class).
The AC monad `ACM`, operator detection (`getOpId?`), variable allocation (`mkVar`), and reification
helpers are carried UNCHANGED.
-/
import Egrind.Grind.AC.Types

open Lean Meta
open Lean.Meta.Sym (isSameExpr ExprPtr)

namespace Egrind.Grind.AC
open Lean.Grind

def get' : GoalM State := do
  acExt.getState

@[inline] def modify' (f : State → State) : GoalM Unit := do
  acExt.modifyState f

def checkMaxSteps : GoalM Bool := do
  return (← get').steps >= (← getConfig).acSteps

def incSteps : GoalM Unit := do
  modify' fun s => { s with steps := s.steps + 1 }

structure ACM.Context where
  opId : Nat

class MonadGetStruct (m : Type → Type) where
  getStruct : m Struct

export MonadGetStruct (getStruct)

@[always_inline]
instance (m n) [MonadLift m n] [MonadGetStruct m] : MonadGetStruct n where
  getStruct    := liftM (getStruct : m Struct)

abbrev ACM := ReaderT ACM.Context GoalM

abbrev ACM.run (opId : Nat) (x : ACM α) : GoalM α :=
  x { opId }

abbrev getOpId : ACM Nat :=
  return (← read).opId

protected def ACM.getStruct : ACM Struct := do
  let s ← get'
  let opId ← getOpId
  if h : opId < s.structs.size then
    return s.structs[opId]
  else
    throwError "`grind` internal error, invalid structure id"

instance : MonadGetStruct ACM where
  getStruct := ACM.getStruct

def modifyStruct (f : Struct → Struct) : ACM Unit := do
  let opId ← getOpId
  modify' fun s => { s with structs := s.structs.modify opId f }

def getOp : ACM Expr :=
  return (← getStruct).op

private def notAssoc : Std.HashSet Name :=
  Std.HashSet.ofList [``Eq, ``And, ``Or, ``Iff, ``getElem, ``OfNat.ofNat, ``ite, ``dite, ``cond, ``LT.lt, ``LE.le]

/--
Returns `true` if `op` is an arithmetic operator supported in other modules.
Remark: `f == op.getAppFn!`
-/
private def isArithOpInOtherModules (_op : Expr) (_f : Expr) : GoalM Bool := do
  -- egrind's AC slice leaves `Config.ring := false`, so grind's "is this op already owned by a ring
  -- module?" filter is always short-circuited. The upstream body called
  -- `Arith.CommRing.getCommRingId?`/`getCommSemiringId?`; egrind now vendors the *real* CommRing
  -- detection under those names, and AC never needs it, so this filter is simplified to `false`.
  unless (← getConfig).ring do return false
  return false

def getTermOpIds (e : Expr) : GoalM (List Nat) := do
  return (← get').exprToOpIds.find? { expr := e } |>.getD []

private def insertOpId (m : PHashMap ExprPtr (List Nat)) (e : Expr) (opId : Nat) : PHashMap ExprPtr (List Nat) :=
  let ids := if let some ids := m.find? { expr := e } then
    go ids
  else
    [opId]
  m.insert { expr := e } ids
where
  go : List Nat → List Nat
  | [] => [opId]
  | id::ids => if opId < id then
    opId :: id :: ids
  else if opId == id then
    opId :: ids
  else
    id :: go ids

def addTermOpId (e : Expr) : ACM Unit := do
  let opId ← getOpId
  modify' fun s => { s with exprToOpIds := insertOpId s.exprToOpIds e opId }

def mkVar (e : Expr) : ACM AC.Var := do
  -- Canonicalize through the shim's persistent hash-cons so structurally-equal terms from
  -- different sources share a pointer — in particular the neutral element `0` synthesized from
  -- the `LawfulIdentity` instance and the goal's own `0` (`max b 0`), which the pointer-keyed
  -- `varMap` would otherwise split into distinct variables, defeating neutral-element elimination.
  let e ← Egrind.Grind.canon e
  let s ← getStruct
  if let some var := s.varMap.find? { expr := e } then
    return var
  let var : AC.Var := s.vars.size
  modifyStruct fun s => { s with
    vars       := s.vars.push e
    varMap     := s.varMap.insert { expr := e } var
  }
  addTermOpId e
  acExt.markTerm e
  return var

def getOpId? (op : Expr) : GoalM (Option Nat) := do
  if let some id? := (← get').opIdOf.find? { expr := op } then
    return id?
  let id? ← go
  modify' fun s => { s with opIdOf := s.opIdOf.insert { expr := op } id? }
  return id?
where
  go : GoalM (Option Nat) := do
    let f := op.getAppFn
    if let .const declName _ := f then
      if notAssoc.contains declName then return none
    let .forallE _ α b _ ← whnf (← inferType op) | return none
    if b.hasLooseBVars then return none
    let .forallE _ α₂ α₃ _ ← whnf b | return none
    if α₃.hasLooseBVars then return none
    unless (← isDefEq α α₂) do return none
    unless (← isDefEq α α₃) do return none
    if (← isArithOpInOtherModules op f) then return none
    let u ← getLevel α
    let assocType := mkApp2 (mkConst ``Std.Associative [u]) α op
    let some assocInst ← synthInstance? assocType | return none
    let commType := mkApp2 (mkConst ``Std.Commutative [u]) α op
    let commInst? ← synthInstance? commType
    let idempotentType := mkApp2 (mkConst ``Std.IdempotentOp [u]) α op
    let idempotentInst? ← synthInstance? idempotentType
    let (neutralInst?, neutral?) ← do
      let neutral ← mkFreshExprMVar α
      let identityType := mkApp3 (mkConst ``Std.LawfulIdentity [u]) α op neutral
      if let some identityInst ← synthInstance? identityType then
        let neutral ← instantiateExprMVars neutral
        let neutral ← preprocessLight neutral
        internalize neutral (← getGeneration op)
        pure (some identityInst, some neutral)
      else
        pure (none, none)
    let id := (← get').structs.size
    modify' fun s => { s with
      structs := s.structs.push {
        id, type := α, u, op, neutral?, assocInst, commInst?,
        idempotentInst?, neutralInst?
    }}
    if let some neutral := neutral? then ACM.run id do
      -- Create neutral variable to ensure it is variable 0
      discard <| mkVar neutral
    return some id

def isOp? (e : Expr) : ACM (Option (Expr × Expr)) := do
  unless e.isApp && e.appFn!.isApp do return none
  unless isSameExpr e.appFn!.appFn! (← getOp) do return none
  return some (e.appFn!.appArg!, e.appArg!)

def isCommutative : ACM Bool :=
  return (← getStruct).commInst?.isSome

def hasNeutral : ACM Bool :=
  return (← getStruct).neutralInst?.isSome

def isIdempotent : ACM Bool :=
  return (← getStruct).idempotentInst?.isSome

end Egrind.Grind.AC
