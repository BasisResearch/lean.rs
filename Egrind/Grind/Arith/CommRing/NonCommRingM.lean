/-
Vendored from Lean toolchain v4.29.1:
  src/lean/Lean/Meta/Tactic/Grind/Arith/CommRing/NonCommRingM.lean
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura

egrind M3 vendoring (CommRing). Changes: module keywords dropped; namespace → `Egrind.Grind.Arith.CommRing`;
`MonadCanon` instance uses identity canonicalization + core `Meta.synthInstance?`; `reportIssue!`
from the shim. The non-commutative ring monad is carried UNCHANGED (egrind's slice targets
commutative rings, but `Reify`/`Proof` reference this monad, so it is vendored for completeness).
-/
import Egrind.Grind.Arith.CommRing.RingM

open Lean Meta

namespace Egrind.Grind.Arith.CommRing

structure NonCommRingM.Context where
  ringId : Nat

/-- We don't want to keep carrying the `RingId` around. -/
abbrev NonCommRingM := ReaderT NonCommRingM.Context GoalM

abbrev NonCommRingM.run (ringId : Nat) (x : NonCommRingM α) : GoalM α :=
  x { ringId }

instance : MonadCanon NonCommRingM where
  canonExpr e := return e
  synthInstance? e := liftM (Lean.Meta.synthInstance? e)

protected def NonCommRingM.getRing : NonCommRingM Ring := do
  let s ← get'
  let ringId := (← read).ringId
  if h : ringId < s.ncRings.size then
    return s.ncRings[ringId]
  else
    throwError "`grind` internal error, invalid ringId"

protected def NonCommRingM.modifyRing (f : Ring → Ring) : NonCommRingM Unit := do
  let ringId := (← read).ringId
  modify' fun s => { s with ncRings := s.ncRings.modify ringId f }

instance : MonadRing NonCommRingM where
  getRing := NonCommRingM.getRing
  modifyRing := NonCommRingM.modifyRing

def getTermNonCommRingId? (e : Expr) : GoalM (Option Nat) := do
    return (← get').exprToNCRingId.find? { expr := e }

def setTermNonCommRingId (e : Expr) : NonCommRingM Unit := do
  let ringId := (← read).ringId
  if let some ringId' ← getTermNonCommRingId? e then
    unless ringId' == ringId do
      reportIssue! "expression in two different rings{indentExpr e}"
    return ()
  modify' fun s => { s with exprToNCRingId := s.exprToNCRingId.insert { expr := e } ringId }

instance : MonadSetTermId NonCommRingM where
  setTermId e := setTermNonCommRingId e

end Egrind.Grind.Arith.CommRing
