/-
Vendored from Lean toolchain v4.29.1:
  src/lean/Lean/Meta/Tactic/Grind/Arith/CommRing/DenoteExpr.lean
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura

egrind M3 vendoring (CommRing). Changes: module keywords dropped; namespace → `Egrind.Grind.Arith.CommRing`.
The extension methods are **renamed** `denoteExpr` → `denoteE` (and `denoteExpr'` → `denoteE'`): grind's
public `Lean.Grind.CommRing.Poly.denoteExpr` etc. are already in the elaborator (via `import Lean`)
and are bound to grind's own `MonadRing`/`MonadCanon` classes, so egrind must define its versions
(bound to egrind's classes) under a fresh name. All egrind call sites use `denoteE`. Logic UNCHANGED.
-/
import Egrind.Grind.Arith.CommRing.Functions

open Lean Meta

namespace Egrind.Grind.Arith.CommRing
/-!
Helper functions for converting reified terms back into their denotations.
-/

variable [Monad M] [MonadError M] [MonadLiftT MetaM M] [MonadCanon M] [MonadRing M]

def denoteNum (k : Int) : M Expr := do
  let ring ← getRing
  let n := mkRawNatLit k.natAbs
  let ofNatInst ← if let some inst ← synthInstance? (mkApp2 (mkConst ``OfNat [ring.u]) ring.type n) then
    pure inst
  else
    pure <| mkApp3 (mkConst ``Grind.Semiring.ofNat [ring.u]) ring.type ring.semiringInst n
  let n := mkApp3 (mkConst ``OfNat.ofNat [ring.u]) ring.type n ofNatInst
  if k < 0 then
    return mkApp (← getNegFn) n
  else
    return n

def _root_.Lean.Grind.CommRing.Power.denoteE (pw : Power) : M Expr := do
  let x := (← getRing).vars[pw.x]!
  if pw.k == 1 then
    return x
  else
    return mkApp2 (← getPowFn) x (toExpr pw.k)

def _root_.Lean.Grind.CommRing.Mon.denoteE (m : Mon) : M Expr := do
  match m with
  | .unit => denoteNum 1
  | .mult pw m => go m (← pw.denoteE)
where
  go (m : Mon) (acc : Expr) : M Expr := do
    match m with
    | .unit => return acc
    | .mult pw m => go m (mkApp2 (← getMulFn) acc (← pw.denoteE))

def _root_.Lean.Grind.CommRing.Poly.denoteE (p : Poly) : M Expr := do
  match p with
  | .num k => denoteNum k
  | .add k m p => go p (← denoteTerm k m)
where
  denoteTerm (k : Int) (m : Mon) : M Expr := do
    if k == 1 then
      m.denoteE
    else
      return mkApp2 (← getMulFn) (← denoteNum k) (← m.denoteE)

  go (p : Poly) (acc : Expr) : M Expr := do
    match p with
    | .num 0 => return acc
    | .num k => return mkApp2 (← getAddFn) acc (← denoteNum k)
    | .add k m p => go p (mkApp2 (← getAddFn) acc (← denoteTerm k m))

@[specialize]
private def denoteECore (getVar : Nat → Expr) (e : RingExpr) : M Expr := do
  go e
where
  go : RingExpr → M Expr
  | .num k => denoteNum k
  | .natCast k => return mkApp (← getNatCastFn) (mkNatLit k)
  | .intCast k => return mkApp (← getIntCastFn) (mkIntLit k)
  | .var x => return getVar x
  | .add a b => return mkApp2 (← getAddFn) (← go a) (← go b)
  | .sub a b => return mkApp2 (← getSubFn) (← go a) (← go b)
  | .mul a b => return mkApp2 (← getMulFn) (← go a) (← go b)
  | .pow a k => return mkApp2 (← getPowFn) (← go a) (toExpr k)
  | .neg a => return mkApp (← getNegFn) (← go a)

def _root_.Lean.Grind.CommRing.Expr.denoteE (e : RingExpr) : M Expr := do
  let ring ← getRing
  denoteECore (fun x => ring.vars[x]!) e

def _root_.Lean.Grind.CommRing.Expr.denoteE' (vars : Array Expr) (e : RingExpr) : M Expr := do
  denoteECore (fun x => vars[x]!) e

private def mkEq (a b : Expr) : M Expr := do
  let r ← getRing
  return mkApp3 (mkConst ``Eq [r.u.succ]) r.type a b

def EqCnstr.denoteE (c : EqCnstr) : M Expr := do
  mkEq (← c.p.denoteE) (← denoteNum 0)

def PolyDerivation.denoteE (d : PolyDerivation) : M Expr := do
  d.p.denoteE

def DiseqCnstr.denoteE (c : DiseqCnstr) : M Expr := do
  return mkNot (← mkEq (← c.d.denoteE) (← denoteNum 0))

end Egrind.Grind.Arith.CommRing
