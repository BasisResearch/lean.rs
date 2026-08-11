/-
Vendored from Lean toolchain v4.29.1: Lean/Meta/Tactic/Grind/Arith/Cutsat/CommRing.lean
Copyright (c) 2025 Amazon.com, Inc. All Rights Reserved. Apache 2.0. Authors: Leonardo de Moura.
egrind M3 vendoring (cutsat). cutsat CommRing.
-/
import Egrind.Grind.Arith.Cutsat.Types
import Egrind.Grind.Arith.CommRing.RingId
import Egrind.Grind.Arith.Cutsat.Util
import Egrind.Grind.Arith.Cutsat.Var
import Egrind.Grind.Arith.CommRing.Reify
import Egrind.Grind.Arith.CommRing.DenoteExpr
import Egrind.Grind.Arith.CommRing.SafePoly
open Lean Meta
open Lean.Meta.Sym (isSameExpr ExprPtr)
namespace Egrind.Grind.Arith.Cutsat
/-!
CommRing interface for cutsat. We use it to normalize nonlinear polynomials.
-/

/-- Returns `true` if `p` contains a nonlinear monomial. -/
def _root_.Int.Linear.Poly.isNonlinearC (p : Poly) : GoalM Bool := do
  let .add _ x p := p | return false
  if (← getVar x).isAppOf ``HMul.hMul || (← getVar x).isAppOf ``HPow.hPow then return true
  p.isNonlinearC

def _root_.Int.Linear.Poly.getGenerationC (p : Poly) : GoalM Nat := do
  go p 0
where
  go : Poly → Nat → GoalM Nat
  | .num _, gen => return gen
  | .add _ x p, gen => do go p (max (← Grind.getGeneration (← getVar x)) gen)

def getIntRingId? : GoalM (Option Nat) := do
  CommRing.getCommRingId? (← getIntExpr)

/-- Normalize the polynomial using `CommRing`-/
def _root_.Int.Linear.Poly.normCommRingC? (p : Poly) : GoalM (Option (CommRing.RingExpr × CommRing.Poly × Poly)) := do
  unless (← p.isNonlinearC) do return none
  let some ringId ← getIntRingId? | return none
  CommRing.RingM.run ringId do
    let e ← p.denoteExprPrimeC
    -- TODO: we can avoid the following statement if we construct the `Int` denotation using
    -- Internalized operators instead of `mkIntMul` and `mkIntAdd`
    let e ← shareCommon (← canon e)
    let gen ← p.getGenerationC
    let some re ← CommRing.reify? e (gen := gen) | return none
    let some p' ← re.toPolyRM? | return none
    let e' ← p'.denoteE
    let e' ← preprocessLight e'
    /-
    **Note**: We are reusing the `IntModule` virtual parent.
    **TODO**: Investigate whether we should have a custom virtual parent for cutsat
    -/
    internalize e' gen (some getIntModuleVirtualParent)
    let p'' ← toPoly e'
    if p == p'' then return none
    modify' fun s => { s with usedCommRing := true }
    pure ()
    return some (re, p', p'')

end Egrind.Grind.Arith.Cutsat
