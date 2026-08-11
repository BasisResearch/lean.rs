/-
Vendored from Lean toolchain v4.29.1: Lean/Meta/Tactic/Grind/Arith/Cutsat/Util.lean
Copyright (c) 2025 Amazon.com, Inc. All Rights Reserved. Apache 2.0. Authors: Leonardo de Moura.
egrind M3 vendoring (cutsat). cutsat Util.
-/
import Egrind.Grind.Arith.Cutsat.Types
import Lean.Meta.Tactic.Simp.Arith.Int.Simp
namespace Int.Linear

def Poly.isZeroCC : Poly → Bool
  | .num 0 => true
  | _ => false

/--
Returns `true` if the variables in the given polynomial are sorted
in decreasing order.
-/
def Poly.isSortedCC (p : Poly) : Bool :=
  go none p
where
  go : Option Var → Poly → Bool
  | _,      .num _     => true
  | none,   .add _ y p => go (some y) p
  | some x, .add _ y p => x > y && go (some y) p

end Int.Linear

open Lean Meta
open Lean.Meta.Sym (isSameExpr ExprPtr)
namespace Egrind.Grind.Arith.Cutsat

def get' : GoalM State := do
  cutsatExt.getState

@[inline] def modify' (f : State → State) : GoalM Unit := do
  cutsatExt.modifyState f

/-- Returns `true` if the cutsat state is inconsistent. -/
def inconsistent : GoalM Bool := do
  if (← isInconsistent) then return true
  return (← get').conflict?.isSome

/-- Creates a new variable in the cutsat module. Forward reference to `mkVarImpl` (`Var.lean`),
wired at import-time `initialize`. This replaces grind's `@[extern]`/`@[export]` native
forward-declaration trick with an `IO.Ref` indirection, so cutsat's cross-file mutual recursion
runs in the **interpreter** too — where the vendored native symbols are not loaded — instead of
aborting elaboration with `Could not find native implementation`. Under `lake build` behaviour is
unchanged (the ref is set on import, before any goal is solved). -/
initialize mkVarRef : IO.Ref (Expr → GoalM Var) ←
  IO.mkRef fun _ => throwError "egrind cutsat: `mkVar` used before its implementation was registered"
def mkVar (e : Expr) : GoalM Var := do (← mkVarRef.get) e

def getVars : GoalM (PArray Expr) :=
  return (← get').vars

def getVar (x : Var) : GoalM Expr :=
  return (← get').vars[x]!

/-- Returns `true` if `e` is already associated with a cutsat variable. -/
def hasVar (e : Expr) : GoalM Bool :=
  return (← get').varMap.contains { expr := e }

def isIntTerm (e : Expr) : GoalM Bool :=
  hasVar e

/-- Returns `true` if `x` has been eliminated using an equality constraint. -/
def eliminated (x : Var) : GoalM Bool :=
  return (← get').elimEqs[x]!.isSome

-- Forward reference to `EqCnstr.assertImpl` (`EqCnstr.lean`); see the `mkVarRef` note above.
initialize eqCnstrAssertRef : IO.Ref (EqCnstr → GoalM Unit) ←
  IO.mkRef fun _ => throwError "egrind cutsat: `EqCnstr.assert` used before its implementation was registered"
def EqCnstr.assert (c : EqCnstr) : GoalM Unit := do (← eqCnstrAssertRef.get) c

/-- Resets the assignment of any variable bigger or equal to `x`. -/
def resetAssignmentFrom (x : Var) : GoalM Unit := do
  modify' fun s => { s with assignment := shrink s.assignment x }

def _root_.Int.Linear.Poly.ppC (p : Poly) : GoalM MessageData := do
  match p with
  | .num k => return m!"{k}"
  | .add 1 x p => go (quoteIfArithTerm (← getVar x)) p
  | .add k x p => go m!"{k}*{quoteIfArithTerm (← getVar x)}" p
where
  go (r : MessageData)  (p : Int.Linear.Poly) : GoalM MessageData := do
    match p with
    | .num 0 => return r
    | .num k => return m!"{r} + {k}"
    | .add 1 x p => go m!"{r} + {quoteIfArithTerm (← getVar x)}" p
    | .add k x p => go m!"{r} + {k}*{quoteIfArithTerm (← getVar x)}" p

def _root_.Int.Linear.Poly.denoteExprPrimeC (p : Poly) : GoalM Expr := do
  let vars ← getVars
  return (← p.denoteExpr (vars[·]!))

def DvdCnstr.isTrivial (c : DvdCnstr) : Bool :=
  match c.p with
  | .num k' => k' % c.d == 0
  | _ => c.d == 1

def DvdCnstr.ppC (c : DvdCnstr) : GoalM MessageData := do
  return m!"{c.d} ∣ {← c.p.ppC}"

def DvdCnstr.denoteExpr (c : DvdCnstr) : GoalM Expr := do
  return mkIntDvd (toExpr c.d) (← c.p.denoteExprPrimeC)

def DvdCnstr.throwUnexpected (c : DvdCnstr) : GoalM α := do
  throwError "`grind` internal error, unexpected{indentD (← c.ppC)} "

def DiseqCnstr.isTrivial (c : DiseqCnstr) : Bool :=
  match c.p with
  | .num k => k != 0
  | _ => c.p.getConst % c.p.gcdCoeffs' != 0

def DiseqCnstr.ppC (c : DiseqCnstr) : GoalM MessageData := do
  return m!"{← c.p.ppC} ≠ 0"

def DiseqCnstr.throwUnexpected (c : DiseqCnstr) : GoalM α := do
  throwError "`grind` internal error, unexpected{indentD (← c.ppC)}"

def DiseqCnstr.denoteExpr (c : DiseqCnstr) : GoalM Expr := do
  return mkNot (mkIntEq (← c.p.denoteExprPrimeC) (mkIntLit 0))

-- Forward reference to `LeCnstr.assertImpl` (`LeCnstr.lean`); see the `mkVarRef` note above.
initialize leCnstrAssertRef : IO.Ref (LeCnstr → GoalM Unit) ←
  IO.mkRef fun _ => throwError "egrind cutsat: `LeCnstr.assert` used before its implementation was registered"
def LeCnstr.assert (c : LeCnstr) : GoalM Unit := do (← leCnstrAssertRef.get) c

def LeCnstr.isTrivial (c : LeCnstr) : Bool :=
  match c.p with
  | .num k => k ≤ 0
  | _ => false

def LeCnstr.ppC (c : LeCnstr) : GoalM MessageData := do
  return m!"{← c.p.ppC} ≤ 0"

def LeCnstr.denoteExpr (c : LeCnstr) : GoalM Expr := do
  return mkIntLE (← c.p.denoteExprPrimeC) (mkIntLit 0)

def LeCnstr.throwUnexpected (c : LeCnstr) : GoalM α := do
  throwError "`grind` internal error, unexpected{indentD (← c.ppC)}"

def EqCnstr.isTrivial (c : EqCnstr) : Bool :=
  match c.p with
  | .num k => k == 0
  | _ => false

def EqCnstr.ppC (c : EqCnstr) : GoalM MessageData := do
  return m!"{← c.p.ppC} = 0"

def EqCnstr.denoteExpr (c : EqCnstr) : GoalM Expr := do
  return mkIntEq (← c.p.denoteExprPrimeC) (mkIntLit 0)

def EqCnstr.throwUnexpected (c : EqCnstr) : GoalM α := do
  throwError "`grind` internal error, unexpected{indentD (← c.ppC)}"

/-- Returns occurrences of `x`. -/
def getOccursOf (x : Var) : GoalM VarSet :=
  return (← get').occurs[x]!

/--
Adds `y` as an occurrence of `x`.
That is, `x` occurs in `lowers[y]`, `uppers[y]`, or `dvdCnstrs[y]`.
-/
def addOcc (x : Var) (y : Var) : GoalM Unit := do
  unless (← getOccursOf x).contains y do
    modify' fun s => { s with occurs := s.occurs.modify x fun ys => ys.insert y }

/--
Given `p` a polynomial being inserted into `lowers`, `uppers`, or `dvdCnstrs`,
get its leading variable `y`, and adds `y` as an occurrence for the remaining variables in `p`.
-/
partial def _root_.Int.Linear.Poly.updateOccsC (p : Poly) : GoalM Unit := do
  let .add _ y p := p | throwError "`grind` internal error, unexpected constant polynomial"
  let rec go (p : Poly) : GoalM Unit := do
    let .add _ x p := p | return ()
    addOcc x y; go p
  go p

/--
Tries to evaluate the polynomial `p` using the partial model/assignment built so far.
The result is `none` if the polynomial contains variables that have not been assigned.
-/
def _root_.Int.Linear.Poly.evalC? (p : Poly) : GoalM (Option Rat) := do
  let a := (← get').assignment
  let rec go (v : Rat) : Poly → Option Rat
    | .num k => some (v + k)
    | .add k x p =>
      if _ : x < a.size then
        go (v + k*a[x]) p
      else
        none
  return go 0 p

abbrev LeCnstr.isUnsat (c : LeCnstr) : Bool :=
  c.p.isUnsatLe

abbrev DvdCnstr.isUnsat (c : DvdCnstr) : Bool :=
  c.p.isUnsatDvd c.d

/--
Returns `.true` if `c` is satisfied by the current partial model,
`.undef` if `c` contains unassigned variables, and `.false` otherwise.
-/
def DvdCnstr.satisfied (c : DvdCnstr) : GoalM LBool := do
  let some v ← c.p.evalC? | return .undef
  if v.den != 1 then return .false
  return decide (c.d ∣ v.num) |>.toLBool

def _root_.Int.Linear.Poly.satisfiedLeC (p : Poly) : GoalM LBool := do
  let some v ← p.evalC? | return .undef
  return decide (v <= 0) |>.toLBool

/--
Returns `.true` if `c` is satisfied by the current partial model,
`.undef` if `c` contains unassigned variables, and `.false` otherwise.
-/
def LeCnstr.satisfied (c : LeCnstr) : GoalM LBool := do
  c.p.satisfiedLeC

/--
Returns `.true` if `c` is satisfied by the current partial model,
`.undef` if `c` contains unassigned variables, and `.false` otherwise.
-/
def DiseqCnstr.satisfied (c : DiseqCnstr) : GoalM LBool := do
  let some v ← c.p.evalC? | return .undef
  return v != 0 |>.toLBool

/--
Returns `.true` if `c` is satisfied by the current partial model,
`.undef` if `c` contains unassigned variables, and `.false` otherwise.
-/
def EqCnstr.satisfied (c : EqCnstr) : GoalM LBool := do
  let some v ← c.p.evalC? | return .undef
  return v == 0 |>.toLBool

/--
Given a polynomial `p`, returns `some (x, k, c)` if `p` contains the monomial `k*x`,
and `x` has been eliminated using the equality `c`.
-/
def _root_.Int.Linear.Poly.findVarToSubstC (p : Poly) : GoalM (Option (Int × Var × EqCnstr)) := do
  match p with
  | .num _ => return none
  | .add k x p =>
    if let some c := (← get').elimEqs[x]! then
      return some (k, x, c)
    else
      findVarToSubstC p

def CooperSplitPred.numCases (pred : CooperSplitPred) : Nat :=
  let a  := pred.c₁.p.leadCoeff
  let b  := pred.c₂.p.leadCoeff
  match pred.c₃? with
  | none => if pred.left then a.natAbs else b.natAbs
  | some c₃ =>
    let c  := c₃.p.leadCoeff
    let d  := c₃.d
    if pred.left then
      Int.lcm a (a * d / Int.gcd (a * d) c)
    else
      Int.lcm b (b * d / Int.gcd (b * d) c)

def CooperSplitPred.ppC (pred : CooperSplitPred) : GoalM MessageData := do
  return m!"{← pred.c₁.ppC}, {← pred.c₂.ppC}, {← if let some c₃ := pred.c₃? then c₃.ppC else pure "none"}"

def UnsatProof.ppC (h : UnsatProof) : GoalM MessageData := do
  match h with
  | .le c | .eq c | .dvd c | .diseq c => c.ppC
  | .cooper c₁ c₂ c₃ => return m!"{← c₁.ppC}, {← c₂.ppC}, {← c₃.ppC}"

end Egrind.Grind.Arith.Cutsat
