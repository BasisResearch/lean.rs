/-
Vendored from Lean toolchain v4.29.1: Lean/Meta/Tactic/Grind/Arith/CommRing/Reify.lean
Copyright (c) 2025 Amazon.com, Inc. All Rights Reserved. Apache 2.0. Authors: Leonardo de Moura.
egrind M3 vendoring (CommRing). module keywords dropped; namespace -> Egrind.Grind.Arith.CommRing; reportIssue!/internalize from shim; clashing methods renamed.
-/
import Egrind.Grind.Arith.CommRing.NonCommRingM
import Egrind.Grind.Arith.CommRing.NonCommSemiringM
open Lean Meta
open Lean.Meta.Sym (isSameExpr ExprPtr)
namespace Egrind.Grind.Arith.CommRing

variable [MonadLiftT MetaM m] [MonadError m] [Monad m] [MonadCanon m] [MonadRing m]

def isAddInst (inst : Expr) : m Bool :=
  return (← isDefEq (← getAddFn).appArg! inst)
def isMulInst (inst : Expr) : m Bool :=
  return (← isDefEq (← getMulFn).appArg! inst)
def isSubInst (inst : Expr) : m Bool :=
  return (← isDefEq (← getSubFn).appArg! inst)
def isNegInst (inst : Expr) : m Bool :=
  return (← isDefEq (← getNegFn).appArg! inst)
def isPowInst (inst : Expr) : m Bool :=
  return (← isDefEq (← getPowFn).appArg! inst)
def isIntCastInst (inst : Expr) : m Bool :=
  return (← isDefEq (← getIntCastFn).appArg! inst)
def isNatCastInst (inst : Expr) : m Bool :=
  return (← isDefEq (← getNatCastFn).appArg! inst)

private def reportAppIssue (e : Expr) : GoalM Unit := do
  reportIssue! "ring term with unexpected instance{indentExpr e}"

variable [MonadLiftT GoalM m] [MonadSetTermId m]

/--
Converts a Lean expression `e` in the `CommRing` into a `CommRing.Expr` object.

If `skipVar` is `true`, then the result is `none` if `e` is not an interpreted `CommRing` term.
We use `skipVar := false` when processing inequalities, and `skipVar := true` for equalities and disequalities
-/
partial def reifyCore? (e : Expr) (skipVar : Bool) (gen : Nat) : m (Option RingExpr) := do
  let mkVar (e : Expr) : m Var := do
    if (← alreadyInternalized e) then
      mkVarCore e
    else
      internalize e gen
      mkVarCore e
  let toVar (e : Expr) : m RingExpr := do
    return .var (← mkVar e)
  let asVar (e : Expr) : m RingExpr := do
    reportAppIssue e
    return .var (← mkVar e)
  let rec go (e : Expr) : m RingExpr := do
    match_expr e with
    | HAdd.hAdd _ _ _ i a b =>
      if (← isAddInst i) then return .add (← go a) (← go b) else asVar e
    | HMul.hMul _ _ _ i a b =>
      if (← isMulInst i) then return .mul (← go a) (← go b) else asVar e
    | HSub.hSub _ _ _ i a b =>
      if (← isSubInst i) then return .sub (← go a) (← go b) else asVar e
    | HPow.hPow _ _ _ i a b =>
      let some k ← getNatValue? b | toVar e
      if (← isPowInst i) then return .pow (← go a) k else asVar e
    | Neg.neg _ i a =>
      if (← isNegInst i) then return .neg (← go a) else asVar e
    | IntCast.intCast _ i a =>
      if (← isIntCastInst i) then
        let some k ← getIntValue? a | toVar e
        return .intCast k
      else
        asVar e
    | NatCast.natCast _ i a =>
      if (← isNatCastInst i) then
        let some k ← getNatValue? a | toVar e
        return .natCast k
      else
        asVar e
    | OfNat.ofNat _ n _ =>
      let some k ← getNatValue? n | toVar e
      return .num k
    | BitVec.ofNat _ n =>
      let some k ← getNatValue? n | toVar e
      return .num k
    | _ => toVar e
  let toTopVar (e : Expr) : m (Option RingExpr) := do
    if skipVar then
      return none
    else
      return some (← toVar e)
  let asTopVar (e : Expr) : m (Option RingExpr) := do
    reportAppIssue e
    toTopVar e
  match_expr e with
  | HAdd.hAdd _ _ _ i a b =>
    if (← isAddInst i) then return some (.add (← go a) (← go b)) else asTopVar e
  | HMul.hMul _ _ _ i a b =>
    if (← isMulInst i) then return some (.mul (← go a) (← go b)) else asTopVar e
  | HSub.hSub _ _ _ i a b =>
    if (← isSubInst i) then return some (.sub (← go a) (← go b)) else asTopVar e
  | HPow.hPow _ _ _ i a b =>
    let some k ← getNatValue? b | asTopVar e
    if (← isPowInst i) then return some (.pow (← go a) k) else asTopVar e
  | Neg.neg _ i a =>
    if (← isNegInst i) then return some (.neg (← go a)) else asTopVar e
  | IntCast.intCast _ i a =>
    if (← isIntCastInst i) then
      let some k ← getIntValue? a | toTopVar e
      return some (.intCast k)
    else
      asTopVar e
  | NatCast.natCast _ i a =>
    if (← isNatCastInst i) then
      let some k ← getNatValue? a | toTopVar e
      return some (.natCast k)
    else
      asTopVar e
  | OfNat.ofNat _ n _ =>
    let some k ← getNatValue? n | asTopVar e
    return some (.num k)
  | _ => toTopVar e

/-- Reify ring expression. -/
def reify? (e : Expr) (skipVar := true) (gen : Nat := 0) : RingM (Option RingExpr) := do
  reifyCore? e skipVar gen

/-- Reify non-commutative ring expression. -/
def ncreify? (e : Expr) (skipVar := true) (gen : Nat := 0) : NonCommRingM (Option RingExpr) := do
  reifyCore? e skipVar gen

private def reportSAppIssue (e : Expr) : GoalM Unit := do
  reportIssue! "semiring term with unexpected instance{indentExpr e}"

section
variable [MonadLiftT GoalM m] [MonadError m] [Monad m] [MonadCanon m] [MonadSemiring m] [MonadSetTermId m]

/--
Similar to `reify?` but for `CommSemiring`
-/
partial def sreifyCore? (e : Expr) : m (Option SemiringExpr) := do
  let mkVar (e : Expr) : m Var := do
    unless (← alreadyInternalized e) do
      internalize e 0
    mkSVarCore e
  let toVar (e : Expr) : m SemiringExpr := do
    return .var (← mkVar e)
  let asVar (e : Expr) : m SemiringExpr := do
    reportSAppIssue e
    return .var (← mkVar e)
  -- egrind shim: grind's reifier compares the operator's `HMul`/`HAdd`/… instance against the
  -- expected semiring instance with pointer-equality (`isSameExpr`), relying on grind having
  -- hash-consed every subterm's instances through `shareCommon` during its own internalization.
  -- egrind's `runRingSolver` internalizes raw goal terms without that canonicalization, so a
  -- defeq-but-not-pointer-identical instance (`instHMul α (Grind.Semiring.toMul …)` reconstructed
  -- vs. the goal's own coercion path) makes the reifier treat a compound `a*(b+c)` as one opaque
  -- variable — collapsing all semiring structure. Fall back to a bounded `isDefEq` on the instance
  -- when the pointer check fails; sound (only decides whether to decompose vs. atomize a term, and
  -- the closing proof is kernel-checked either way) and cost-free on the pointer-hit hot path.
  let sameInst (want i : Expr) : m Bool := do
    if isSameExpr want i then return true
    -- Match the CommRing reifier's `isMulInst`/`isAddInst`, which use plain `isDefEq` at default
    -- transparency; the pointer fast-path above keeps the common (already-canonical) case free.
    liftM (α := Bool) (m := GoalM) (try Meta.isDefEq want i catch _ => pure false)
  let rec go (e : Expr) : m SemiringExpr := do
    match_expr e with
    | HAdd.hAdd _ _ _ i a b =>
      if ← sameInst (← getAddFn').appArg! i then return .add (← go a) (← go b) else asVar e
    | HMul.hMul _ _ _ i a b =>
      if ← sameInst (← getMulFn').appArg! i then return .mul (← go a) (← go b) else asVar e
    | HPow.hPow _ _ _ i a b =>
      let some k ← getNatValue? b | toVar e
      if ← sameInst (← getPowFn').appArg! i then return .pow (← go a) k else asVar e
    | NatCast.natCast _ i a =>
      if ← sameInst (← getNatCastFn').appArg! i then
        let some k ← getNatValue? a | toVar e
        return .num k
      else
        asVar e
    | OfNat.ofNat _ n _ =>
      let some k ← getNatValue? n | toVar e
      return .num k
    | _ => toVar e
  let toTopVar (e : Expr) : m (Option SemiringExpr) := do
    return some (← toVar e)
  let asTopVar (e : Expr) : m (Option SemiringExpr) := do
    reportSAppIssue e
    toTopVar e
  match_expr e with
  | HAdd.hAdd _ _ _ i a b =>
    if ← sameInst (← getAddFn').appArg! i then return some (.add (← go a) (← go b)) else asTopVar e
  | HMul.hMul _ _ _ i a b =>
    if ← sameInst (← getMulFn').appArg! i then return some (.mul (← go a) (← go b)) else asTopVar e
  | HPow.hPow _ _ _ i a b =>
    let some k ← getNatValue? b | return none
    if ← sameInst (← getPowFn').appArg! i then return some (.pow (← go a) k) else asTopVar e
  | NatCast.natCast _ i a =>
    if ← sameInst (← getNatCastFn').appArg! i then
      let some k ← getNatValue? a | toTopVar e
      return some (.num k)
    else
      asTopVar e
  | OfNat.ofNat _ n _ =>
    let some k ← getNatValue? n | asTopVar e
    return some (.num k)
  | _ => toTopVar e

end

/-- Reify semiring expression. -/
def sreify? (e : Expr) : SemiringM (Option SemiringExpr) := do
  sreifyCore? e

/-- Reify non-commutative semiring expression. -/
def ncsreify? (e : Expr) : NonCommSemiringM (Option SemiringExpr) := do
  sreifyCore? e

end  Egrind.Grind.Arith.CommRing
