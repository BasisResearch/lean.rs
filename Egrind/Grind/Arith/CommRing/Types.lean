/-
Vendored from Lean toolchain v4.29.1:
  src/lean/Lean/Meta/Tactic/Grind/Arith/CommRing/Types.lean
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura

egrind M3 vendoring (CommRing solver; see experiments/M3_SHIM_DESIGN.md). Changes from upstream:
  - module-system keywords dropped;
  - `import Lean.Meta.Tactic.Grind.Types` retargeted to the egg-backed `Egrind.Grind.Shim`;
  - the pure `CommRing.Poly` operations are imported straight from grind (`…CommRing.Poly` is
    monad-free and importable), not re-vendored;
  - namespace `Lean.Meta.Grind.Arith.CommRing` → `Egrind.Grind.Arith.CommRing`;
  - `builtin_initialize ringExt` → `initialize`.
The solver's own state (the Buchberger `EqCnstr`/`Poly` basis and its `PolyDerivation` certificates)
is carried UNCHANGED.
-/
import Egrind.Grind.Shim
import Init.Grind.Ring.CommSemiringAdapter
import Lean.Meta.Tactic.Grind.Arith.CommRing.Poly

open Lean Meta
open Lean.Meta.Sym (isSameExpr ExprPtr)

namespace Egrind.Grind.Arith.CommRing
export Lean.Grind.CommRing (Var Power Mon Poly)
abbrev RingExpr := Grind.CommRing.Expr
/-
**Note**: recall that we use ring expressions to represent semiring expressions,
and ignore non-applicable constructors.
-/
abbrev SemiringExpr := Grind.CommRing.Expr

mutual
structure EqCnstr where
  p     : Poly
  h     : EqCnstrProof
  sugar : Nat
  id    : Nat

inductive EqCnstrProof where
  | core (a b : Expr) (ra rb : RingExpr)
  | coreS (a b : Expr) (sa sb : SemiringExpr) (ra rb : RingExpr)
  | superpose (k₁ : Int) (m₁ : Mon) (c₁ : EqCnstr) (k₂ : Int) (m₂ : Mon) (c₂ : EqCnstr)
  | simp (k₁ : Int) (c₁ : EqCnstr) (k₂ : Int) (m₂ : Mon) (c₂ : EqCnstr)
  | mul (k : Int) (e : EqCnstr)
  | div (k : Int) (e : EqCnstr)
  | gcd (a b : Int) (c₁ c₂ : EqCnstr)
  | numEq0 (k : Nat) (c₁ c₂ : EqCnstr)
end

instance : Inhabited EqCnstrProof where
  default := .core default default default default

instance : Inhabited EqCnstr where
  default := { p := default, h := default, sugar := 0, id := 0 }

protected def EqCnstr.compare (c₁ c₂ : EqCnstr) : Ordering :=
  (compare c₁.sugar c₂.sugar) |>.then
  (compare c₁.p.degree c₂.p.degree) |>.then
  (compare c₁.id c₂.id)

abbrev Queue : Type := Std.TreeSet EqCnstr EqCnstr.compare

/--
A polynomial equipped with a chain of rewrite steps that justifies its equality to the original input.
See the upstream docstring for the worked examples; the derivation is a certificate for
`c * input_p = p` built from the basis equations used to reduce it.
-/
inductive PolyDerivation where
  | input (p : Poly)
  | step (p : Poly) (k₁ : Int) (d : PolyDerivation) (k₂ : Int) (m₂ : Mon) (c : EqCnstr)
  | normEq0 (p : Poly) (d : PolyDerivation) (c : EqCnstr)

def PolyDerivation.p : PolyDerivation → Poly
  | .input p   => p
  | .step p .. => p
  | .normEq0 p .. => p

/-- A disequality `lhs ≠ rhs` asserted by the core. -/
structure DiseqCnstr where
  lhs : Expr
  rhs : Expr
  /-- Reified `lhs` -/
  rlhs : RingExpr
  /-- Reified `rhs` -/
  rrhs : RingExpr
  /-- `lhs - rhs` simplification chain. If it becomes `0` we have an inconsistency. -/
  d : PolyDerivation
  /--
  If `lhs` and `rhs` are semiring expressions that have been adapted as ring ones.
  The respective semiring reified expressions are stored here.
  -/
  ofSemiring? : Option (SemiringExpr × SemiringExpr)

/-- Shared state for non-commutative and commutative semirings. -/
structure Semiring where
  id             : Nat
  type           : Expr
  /-- Cached `getDecLevel type` -/
  u              : Level
  /-- `Semiring` instance for `type` -/
  semiringInst   : Expr
  addFn?         : Option Expr := none
  mulFn?         : Option Expr := none
  powFn?         : Option Expr := none
  natCastFn?     : Option Expr := none
  /-- Mapping from Lean expressions to their representations as `SemiringExpr` -/
  denote         : PHashMap ExprPtr SemiringExpr := {}
  /--
  Mapping from variables to their denotations.
  Remark each variable can be in only one ring.
  -/
  vars           : PArray Expr := {}
  /-- Mapping from `Expr` to a variable representing it. -/
  varMap         : PHashMap ExprPtr Var := {}
  deriving Inhabited

/-- Shared state for non-commutative and commutative rings. -/
structure Ring where
  id             : Nat
  type           : Expr
  /-- Cached `getDecLevel type` -/
  u              : Level
  /-- `Ring` instance for `type` -/
  ringInst       : Expr
  /-- `Semiring` instance for `type` -/
  semiringInst   : Expr
  /-- `IsCharP` instance for `type` if available. -/
  charInst?      : Option (Expr × Nat)
  addFn?         : Option Expr := none
  mulFn?         : Option Expr := none
  subFn?         : Option Expr := none
  negFn?         : Option Expr := none
  powFn?         : Option Expr := none
  intCastFn?     : Option Expr := none
  natCastFn?     : Option Expr := none
  one?           : Option Expr := none
  /--
  Mapping from variables to their denotations.
  Remark each variable can be in only one ring.
  -/
  vars           : PArray Expr := {}
  /-- Mapping from `Expr` to a variable representing it. -/
  varMap         : PHashMap ExprPtr Var := {}
  /-- Mapping from Lean expressions to their representations as `RingExpr` -/
  denote         : PHashMap ExprPtr RingExpr := {}
  deriving Inhabited

/-- State for each `CommRing` processed by this module. -/
structure CommRing extends Ring where
  /-- Inverse if `fieldInst?` is `some inst` -/
  invFn?         : Option Expr := none
  /--
  If this is a `OfSemiring.Q α` ring, this field contain the
  `semiringId` for `α`.
  -/
  semiringId?    : Option Nat
  /-- `CommSemiring` instance for `type` -/
  commSemiringInst   : Expr
  /-- `CommRing` instance for `type` -/
  commRingInst   : Expr
  /-- `NoNatZeroDivisors` instance for `type` if available. -/
  noZeroDivInst? : Option Expr
  /-- `Field` instance for `type` if available. -/
  fieldInst?     : Option Expr
  /-- `denoteEntries` is `denote` as a `PArray` for deterministic traversal. -/
  denoteEntries  : PArray (Expr × RingExpr) := {}
  /-- Next unique id for `EqCnstr`s. -/
  nextId         : Nat := 0
  /-- Number of "steps": simplification and superposition. -/
  steps          : Nat := 0
  /-- Equations to process. -/
  queue          : Queue := {}
  /--
  The basis is currently just a list.
  -/
  basis          : List EqCnstr := {}
  /-- Disequalities. -/
  diseqs         : PArray DiseqCnstr := {}
  /--
  If `recheck` is `true`, then new equalities have been added to the basis since we checked
  disequalities and implied equalities.
  -/
  recheck        : Bool := false
  /-- Inverse theorems that have been already asserted. -/
  invSet         : PHashSet Expr := {}
  /--
  An equality of the form `c = 0`. It is used to simplify polynomial coefficients.
  -/
  numEq0?        : Option EqCnstr := none
  /-- Flag indicating whether `numEq0?` has been updated. -/
  numEq0Updated  : Bool := false
  deriving Inhabited

/--
State for each `CommSemiring` processed by this module.
Recall that `CommSemiring` are processed using the envelop `OfCommSemiring.Q`
-/
structure CommSemiring extends Semiring where
  /-- Id for `OfCommSemiring.Q` -/
  ringId         : Nat
  /-- `CommSemiring` instance for `type` -/
  commSemiringInst   : Expr
  /-- `AddRightCancel` instance for `type` if available. -/
  addRightCancelInst? : Option (Option Expr) := none
  toQFn?         : Option Expr := none
  deriving Inhabited

/-- State for all `CommRing` types detected by `grind`. -/
structure State where
  /-- Commutative rings. -/
  rings : Array CommRing := {}
  /-- Mapping from types to its "ring id". We cache failures using `none`. -/
  typeIdOf : PHashMap ExprPtr (Option Nat) := {}
  /- Mapping from expressions/terms to their ring ids. -/
  exprToRingId : PHashMap ExprPtr Nat := {}
  /-- Commutative semirings. We support them using the envelope `OfCommRing.Q` -/
  semirings : Array CommSemiring := {}
  /-- Mapping from types to its "semiring id". We cache failures using `none`. -/
  stypeIdOf : PHashMap ExprPtr (Option Nat) := {}
  /- Mapping from expressions/terms to their semiring ids. -/
  exprToSemiringId : PHashMap ExprPtr Nat := {}
  /-- Non commutative rings. -/
  ncRings : Array Ring := {}
  /- Mapping from expressions/terms to their (non-commutative) ring ids. -/
  exprToNCRingId : PHashMap ExprPtr Nat := {}
  /-- Mapping from types to its "ring id". We cache failures using `none`. -/
  nctypeIdOf : PHashMap ExprPtr (Option Nat) := {}
  /-- Non commutative semirings. -/
  ncSemirings : Array Semiring := {}
  /- Mapping from expressions/terms to their (non-commutative) semiring ids. -/
  exprToNCSemiringId : PHashMap ExprPtr Nat := {}
  /-- Mapping from types to its "semiring id". We cache failures using `none`. -/
  ncstypeIdOf : PHashMap ExprPtr (Option Nat) := {}
  steps := 0
  deriving Inhabited

initialize ringExt : SolverExtension State ← registerSolverExtension (return {})

def get' : GoalM State := do
  ringExt.getState

@[inline] def modify' (f : State → State) : GoalM Unit := do
  ringExt.modifyState f

end Egrind.Grind.Arith.CommRing
