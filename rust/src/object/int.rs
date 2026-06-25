//! Lean `Int` — arbitrary-precision integers.
//!
//! Like [`Nat`](super::nat::Nat), `Int` is a marshallable Lean type but *not* `Checkable`:
//! a small `Int` is a bare tagged scalar, indistinguishable at runtime from a
//! `Nat`/`UInt64`/`Int64`. A `LeanInt` only arises at a trusted boundary or by
//! construction here.

use super::{lean_binop, lean_ord, lean_type, lean_unop, LeanObject};
use crate::raw;

/// Type-level marker for a Lean `Int`.
pub enum Int {}

lean_type!(Int);

/// A Lean `Int`, statically known.
pub type LeanInt = LeanObject<Int>;

impl LeanInt {
    /// Build a Lean `Int` from an `i64` (small values stay tagged scalars).
    pub fn from_i64(n: i64) -> Self {
        unsafe { LeanObject::from_raw(raw::lrs_int64_to_int(n)) }
    }

    /// Read as `i64`, **truncating** if the value is out of range. Use
    /// [`LeanInt::try_to_i64`] when you need to know whether it fit.
    pub fn to_i64(&self) -> i64 {
        unsafe { raw::lrs_int64_of_int(self.as_raw()) }
    }

    /// Read as `i64`, or `None` if the value does not fit `[i64::MIN, i64::MAX]`.
    /// Asks the representation directly (scalar always fits; bignum by range) —
    /// no allocation.
    pub fn try_to_i64(&self) -> Option<i64> {
        unsafe {
            if raw::lrs_int_fits_i64(self.as_raw()) != 0 {
                Some(raw::lrs_int64_of_int(self.as_raw()))
            } else {
                None
            }
        }
    }

}

// Arithmetic and ordering via `+ - * -(unary)`, `==`, `<`, … (`a + b` and `&a + &b`).
lean_binop!(LeanInt, Add, add, raw::lrs_int_add);
lean_binop!(LeanInt, Sub, sub, raw::lrs_int_sub);
lean_binop!(LeanInt, Mul, mul, raw::lrs_int_mul);
lean_unop!(LeanInt, Neg, neg, raw::lrs_int_neg);
lean_ord!(LeanInt, raw::lrs_int_dec_eq, raw::lrs_int_dec_lt);
