//! Lean `Nat` — arbitrary-precision naturals.
//!
//! `Nat` is a marshallable Lean type but deliberately *not* `Checkable`: a small `Nat` is a
//! bare tagged scalar, indistinguishable at runtime from a `UInt64` or `Int`, so
//! there is no `is_nat` predicate and no [`downcast`](super::LeanObject::downcast).
//! A `LeanNat` only arises at a trusted boundary (an `@[extern]` signature) or by
//! construction here.

use super::{lean_binop, lean_ord, lean_type, LeanObject};
use crate::raw;

/// Type-level marker for a Lean `Nat`.
pub enum Nat {}

lean_type!(Nat);

/// A Lean `Nat`, statically known.
pub type LeanNat = LeanObject<Nat>;

impl LeanNat {
    /// Build a Lean `Nat` from a `u64` (small values stay tagged scalars).
    pub fn from_u64(n: u64) -> Self {
        unsafe { LeanObject::from_raw(raw::lrs_uint64_to_nat(n)) }
    }

    /// Read as `u64`, **truncating** if the value exceeds `u64`. Use
    /// [`LeanNat::try_to_u64`] when you need to know whether it fit.
    pub fn to_u64(&self) -> u64 {
        unsafe { raw::lrs_uint64_of_nat(self.as_raw()) }
    }

    /// Read as `u64`, or `None` if the value is too large to fit. Asks the Nat's
    /// representation directly (scalar always fits; a bignum iff its magnitude is
    /// <= 64 bits) — no allocation.
    pub fn try_to_u64(&self) -> Option<u64> {
        unsafe {
            if raw::lrs_nat_fits_u64(self.as_raw()) != 0 {
                Some(raw::lrs_uint64_of_nat(self.as_raw()))
            } else {
                None
            }
        }
    }

}

// Arithmetic and ordering via `+ - *`, `==`, `<`, … (both `a + b` and `&a + &b`).
// Note: `Nat` subtraction is *truncating* — `5 - 10 == 0` — matching Lean's `Nat`.
lean_binop!(LeanNat, Add, add, raw::lrs_nat_add);
lean_binop!(LeanNat, Sub, sub, raw::lrs_nat_sub);
lean_binop!(LeanNat, Mul, mul, raw::lrs_nat_mul);
lean_ord!(LeanNat, raw::lrs_nat_dec_eq, raw::lrs_nat_dec_lt);
