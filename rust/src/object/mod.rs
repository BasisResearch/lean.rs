//! The safe, refcount-owning, *type-tagged* handle to a Lean value.
//!
//! [`LeanObject<T>`] owns one reference count (`Clone` = `lrs_inc`, `Drop` =
//! `lrs_dec`) and carries, at the type level, *which* Lean type it holds. The
//! tag is a zero-sized phantom, so `LeanObject<T>` is `#[repr(transparent)]` over
//! the raw pointer for every `T` — ABI-identical to `Obj`, usable directly as an
//! `@[extern]` argument/result.
//!
//! The design is "parse, don't validate": establish the Lean type *once* — either
//! at a trusted boundary (an `@[extern]` signature Lean guarantees) or with a
//! runtime [`LeanObject::downcast`] — and from then on the type-specific
//! operations (in the per-type submodules below) are infallible.
//!
//! One submodule per Lean type. Each owns its marker, its sealing, and its API:
//! - [`string`] — Lean `String` ([`LeanString`])
//! - [`nat`]    — Lean `Nat` ([`LeanNat`])

use core::marker::PhantomData;

use crate::raw::{self, Obj};

pub mod array;
pub mod descriptor;
pub mod int;
pub mod layout;
pub mod nat;
pub mod option;
pub mod reflect;
pub mod string;
pub mod typed;
pub mod unit;

pub use array::LeanArray;
pub use int::LeanInt;
pub use nat::LeanNat;
pub use option::LeanOption;
pub use string::LeanString;
// Markers and the rarely-named `LeanUnit`, re-exported for `downcast::<Str>()` and
// direct tagging. The crate's own demo surface doesn't name them all, so allow the
// staticlib's unused-pub warning (they're public API for the Rust-facing consumer).
#[allow(unused_imports)]
pub use self::{
    array::Array, int::Int, nat::Nat, option::Opt, string::Str,
    unit::{LeanUnit, Unit},
};

/// A Lean value whose type we have not established (the default tag).
pub enum Unknown {}

mod sealed {
    pub trait Sealed {}
    impl Sealed for super::Unknown {}
}

/// A valid Lean-type marker. Sealed: only this crate's per-type submodules
/// implement it (via a private `Sealed` supertrait), so downstream cannot invent one.
pub trait LeanType: sealed::Sealed {}
impl LeanType for Unknown {}

/// Seal a marker type as a [`LeanType`] in one line, instead of repeating the two
/// boilerplate impls in every per-type submodule.
macro_rules! lean_type {
    ($marker:ty) => {
        impl $crate::object::sealed::Sealed for $marker {}
        impl $crate::object::LeanType for $marker {}
    };
}
pub(crate) use lean_type;

/// Implement a `core::ops` binary operator for a numeric wrapper, backed by a shim
/// function `fn(Obj, Obj) -> Obj` (borrowed args, owned result). Generates both the
/// by-value form (`a + b`, consumes operands) and the by-reference form (`&a + &b`,
/// consumes neither — cheaper for a refcounted value).
macro_rules! lean_binop {
    ($W:ty, $Op:ident, $method:ident, $shim:path) => {
        impl core::ops::$Op<&$W> for &$W {
            type Output = $W;
            fn $method(self, rhs: &$W) -> $W {
                unsafe { $crate::object::LeanObject::from_raw($shim(self.as_raw(), rhs.as_raw())) }
            }
        }
        impl core::ops::$Op for $W {
            type Output = $W;
            fn $method(self, rhs: $W) -> $W {
                // self and rhs are borrowed for the op, then dropped (dec'd) here.
                unsafe { $crate::object::LeanObject::from_raw($shim(self.as_raw(), rhs.as_raw())) }
            }
        }
    };
}
pub(crate) use lean_binop;

/// Like [`lean_binop`] but for a unary operator backed by `fn(Obj) -> Obj`.
macro_rules! lean_unop {
    ($W:ty, $Op:ident, $method:ident, $shim:path) => {
        impl core::ops::$Op for &$W {
            type Output = $W;
            fn $method(self) -> $W {
                unsafe { $crate::object::LeanObject::from_raw($shim(self.as_raw())) }
            }
        }
        impl core::ops::$Op for $W {
            type Output = $W;
            fn $method(self) -> $W {
                unsafe { $crate::object::LeanObject::from_raw($shim(self.as_raw())) }
            }
        }
    };
}
pub(crate) use lean_unop;

/// Implement `PartialEq`/`Eq`/`PartialOrd`/`Ord` for a numeric wrapper from the
/// shim's decidable `eq` and `lt` predicates (`fn(Obj, Obj) -> u8`).
macro_rules! lean_ord {
    ($W:ty, $eq:path, $lt:path) => {
        impl PartialEq for $W {
            fn eq(&self, other: &Self) -> bool {
                unsafe { $eq(self.as_raw(), other.as_raw()) != 0 }
            }
        }
        impl Eq for $W {}
        impl PartialOrd for $W {
            fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
                Some(self.cmp(other))
            }
        }
        impl Ord for $W {
            fn cmp(&self, other: &Self) -> core::cmp::Ordering {
                use core::cmp::Ordering::*;
                if unsafe { $eq(self.as_raw(), other.as_raw()) != 0 } {
                    Equal
                } else if unsafe { $lt(self.as_raw(), other.as_raw()) != 0 } {
                    Less
                } else {
                    Greater
                }
            }
        }
    };
}
pub(crate) use lean_ord;

/// A Lean type whose runtime representation can be *recognised* from the object
/// alone, enabling a checked [`LeanObject::downcast`].
///
/// Not every `LeanType` is `Checkable`: a `Nat`, for instance, is a bare tagged
/// scalar indistinguishable at runtime from a `UInt64` or `Int`, so it has no
/// predicate and only ever arrives at a trusted boundary.
pub trait Checkable: LeanType {
    /// Does this **heap** object hold a value of this Lean type? Implementations
    /// only write this part and may freely dereference `o` (e.g. read its tag):
    /// the total [`matches`](Checkable::matches) rules out tagged scalars first,
    /// and it is the only thing that calls this.
    fn matches_heap(o: Obj) -> bool;

    /// Does `o` hold a value of this Lean type? Total and safe on *any* object: a
    /// tagged scalar is never a heap type, so this short-circuits to `false`
    /// before any dereference. This is what [`LeanObject::downcast`] calls.
    fn matches(o: Obj) -> bool {
        let is_scalar = unsafe { raw::lrs_is_scalar(o) };
        !is_scalar && Self::matches_heap(o)
    }
}

/// An owned, type-tagged reference to a Lean object. `dec`s on drop, `inc`s on
/// clone; `#[repr(transparent)]` over the raw pointer for every `T`.
#[repr(transparent)]
pub struct LeanObject<T = Unknown>(Obj, PhantomData<T>);

impl<T> LeanObject<T> {
    /// Wrap an owned raw pointer, *asserting* it holds a Lean value of type `T`.
    ///
    /// # Safety
    /// `ptr` must point at a live Lean object, you must own a reference to it (it
    /// is `dec`d on drop), and its runtime type must actually be `T`. When the
    /// type is not already guaranteed, prefer [`LeanObject::downcast`].
    pub unsafe fn from_raw(ptr: Obj) -> Self {
        LeanObject(ptr, PhantomData)
    }

    /// Borrow the raw pointer without giving up ownership (for shim functions that
    /// take a *borrowed* argument).
    pub fn as_raw(&self) -> Obj {
        self.0
    }

    /// Give up ownership and return the raw pointer; it will *not* be dec'd here.
    pub fn into_raw(self) -> Obj {
        let ptr = self.0;
        core::mem::forget(self);
        ptr
    }

    /// Drop the static type tag, keeping ownership.
    pub fn erase(self) -> LeanObject<Unknown> {
        unsafe { LeanObject::from_raw(self.into_raw()) }
    }
}

impl LeanObject<Unknown> {
    /// Parse: check the runtime type and, on a match, return the typed handle. On
    /// a mismatch, hand the original handle back so it is not dropped/lost.
    pub fn downcast<U: Checkable>(self) -> Result<LeanObject<U>, Self> {
        if U::matches(self.as_raw()) {
            Ok(unsafe { LeanObject::from_raw(self.into_raw()) })
        } else {
            Err(self)
        }
    }
}

impl<T> Clone for LeanObject<T> {
    /// Bump the Lean reference count and hand back a second owned handle.
    fn clone(&self) -> Self {
        unsafe { raw::lrs_inc(self.0) };
        LeanObject(self.0, PhantomData)
    }
}

impl<T> Drop for LeanObject<T> {
    /// Release this handle's reference count (a no-op on tagged scalars).
    fn drop(&mut self) {
        unsafe { raw::lrs_dec(self.0) };
    }
}

impl<T> core::fmt::Debug for LeanObject<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "LeanObject({:p})", self.0)
    }
}
