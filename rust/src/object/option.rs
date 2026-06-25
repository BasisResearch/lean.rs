//! Lean `Option α` — the canonical *general inductive* at the FFI boundary.
//!
//! `Option` has no special compiler support, so it follows the general inductive
//! ABI, exercising both of its representations:
//! - `none` is the nullary constructor (index 0) → `lean_box(0)`, a tagged scalar.
//! - `some a` is constructor index 1 → a ctor object, tag 1, with one object field.
//!
//! Like `Nat`/`Array`, an `Option` is *not* `Checkable` (a `none` is `box(0)`, and
//! `some`'s tag 1 is shared with countless other inductives), so it arrives at a
//! trusted `@[extern]` boundary. The same recipe — `box(cidx)` for nullary
//! constructors, `alloc_ctor`/`ctor_set` + `ctor_get` for the rest — marshals any
//! object-field inductive (`List`, `Sum`, your own `inductive`); it is the
//! foundation a `#[derive]` would generate.

use core::marker::PhantomData;

use super::LeanObject;
use crate::raw;

/// Type-level marker for a Lean `Option E`. `E` is the payload's marker.
pub struct Opt<E>(PhantomData<E>);

impl<E> super::sealed::Sealed for Opt<E> {}
impl<E> super::LeanType for Opt<E> {}

/// A Lean `Option E`.
pub type LeanOption<E> = LeanObject<Opt<E>>;

impl<E> LeanOption<E> {
    /// `Option.none` — the nullary constructor, encoded as `lean_box(0)`.
    pub fn none() -> Self {
        unsafe { LeanObject::from_raw(raw::lrs_box(0)) }
    }

    /// `Option.some val` — constructor 1: a ctor object with one object field.
    pub fn some(val: LeanObject<E>) -> Self {
        unsafe {
            let o = raw::lrs_alloc_ctor(1, 1, 0); // tag 1, 1 object field, 0 scalar bytes
            raw::lrs_ctor_set(o, 0, val.into_raw()); // ctor takes ownership of val
            LeanObject::from_raw(o)
        }
    }

    /// Destructure into a Rust `Option`, consuming the handle.
    pub fn into_option(self) -> Option<LeanObject<E>> {
        unsafe {
            if raw::lrs_is_scalar(self.as_raw()) {
                None // `none` == lean_box(0)
            } else {
                // `ctor_get` returns a *borrowed* field; take our own reference so
                // it survives `self` (the ctor) being dropped at end of scope.
                let field = raw::lrs_ctor_get(self.as_raw(), 0);
                raw::lrs_inc(field);
                Some(LeanObject::from_raw(field))
            }
        }
    }
}

impl<E> From<Option<LeanObject<E>>> for LeanOption<E> {
    fn from(o: Option<LeanObject<E>>) -> Self {
        match o {
            Some(v) => LeanOption::some(v),
            None => LeanOption::none(),
        }
    }
}

impl<E> From<LeanOption<E>> for Option<LeanObject<E>> {
    fn from(o: LeanOption<E>) -> Self {
        o.into_option()
    }
}
