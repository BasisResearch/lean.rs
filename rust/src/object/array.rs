//! Lean `Array α` — a boxed, heap-allocated vector of `lean_object` elements.
//!
//! `LeanArray<E>` is tagged with the element's Lean-type marker `E`, so `get`
//! returns a typed [`LeanObject<E>`]. The element type is established the usual
//! way — at a trusted `@[extern]` boundary (Lean's signature says `Array Nat`), or
//! by construction here. A *runtime* [`downcast`](super::LeanObject::downcast) can
//! only confirm array-ness, not the element type (an array carries no per-element
//! type tag, and an empty one has nothing to inspect), so `Checkable` is provided
//! for `Array<Unknown>` alone; read elements as `LeanObject<Unknown>` and downcast
//! each in turn if you need to recover their types dynamically.

use core::marker::PhantomData;

use super::{Checkable, LeanObject, LeanType, Unknown};
use crate::raw::{self, Obj};

/// Type-level marker for a Lean `Array E`. `E` is the element's marker.
pub struct Array<E>(PhantomData<E>);

impl<E> super::sealed::Sealed for Array<E> {}
impl<E> LeanType for Array<E> {}

/// Array-ness is checkable; the element type is not (so only `Array<Unknown>`).
impl Checkable for Array<Unknown> {
    fn matches_heap(o: Obj) -> bool {
        unsafe { raw::lrs_is_array(o) }
    }
}

/// A Lean `Array E`.
pub type LeanArray<E> = LeanObject<Array<E>>;

impl<E> LeanArray<E> {
    /// A fresh empty array.
    pub fn new() -> Self {
        unsafe { LeanObject::from_raw(raw::lrs_mk_empty_array()) }
    }

    /// Number of elements.
    pub fn len(&self) -> usize {
        unsafe { raw::lrs_array_size(self.as_raw()) }
    }

    /// Whether the array is empty.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Element `i` as an owned handle, or `None` if out of bounds.
    pub fn get(&self, i: usize) -> Option<LeanObject<E>> {
        if i >= self.len() {
            return None;
        }
        // `lrs_array_uget` returns an already-inc'd (owned) reference.
        Some(unsafe { LeanObject::from_raw(raw::lrs_array_uget(self.as_raw(), i)) })
    }

    /// Append `elem`, returning the extended array. Consumes both `self` and
    /// `elem` (Lean's `Array.push` takes ownership and may reuse the buffer).
    pub fn push(self, elem: LeanObject<E>) -> Self {
        unsafe { LeanObject::from_raw(raw::lrs_array_push(self.into_raw(), elem.into_raw())) }
    }
}

impl<E> Default for LeanArray<E> {
    fn default() -> Self {
        Self::new()
    }
}

impl<E> FromIterator<LeanObject<E>> for LeanArray<E> {
    fn from_iter<I: IntoIterator<Item = LeanObject<E>>>(iter: I) -> Self {
        iter.into_iter().fold(LeanArray::new(), LeanArray::push)
    }
}
