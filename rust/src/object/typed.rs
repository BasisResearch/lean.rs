//! **Typed, checked** reading of Lean inductives into mirroring Rust types — the
//! `#[derive(FromLean)]` runtime (the parity move against PyO3's
//! `#[derive(FromPyObject)]`).
//!
//! The dynamically-typed path ([`reflect`](super::reflect)) reads any inductive into a
//! generic [`LeanValue`](super::reflect::LeanValue) tree that the caller then pattern
//! matches at runtime. For the common case — a Rust enum/struct that *mirrors* a
//! specific Lean inductive — `#[derive(FromLean)]` generates a direct reader instead:
//!
//! ```ignore
//! #[derive(lean_rs::FromLean)]
//! enum Shape {
//!     Circle { radius: u64 },
//!     Rect { w: u32, h: u32, filled: bool },
//!     Group { first: Box<Shape>, second: Box<Shape> },
//! }
//! // Lean side: `#derive_repr_def Shape` emits the descriptor as `Shape.repr`.
//! let shape = Shape::from_lean_checked(&descriptor_json, obj)?;
//! ```
//!
//! **Checked** is the point: the Lean-emitted `#derive_repr_def` descriptor is verified
//! against the shape the Rust type was compiled to expect (constructor count and names,
//! field kinds, in order) *before* any object memory is touched. A mirror that drifted
//! from its Lean type is an `Err` naming the mismatch — not a read of garbage at wrong
//! offsets.
//!
//! Two traits drive it, both implemented by the derive (plus builtins here):
//! [`FromLeanInductive`] is the whole-type reader; [`LeanField`] says how one
//! constructor field reads (scalars unboxed in place, objects recursing).

use crate::handle;
use crate::raw::{self, Obj};

use super::descriptor::{FieldRepr, TypeRepr};
use super::layout::Slot;
use super::reflect::Schema;

/// A type that can be a *constructor field* of a mirrored inductive: knows its
/// [`FieldRepr`] (what the descriptor must say at its position) and how to read itself
/// out of a parent constructor object. Implemented here for the scalar builtins and
/// `String`/`Box`, and by `#[derive(FromLean)]` for nested mirrors.
pub trait LeanField: Sized {
    /// This type's representation as a constructor field (`UInt(width)`, `Object(name)`, …).
    fn field_repr() -> FieldRepr;
    /// Verify any descriptor this field type itself relies on (nested mirrors recurse;
    /// builtins and unboxed-enum mirrors need nothing beyond their width).
    fn check_schema(_schema: &Schema, _visited: &mut Vec<String>) -> Result<(), String> {
        Ok(())
    }
    /// Read this field out of `parent` at `slot`.
    ///
    /// # Safety
    /// `parent` must be a live constructor object whose (checked) descriptor places a
    /// field of this repr at `slot`.
    unsafe fn read_field(parent: Obj, slot: Slot) -> Self;
}

/// The constructor tag of a live inductive value (a nullary constructor is the tagged
/// scalar `lean_box(cidx)`; anything else is a heap constructor object).
///
/// # Safety
/// `o` must be a live Lean object of an inductive type.
pub unsafe fn ctor_tag(o: Obj) -> u32 {
    if raw::lrs_is_scalar(o) {
        raw::lrs_unbox(o) as u32
    } else {
        raw::lrs_obj_tag(o)
    }
}

/// Borrow an object field of `parent` at `slot` (no refcount change).
///
/// # Safety
/// `parent` must be a live constructor object with an object field at `slot`.
pub unsafe fn object_field(parent: Obj, slot: Slot) -> Obj {
    raw::lrs_ctor_get(parent, slot.loc())
}

/// Read an *owned* inductive value into its mirror, consuming it — the
/// `marshal::FromLean` entry for `#[derive(FromLean)]` types at a trusted `@[extern]`
/// boundary (where the Lean signature pins the type; use
/// [`FromLeanInductive::from_lean_checked`] when the descriptor arrives at runtime).
pub fn take_inductive<T: FromLeanInductive>(o: Obj) -> T {
    // SAFETY: the caller's boundary contract (an `@[extern]` signature) guarantees the
    // object's type; the read borrows and the single root `dec` frees the tree.
    let v = unsafe { T::read_borrowed(o) };
    unsafe { raw::lrs_dec(o) };
    v
}

/// Read an unboxed integer field of the given byte width. (The typed counterpart of the
/// reflective reader's accessor dispatch.)
pub unsafe fn read_uint_field(o: Obj, off: u32, width: u32) -> u64 {
    match width {
        1 => raw::lrs_ctor_get_uint8(o, off) as u64,
        2 => raw::lrs_ctor_get_uint16(o, off) as u64,
        4 => raw::lrs_ctor_get_uint32(o, off) as u64,
        8 => raw::lrs_ctor_get_uint64(o, off),
        _ => unreachable!("unsupported scalar width {width}"),
    }
}

macro_rules! uint_field {
    ($rt:ty, $width:literal) => {
        impl LeanField for $rt {
            fn field_repr() -> FieldRepr {
                FieldRepr::UInt($width)
            }
            unsafe fn read_field(parent: Obj, slot: Slot) -> $rt {
                read_uint_field(parent, slot.loc(), $width) as $rt
            }
        }
    };
}

uint_field!(u8, 1);
uint_field!(u16, 2);
uint_field!(u32, 4);
uint_field!(u64, 8);
uint_field!(i8, 1);
uint_field!(i16, 2);
uint_field!(i32, 4);
uint_field!(i64, 8);

impl LeanField for bool {
    fn field_repr() -> FieldRepr {
        FieldRepr::UInt(1)
    }
    unsafe fn read_field(parent: Obj, slot: Slot) -> bool {
        raw::lrs_ctor_get_uint8(parent, slot.loc()) != 0
    }
}

impl LeanField for f64 {
    fn field_repr() -> FieldRepr {
        FieldRepr::Float
    }
    unsafe fn read_field(parent: Obj, slot: Slot) -> f64 {
        raw::lrs_ctor_get_float(parent, slot.loc())
    }
}

impl LeanField for usize {
    fn field_repr() -> FieldRepr {
        FieldRepr::USize
    }
    unsafe fn read_field(parent: Obj, slot: Slot) -> usize {
        raw::lrs_ctor_get_usize(parent, slot.loc())
    }
}

impl LeanField for String {
    fn field_repr() -> FieldRepr {
        FieldRepr::Object("String".to_string())
    }
    unsafe fn read_field(parent: Obj, slot: Slot) -> String {
        handle::peek_string(raw::lrs_ctor_get(parent, slot.loc())) // borrowed child
    }
}

/// `Box` is transparent (the usual knot-tying for recursive mirrors).
impl<T: LeanField> LeanField for Box<T> {
    fn field_repr() -> FieldRepr {
        T::field_repr()
    }
    fn check_schema(schema: &Schema, visited: &mut Vec<String>) -> Result<(), String> {
        T::check_schema(schema, visited)
    }
    unsafe fn read_field(parent: Obj, slot: Slot) -> Box<T> {
        Box::new(T::read_field(parent, slot))
    }
}

/// A Rust type mirroring a Lean inductive, readable (checked) from a live Lean object.
/// Implemented by `#[derive(FromLean)]` — see the module docs.
pub trait FromLeanInductive: Sized {
    /// The Lean type this mirrors (the Rust type's name, e.g. `"Shape"`).
    fn lean_type_name() -> String;
    /// The descriptor shape this Rust type was compiled against.
    fn expected_repr() -> TypeRepr;
    /// Verify the Lean-emitted `schema` matches [`expected_repr`](Self::expected_repr),
    /// recursing into mirrored field types (`visited` breaks descriptor cycles).
    fn check_schema(schema: &Schema, visited: &mut Vec<String>) -> Result<(), String>;
    /// Borrow-read a live Lean value of this type (no refcount change).
    ///
    /// # Safety
    /// `o` must be a live Lean object whose runtime type matches a descriptor this
    /// type's [`check_schema`](Self::check_schema) has accepted.
    unsafe fn read_borrowed(o: Obj) -> Self;

    /// The main entry point: parse the `#derive_repr_def` descriptor, verify it against
    /// the compiled-in expectation, then read the *owned* object `o` (consuming it).
    /// A layout mismatch is an `Err` naming the divergence — never a garbage read.
    fn from_lean_checked(descriptor_json: &str, o: Obj) -> Result<Self, String> {
        let schema =
            Schema::from_json(descriptor_json).map_err(|e| format!("descriptor JSON: {e}"))?;
        Self::check_schema(&schema, &mut Vec::new())?;
        let v = unsafe { Self::read_borrowed(o) };
        unsafe { raw::lrs_dec(o) };
        Ok(v)
    }
}

/// Compare the Lean-emitted descriptor for `expected.name` against the Rust-side
/// expectation: same constructor count, matching names (case/underscore-insensitively,
/// so Rust's `MyCtor` matches Lean's `myCtor`), and *identical* field reprs in order.
pub fn check_type_repr(schema: &Schema, expected: &TypeRepr) -> Result<(), String> {
    let actual = schema
        .get(&expected.name)
        .ok_or_else(|| format!("no descriptor for `{}` in the schema", expected.name))?;
    if actual.ctors.len() != expected.ctors.len() {
        return Err(format!(
            "`{}`: Lean has {} constructors, the Rust mirror has {}",
            expected.name,
            actual.ctors.len(),
            expected.ctors.len()
        ));
    }
    for (i, (a, e)) in actual.ctors.iter().zip(&expected.ctors).enumerate() {
        if normalize(&a.name) != normalize(&e.name) {
            return Err(format!(
                "`{}` constructor {i}: Lean names it `{}`, the Rust mirror `{}`",
                expected.name, a.name, e.name
            ));
        }
        if a.fields != e.fields {
            return Err(format!(
                "`{}.{}`: field layout mismatch — Lean {:?} vs Rust mirror {:?}",
                expected.name, a.name, a.fields, e.fields
            ));
        }
    }
    Ok(())
}

/// Name comparison across the two conventions: `Circle`/`circle`/`my_ctor`/`myCtor`.
fn normalize(s: &str) -> String {
    s.chars().filter(|c| *c != '_').collect::<String>().to_lowercase()
}
