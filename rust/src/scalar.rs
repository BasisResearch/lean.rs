//! Lean *scalar* base types — the ones that cross the FFI boundary **unboxed**,
//! as plain C values, with no `lean_object` and no refcount. For these the Rust
//! type *is* the representation, so an `@[extern]` simply takes/returns the Rust
//! primitive (as `lean_rs_add(a: u64, …)` already does). This module names the
//! correspondence and seals it.

use core::ffi::c_uint;

mod sealed {
    pub trait Sealed {}
}

/// A Lean scalar type, represented directly by a Rust value. Sealed.
///
/// [`LEAN`](Scalar::LEAN) is the Lean type's name, for metadata / future codegen.
pub trait Scalar: sealed::Sealed + Copy {
    /// The corresponding Lean type (e.g. `"UInt64"`, `"Bool"`, `"Float"`).
    const LEAN: &'static str;
}

macro_rules! scalars {
    ($($rust:ty => $lean:literal),* $(,)?) => {$(
        impl sealed::Sealed for $rust {}
        impl Scalar for $rust {
            const LEAN: &'static str = $lean;
        }
    )*};
}

scalars! {
    bool  => "Bool",
    u8    => "UInt8",  u16 => "UInt16", u32 => "UInt32", u64 => "UInt64", usize => "USize",
    i8    => "Int8",   i16 => "Int16",  i32 => "Int32",  i64 => "Int64",  isize => "ISize",
    f64   => "Float",  f32 => "Float32",
}

/// A Lean `Char` — a Unicode scalar value. Crosses the boundary as a `UInt32`
/// (`c_uint`), so a binding takes/returns `Char` by value.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Char(c_uint);

impl sealed::Sealed for Char {}
impl Scalar for Char {
    const LEAN: &'static str = "Char";
}

impl Char {
    /// Wrap a Rust `char` (always a valid Unicode scalar value).
    pub fn new(c: char) -> Self {
        Char(c as c_uint)
    }

    /// The Rust `char`, or `None` if the raw value is not a valid scalar value
    /// (e.g. a surrogate) — Lean's `Char` is validated, but FFI is checked here.
    pub fn get(self) -> Option<char> {
        char::from_u32(self.0 as u32)
    }
}

impl From<char> for Char {
    fn from(c: char) -> Self {
        Char::new(c)
    }
}
