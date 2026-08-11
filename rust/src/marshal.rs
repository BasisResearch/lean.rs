//! The conversion trait core: how Rust types cross the `@[extern]` boundary.
//!
//! [`FromLean`] (parameters) and [`IntoLean`] (returns) are the PyO3
//! `FromPyObject`/`IntoPyObject` analogues. The `#[lean_export]` macro no longer decides
//! what is marshallable — it emits code that *uses* these traits, so an unsupported
//! parameter or return type fails with an ordinary rustc trait-bound error
//! ("`Foo` does not implement `FromLean`"), and adding a marshallable type is just
//! another trait impl, no macro change.
//!
//! Each impl fixes three things:
//!   * `Ffi` — the `extern "C"` representation at the **compiled** ABI (Lean passes
//!     scalars unboxed, everything else as a `lean_object *`). Generated signatures are
//!     written `<T as FromLean>::Ffi`, so the associated type *is* the ABI.
//!   * `LEAN_NAME` / `IMPORTS` — the Lean-side type name and the modules its `.olean`
//!     must import. The binding generator reads these at generator runtime, so the
//!     rendered Lean signature cannot drift from the Rust impl.
//!   * the `*_boxed` hooks — the bridge to the **interpreter** ABI (every value boxed),
//!     used by the generated `l_*___boxed` wrappers.
//!
//! The pair is deliberately split (PyO3-style) rather than one bidirectional trait:
//! a handle parameter is `&T` (Lean keeps ownership — there is no sound `&T → Obj`
//! return conversion), and an owned handle return is `T` (there is no sound `Obj → T`
//! move out of a shared external object). Each direction implements exactly the trait
//! it can honour.

use crate::handle;
use crate::raw::Obj;

/// A type that can be received **from Lean** as an `@[extern]` parameter.
pub trait FromLean: Sized {
    /// The compiled-ABI (`extern "C"`) representation: `Self` for unboxed scalars,
    /// [`Obj`] for anything heap-allocated.
    type Ffi;
    /// The Lean-side type name, e.g. `"Int64"`, `"String"`, `"Stack"`.
    const LEAN_NAME: &'static str;
    /// Modules the generated binding must `import` to name `LEAN_NAME` (empty for
    /// builtins; the defining module for a handle type).
    const IMPORTS: &'static [&'static str] = &[];
    /// Rendered as `@&` in the Lean signature — true for borrowed handles (`&T`),
    /// whose refcount stays with the caller.
    const BORROWED: bool = false;
    /// Compiled ABI → Rust value. Owned (non-borrowed) heap arguments are *consumed*
    /// (released) here, per Lean's owned-argument discipline.
    fn from_ffi(v: Self::Ffi) -> Self;
    /// Interpreter ABI → compiled ABI: unbox an owned boxed argument (used by the
    /// generated `l_*___boxed` wrappers). Identity when `Ffi` is already [`Obj`].
    fn ffi_from_boxed(o: Obj) -> Self::Ffi;
}

/// A type that can be returned **to Lean** from an `@[extern]` function.
pub trait IntoLean: Sized {
    /// The compiled-ABI (`extern "C"`) representation (see [`FromLean::Ffi`]).
    type Ffi;
    /// The Lean-side type name (see [`FromLean::LEAN_NAME`]).
    const LEAN_NAME: &'static str;
    /// Modules the generated binding must `import` (see [`FromLean::IMPORTS`]).
    const IMPORTS: &'static [&'static str] = &[];
    /// Rust value → compiled ABI. The result is owned by Lean.
    fn into_ffi(self) -> Self::Ffi;
    /// Compiled ABI → interpreter ABI: box a return value (used by the generated
    /// `l_*___boxed` wrappers). Identity when `Ffi` is already [`Obj`].
    fn ffi_into_boxed(v: Self::Ffi) -> Obj;
}

/// Both traits for an unboxed scalar: `Ffi = Self` (identity at the compiled ABI),
/// with the existing `take_*`/`box_*` helpers bridging the interpreter ABI.
macro_rules! scalar_marshal {
    ($rt:ty, $lean:literal, $take:ident, $box:ident) => {
        impl FromLean for $rt {
            type Ffi = $rt;
            const LEAN_NAME: &'static str = $lean;
            fn from_ffi(v: $rt) -> $rt {
                v
            }
            fn ffi_from_boxed(o: Obj) -> $rt {
                handle::$take(o)
            }
        }
        impl IntoLean for $rt {
            type Ffi = $rt;
            const LEAN_NAME: &'static str = $lean;
            fn into_ffi(self) -> $rt {
                self
            }
            fn ffi_into_boxed(v: $rt) -> Obj {
                handle::$box(v)
            }
        }
    };
}

scalar_marshal!(i8, "Int8", take_int8, box_int8);
scalar_marshal!(i16, "Int16", take_int16, box_int16);
scalar_marshal!(i32, "Int32", take_int32, box_int32);
scalar_marshal!(i64, "Int64", take_int64, box_int64);
scalar_marshal!(u8, "UInt8", take_uint8, box_uint8);
scalar_marshal!(u16, "UInt16", take_uint16, box_uint16);
scalar_marshal!(u32, "UInt32", take_uint32, box_uint32);
scalar_marshal!(u64, "UInt64", take_uint64, box_uint64);
scalar_marshal!(bool, "Bool", take_bool, box_bool);
scalar_marshal!(f64, "Float", take_float, box_float);

impl FromLean for String {
    type Ffi = Obj;
    const LEAN_NAME: &'static str = "String";
    fn from_ffi(v: Obj) -> String {
        handle::take_string(v) // owned argument: read + release
    }
    fn ffi_from_boxed(o: Obj) -> Obj {
        o // already boxed; `from_ffi` consumes it
    }
}
impl IntoLean for String {
    type Ffi = Obj;
    const LEAN_NAME: &'static str = "String";
    fn into_ffi(self) -> Obj {
        handle::box_string(&self)
    }
    fn ffi_into_boxed(v: Obj) -> Obj {
        v
    }
}

/// Parenthesise a compound Lean type for use in a signature position
/// (`Array Int64` → `(Array Int64)`; atomic names pass through).
pub fn paren(t: &str) -> String {
    if t.contains(' ') {
        format!("({t})")
    } else {
        t.to_string()
    }
}
