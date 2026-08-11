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
//!   * `lean_name()` / `imports()` — the Lean-side type name (compound for containers:
//!     `Array Int64`, `Option (Array Float)`) and the modules its `.olean` must import.
//!     The binding generator calls these at generator runtime, so the rendered Lean
//!     signature cannot drift from the Rust impl.
//!   * the `*_boxed` hooks — the bridge to the **interpreter** ABI (every value boxed),
//!     used by the generated `l_*___boxed` wrappers.
//!
//! The pair is deliberately split (PyO3-style) rather than one bidirectional trait:
//! a handle parameter is `&T` (Lean keeps ownership — there is no sound `&T → Obj`
//! return conversion), and an owned handle return is `T` (there is no sound `Obj → T`
//! move out of a shared external object). Each direction implements exactly the trait
//! it can honour.
//!
//! # Provided conversions
//!
//! | Rust                        | Lean                | direction      |
//! |-----------------------------|---------------------|----------------|
//! | `i8`…`i64`, `u8`…`u64`      | `Int8`…`UInt64`     | both, unboxed  |
//! | `bool`, `f64`               | `Bool`, `Float`     | both, unboxed  |
//! | `String`                    | `String`            | both           |
//! | `&str`                      | `@& String`         | param, no copy |
//! | `Option<T>`                 | `Option T`          | both           |
//! | `Vec<T>`                    | `Array T`           | both           |
//! | `(A, B)` … `(A, B, C, D)`   | `A × B` … (`Prod`)  | both           |
//! | `#[derive(LeanType)]` `T`   | opaque `T` handle   | `&T` in, `T` out |
//! | `Result<T, E: Display>`     | `IO T` / `Except String T` | return (via `#[lean_export]`) |

use crate::handle;
use crate::raw::{self, Obj};

/// A type that can be received **from Lean** as an `@[extern]` parameter.
pub trait FromLean: Sized {
    /// The compiled-ABI (`extern "C"`) representation: `Self` for unboxed scalars,
    /// [`Obj`] for anything heap-allocated.
    type Ffi;
    /// Rendered as `@&` in the Lean signature — true for borrowed parameters (`&T`
    /// handles, `&str`), whose refcount stays with the caller.
    const BORROWED: bool = false;
    /// The Lean-side type, e.g. `"Int64"`, `"String"`, `"Array Int64"`.
    fn lean_name() -> String;
    /// Modules the generated binding must `import` to name `lean_name()` (empty for
    /// builtins; the defining module for a handle type).
    fn imports() -> Vec<String> {
        Vec::new()
    }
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
    /// The Lean-side type (see [`FromLean::lean_name`]).
    fn lean_name() -> String;
    /// Modules the generated binding must `import` (see [`FromLean::imports`]).
    fn imports() -> Vec<String> {
        Vec::new()
    }
    /// Rust value → compiled ABI. The result is owned by Lean.
    fn into_ffi(self) -> Self::Ffi;
    /// Compiled ABI → interpreter ABI: box a return value (used by the generated
    /// `l_*___boxed` wrappers). Identity when `Ffi` is already [`Obj`].
    fn ffi_into_boxed(v: Self::Ffi) -> Obj;
}

/// Parenthesise a compound Lean type for use in an argument position
/// (`Array Int64` → `(Array Int64)`; atomic names pass through).
pub fn paren(t: &str) -> String {
    if t.contains(' ') {
        format!("({t})")
    } else {
        t.to_string()
    }
}

// ---------------------------------------------------------------------------------
// Scalars: `Ffi = Self` (identity at the compiled ABI), with the existing
// `take_*`/`box_*` helpers bridging the interpreter ABI.
// ---------------------------------------------------------------------------------

macro_rules! scalar_marshal {
    ($rt:ty, $lean:literal, $take:ident, $box:ident) => {
        impl FromLean for $rt {
            type Ffi = $rt;
            fn lean_name() -> String {
                $lean.to_string()
            }
            fn from_ffi(v: $rt) -> $rt {
                v
            }
            fn ffi_from_boxed(o: Obj) -> $rt {
                handle::$take(o)
            }
        }
        impl IntoLean for $rt {
            type Ffi = $rt;
            fn lean_name() -> String {
                $lean.to_string()
            }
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

// ---------------------------------------------------------------------------------
// Strings.
// ---------------------------------------------------------------------------------

impl FromLean for String {
    type Ffi = Obj;
    fn lean_name() -> String {
        "String".to_string()
    }
    fn from_ffi(v: Obj) -> String {
        handle::take_string(v) // owned argument: read + release
    }
    fn ffi_from_boxed(o: Obj) -> Obj {
        o // already boxed; `from_ffi` consumes it
    }
}
impl IntoLean for String {
    type Ffi = Obj;
    fn lean_name() -> String {
        "String".to_string()
    }
    fn into_ffi(self) -> Obj {
        handle::box_string(&self)
    }
    fn ffi_into_boxed(v: Obj) -> Obj {
        v
    }
}

/// `&str` parameter: borrow the Lean string's UTF-8 bytes in place — no copy. The Lean
/// signature is `@& String`, so the caller keeps ownership for the duration of the call.
impl<'s> FromLean for &'s str {
    type Ffi = Obj;
    const BORROWED: bool = true;
    fn lean_name() -> String {
        "String".to_string()
    }
    fn from_ffi(o: Obj) -> &'s str {
        unsafe {
            let len = raw::lrs_string_size(o) - 1; // size counts the trailing NUL
            let bytes = core::slice::from_raw_parts(raw::lrs_string_cstr(o) as *const u8, len);
            // SAFETY: Lean strings are UTF-8 by construction; the borrow is `@&`, so the
            // object outlives the call the reference is scoped to.
            core::str::from_utf8_unchecked(bytes)
        }
    }
    fn ffi_from_boxed(o: Obj) -> Obj {
        o // borrowed: the caller keeps the reference
    }
}

// ---------------------------------------------------------------------------------
// Option<T> ↔ `Option T` (`none` is the tagged scalar 0, `some` a tag-1 ctor).
// ---------------------------------------------------------------------------------

impl<T: FromLean> FromLean for Option<T> {
    type Ffi = Obj;
    fn lean_name() -> String {
        format!("Option {}", paren(&T::lean_name()))
    }
    fn imports() -> Vec<String> {
        T::imports()
    }
    fn from_ffi(o: Obj) -> Option<T> {
        unsafe {
            if raw::lrs_is_scalar(o) {
                return None; // `none` — a tagged scalar, no refcount to release
            }
            let payload = raw::lrs_ctor_get(o, 0); // borrowed
            raw::lrs_inc(payload); // own the payload before releasing the ctor
            raw::lrs_dec(o);
            Some(T::from_ffi(T::ffi_from_boxed(payload)))
        }
    }
    fn ffi_from_boxed(o: Obj) -> Obj {
        o
    }
}
impl<T: IntoLean> IntoLean for Option<T> {
    type Ffi = Obj;
    fn lean_name() -> String {
        format!("Option {}", paren(&T::lean_name()))
    }
    fn imports() -> Vec<String> {
        T::imports()
    }
    fn into_ffi(self) -> Obj {
        unsafe {
            match self {
                None => raw::lrs_box(0),
                Some(v) => {
                    let o = raw::lrs_alloc_ctor(1, 1, 0);
                    raw::lrs_ctor_set(o, 0, T::ffi_into_boxed(T::into_ffi(v)));
                    o
                }
            }
        }
    }
    fn ffi_into_boxed(v: Obj) -> Obj {
        v
    }
}

// ---------------------------------------------------------------------------------
// Vec<T> ↔ `Array T` — kills the biggest manual-refcounting chore.
// ---------------------------------------------------------------------------------

impl<T: FromLean> FromLean for Vec<T> {
    type Ffi = Obj;
    fn lean_name() -> String {
        format!("Array {}", paren(&T::lean_name()))
    }
    fn imports() -> Vec<String> {
        T::imports()
    }
    fn from_ffi(a: Obj) -> Vec<T> {
        unsafe {
            let n = raw::lrs_array_size(a);
            let mut out = Vec::with_capacity(n);
            for i in 0..n {
                let e = raw::lrs_array_uget(a, i); // owned (already inc'd)
                out.push(T::from_ffi(T::ffi_from_boxed(e)));
            }
            raw::lrs_dec(a);
            out
        }
    }
    fn ffi_from_boxed(o: Obj) -> Obj {
        o
    }
}
impl<T: IntoLean> IntoLean for Vec<T> {
    type Ffi = Obj;
    fn lean_name() -> String {
        format!("Array {}", paren(&T::lean_name()))
    }
    fn imports() -> Vec<String> {
        T::imports()
    }
    fn into_ffi(self) -> Obj {
        unsafe {
            let mut a = raw::lrs_mk_empty_array();
            for v in self {
                a = raw::lrs_array_push(a, T::ffi_into_boxed(T::into_ffi(v)));
            }
            a
        }
    }
    fn ffi_into_boxed(v: Obj) -> Obj {
        v
    }
}

// ---------------------------------------------------------------------------------
// Tuples ↔ `Prod` (Lean's `(a, b, c)` is the right-nested `A × B × C`). Pairs are the
// base case; higher arities delegate to nesting, matching Lean's representation.
// ---------------------------------------------------------------------------------

impl<A: FromLean, B: FromLean> FromLean for (A, B) {
    type Ffi = Obj;
    fn lean_name() -> String {
        format!("Prod {} {}", paren(&A::lean_name()), paren(&B::lean_name()))
    }
    fn imports() -> Vec<String> {
        let mut v = A::imports();
        v.extend(B::imports());
        v
    }
    fn from_ffi(o: Obj) -> (A, B) {
        unsafe {
            let a = raw::lrs_ctor_get(o, 0);
            let b = raw::lrs_ctor_get(o, 1);
            raw::lrs_inc(a); // own both fields before releasing the ctor
            raw::lrs_inc(b);
            raw::lrs_dec(o);
            (A::from_ffi(A::ffi_from_boxed(a)), B::from_ffi(B::ffi_from_boxed(b)))
        }
    }
    fn ffi_from_boxed(o: Obj) -> Obj {
        o
    }
}
impl<A: IntoLean, B: IntoLean> IntoLean for (A, B) {
    type Ffi = Obj;
    fn lean_name() -> String {
        format!("Prod {} {}", paren(&A::lean_name()), paren(&B::lean_name()))
    }
    fn imports() -> Vec<String> {
        let mut v = A::imports();
        v.extend(B::imports());
        v
    }
    fn into_ffi(self) -> Obj {
        unsafe {
            let o = raw::lrs_alloc_ctor(0, 2, 0); // `Prod.mk`
            raw::lrs_ctor_set(o, 0, A::ffi_into_boxed(A::into_ffi(self.0)));
            raw::lrs_ctor_set(o, 1, B::ffi_into_boxed(B::into_ffi(self.1)));
            o
        }
    }
    fn ffi_into_boxed(v: Obj) -> Obj {
        v
    }
}

/// Implement a higher tuple arity by right-nesting into pairs.
macro_rules! tuple_marshal {
    (($($t:ident : $i:tt),+) => $nested:ty; $pack:expr; $unpack:expr) => {
        impl<$($t: FromLean),+> FromLean for ($($t),+) {
            type Ffi = Obj;
            fn lean_name() -> String {
                <$nested as FromLean>::lean_name()
            }
            fn imports() -> Vec<String> {
                <$nested as FromLean>::imports()
            }
            fn from_ffi(o: Obj) -> Self {
                let unpack: fn($nested) -> Self = $unpack;
                unpack(<$nested as FromLean>::from_ffi(o))
            }
            fn ffi_from_boxed(o: Obj) -> Obj {
                o
            }
        }
        impl<$($t: IntoLean),+> IntoLean for ($($t),+) {
            type Ffi = Obj;
            fn lean_name() -> String {
                <$nested as IntoLean>::lean_name()
            }
            fn imports() -> Vec<String> {
                <$nested as IntoLean>::imports()
            }
            fn into_ffi(self) -> Obj {
                let pack: fn(Self) -> $nested = $pack;
                <$nested as IntoLean>::into_ffi(pack(self))
            }
            fn ffi_into_boxed(v: Obj) -> Obj {
                v
            }
        }
    };
}

tuple_marshal!((A:0, B:1, C:2) => (A, (B, C));
    |t| (t.0, (t.1, t.2));
    |(a, (b, c))| (a, b, c));
tuple_marshal!((A:0, B:1, C:2, D:3) => (A, (B, (C, D)));
    |t| (t.0, (t.1, (t.2, t.3)));
    |(a, (b, (c, d)))| (a, b, c, d));
