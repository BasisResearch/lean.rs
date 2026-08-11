//! `lean_rs` — a bridge between **Lean 4** and **Rust**, in both directions.
//!
//! This crate is the Rust half of [lean.rs](https://github.com/BasisResearch/lean.rs).
//! It does three things, each building on the last:
//!
//! 1. **Marshalling** — move values across the FFI boundary safely. Lean's heap
//!    objects (`String`, `Nat`, `Int`, `List`, arbitrary inductives) become
//!    type-tagged, refcount-owning Rust handles; Lean's scalars (`UInt*`, `Bool`,
//!    `Float`, …) stay unboxed. See [the marshalling layer](#the-marshalling-layer).
//! 2. **Exposing Rust to Lean** — hold a live Rust value in Lean as an *opaque
//!    handle* and call its methods, with all of the ABI (boxing, refcounting,
//!    name mangling) generated for you by two macros, [`LeanType`](derive@crate::LeanType) and
//!    [`lean_export`]. See [exposing Rust to Lean](#exposing-rust-to-lean).
//! 3. **Driving Lean from Rust** — embed the Lean elaborator and kernel as a
//!    linear [`Kernel`](kernel::Kernel) resource: import modules, elaborate
//!    source, `#eval` constants to live objects, add kernel declarations. See
//!    [embedding the kernel](#embedding-the-kernel).
//!
//! Two worked case studies put it together by driving real third-party Rust
//! libraries — [`egg`](egg_demo) and [`egglog`](egglog_demo) — from Lean through
//! structured s-expressions, with embedded Lean syntax on the front end.
//!
//! > This is the crate-level **tutorial**. The prose manual (Verso) and the
//! > runnable example projects live alongside it — see
//! > [the rest of the docs](#where-to-go-next).
//!
//! # A 60-second tour
//!
//! On the Lean side you declare an `@[extern]` and call it like any other
//! function; on the Rust side you write a `#[no_mangle] extern "C"` function that
//! takes and returns Lean values:
//!
//! ```lean
//! @[extern "lean_rs_add"]
//! opaque add (a b : UInt64) : UInt64
//!
//! #eval add 19 23   -- 42, computed in Rust
//! ```
//!
//! ```ignore
//! #[no_mangle]
//! pub extern "C" fn lean_rs_add(a: u64, b: u64) -> u64 { a + b }
//! ```
//!
//! Scalars cross unboxed, so that example needs no runtime support. The
//! interesting part is everything that *isn't* a scalar, which is what the rest
//! of this crate is about.
//!
//! # The marshalling layer
//!
//! A Lean heap value is a `lean_object*` carrying a reference count. The raw
//! pointer surface lives in the `raw` module (one thin `extern "C"` line per shim
//! symbol re-exported by `native/leanrs.c`); on top of it [`object::LeanObject<T>`]
//! is a safe, `#[repr(transparent)]` handle that owns exactly one reference
//! (`Clone` = inc, `Drop` = dec) and remembers *which* Lean type it holds at the
//! type level. The design is "parse, don't validate": establish the type once at
//! a trusted boundary (an `@[extern]` signature) or via
//! [`downcast`](object::LeanObject::downcast), and every type-specific operation
//! afterward is infallible. There is one submodule per boxed type —
//! [`object::string`], [`object::nat`], [`object::int`], [`object::array`],
//! [`object::option`] — plus the `scalar` module for the unboxed base types.
//!
//! The most general piece is [`object::reflect`]: a Lean-derived *layout
//! descriptor* (a [`Schema`]) lets Rust read an
//! arbitrary inductive value field-by-field at the offsets Lean actually uses,
//! and rebuild it. [`lean_rs_reflect_roundtrip`] is the robustness check —
//! Lean constructs a value and derives its descriptor, Rust reads it reflectively
//! and rebuilds it, and a *wrong* descriptor dereferences garbage and segfaults
//! rather than silently agreeing.
//!
//! # Exposing Rust to Lean
//!
//! To hand Lean a live Rust value, box it as a Lean **external object**: an opaque
//! `lean_object` of a per-type class whose finalizer drops the `Box` when Lean's
//! refcount hits zero. Lean holds the value opaquely and reads it back through
//! generated `@[extern]` accessors. The [`handle::LeanHandle`] trait is the
//! contract; you never implement it by hand.
//!
//! Instead, annotate a plain Rust type and `impl`:
//!
//! ```ignore
//! #[derive(lean_rs::LeanType)]          // opaque handle + field accessors + ctor
//! pub struct Stack { items: Vec<i64> }
//!
//! #[lean_rs::lean_export]               // expose the methods to Lean
//! impl Stack {
//!     pub fn empty() -> Stack { Stack { items: vec![] } }
//!     pub fn push(&self, x: i64) -> Stack { /* returns a fresh handle */ }
//!     pub fn sum(&self) -> i64 { self.items.iter().sum() }
//!     #[lean_io] pub fn log(&self) { /* IO-effectful method */ }
//! }
//! ```
//!
//! [`LeanType`](derive@crate::LeanType) generates the [`LeanHandle`](handle::LeanHandle) impl, the
//! constructor, the per-field accessors, and an `initialize_<Type>` symbol;
//! [`lean_export`] turns each `pub` method into an `@[extern] opaque`. What a
//! signature may contain is decided by the [`marshal`] traits ([`FromLean`](marshal::FromLean)
//! for parameters, [`IntoLean`](marshal::IntoLean) for returns — scalars, `String`/`&str`,
//! `Option`, `Vec`, tuples, handles), so an unsupported type is an ordinary rustc
//! trait-bound error. Errors don't abort: a `Result<T, E: Display>` return maps `Err`
//! to a catchable `IO.Error.userError` (under `#[lean_io]`) or `Except String T`
//! (pure), and a Rust panic is caught at the boundary and surfaced the same way.
//! Crucially, both macros emit a fully-boxed `l_<Type>_<member>___boxed`
//! wrapper implementing Lean's calling convention exactly, so **boxing,
//! refcounting and name mangling are automatic** and the same bindings work
//! whether Lean links the static library or loads it dynamically with
//! `--load-dynlib`.
//!
//! The matching Lean side is never hand-written. [`bindgen`] elaborates an
//! *ephemeral*, schema-derived `.lean` (the `NonemptyType` opaque idiom +
//! `@[extern] opaque` signatures) straight to a binary `.olean` through the
//! embedded kernel — so the binding can never drift from the Rust type. A
//! compile-time [`inventory`] registry means the generator discovers every
//! `#[derive(LeanType)]`/`#[lean_export]` type automatically; see
//! [`HandleSchema::generate_all`](bindgen::HandleSchema::generate_all).
//!
//! # Embedding the kernel
//!
//! [`kernel::Kernel`] is a linear resource wrapping a Lean `Environment`, driven
//! directly through the `lean_*` FFI entry points. It brings the runtime up
//! (init protocol, search path, task manager), then:
//!
//! ```ignore
//! let mut k = lean_rs::kernel::Kernel::new();       // LEAN_PATH auto-discovered
//! k.import(&["Init", "LeanRs"])?;                 // import modules by name
//! k.elaborate_with("def x : Nat := 7").run()?;      // drive the elaborator
//! assert!(k.contains("x"));                          // introspect the environment
//! let n: u64 = k.eval("x")?;                        // typed eval via FromLean
//! let s = k.eval_string("greeting")?;               // …or the untyped escape hatch
//! k.add_axiom("myAxiom", "Nat")?;                   // add a kernel declaration
//! ```
//!
//! [`elaborate_with`](kernel::Kernel::elaborate_with) returns a builder taking
//! semantic Rust types (file name, main module, trust level, error-promoting
//! message kinds, `.olean` output path) rather than opaque pointers. olean
//! emission goes through `runFrontend`, the only path that finalizes an
//! async-elaborated environment correctly.
//!
//! # Case studies
//!
//! - [`egg_demo`] drives the [`egg`](https://docs.rs/egg) equality-saturation
//!   library: a `Sexp` handle is built in Lean, sent as a live object to
//!   `EggRun.run`, saturated, and the extracted result walked back — real Rust
//!   objects in and out, never a serialized string.
//! - [`egglog_demo`] drives [`egglog`](https://github.com/egraphs-good/egglog)
//!   **fully programmatically** (its datatype, rewrites and input are built as
//!   real AST values, zero program text), and walks its extracted `TermDag` back
//!   into a `Sexp`.
//!
//! Both are reached from Lean through the embedded `egglog!(…)` s-expression
//! syntax (an elaboration macro, the `references/cleango` pattern) — so the
//! expression is parsed by Lean and elaborated into FFI constructor calls
//! building a live Rust object, with no string parsing on either side. The
//! runnable project is `tests/integration/egg/`.
//!
//! # Where to go next
//!
//! - **Prose manual** (Verso): the narrative tutorial under `docs/`, built to
//!   HTML and published to GitHub Pages alongside this rustdoc.
//! - **Example projects**: `tests/integration/` — `handle/` (opaque handles),
//!   `egg/` (egg + egglog + embedded syntax), and the kernel test
//!   (`rust/tests/kernel.rs`).
//! - **Module reference**: start at [`object`], [`handle`], [`kernel`],
//!   [`bindgen`].
#![allow(dead_code)] // API surface is built out ahead of the demos that exercise it

// Refer to ourselves as `::lean_rs` so `#[derive(LeanType)]` output (which uses absolute
// `::lean_rs::…` paths, for downstream crates) also resolves when we derive in-crate.
extern crate self as lean_rs;

pub mod object;
mod scalar;
mod raw;

pub mod kernel;
pub mod handle;
pub mod marshal;
pub mod bindgen;
pub mod egg_demo;
pub mod egrind;
pub mod egglog_demo;

/// The raw Lean object pointer, re-exported so `#[derive(LeanType)]`-generated FFI
/// signatures (and downstream code) can name it without the private `raw` module.
pub use raw::Obj;
/// `#[derive(LeanType)]` — expose a Rust struct to Lean as an opaque handle.
pub use lean_derive::LeanType;
/// `#[derive(FromLean)]` — a typed, checked reader for a Rust mirror of a Lean
/// inductive (see [`object::typed`]).
pub use lean_derive::FromLean;
/// `#[lean_export]` — expose an `impl` block's methods to Lean (`#[lean_io]` marks
/// effectful ones).
pub use lean_derive::lean_export;
/// Re-export so `#[derive(LeanType)]`/`#[lean_export]`-generated `inventory::submit!`
/// registrations resolve via `::lean_rs::inventory` without downstream crates depending
/// on `inventory` directly.
pub use inventory;

#[cfg(test)]
mod tests;

use object::reflect::Schema;
use object::LeanString;

/// Reflectively round-trip a Lean value: read `val` (a value of the Lean type
/// named `root`) using the descriptor `repr`, then rebuild it. This is the robust
/// check — `val` is constructed by *Lean*, so the reflective interpreter reads it
/// at offsets dictated by the macro-derived descriptor against Lean's actual
/// representation. A misclassified field (e.g. an enum read as an object) or a
/// wrong offset dereferences garbage and segfaults rather than silently agreeing.
#[no_mangle]
pub extern "C" fn lean_rs_reflect_roundtrip(repr: LeanString, root: LeanString, val: Obj) -> Obj {
    let schema = Schema::from_json(repr.as_str().expect("repr is UTF-8"))
        .expect("repr is a valid descriptor");
    let root = root.as_str().expect("root is UTF-8").to_owned();
    let value = schema.read(&root, val); // reads the Lean-built object reflectively
    schema.build(&root, &value) // rebuilds; returned to Lean to compare
}
