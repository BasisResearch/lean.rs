//! A bridge between [Lean 4](https://lean-lang.org) and Rust, in both directions.
//!
//! * **Rust to Lean.** Call Rust from Lean with automatic marshalling of `String`,
//!   `Nat`, `Int`, `List`, and arbitrary inductives. Hold a live Rust value inside
//!   Lean as an opaque handle and call its methods. Two macros, `#[derive(LeanType)]`
//!   and `#[lean_export]`, generate the boxing, refcounting, and name mangling, and
//!   the same bindings work whether Lean links the static library or loads it at
//!   runtime.
//! * **Lean to Rust.** Embed the Lean elaborator and kernel as a linear `Kernel`
//!   resource and drive it from Rust. Import modules, elaborate source, `#eval`
//!   constants to live objects, and add kernel declarations, all from Rust code.
//! * **Swappable kernel.** Swap [nanoda](https://github.com/ammkrn/nanoda_lib), a
//!   pure-Rust Lean 4 kernel, in for Lean's built-in C++ one. Declarations marshal
//!   straight from live Lean heap objects into nanoda's structures, with no export
//!   file and no external checker process. We re-checked every declaration in
//!   Mathlib this way, 735,861 of them, in half an hour.
//!
//! # Quick start
//!
//! Scalars cross the boundary unboxed, so the simplest call needs no runtime
//! support. Declare an `@[extern]` on the Lean side and write the matching
//! `#[no_mangle]` function on the Rust side.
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
//! Non-scalar values must be marshalled through the runtime. Exposing a whole Rust
//! type takes two
//! annotations. The macros emit the opaque handle, the field accessors, and the
//! ABI-correct `@[extern]` wrappers, so a Lean program can hold the value and call
//! its methods.
//!
//! ```ignore
//! #[derive(lean_rs::LeanType)]
//! pub struct Stack { items: Vec<i64> }
//!
//! #[lean_rs::lean_export]
//! impl Stack {
//!     pub fn empty() -> Stack { Stack { items: vec![] } }
//!     pub fn push(&self, x: i64) -> Stack { /* returns a fresh handle */ }
//!     pub fn sum(&self) -> i64 { self.items.iter().sum() }
//! }
//! ```
//!
//! # Driving Lean from Rust
//!
//! The reverse direction embeds Lean itself. `Kernel` wraps a Lean `Environment` as
//! a linear resource and drives the runtime through the `lean_*` entry points.
//!
//! ```ignore
//! let mut k = lean_rs::kernel::Kernel::new();   // LEAN_PATH auto-discovered
//! k.import(&["Init", "LeanRs"])?;               // import modules by name
//! k.elaborate_with("def x : Nat := 7").run()?;  // drive the elaborator
//! let n: u64 = k.eval("x")?;                     // typed eval, marshalled back to Rust
//! k.add_axiom("myAxiom", "Nat")?;               // add a kernel declaration
//! ```
//!
//! # Swapping the kernel
//!
//! A Lean kernel is the component that decides whether a proof is valid, so a
//! second, independent kernel checks the first.
//! `set_kernel_backend(KernelBackend::Nanoda)` turns Lean's built-in kernel off on
//! the gate its own calls go through (`debug.skipKernelTC`) and hands each
//! declaration to nanoda instead. Nothing is serialised. The marshaller walks live
//! `ConstantInfo`, `Expr`, `Level`, and `Name` objects off the Lean heap and interns
//! them into nanoda's own structures.
//!
//! The same check is available from a `.lean` file. `@[nanoda]` certifies one
//! declaration and `#certify_module` certifies a whole file; pair either with
//! `set_option debug.skipKernelTC true` to make nanoda the sole checker.
//! `nanoda_certify_all(threads)` checks an entire imported library in parallel, and
//! the `nanoda_check <Module>` binary is how we re-checked all of Mathlib.
//!
//! # Where to go next
//!
//! [`GETTING_STARTED.md`](https://github.com/BasisResearch/lean.rs/blob/main/GETTING_STARTED.md)
//! walks a fresh clone through every step above, and
//! [`examples/`](https://github.com/BasisResearch/lean.rs/tree/main/examples) has a
//! self-contained walkthrough for each one, from the scalar call to the whole-Mathlib
//! nanoda run. The [Verso manual](https://basisresearch.github.io/lean.rs/) is the
//! long-form narrative tutorial and the
//! [API reference](https://basisresearch.github.io/lean.rs/api/lean_rs/index.html) is
//! this rustdoc.
#![allow(dead_code)] // API surface is built out ahead of the demos that exercise it

// Refer to ourselves as `::lean_rs` so `#[derive(LeanType)]` output (which uses absolute
// `::lean_rs::…` paths, for downstream crates) also resolves when we derive in-crate.
extern crate self as lean_rs;

pub mod object;
mod scalar;
mod raw;

pub mod kernel;
mod nanoda;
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
