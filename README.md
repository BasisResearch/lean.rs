# lean.rs

A bridge between [**Lean 4**](https://lean-lang.org) and **Rust**, in both
directions.

* **Rust → Lean.** Call Rust from Lean with automatic marshalling of `String`,
  `Nat`, `Int`, `List`, and arbitrary inductives. Hold a live Rust value inside
  Lean as an opaque handle and call its methods — boxing, refcounting, and name
  mangling are generated for you by two macros, `#[derive(LeanType)]` and
  `#[lean_export]`. The same bindings work whether Lean links the static library
  or loads it dynamically.
* **Lean ← Rust.** Embed the Lean elaborator and kernel as a linear `Kernel`
  resource: import modules, elaborate source, `#eval` constants to live objects,
  and add kernel declarations — all driven from Rust.
* **Swappable kernel.** Check declarations with
  [nanoda](https://github.com/ammkrn/nanoda_lib) — a pure-Rust Lean 4 kernel —
  instead of Lean's built-in C++ one, in-process: no export files on disk, no
  external comparator run. `k.set_kernel_backend(KernelBackend::Nanoda)` skips
  the Lean kernel on the add/elaborate path and has nanoda certify the new
  declarations (rolling back if it rejects them);
  `k.nanoda_certify(&["Nat.add_comm"])` re-checks anything already in the
  environment, dependency closure included.

📖 **Documentation:** the [Verso manual](https://basisresearch.github.io/lean.rs/)
(narrative tutorial) and the
[Rust API reference](https://basisresearch.github.io/lean.rs/api/lean_rs/index.html)
(rustdoc) are built and published on every push.

## Quick start

The simplest call needs no runtime support, because scalars cross the boundary
unboxed:

```lean
@[extern "lean_rs_add"]
opaque add (a b : UInt64) : UInt64

#eval add 19 23   -- 42, computed in Rust
```

```rust
#[no_mangle]
pub extern "C" fn lean_rs_add(a: u64, b: u64) -> u64 { a + b }
```

Exposing a whole Rust type is two annotations — the macros emit the opaque
handle, the accessors, and the ABI-correct `@[extern]` wrappers:

```rust
#[derive(lean_rs::LeanType)]
pub struct Stack { items: Vec<i64> }

#[lean_rs::lean_export]
impl Stack {
    pub fn empty() -> Stack { Stack { items: vec![] } }
    pub fn push(&self, x: i64) -> Stack { /* returns a fresh handle */ }
    pub fn sum(&self) -> i64 { self.items.iter().sum() }
}
```

## Installation

You need a [Lean toolchain](https://github.com/leanprover/elan) (version pinned in
`lean-toolchain`) and a [Rust toolchain](https://rustup.rs) whose ABI agrees with
Lean's. On macOS the bignum bridge needs GMP headers (`brew install gmp`); on
Linux they are usually already present (`apt install libgmp-dev`).

```bash
elan toolchain install $(cat lean-toolchain)
```

## Build & run

Lake drives `cargo` for you:

```bash
lake exe lean_rs     # builds liblean_rs, the C shim, links + runs the smoke test
```

Work with the Rust crate directly:

```bash
cd rust
cargo build --release            # produce liblean_rs.a / .dylib
cargo test                       # unit + kernel-embedding tests (live Lean runtime)
cargo doc --no-deps --open       # the API reference
cargo tarpaulin --engine llvm --lib   # line coverage (macOS needs --engine llvm)
```

## Examples

Runnable consumer projects live under `tests/integration/`:

* [`tests/integration/handle/`](tests/integration/handle) — a live Rust value held
  by Lean as an opaque handle and inspected through generated bindings.
* [`tests/integration/egg/`](tests/integration/egg) — the **egg** and **egglog**
  case study: an s-expression is written in Lean with embedded `egglog!(…)`
  syntax, elaborated into a live Rust object, sent to the real
  [egg](https://docs.rs/egg) and [egglog](https://github.com/egraphs-good/egglog)
  libraries, and the result walked back structurally — no string parsing on
  either side. See [`rust/src/egg_demo.rs`](rust/src/egg_demo.rs) and
  [`rust/src/egglog_demo.rs`](rust/src/egglog_demo.rs).

The kernel embedding is exercised by [`rust/tests/kernel.rs`](rust/tests/kernel.rs).

## Layout

```
lean-toolchain      pinned Lean version (Lake + cargo must agree on the ABI)
lakefile.lean       builds the Rust staticlib via cargo, the C shim, and lean_rs
Main.lean           the smoke-test executable (reflective FFI round-trips)
LeanRs/           the Lean support library (#derive_repr macros + FFI bindings)
rust/               the `lean_rs` crate — the Rust side of the bridge
  src/object/       marshalling: type-tagged, refcount-owning Lean handles
  src/handle.rs     opaque handles (LeanHandle); LeanType / lean_export
  src/kernel.rs     the embedded Lean elaborator + kernel
  src/bindgen.rs    generates the importable .olean of Lean bindings
  src/egg_demo.rs   egg case study;  src/egglog_demo.rs  egglog case study
  lean_derive/      the #[derive(LeanType)] / #[lean_export] proc-macros
native/leanrs.c   generic C shim re-exporting lean.h as real symbols
docs/               the Verso manual (its own Lake project — see docs/README.md)
tests/integration/  runnable consumer projects
```

## How it works

The Lean side is never hand-written: `bindgen` elaborates ephemeral,
schema-derived Lean source straight to a binary `.olean` through the embedded
kernel, so the bindings cannot drift from the Rust types. A compile-time
`inventory` registry discovers every exposed type automatically. The reflective
interpreter (`rust/src/object/reflect.rs`) reads any Lean inductive at the offsets
Lean actually uses, anchored by a round-trip test that segfaults on a wrong
descriptor rather than silently agreeing. For the full story, read the
[manual](https://basisresearch.github.io/lean.rs/).
