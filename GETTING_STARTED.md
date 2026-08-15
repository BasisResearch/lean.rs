# Getting started with lean.rs

lean.rs is a bridge between Lean 4 and Rust that runs in both directions. Lean can
call Rust and hold live Rust values; Rust can embed the Lean elaborator and kernel
and drive them. This page walks you from a fresh clone to a working call in each direction. It
finishes by swapping Lean's kernel for a pure-Rust one to re-check all of Mathlib with
it.

The [`examples/`](examples) tree has a self-contained walkthrough for every step
below. Here we string them into one narrative.

## Prerequisites

You need a [Lean toolchain](https://github.com/leanprover/elan) and a
[Rust toolchain](https://rustup.rs) whose ABI agrees with Lean's. The version is
pinned in `lean-toolchain`, and Lake and cargo must both build against it. The bignum
bridge in the C shim needs GMP headers: `brew install gmp` on macOS,
`apt install libgmp-dev` on Linux.

```bash
elan toolchain install $(cat lean-toolchain)
```

## Build it once

Lake drives cargo for you, so a single command builds the Rust staticlib, the C shim,
links the `lean_rs` executable, and runs a smoke test.

```bash
lake exe lean_rs
```

The smoke test is `Main.lean`. It constructs a few Lean values, derives their layout
descriptors, and round-trips them through Rust. A wrong descriptor segfaults rather
than agreeing, so a clean run is evidence the marshalling reads Lean's memory
correctly.

## Your first call: Rust from Lean

The simplest direction is a plain function call. Declare an `@[extern]` on the Lean
side and write the matching `#[no_mangle]` function on the Rust side.

```lean
@[extern "lean_rs_add"]
opaque add (a b : UInt64) : UInt64

#eval add 19 23   -- 42, computed in Rust
```

```rust
#[no_mangle]
pub extern "C" fn lean_rs_add(a: u64, b: u64) -> u64 { a + b }
```

Scalars cross the boundary unboxed, so this call needs no runtime support at all. The
values that are not scalars are the real work. The next two steps handle them in each
direction.

## Handing Lean a live Rust value

To let Lean hold a Rust value, box it as an opaque handle. You never write the boxing
by hand. Annotate a plain Rust type and `impl`, and two macros generate the handle,
the field accessors, and the ABI-correct `@[extern]` wrappers.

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

Lean holds the `Stack` opaquely and calls its methods through the generated bindings.
The matching Lean side is never hand-written: `bindgen` elaborates a schema-derived
`.lean` straight to a binary `.olean` through the embedded kernel, so the binding can
never drift from the Rust type. [`examples/02_handle`](examples/02_handle) builds and
runs this end to end.

## Reading arbitrary Lean values in Rust

The reverse marshalling reads a Lean value in Rust field by field. A Lean-derived
layout descriptor tells the reflective reader the offsets Lean actually uses, so it
works on any inductive, including ones the library has never seen.
[`examples/03_reflect`](examples/03_reflect) defines its own types, derives their
descriptors, and round-trips them. That round-trip is the test: a misclassified field
dereferences garbage and segfaults instead of quietly passing.

## Driving Lean from Rust

The other whole direction embeds Lean itself. `Kernel` wraps a Lean `Environment` as a
linear resource and drives the runtime through the `lean_*` entry points, so Rust can
import modules, elaborate source, evaluate constants to live objects, and add kernel
declarations.

```rust
let mut k = lean_rs::kernel::Kernel::new();   // LEAN_PATH auto-discovered
k.import(&["Init", "LeanRs"])?;               // import modules by name
k.elaborate_with("def x : Nat := 7").run()?;  // drive the elaborator
let n: u64 = k.eval("x")?;                     // typed eval, marshalled back to Rust
k.add_axiom("myAxiom", "Nat")?;               // add a kernel declaration
```

[`examples/04_kernel`](examples/04_kernel) exercises all of this against a live Lean
runtime.

## Swapping the kernel for nanoda

A Lean kernel is the component that decides whether a proof is valid, so a second,
independent kernel checks the first. lean.rs can swap in
[nanoda](https://github.com/ammkrn/nanoda_lib), a pure-Rust Lean 4 kernel, on the same
gate Lean's own kernel calls go through.

```rust
k.set_kernel_backend(KernelBackend::Nanoda);
k.elaborate_with("theorem t : 1 + 1 = 2 := rfl").run()?;  // checked by nanoda, not Lean
```

Nothing is serialised. The marshaller walks live `ConstantInfo`, `Expr`, `Level`, and
`Name` objects off the Lean heap and interns them into nanoda's own structures. From a
`.lean` file the same check is a `@[nanoda]` attribute on one declaration or a
`#certify_module` command on a whole file; pair either with
`set_option debug.skipKernelTC true` to make nanoda the sole checker.

The `nanoda_check` binary scales this to a whole library. We pointed it at Mathlib and
it re-certified 735,861 declarations in half an hour.
[`examples/05_nanoda`](examples/05_nanoda) shows the attribute, the command, and the
whole-library run.

## Where to go next

- [`examples/`](examples) walks each step above with runnable code.
- The [Verso manual](https://basisresearch.github.io/lean.rs/) is the long-form
  narrative tutorial, and the
  [API reference](https://basisresearch.github.io/lean.rs/api/lean_rs/index.html) is
  the rustdoc.
- [`examples/06_egg`](examples/06_egg) is the case study that puts both directions
  together: an s-expression written in Lean with embedded syntax, sent to the real
  `egg` and `egglog` libraries as a live Rust object, and walked back with no string
  parsing on either side.
