# 05 — Swapping the kernel for nanoda

A Lean kernel is the component that decides whether a proof is valid, so a second,
independent kernel checks the first. lean.rs can swap in
[nanoda](https://github.com/ammkrn/nanoda_lib), a pure-Rust Lean 4 kernel, in place of
Lean's built-in C++ one. Nothing is serialised on the way. The marshaller walks live
`ConstantInfo`, `Expr`, `Level`, and `Name` objects straight off the Lean heap and
interns them into nanoda's own structures.

The swap rides the same gate Lean's own kernel calls go through. Lean's `addDecl`
consults `debug.skipKernelTC`; setting the backend turns the built-in kernel off there
and hands each declaration to nanoda instead.

```rust
k.set_kernel_backend(KernelBackend::Nanoda);
k.elaborate_with("theorem t : 1 + 1 = 2 := rfl").run()?;  // checked by nanoda, not Lean
k.nanoda_certify(&["Nat.add_comm"])?;                     // re-check something already there
```

## From a `.lean` file

The same check is available in source. `@[nanoda]` certifies one declaration as it is
added; `#certify_module` certifies the whole file. Pair either with
`set_option debug.skipKernelTC true` to make nanoda the sole checker, so the built-in
kernel does no checking and nanoda stands in for it.

```lean
import LeanRs
set_option debug.skipKernelTC true   -- Lean's kernel checks nothing

@[nanoda] def double (n : Nat) : Nat := n + n
inductive Rose where | node : List Rose → Rose

#certify_module   -- info: nanoda certified 86 declarations
```

```sh
lake build NanodaTests
# tests/NanodaTest/Basic.lean … nanoda certified 86 declarations
```

## A whole library

`nanoda_certify_all(threads)` checks an entire imported environment in parallel, and the
`nanoda_check` binary is the command-line front for it. Point it at a compiled library
on `LEAN_PATH` and it re-certifies every constant.

```sh
cd rust
cargo build --release --bin nanoda_check
./target/release/nanoda_check Init 8
# OK: nanoda checked 60524 declarations (60598 constants enumerated) in 11.2s
```

Init is 60k declarations. Mathlib is more than ten times that. We built the search path
across Mathlib and its dependencies and ran the same binary over all of it.

```sh
LEAN_PATH="<Mathlib>/.lake/build/lib/lean:<deps>:<toolchain>/lib/lean" \
  ./target/release/nanoda_check Mathlib 8
# OK: nanoda checked 735861 declarations (736618 constants enumerated) in 1884.1s
```

735,861 declarations of Mathlib, re-checked by an independent pure-Rust kernel in half
an hour, with no export file and no external checker process. The gap to the enumerated
count is the `unsafe` declarations and `partial` definitions, which the built-in kernel
does not check for logical soundness either.
