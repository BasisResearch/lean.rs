# lean.rs

[![CI](https://github.com/BasisResearch/lean.rs/actions/workflows/ci.yml/badge.svg)](https://github.com/BasisResearch/lean.rs/actions/workflows/ci.yml)
[![Docs](https://img.shields.io/badge/docs-manual%20%2B%20API-blue)](https://basisresearch.github.io/lean.rs/)

<!-- This section is generated from rust/src/lib.rs; edit that, not here. See "Editing this README" below. -->
{{readme}}

## Installation

You need a [Lean toolchain](https://github.com/leanprover/elan), pinned in
`lean-toolchain`, and a [Rust toolchain](https://rustup.rs) whose ABI agrees with
Lean's. On macOS the bignum bridge wants GMP headers (`brew install gmp`); on Linux
they are usually already present (`apt install libgmp-dev`).

```bash
elan toolchain install $(cat lean-toolchain)
```

## Build and run

Lake drives `cargo` for you.

```bash
lake exe lean_rs     # builds liblean_rs, the C shim, links and runs the smoke test
```

Or work with the Rust crate on its own.

```bash
cd rust
cargo build --release     # produce liblean_rs.a / .dylib
cargo test                # unit + kernel-embedding tests (live Lean runtime)
cargo doc --no-deps --open
```

## Checking a library with nanoda

`nanoda_check` imports a compiled library off `LEAN_PATH` and re-certifies every
constant with the pure-Rust kernel. This is how we ran it over all of Mathlib.

```bash
cd rust
cargo build --release --bin nanoda_check
LEAN_PATH="<Mathlib>/.lake/build/lib/lean:<deps>:<toolchain>/lib/lean" \
  ./target/release/nanoda_check Mathlib 8
# OK: nanoda checked 735861 declarations (736618 constants enumerated) in 1884.1s
```

## Layout

```
lean-toolchain      pinned Lean version (Lake and cargo must agree on the ABI)
lakefile.lean       builds the Rust staticlib via cargo, the C shim, and lean_rs
Main.lean           the smoke-test executable (reflective FFI round-trips)
LeanRs/             the Lean support library (macros, FFI bindings, @[nanoda])
rust/               the `lean_rs` crate, the Rust side of the bridge
  src/object/       marshalling: type-tagged, refcount-owning Lean handles
  src/kernel.rs     the embedded Lean elaborator and kernel
  src/nanoda.rs     the nanoda kernel swap (heap-to-heap marshalling)
  src/bin/nanoda_check.rs   the whole-library checker
  lean_derive/      the #[derive(LeanType)] / #[lean_export] proc-macros
native/leanrs.c     generic C shim re-exporting lean.h as real symbols
docs/               the Verso manual (its own Lake project)
tests/integration/  runnable consumer projects
```

## Editing this README

The overview above is generated from the crate's doc comment, so the crate front
page on docs.rs and this README never drift. Edit `rust/src/lib.rs` (the `//!`
block) for the overview or `rust/README.tpl` for everything else, then regenerate:

```bash
cargo readme --project-root rust --template README.tpl --output README.md
```

CI runs the same command and fails if `README.md` is out of date.
