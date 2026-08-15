# 03 — Reading a Lean value in Rust

The previous example handed Lean a Rust value. This one goes the other way, reading a
Lean value in Rust field by field, at the offsets Lean actually uses. It works on any
inductive, including types the library has never seen, because Lean derives a layout
descriptor and Rust reads against it.

A Lean heap value is a `lean_object` with a constructor tag and a mix of boxed and
unboxed fields. The `#derive_repr_def` macro records that layout as a descriptor; the
reflective reader in Rust walks it.

```lean
import LeanRs
open LeanRs

structure Cell where
  row : UInt32
  dir : Dir        -- an enum field, stored as an unboxed uint8
  flag : Bool
  deriving Repr

#derive_repr_def Cell
```

The round-trip is the test. Lean constructs the value and derives the descriptor; Rust
reads it reflectively and rebuilds it. A descriptor that misclassifies a field, say an
enum read as an object pointer, dereferences garbage and segfaults. It does not quietly
agree. So a clean round-trip is evidence the marshalling reads Lean's memory correctly.

## Run

`Main.lean` runs the round-trips over several shapes as the build's smoke test.

```sh
lake exe lean_rs
```

The [`custom_type/`](../../tests/integration/custom_type) project is the downstream
version: it defines its own `Shape`, `Sprite`, and `Color`, derives their descriptors,
and round-trips them through `LeanRs.reflectRoundtrip`.

```sh
tests/integration/run.sh
# === custom_type
# --- custom_type: PASS
```
