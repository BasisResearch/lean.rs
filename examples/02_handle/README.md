# 02 — A live Rust value, held by Lean

A scalar crosses the boundary as itself. A whole Rust value cannot, so lean.rs hands it
to Lean as an opaque handle, a `lean_object` of a per-type class whose finalizer drops
the Rust `Box` when Lean's refcount hits zero. Lean holds the value and calls its
methods. It never sees inside.

You never write the boxing by hand. Annotate a plain Rust type and `impl`, and two
macros emit the handle, the field accessors, the constructor, and the ABI-correct
`@[extern]` wrappers.

```rust
#[derive(lean_rs::LeanType)]          // opaque handle + accessors + constructor
pub struct Point { x: i64, y: i64 }

#[lean_rs::lean_export]               // expose the methods to Lean
impl Point {
    pub fn origin() -> Point { Point { x: 0, y: 0 } }
    pub fn norm_sq(&self) -> i64 { self.x * self.x + self.y * self.y }
}
```

The matching Lean side is never hand-written either. `bindgen` reads the
`#[derive(LeanType)]` schema and elaborates a schema-derived `.lean` straight to a
binary `.olean` through the embedded kernel, so the binding cannot drift from the Rust
type. A compile-time registry discovers every exposed type, so generation needs no
list to maintain. The result is an ordinary `import`:

```lean
import Point
#eval (Point.origin ()).norm_sq   -- 0, the method ran in Rust
```

The same bindings work whether Lean links the Rust staticlib or loads the `.dylib` at
runtime with `--load-dynlib`.

## Run

The [`handle/`](../../tests/integration/handle) project imports Rust-generated `.olean`s
and calls the methods as `@[extern]`s into the linked staticlib. `run.sh` generates the
bindings first, then builds and runs it.

```sh
tests/integration/run.sh
# === handle
# --- handle: PASS
```

## Where the rest is covered

- **Reflective marshalling** of arbitrary inductives (no per-type Rust code) is
  [03_reflect](../03_reflect).
- **`IO`-effectful methods** (`#[lean_io]`) and **error returns** (`Result` mapping to a
  catchable Lean error) are in the crate's API reference and the kernel test.
