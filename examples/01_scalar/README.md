# 01 — A scalar call, Rust from Lean

The smallest thing lean.rs can do is let Lean call a Rust function. Declare an
`@[extern]` on the Lean side, name the symbol, and write a matching `#[no_mangle]`
function on the Rust side.

```lean
@[extern "lean_rs_add"]
opaque add (a b : UInt64) : UInt64

#eval add 19 23   -- 42, computed in Rust
```

```rust
#[no_mangle]
pub extern "C" fn lean_rs_add(a: u64, b: u64) -> u64 { a + b }
```

`UInt64`, `Bool`, `Float`, and the other base types cross the boundary unboxed, so this
call needs no runtime support and no marshalling. The Lean value *is* the Rust value.
That is the whole trick for scalars. The example is three lines a side.

Everything that is not a scalar needs work. The rest of the examples cover that work:
[02_handle](../02_handle) hands Lean a whole Rust value, and
[03_reflect](../03_reflect) reads a whole Lean value in Rust.

## Run

The scalar path is exercised by the integration projects, which link Rust into a Lean
executable and call across the boundary.

```sh
tests/integration/run.sh
# … integration: ALL PROJECTS PASSED
```
