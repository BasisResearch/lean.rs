# 04 — Driving Lean from Rust

The examples so far call across a boundary. This one crosses it whole: Rust embeds the
Lean elaborator and kernel and drives them. `Kernel` wraps a Lean `Environment` as a
linear resource, brings the runtime up, and exposes the operations you would run at a
Lean prompt.

```rust
let mut k = lean_rs::kernel::Kernel::new();      // LEAN_PATH auto-discovered
k.import(&["Init", "LeanRs"])?;                  // import modules by name
k.elaborate_with("def x : Nat := 7").run()?;     // drive the elaborator on real source
assert!(k.contains("x"));                         // introspect the resulting environment
let n: u64 = k.eval("x")?;                        // eval a compiled constant, marshalled to Rust
k.add_axiom("myAxiom", "Nat")?;                   // add a declaration through the kernel
```

`eval` returns the live Lean value. The marshalling layer from
[03_reflect](../03_reflect) turns it into a Rust type, so `k.eval::<u64>("x")` gives you
a `u64` and `k.eval::<Foo>("fooVal")` gives you a `#[derive(FromLean)]` mirror of a Lean
inductive you elaborated seconds earlier.

`elaborate_with` returns a builder that takes semantic Rust types, the module name, the
trust level, the message kinds to promote to errors, an optional `.olean` output path,
rather than opaque pointers. Everything runs against a real Lean runtime, one that owns
the main heap, so the kernel test drives it on the process's main thread.

## Run

```sh
cd rust
cargo test --test kernel
```

The test elaborates an inductive and a value, evaluates them back into Rust, reads a
recursive value reflectively, adds an axiom through the kernel, and checks the error
paths (absent constant, ill-typed source, failed import). Every step prints an `ok:`
line.
