# Integration tests — `lean_rs` as a consumed library

Each subdirectory is a **standalone Lean Lake project** that `require`s the parent
`lean_rs` package as a path dependency (`path = "../../.."`), `import LeanRs`, and
exercises the Rust FFI exactly as a downstream user would. Lake builds the `LeanRs`
lib plus the Rust staticlib / C shim (the package's `extern_lib`s) and links them into
each executable.

Every project's `main` is self-asserting: a failed check `throw`s, so a nonzero exit
means failure. The runner only checks exit codes.

## Projects

- **`custom_type/`** — the reflective-marshalling case: the project defines its **own**
  inductives (`Shape`, `Sprite`, `Color`) — types the library has never seen — derives
  their layout descriptors with `#derive_repr_def`, and round-trips values through the
  generic `LeanRs.reflectRoundtrip`. Rust reads each live object at the descriptor's
  offsets and rebuilds it; a misclassified field would segfault rather than silently
  agree, so a passing round-trip is real evidence the reflective marshalling is correct.
- **`handle/`** — the static binding path: imports Rust-generated `.olean`s (`Point`,
  `Rect`, …) that expose Rust values to Lean as **opaque handles**. The bindings are
  emitted from `#[derive(LeanType)]` schemas with no `.lean` source (see
  `rust/examples/gen_bindings.rs`, run first by `run.sh`); the methods/accessors are
  `@[extern]` calls into the linked Rust staticlib.

## Running

```sh
tests/integration/run.sh
```

Builds and runs every project; prints `integration: ALL PROJECTS PASSED` and exits 0 on
success. To run one by hand:

```sh
cd tests/integration/custom_type && lake exe custom_type
```

Adding a project: create a directory with a `lakefile.toml` (requiring `lean_rs` by
path), a matching `lean-toolchain`, and a self-asserting `Main.lean`; then add its name
to the `projects` array in `run.sh`.
