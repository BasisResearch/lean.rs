# PyO3-parity plan for the lean.rs bindings

lean.rs already matches PyO3's core gesture: two annotations (`#[derive(LeanType)]` +
`#[lean_export]`) expose a Rust type to Lean with refcounting, finalizers, and typed
`.olean` bindings generated for you — with no GIL-token tax and a bidirectional embedding
story PyO3 can't match. What it lacks is PyO3's *forgiveness*: rich automatic conversions
(`Vec`, `Option`, tuples, user derives), `Result`-to-exception mapping, panics caught at
the boundary, and seams that fail with an error instead of an abort or a segfault.

This plan closes that gap. Milestones are ordered by engineering dependency, not gap
severity: the trait refactor (M1) comes first because the error (M2) and collection (M3)
work both hang off it.

## M1 — Conversion trait core (the architectural move) ✅ landed

> **As landed:** the single `LeanMarshal` sketched below became a *pair* —
> `marshal::FromLean` (parameters) / `marshal::IntoLean` (returns), the direct
> `FromPyObject`/`IntoPyObject` analogue — because neither direction of a handle can
> honour both: a `&T` parameter has no sound `&T → Obj` conversion, and an owned `T`
> return has no sound `Obj → T` (no moving out of a shared external object), and
> coherence has no negative reasoning to paper over it with blanket impls. Everything
> else landed as planned: associated-type `Ffi` in the extern signatures, `LEAN_NAME`/
> `IMPORTS` read at generator runtime (`is_builtin_lean` deleted), compound types
> parenthesised, rustc trait-bound errors as the failure UX.

Today `#[lean_export]` classifies parameters with a closed syntactic match — scalar,
`String`, `&Handle`, or compile error (`rust/lean_derive/src/lib.rs:334-367`), and
`lean_type_of` is a hardcoded table (`lib.rs:83-99`). PyO3's extensibility comes from
`FromPyObject`/`IntoPyObject`; the equivalent here:

```rust
pub trait LeanMarshal: Sized {
    type Ffi;                      // u64 for scalars, Obj for boxed — the extern "C" repr
    const LEAN_NAME: &'static str; // "Int64", "Array Int64", …
    const IMPORTS: &'static [&'static str];
    fn from_ffi(v: Self::Ffi) -> Self;
    fn into_ffi(self) -> Self::Ffi;
}
```

The macro stops deciding what is marshallable and instead emits code that *uses* the
trait; rustc's trait-bound errors replace the macro's `compile_err` (the same failure UX
as PyO3). Two tricks make this work without the macro parsing types:

- Generated extern signatures use the associated type:
  `fn f(x: <i64 as LeanMarshal>::Ffi)` — associated types are legal in `extern "C"`
  signatures, so unboxed scalars keep their ABI.
- The schema (`bindgen::Param.lean_type`) reads `<T as LeanMarshal>::LEAN_NAME` at
  generator runtime instead of a macro-time string, so `.olean` generation stays
  drift-free. `is_builtin_lean` (`rust/src/bindgen.rs:16-23`) is replaced by the trait's
  `IMPORTS`, and `to_lean_source` learns to parenthesise compound types
  (`(xs : Array Int64)`).

Scope: a mechanical refactor — implement the trait for the existing scalar/String/handle
set, port both ABIs' wrappers, no new capabilities.

**Acceptance:** the `tests/integration/handle` and `tests/integration/egg` consumers
build and run unchanged.

## M2 — Errors that don't abort (the biggest user-facing gap) ✅ landed

> **As landed:** all three items, plus pure `Result` panics also map to
> `Except.error` (only pure *non-`Result`* returns take the clean-abort path).
> Acceptance covered in `tests/integration/handle/Main.lean` (panic caught via
> `try…catch`; `Err` → `Except.error`/`IO.Error.userError` with the display string
> intact) and exercised on the dynamic/interpreter path too.

PyO3 maps `PyResult` to exceptions and catches panics into `PanicException`; lean.rs
currently rejects `Result` returns entirely and a panic across `extern "C"` kills the
process (or corrupts the heap mid-`dec`).

1. **`Result<T, E: Display>` returns.** For `#[lean_io]` methods → Lean `IO T`, with
   `Err` becoming `IO.Error.userError` (new `io_err_string` helper in
   `rust/src/handle.rs` beside the existing `io_ok_obj`/`io_ok_unit`). For pure methods
   → `Except String T`, built with `lean_alloc_ctor(0|1, 1, 0)`; bindgen emits the
   `Except String T` return type.
2. **`catch_unwind` in every generated extern** (both the compiled-ABI fn and the
   `___boxed` wrapper). In an `IO` context a panic surfaces as a catchable `IO.Error`
   carrying the panic message — the direct analogue of `PanicException`. For pure
   non-`Except` returns, the honest option is a clean abort with the formatted panic
   message rather than unwinding into Lean's frames (which is UB today); document that
   panicky pure fns should return `Result`.
3. Drop the `unwrap_or(&0)` defensive pattern from the examples
   (`rust/src/handle.rs:232`) — examples should model the new idiom.

**Acceptance:** a Lean test catches a Rust panic via `try … catch`, and an `Err`
roundtrips as `Except.error` with the display string intact.

## M3 — Marshalling breadth ✅ landed

> **As landed:** `Option`/`Vec`/`&str`/tuples (arity 2–4, right-nested `Prod`) are plain
> trait impls in `marshal.rs`; compound Lean names come from `lean_name()`/`imports()`
> *functions* (const `&'static str` can't concatenate in generic impls on stable).
> `#[derive(FromLean)]` lives on the reflect side (`object::typed`): it generates a
> checked reader that verifies the `#derive_repr_def` descriptor against the mirror's
> compiled-in expectation before touching memory (mismatch = `Err`, not a garbage read),
> plus a `marshal::FromLean` impl (enum inductives cross unboxed as `uintN`). The `Display → ToString`
> stretch landed with M6: a `to_string(&self) -> String` member (the conventional
> export of a `Display` impl) becomes a `ToString` instance in the generated `.olean`.

All trait impls on the M1 core, no macro changes:

1. `Option<T>` ↔ `Option T` (ctor tags 0/1, boxed payload).
2. `Vec<T>` ↔ `Array T` in both directions, using the existing `lrs_array_*` helpers —
   kills the biggest manual-refcounting chore.
3. `&str` parameters (borrow the Lean string bytes, no copy).
4. Tuples up to a fixed arity ↔ `Prod`.
5. A typed derive for inductives: `#[derive(FromLean)]` on a Rust enum generates a
   checked reader against the `#derive_repr_def` descriptor, replacing the
   dynamically-typed `LeanValue` from `rust/src/object/reflect.rs` for the common case.
   This is the parity move against PyO3's `#[derive(FromPyObject)]`.
6. Stretch: when the Rust type implements `Display`, emit a `ToString` instance in the
   generated `.olean` — the `__repr__` analogue.

## M4 — Seams that fail loud, not with a segfault ✅ landed

> **As landed:** (1) `#derive_repr_def` emits a versioned envelope
> `{"v":1,"hash":…,"types":…}` whose FNV-1a-64 layout fingerprint (ctor names, field
> kinds, order — canonical form documented in both halves) `Schema::from_json`
> recomputes and refuses on mismatch; legacy bare arrays still parse. (2)
> `gen_bindings` dlopens the built dylib and resolves every `initialize_<Type>`,
> extern symbol, and `l_*___boxed` wrapper (150 today), failing the build with the
> missing symbol named. (3) `run_module_init` compares the crate's built-for Lean
> version against `LEAN_VERSION_STRING` baked into the linked C shim and errors at
> startup on drift (`handle::lean_version_check` is public for embedders).

PyO3's failure modes are almost uniformly an exception; lean.rs has two UB-shaped seams:

1. **Descriptor versioning.** `#derive_repr_def` embeds a layout hash (constructor
   names, field kinds, order) in the JSON; `Schema::from_json`/`read` verifies it and
   returns `Err` on mismatch instead of reading garbage.
2. **Initializer verification.** `gen_bindings` dlopens the freshly built dylib and
   checks every `extern_symbol` and `initialize_<TypeName>` actually resolves, failing
   the build with the missing symbol named — closes the links-fine-fails-at-runtime hole.
3. A Lean-version string check at handle registration, so an ABI-mismatched toolchain
   bump errors at startup.

## M5 — Embedding ergonomics ✅ landed

> **As landed:** `Kernel::new()`/`Kernel::builder().lean_path(…).build()` — with
> `LEAN_PATH` unset, the path is discovered (builder overrides, then
> `.lake/build/lib/lean`, then `lean --print-prefix` with the build-time path as
> fallback); the kernel test lost its `set_var` incantation. `k.eval::<T>("name")`
> extracts through `marshal::FromLean` — including `#[derive(FromLean)]` mirrors —
> with `eval_string`/`eval_raw` kept as escape hatches.

1. **`LEAN_PATH` auto-discovery.** `Kernel::new()` falls back to probing
   `elan`/`lean --print-prefix` plus the consumer's `.lake/build/lib`, with a
   `Kernel::builder().lean_path(…)` override — removes the `unsafe { set_var }`
   incantation from every embedder (`rust/tests/kernel.rs:17`).
2. **Typed eval.** `k.eval::<T>("name")` via the M1 trait, parity with PyO3's
   `.extract::<T>()`; `eval_string`/`eval_raw` remain as the escape hatch.

## M6 — Build polish and docs ✅ landed

> **As landed:** (1) incremental bindgen — the rendered source is snapshotted next to
> each `.olean` (`<T>.olean.src`) and byte-identical schemas skip elaboration
> (unchanged regeneration: ~0.3s for 12 types), with one kernel reused across types.
> (2) `gmpIncludeArgs` now verifies `gmp.h` actually exists (brew prefix or default
> search paths) and otherwise fails the build naming the fix (`brew install gmp` /
> `apt install libgmp-dev`). (3) The Verso manual gained the conversion table and an
> "Errors that don't abort" chapter; kernel/eval/reflect sections updated for
> M2–M5; the rustdoc crate tour matches. (4) Randomized boundary roundtrip property
> tests cover the M3 impls (scalars, strings, containers, nested tuples).

1. **Incremental bindgen.** Hash each type's rendered Lean source next to its `.olean`;
   unchanged schema → skip elaboration. Reuse one kernel across types in `generate_all`
   instead of a fresh spin-up per type (`rust/src/bindgen.rs:161-172`).
2. GMP detection hardening in the lakefile (or a clear preflight error naming
   `brew install gmp`).
3. **A conversion-table page in the Verso manual** — PyO3's guide leads with its
   Rust↔Python type table and it does a lot of ergonomic lifting; add the Rust↔Lean
   equivalent, plus an error-handling chapter once M2 lands.
4. Boundary roundtrip property tests (marshal → Lean → marshal back) over the M3 impls.

## Non-goals

Class inheritance, magic-method breadth, and async don't map onto Lean and shouldn't be
chased. The GIL-token ergonomics PyO3 pays for are already absent here — that head start
is worth protecting when designing the M1 trait (no lifetime tokens in user signatures).

## Sizing

M1 and M2 are the load-bearing pair and touch the same files
(`rust/lean_derive/src/lib.rs`, `rust/src/handle.rs`, bindgen rendering); land them as
one arc. M3 is parallelisable impl-by-impl afterwards. M4 and M5 are each small and
independent. M6 rides behind whichever milestone it documents.
