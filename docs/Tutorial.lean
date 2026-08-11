import VersoManual

open Verso.Genre Manual

set_option pp.rawOnError true

#doc (Manual) "lean.rs" =>
%%%
authors := ["Kiran Gopinathan"]
%%%

_lean.rs_ is a bridge between *Lean 4* and *Rust*, in both directions.

It lets you call Rust from Lean (with automatic marshalling of `String`, `Nat`,
`Int`, `List`, and arbitrary inductives), hold a live Rust value inside Lean as an
opaque handle and call its methods, and — going the other way — drive the Lean
elaborator and kernel directly from Rust: import modules, elaborate source,
`#eval` constants to live objects, and add kernel declarations.

This manual is the narrative companion to the Rust API reference (rustdoc). Read
them side by side: the manual explains _why_ each piece exists and how they fit
together; the [API reference](api/lean_rs/index.html) documents every type and
function. The source lives at
[github.com/BasisResearch/lean.rs](https://github.com/BasisResearch/lean.rs).

# Why this exists

Lean 4 compiles to C and ships a small, well-specified C ABI: every heap value is
a `lean_object *` with a reference count, and scalars (`UInt64`, `Bool`, `Float`,
…) cross the boundary unboxed. That makes Lean unusually pleasant to interoperate
with — but the details (boxing, refcount discipline, name mangling, the
external-object protocol, bringing the runtime up) are fiddly and easy to get
subtly wrong in ways that corrupt the heap rather than fail loudly.

_lean.rs_ encapsulates those details. The marshalling layer turns the raw
pointer surface into safe, type-tagged Rust handles. Two macros generate the
entire ABI for exposing a Rust type to Lean. And the kernel embedding wraps the
elaborator init protocol into a single linear resource. The guiding principle
throughout is that a mistake should be _impossible to express_, not merely
discouraged.

# Installation

The project is a Lean package whose `lakefile.lean` builds a Rust crate
(`rust/`) with `cargo` and links the resulting static library, plus a generic C
shim (`native/leanrs.c`) that re-exports Lean's `static inline` runtime API as
real symbols the Rust side can call.

## Prerequisites

You need a Lean toolchain and a Rust toolchain whose target ABI agrees with
Lean's. The Lean version is pinned in `lean-toolchain`; install it with
[elan](https://github.com/leanprover/elan). Install Rust with
[rustup](https://rustup.rs). On macOS the bignum bridge needs GMP headers
(`brew install gmp`); on Linux they are usually already on the include path.

```
elan toolchain install $(cat lean-toolchain)
```

## Building

The whole thing builds with Lake, which drives `cargo` for you:

```
lake exe lean_rs
```

That compiles the Rust crate to `liblean_rs.a`, builds the C shim, links the
`lean_rs` executable, and runs it. The smoke-test `main` exercises the
reflective round-trip across a range of inductive shapes.

## Using it from Rust

The Rust crate is `lean_rs`. Inside the workspace it is built by Lake, but you
can also work with it directly:

```
cd rust
cargo build --release      # produce liblean_rs.a / .dylib
cargo test                 # unit + kernel tests (run against a live Lean runtime)
cargo doc --no-deps --open # this API reference
```

The Rust unit tests link `leanshared` and bring the Lean runtime up per test
thread, because allocating a `String` or a bignum `Nat` needs it. None of that
affects the static library Lake consumes.

# Quick start

The simplest possible call needs no runtime support at all, because scalars cross
the boundary unboxed. On the Lean side, declare an `@[extern]`:

```
@[extern "lean_rs_add"]
opaque add (a b : UInt64) : UInt64

#eval add 19 23   -- 42, computed in Rust
```

On the Rust side, write the matching `extern "C"` function:

```
#[no_mangle]
pub extern "C" fn lean_rs_add(a: u64, b: u64) -> u64 {
    a + b
}
```

Lake compiles the Rust function into `liblean_rs.a` and links it; Lean's `add`
resolves to `lean_rs_add` at link time. Everything past this point is about the
values that _aren't_ scalars.

# Marshalling values

A Lean heap value is a `lean_object *` carrying a reference count. The raw pointer
surface — one thin `extern "C"` declaration per shim symbol — lives in the crate's
`raw` module. On top of it sits the safe handle, `LeanObject<T>`.

`LeanObject<T>` owns exactly one reference count: cloning it increments, dropping
it decrements. It also remembers, _at the type level_, which Lean type it holds —
the tag `T` is a zero-sized phantom, so `LeanObject<T>` is `repr(transparent)`
over the raw pointer and ABI-identical to a bare `lean_object *`. You can use it
directly as an `@[extern]` argument or result.

The design is _parse, don't validate_: you establish the Lean type once, either at
a trusted boundary (an `@[extern]` signature Lean guarantees) or with a runtime
`downcast`, and from then on every type-specific operation is infallible. There is
one submodule per boxed type — `string`, `nat`, `int`, `array`, `option` — and
the unboxed base types are described in `scalar`.

## Reflective marshalling

The most general tool is the reflective interpreter. A Lean macro
(`#derive_repr_def`) emits a _layout descriptor_ for an inductive: which
constructors it has, and for each field whether it is a boxed object or an unboxed
scalar and at what offset. Rust parses that descriptor into a `Schema` and can
then read _any_ value of that type field-by-field at the offsets Lean actually
uses, and rebuild it.

This is the robustness check that anchors the whole project. `reflectRoundtrip`
takes a Lean-constructed value plus its derived descriptor, reads the value
reflectively in Rust, and rebuilds it. A _wrong_ descriptor — say, a field
classified as an object pointer when it is really an unboxed enum — dereferences
garbage and segfaults rather than silently agreeing. The test suite round-trips
recursive types, enums, every scalar width, and proof-erased fields.

Two layers make the descriptor path safe to rely on. First, the descriptor ships
in a versioned envelope carrying a _layout fingerprint_ — a hash over constructor
names, field kinds, and order, computed identically by the Lean emitter and the
Rust reader — and `Schema::from_json` refuses a mismatch, so a stale descriptor
or a drifted emitter/reader pair is an error, never a garbage read. Second, when
the Rust side knows which type it expects, `#[derive(FromLean)]` on a mirroring
Rust enum or struct generates a _typed, checked_ reader: the descriptor is
verified against the mirror's compiled-in expectation (constructor names, field
kinds, order) before any object memory is touched, and the value lands directly
in your Rust type — no dynamically-typed intermediate to pattern match.

# Exposing Rust to Lean

To hand Lean a live Rust value — not a copy, the actual heap object — you box it
as a Lean _external object_: an opaque `lean_object` of a per-type class whose
finalizer drops the Rust `Box` when Lean's reference count reaches zero. Lean
holds the value opaquely and reads it back through generated `@[extern]`
accessors. The contract is the `LeanHandle` trait, but you never implement it by
hand. Instead you annotate a plain Rust type and `impl` with two macros.

## The two macros

```
#[derive(lean_rs::LeanType)]          // opaque handle + field accessors + ctor
pub struct Stack { items: Vec<i64> }

#[lean_rs::lean_export]               // expose the methods to Lean
impl Stack {
    pub fn empty() -> Stack { Stack { items: vec![] } }
    pub fn push(&self, x: i64) -> Stack { /* returns a fresh handle */ }
    pub fn sum(&self) -> i64 { self.items.iter().sum() }
    #[lean_io] pub fn log(&self) { /* IO-effectful method */ }
}
```

`LeanType` generates the `LeanHandle` implementation, a constructor, per-field
accessors, and an `initialize_<Type>` symbol. `lean_export` turns each `pub`
method into an `@[extern] opaque` — handling `&self`, parameter and return
marshalling (next section), and `#[lean_io]` effects. `LeanType` also works on
enums and tuple/unit structs; the `Sexp` type in the egg case study is an enum.

## The conversion table

What may appear in an exported signature is decided by two traits in the
`marshal` module — `FromLean` for parameters and `IntoLean` for returns, the
analogue of PyO3's `FromPyObject`/`IntoPyObject`. The macros emit code _against_
the traits rather than deciding anything themselves, so an unsupported type is an
ordinary rustc trait-bound error at the annotation site, and a new conversion is
one more trait impl — never a macro change.

```
Rust                       Lean                       notes
-----------------------    -----------------------    ------------------------------
i8 … i64 / u8 … u64        Int8 … Int64 / UInt8 …     unboxed, both directions
bool, f64                  Bool, Float                unboxed, both directions
String                     String                     copied, both directions
&str                       @& String                  parameter only; zero-copy borrow
Option<T>                  Option T                   both directions
Vec<T>                     Array T                    both directions
(A, B) … (A, B, C, D)      A × B × …                  right-nested Prod, both
#[derive(LeanType)] T      opaque handle T            &T parameter; owned T return
#[derive(FromLean)] T      the mirrored inductive     parameter / typed eval
Result<T, E: Display>      IO T or Except String T    return only — next section
```

Each impl also carries its Lean-side name and required imports, which the binding
generator reads at generator runtime — so the rendered `.olean` signature cannot
drift from what the Rust code actually marshals.

## Errors that don't abort

A fallible method returns `Result<T, E>` for any `E` that implements `Display`,
and the error crosses the boundary as a _catchable Lean error_ instead of an
abort:

 * under `#[lean_io]` the binding stays `IO T`, and an `Err` becomes
   `IO.Error.userError` with the display string — caught with `try … catch`;
 * a pure method becomes `Except String T`, with `Err` as `Except.error`.

Panics are caught at the boundary too. In an `IO` (or `Except`) context a Rust
panic surfaces as a catchable error carrying the panic message — the analogue of
PyO3's `PanicException`:

```
let bad := Counter.new (-5)
try
  bad.assert_positive        -- Rust panics; Lean catches
catch e =>
  IO.println (toString e)    -- "count must be positive, got -5"
```

A pure non-`Result` method has no error channel, and unwinding across the
`extern "C"` boundary into Lean's frames is undefined behaviour — so a panic
there aborts the process _cleanly_, printing the panic message and the symbol
first. Rule of thumb: anything that can panic should return `Result`.

Failing loud extends to the seams around the bindings. The binding generator
dlopens the freshly built library and verifies every generated symbol resolves,
so a missing symbol fails the build by name instead of failing at Lean runtime;
and every generated module initializer compares the Lean version the Rust crate
was built for against the version the linked runtime was compiled with, so an
ABI-mismatched toolchain bump errors at startup instead of corrupting memory.

## The ABI is generated for you

The point of the macros is that _you never touch the ABI_. Both emit a
fully-boxed wrapper named `l_<Type>_<member>___boxed` that implements Lean's
calling convention exactly: it unboxes and consumes each boxed argument, calls
your Rust function, and boxes the result, incrementing and decrementing reference
counts as the convention requires. Handle arguments pass through as external
objects; `IO` results are wrapped correctly. Identifier underscores are mangled
(`as_num` becomes `l_Json_as__num___boxed`), exactly as Lean's own code generator
does.

Because the wrapper _is_ the convention, the same bindings work two ways with no
changes:

 * _Statically_, when Lake links `liblean_rs.a` into a compiled Lean executable.
 * _Dynamically_, when a bare `lean` process loads `liblean_rs.dylib` with
   `--load-dynlib` and resolves the bindings at runtime.

An earlier attempt that exposed only the unboxed `l_*` aliases failed in the
dynamic path: the interpreter misreads boxed `IO` scalars and mishandles
external-object refcounting. Only the fully-boxed `___boxed` wrappers are correct,
so that is what the macros always emit.

## The Lean side is never hand-written

The matching Lean bindings are _generated_, never maintained by hand. The
`bindgen` module elaborates an ephemeral, schema-derived `.lean` source — the
standard `NonemptyType` opaque idiom plus `@[extern] opaque` signatures — straight
to a binary `.olean` through the embedded kernel. No `.lean` file is ever written
to disk, so the binding cannot drift from the Rust type; the build artifact is the
`.olean`.

Discovery is automatic too. `#[derive(LeanType)]` and `#[lean_export]` each
register the type in a compile-time `inventory` registry, so the generator
(`gen_bindings`) finds every exposed type with no hardcoded list, topologically
sorting them so a type that references another (a method returning a different
handle) is generated after its dependency.

One gotcha worth knowing: a zero-argument, non-`self`, non-`IO` `@[extern] opaque`
miscompiles — Lean treats it as a cached _constant_, declared as a C variable yet
called as a function. The macro injects a `Unit` parameter so it stays a real
function; that is why `Stack.empty` is called as `Stack.empty ()`.

# Driving Lean from Rust

The other direction embeds the Lean elaborator and kernel _inside_ Rust. `Kernel`
is a linear resource wrapping a Lean `Environment`, driven directly through the
`lean_*` FFI entry points rather than through a thin Lean wrapper.

```
let mut k = lean_rs::kernel::Kernel::new();
k.import(&["Init", "LeanRs"])?;            // import modules by name, off LEAN_PATH
k.elaborate_with("def x : Nat := 7").run()?; // drive the elaborator
assert!(k.contains("x"));                    // introspect the environment
let s = k.eval_string("greeting")?;          // #eval a constant to a value
k.add_axiom("myAxiom", "Nat")?;              // add a kernel declaration directly
```

`Kernel::new` brings the runtime up — the full init protocol, the module search
path, and the global task manager that the elaborator's async mode needs. Getting
that protocol right was most of the work: the options structure is a real struct
(not a boxed `0`), the task manager must exist before the first elaboration spawns
a task, and the search path must include the toolchain's standard library, which
an embedded binary cannot locate on its own.

The search path is discovered for you: when `LEAN_PATH` is unset, `Kernel::new`
probes the active `lean --print-prefix` for the toolchain standard library and
adds the consumer's `.lake/build/lib/lean` when present, so no environment
incantation is needed. `Kernel::builder().lean_path(dir).build()` prepends
explicit directories when a project keeps its `.olean`s somewhere else.

## The elaboration builder

`elaborate_with` returns a builder that takes semantically meaningful Rust types
rather than opaque pointers: the file name, the main module name, the trust level,
the message kinds to promote to errors, and an output path for `.olean` emission.
Diagnostics can be requested as JSON. Emission goes through `runFrontend`, which
is the only path that finalizes an async-elaborated environment correctly — a
standalone `writeModule` on such an environment corrupts the heap.

## Reading values back

The typed entry point is `eval` — the analogue of PyO3's `.extract::<T>()`. Any
type in the conversion table extracts directly, including a `#[derive(FromLean)]`
mirror of an inductive the kernel elaborated moments earlier:

```
let n: i64 = k.eval("answer")?;
let xs: Vec<u64> = k.eval("someArray")?;
let foo: Foo = k.eval("fooVal")?;   // a #[derive(FromLean)] mirror
```

Underneath, `eval_string` and `eval_raw` remain as the escape hatch: they
JIT-compile a constant and hand back its value — a `String`'s bytes, or a live
`lean_object` the reflective interpreter can read. Combined with
`#derive_repr_def`, this gives a fully Rust-driven round-trip with nothing
hardcoded: Lean derives a descriptor, Rust evaluates it as JSON and parses a
`Schema`, Lean computes a value, Rust evaluates it to a live object and reads it
at the descriptor's offsets. A wrong descriptor dereferences garbage rather than
agreeing.

# Case study: egg and egglog

The two case studies drive real third-party Rust libraries from Lean, and they are
the best way to see every piece working together. Both live in the
`tests/integration/egg/` project.

## Structured s-expressions, not strings

The shared data type is `Sexp` — an atom or an application `(op arg…)` — exposed
as a handle with the `LeanType` derive. The crucial discipline is that _no strings
cross the boundary_: Lean builds an expression structurally with the generated
`Sexp.atom` / `Sexp.app2` constructors, sends that live Rust object across, and
walks the returned object with `is_atom` / `head` / `arity` / `arg`. The only
strings anywhere are atom labels — variable names and operators — which are
inherently strings.

## egg

`egg_demo.rs` wraps the [egg](https://docs.rs/egg) equality-saturation library.
`EggRun.run` takes a `Sexp` by borrow, converts it to egg's `RecExpr`, runs the
rewrite rules to saturation, extracts the cheapest equivalent expression, and
returns it as a fresh `Sexp`. From Lean, simplifying `(/ (* a 2) 2)` yields the
atom `a` — and Lean reads that conclusion by walking the result object, never by
parsing text.

## egglog, fully programmatically

`egglog_demo.rs` drives [egglog](https://github.com/egraphs-good/egglog), egg's
Datalog-flavoured successor, with _zero program text_. The `Math` datatype is
declared with `add_sort` and `add_constructor`; the rewrites are real
`Command::Rewrite` values over `Expr` patterns; the input is an `Expr` built
programmatically; saturation runs the ruleset; and extraction returns a structured
`TermDag` that the Rust side walks back into a `Sexp`. Not a single line of egglog
source is constructed anywhere.

## Embedded syntax on the front end

Both libraries are reached from Lean through _embedded s-expression syntax_. Rather
than calling `Sexp.atom` and `Sexp.app2` by hand, you write:

```
let expr := egglog!( (/ (* a 2) 2) )
```

The `egglog!` macro (in `Notation.lean`) is a `declare_syntax_cat` grammar plus a
`MacroM` elaborator — the `references/cleango` pattern — that parses the
s-expression _at compile time_ and elaborates it into the `Sexp` constructor calls
that build a live Rust object. There is no runtime string parsing on either side
of the boundary: Lean's parser produces a syntax tree, the macro turns it into FFI
calls, and Rust receives a finished object.

# Building the documentation

This manual is written in [Verso](https://github.com/leanprover/verso), Lean's
documentation authoring system, and lives in `docs/` as its own small Lake project
with its own `lean-toolchain` — deliberately, so the heavy Verso toolchain is
decoupled from the library build. Build it with:

```
cd docs
lake exe docs --output _out
```

which renders a multi-page site under `docs/_out/html-multi/`. The Rust API
reference is built separately with `cargo doc`. On every push to `main`, the
`.github/workflows/docs.yml` workflow builds both, places the rustdoc under
`api/`, and publishes the combined site to GitHub Pages.

# Where to go next

 * The [API reference](api/lean_rs/index.html) documents every Rust type and
   function, starting from the crate-level overview.
 * The example projects under `tests/integration/` are runnable: `handle/` for
   opaque handles, `egg/` for the egg + egglog case study and the embedded
   syntax, and `rust/tests/kernel.rs` for the kernel embedding.
 * The source and issue tracker are on
   [GitHub](https://github.com/BasisResearch/lean.rs).
