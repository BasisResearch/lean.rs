/-!
# `LeanRs.FFI` — the importable Rust FFI surface

The `@[extern]` bindings here resolve to `lean_rs_*` symbols in the Rust staticlib, linked
by Lake into any executable that `require`s this package. Downstream projects `import
LeanRs` and use them directly.

The entry point is `LeanRs.reflectRoundtrip`: a *generic* reflective marshaller. Pair it
with the `#derive_repr_def` macro (`LeanRs.Repr`) — which emits a `T.repr` JSON descriptor
for an inductive `T` — and Rust reads any value of `T` at the offsets the descriptor
dictates, then rebuilds it. Because the value is built by Lean, a wrong descriptor
dereferences garbage rather than silently agreeing.

(Bindings for individual Rust *types* are not declared here — they are generated as
standalone `.olean`s from `#[derive(LeanType)]` schemas; see `rust/src/bindgen.rs`.)
-/

namespace LeanRs

/-- Reflectively round-trip a value: Rust reads `val` (a value of the type named
    `root`) using the descriptor `repr`, then rebuilds and returns it. Generic over
    `α`; the type is erased at the FFI boundary, so the Rust symbol receives just
    `(repr, root, val)`. Use with a `#derive_repr_def T`-generated `T.repr`. -/
@[extern "lean_rs_reflect_roundtrip"]
opaque reflectRoundtrip {α : Type} [Nonempty α] (repr root : String) (val : α) : α

end LeanRs
