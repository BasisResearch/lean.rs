import LeanRs
/-!
Integration test: a downstream project defines its **own** inductive types — ones the
`lean_rs` library has never seen — derives their layout descriptors with
`#derive_repr_def`, and round-trips values through the generic `LeanRs.reflectRoundtrip`.

This is the headline capability: Lean *constructs* each value, the macro emits its
descriptor (crossing the boundary as a `String`), and the Rust interpreter reads the
live object at the descriptor's offsets and rebuilds it. A misclassified field (e.g. an
enum read as an object pointer) would dereference garbage and segfault, so a passing
round-trip is real evidence the marshalling is correct. Self-asserting (nonzero exit on
failure); run via `tests/integration/run.sh`.
-/
open LeanRs

/-- A recursive shape tree: object fields (`group`), unboxed scalars (`circle`/`rect`),
    a `Bool`, and a nullary-free recursion. -/
inductive Shape where
  | circle (radius : UInt64)
  | rect (w h : UInt32) (filled : Bool)
  | group (first second : Shape)
  deriving BEq, Repr, Inhabited
#derive_repr_def Shape

/-- A 3-constructor enum → unboxed `uint8`, used as a field below. -/
inductive Color | red | green | blue
  deriving BEq, Repr, Inhabited

/-- A flat record touching every scalar group at once: a `USize`, integer widths, a
    `Float`, and an **enum field** (`color`). -/
structure Sprite where
  id    : USize
  x     : UInt32
  y     : UInt16
  alpha : UInt8
  scale : Float
  color : Color
  deriving BEq, Repr, Inhabited
#derive_repr_def Sprite

def check (name : String) (cond : Bool) : IO Unit := do
  IO.println s!"  {if cond then "ok  " else "FAIL"}  {name}"
  unless cond do throw (IO.userError s!"check failed: {name}")

def main : IO Unit := do
  IO.println "[custom_type] reflective round-trips of downstream-defined types"
  let shapes : List Shape := [
    .circle 5,
    .rect 3 4 true,
    .group (.circle 5) (.rect 3 4 false),
    .group (.group (.circle 1) (.circle 2)) (.rect 7 8 true) ]
  for s in shapes do
    check s!"Shape {repr s}" (reflectRoundtrip Shape.repr "Shape" s == s)
  let sprites : List Sprite := [
    { id := 99,  x := 1024, y := 512, alpha := 200, scale := 1.5,  color := .blue },
    { id := 0,   x := 0,    y := 0,   alpha := 0,   scale := 0.0,  color := .red },
    { id := 1000000, x := 4294967295, y := 65535, alpha := 255, scale := 3.14159, color := .green } ]
  for sp in sprites do
    check s!"Sprite {repr sp}" (reflectRoundtrip Sprite.repr "Sprite" sp == sp)
  IO.println "[custom_type] all checks passed"
