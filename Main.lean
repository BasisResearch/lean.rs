import LeanRs
/-!
Smoke-test executable for the `lean_rs` library: it `import`s `LeanRs` and exercises
the public API — `LeanRs.reflectRoundtrip` paired with the `#derive_repr_def` macro. See
`tests/integration/` for standalone consumer projects (including `handle/`, the generated
opaque-handle bindings).

The reflective round-trips are the robustness check: Lean *constructs* the value and the
`#derive_repr_def` macro derives the descriptor; the generic `LeanRs.reflectRoundtrip`
reads it through the Rust interpreter and rebuilds it. A wrong descriptor (e.g. an enum
field read as an object pointer) dereferences garbage and **segfaults** rather than
silently agreeing — which is what makes this a real test.
-/

open LeanRs

/-- A general inductive with both object fields (`left`/`right`) and a scalar field
    (`weight`), to exercise the full constructor ABI from Rust. -/
inductive Node where
  | leaf (value : UInt64)
  | branch (left right : Node) (weight : UInt32)
  deriving BEq, Repr, Inhabited
#derive_repr_def Node

/-- An enum inductive: all constructors nullary → unboxed `uint8`. -/
inductive Dir | north | east | south | west
  deriving BEq, Repr, Inhabited

/-- A struct with an **enum field** (`dir`) — the exact class of bug where a wrong
    descriptor (`object "Dir"` instead of `uint8`) segfaults on read. -/
structure Cell where
  row : UInt32
  dir : Dir
  flag : Bool
  deriving BEq, Repr, Inhabited
#derive_repr_def Cell

/-- A recursive type with a nullary constructor. -/
inductive Lst | nil | cons (head : UInt64) (tail : Lst)
  deriving BEq, Repr, Inhabited
#derive_repr_def Lst

/-- Every scalar field group at once: a `USize`, all integer widths, a `Float`, and
    an enum field — the full scalar-layout surface. -/
structure Wide where
  big : USize
  a : UInt64
  b : UInt32
  c : UInt16
  d : UInt8
  f : Float
  dir : Dir
  deriving BEq, Repr, Inhabited
#derive_repr_def Wide

/-- A constructor with an irrelevant (proof) field `h`, which must be erased on both
    sides. Two relevant fields keep it a ctor object (one would make it a trivial
    wrapper, represented unboxed). -/
inductive HasProof | mk (n : UInt64) (m : UInt32) (h : True)
  deriving Inhabited
def HasProof.key : HasProof → UInt64 × UInt32 | .mk n m _ => (n, m)
instance : BEq HasProof := ⟨fun a b => a.key == b.key⟩
#derive_repr_def HasProof

def main : IO Unit := do
  -- Reflective FFI round-trips: Lean builds the value, the macro derives the
  -- descriptor (crossing as a `String` arg), the generic Rust interpreter reads +
  -- rebuilds it. A wrong descriptor segfaults on read.
  let tree  : Node     := .branch (.leaf 10) (.branch (.leaf 20) (.leaf 12) 5) 3
  let cell  : Cell     := { row := 7, dir := .south, flag := true }
  let lst   : Lst      := .cons 7 (.cons 42 .nil)
  let wide  : Wide     := { big := 999, a := 1099511627776, b := 1048576, c := 1024, d := 200, f := 2.5, dir := .west }
  let proof : HasProof := .mk 42 7 trivial
  let checks : List (String × Bool) := [
    ("Node (recursion + object + scalar)", reflectRoundtrip Node.repr "Node" tree == tree),
    ("Cell (enum field)",                  reflectRoundtrip Cell.repr "Cell" cell == cell),
    ("Lst (nullary + recursion)",          reflectRoundtrip Lst.repr "Lst" lst == lst),
    ("Wide (every scalar group)",          reflectRoundtrip Wide.repr "Wide" wide == wide),
    ("HasProof (irrelevant field erased)", reflectRoundtrip HasProof.repr "HasProof" proof == proof) ]
  for (name, ok) in checks do
    IO.println s!"reflect {name} : {ok}"
    unless ok do throw (IO.userError s!"reflective FFI round-trip FAILED for {name}")
