import Point
import Rect
import Stack
import Counter
import Json
/-!
Integration test for the **static binding path**: `Point` is the Rust-generated binding
(`Point.olean`, emitted from the `#[derive]`-style schema in `rust/src/handle.rs` with no
`.lean` source). It exposes a live Rust `Point` value to Lean as an **opaque handle** — the
value lives in Rust; `Point.mk`/`Point.x`/`Point.y` are `@[extern]` calls into the linked
Rust staticlib. Constructing and reading it here exercises the full round trip:
Lean → Rust (build value, box as external object) → Lean (handle) → Rust (read field).

Self-asserting; run via `tests/integration/run.sh` (which generates `Point.olean` first).
-/

def check (name : String) (cond : Bool) : IO Unit := do
  IO.println s!"  {if cond then "ok  " else "FAIL"}  {name}"
  unless cond do throw (IO.userError s!"check failed: {name}")

def main : IO Unit := do
  IO.println "[handle] a live Rust value held by Lean as an opaque handle"
  let p := Point.mk 3 4          -- Rust builds a Point; Lean holds only the handle
  check "Point.mk 3 4 |>.x = 3" (p.x == 3)
  check "Point.mk 3 4 |>.y = 4" (p.y == 4)
  let q := Point.mk (-7) 100
  check "Point.mk (-7) 100 |>.x = -7" (q.x == -7)
  check "Point.mk (-7) 100 |>.y = 100" (q.y == 100)
  -- A second derived type with mixed field types (UInt32 + Bool).
  let r := Rect.mk 30 40 true
  check "Rect.mk 30 40 true |>.w = 30" (r.w == 30)
  check "Rect.mk 30 40 true |>.h = 40" (r.h == 40)
  check "Rect.mk 30 40 true |>.filled = true" (r.filled == true)
  let r2 := Rect.mk 1 2 false
  check "Rect.mk 1 2 false |>.filled = false" (r2.filled == false)

  -- A complex heap object (Vec) with functional methods returning fresh handles.
  let s := ((Stack.empty ()).push 10 |>.push 20 |>.push 12)
  check "Stack length = 3" (s.len == 3)
  check "Stack sum = 42" (s.sum == 42)
  check "Stack peek = ok 12" (match s.peek with | .ok v => v == 12 | .error _ => false)
  check "Stack.empty.len = 0" ((Stack.empty ()).len == 0)
  -- A pure `Result` return: `Err` roundtrips as `Except.error` with its display string.
  check "empty Stack peek = Except.error"
    (match (Stack.empty ()).peek with | .error m => m == "peek: empty stack" | .ok _ => false)

  -- Automatic conversions: `Vec` ↔ `Array`, `Option` ↔ `Option`, tuples ↔ `Prod`, `&str`.
  check "Stack.of_array #[1,2,3] |>.sum = 6" ((Stack.of_array #[1,2,3]).sum == 6)
  check "Stack.to_array = #[10,20,12]" (s.to_array == #[10,20,12])
  check "Stack.top = some 12" (s.top == some 12)
  check "empty Stack top = none" ((Stack.empty ()).top == none)
  check "Stack.len_sum = (3, 42)" (s.len_sum == (3, 42))
  check "Stack.describe (a zero-copy &str param)" (s.describe "st" == "st: [10, 20, 12]")
  -- The Rust `Display` impl surfaces as a Lean `ToString` instance (the `__repr__` move).
  check "toString via the Rust Display impl" (toString s == "Stack[10, 20, 12]")

  -- A RefCell-backed object with effectful (IO) methods — real Rust-side mutation.
  let c := Counter.new 100
  check "Counter starts at 100" ((← c.get) == 100)
  c.incr
  c.incr
  c.add 10
  check "Counter after incr,incr,add 10 = 112" ((← c.get) == 112)

  -- An `IO` method returning `Result`: `Ok` is the value, `Err` a catchable IO.Error.
  check "Counter.withdraw 12 = 100" ((← c.withdraw 12) == 100)
  let caughtErr ← try
      let _ ← c.withdraw 100000
      pure false
    catch e => pure (toString e == "insufficient count: have 100, need 100000")
  check "Err surfaces as catchable IO.Error with the message intact" caughtErr
  -- A Rust panic is caught at the boundary and surfaces as a catchable IO.Error.
  let bad := Counter.new (-5)
  let caughtPanic ← try
      bad.assert_positive
      pure false
    catch e => pure ((toString e).startsWith "count must be positive, got -5")
  check "a Rust panic is caught via try/catch" caughtPanic

  -- An *enum* handle (`#[derive(LeanType)] enum Json`), constructed + queried via methods.
  let n := Json.num 3.5
  check "Json.num 3.5 |>.is_null = false" (n.is_null == false)
  check "Json.num 3.5 |>.as_num = 3.5" (n.as_num == 3.5)
  let z := Json.null ()
  check "Json.null |>.is_null = true" (z.is_null == true)
  let b := Json.bool true
  check "Json.bool _ |>.is_null = false" (b.is_null == false)
  IO.println "[handle] all checks passed"
