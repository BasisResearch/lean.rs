import Point
import Rect
import Stack
import Counter
import Json
/-!
Integration test for the **dynamic** binding path. Unlike `handle/` (a Lake exe that
*statically links* the Rust staticlib), this file is run by the Lean interpreter with the
Rust code loaded as a shared library at runtime:

    lean --load-dynlib=liblean_rs.dylib --run Demo.lean

The generated `.olean`s supply the types; the `@[extern]` symbols (resolved by the
interpreter via the Lean-mangled `l_*___boxed` wrappers, which box/unbox every argument and
result automatically) come entirely from the dynamically-loaded `.dylib`. Constructors,
accessors, handle-returning methods, and `IO` mutation all work — the same surface as the
static path.
-/

def check (name : String) (cond : Bool) : IO Unit := do
  IO.println s!"  {if cond then "ok  " else "FAIL"}  {name}"
  unless cond do throw (IO.userError s!"check failed: {name}")

def main : IO Unit := do
  IO.println "[dynamic] bindings resolved at runtime from liblean_rs.dylib (no static link)"
  -- struct accessors
  let p := Point.mk 3 4
  check "Point.x = 3" (p.x == 3)
  let r := Rect.mk 30 40 true
  check "Rect.w = 30" (r.w == 30)
  check "Rect.filled" (r.filled == true)
  -- a Vec-backed handle with functional methods returning fresh handles
  let s := ((Stack.empty ()).push 10 |>.push 20 |>.push 12)
  check "Stack.len = 3" (s.len == 3)
  check "Stack.sum = 42" (s.sum == 42)
  check "Stack.peek = ok 12" (match s.peek with | .ok v => v == 12 | .error _ => false)
  -- a RefCell-backed handle with IO methods mutating live Rust state
  let c := Counter.new 100
  c.incr
  c.add 10
  check "Counter after incr+add 10 = 111" ((← c.get) == 111)
  -- an enum handle with Float/Bool methods
  let n := Json.num 3.5
  check "Json.num 3.5 |>.as_num = 3.5" (n.as_num == 3.5)
  check "Json.null |>.is_null" ((Json.null ()).is_null == true)
  IO.println "[dynamic] all checks passed"
