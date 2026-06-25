import Sexp
import EggRun
import Egglog
import Notation
/-!
Case study: driving the real **egg** equality-saturation library from Lean through
**embedded s-expression syntax** — no string parsing on either side.

`Sexp` and `EggRun` are Rust-generated bindings (no `.lean` source) wrapping real runtime
objects. The egglog-style syntax `egglog!(…)` (see `Notation.lean`) is parsed by Lean and
*elaborated* into FFI constructor calls building a live Rust `Sexp` object — embedding the
s-expression syntax directly, the `references/cleango` way. That runtime object is sent to
`EggRun.run`, which converts it to egg's `RecExpr`, runs the rewrite rules, and extracts the
simplest equivalent. The result returns as a `Sexp` we *walk* via its API
(`is_atom`/`head`/`arity`/`arg`) — reading the s-expression encoding off the real Rust
object, never a serialized string.
-/

def check (name : String) (cond : Bool) : IO Unit := do
  IO.println s!"  {if cond then "ok  " else "FAIL"}  {name}"
  unless cond do throw (IO.userError s!"check failed: {name}")

def main : IO Unit := do
  IO.println "[egg] driving egg via embedded s-expression syntax (real objects, no string parsing)"

  -- The s-expression is written *directly* in Lean; the macro elaborates it into a live
  -- Rust `Sexp` object (no runtime string parsing).
  let expr := egglog!( (/ (* a 2) 2) )
  IO.println s!"  input: {expr.render}"

  -- Walk the input via the handle API (extract its s-expression structure from Lean).
  check "input head = /"            (expr.head == "/")
  check "input arity = 2"           (expr.arity == 2)
  check "input arg0 head = *"       ((expr.arg 0).head == "*")
  check "input arg0 arg1 head = 2"  (((expr.arg 0).arg 1).head == "2")

  -- Send the runtime object to egg; run equality saturation (rules in Rust).
  let g := EggRun.run expr
  IO.println s!"  saturated e-graph: {g.num_classes} e-classes, {g.num_nodes} e-nodes"
  check "e-graph is non-trivial" (g.num_nodes ≥ 4)

  -- Receive the extracted expression as a structured `Sexp` and walk it.
  let best := g.best
  IO.println s!"  best: {best.render}  (is_atom={best.is_atom}, head={best.head}, arity={best.arity})"
  check "(* a 2)/2 extracts to the atom `a`" (best.is_atom && best.head == "a" && best.arity == 0)

  -- A second expression in embedded syntax: `(+ (* a 1) 0)` also simplifies to `a`.
  let b2 := (EggRun.run (egglog!( (+ (* a 1) 0) ))).best
  check "(+ (* a 1) 0) extracts to `a`" (b2.is_atom && b2.head == "a")

  -- Drive the real **egglog** library with the very same structured `Sexp`, entirely
  -- programmatically (no egglog source text): egglog's `Math` datatype + rewrites + input
  -- are built as real `Command`/`Expr` objects, and its extracted `TermDag` is walked back.
  let viaEgglog := Egglog.simplify (egglog!( (/ (* a 2) 2) ))
  IO.println s!"  egglog result: {viaEgglog.render}"
  check "egglog simplifies (* a 2)/2 to `a`" (viaEgglog.is_atom && viaEgglog.head == "a")

  IO.println "[egg] embedded egglog syntax → real Rust objects → egg & egglog → structure walked back"
