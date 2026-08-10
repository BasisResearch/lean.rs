import Lean
import Sexp
import EggRun

/-!
# E1: is the Rust/egg FFI callable from the *elaborator* (compile time)?

The egg case study runs inside a compiled `lake exe` (`main : IO Unit`), where the staticlib
is linked into the final binary. A tactic is different: it runs in the elaborator while a
downstream file is being *compiled*, so egg's native symbols must be loadable at elaboration
time (the `--load-dynlib` path), not just at final link time. This module probes exactly that:
a command elaborator and a tactic that each drive real egg and log the result. If `lake build`
prints the log lines, the symbols resolved at elab time and the tactic approach is viable.
-/

open Lean Elab Command

/-- Stage 1: the simplest handle FFI at elab time — build an atom, read it back. No egraph. -/
elab "#probe_atom" : command => do
  let a := Sexp.atom "hello"
  logInfo m!"[E1.1 atom] render = {a.render}, is_atom = {a.is_atom}, head = {a.head}"

/-- Stage 2: build a nested application handle and walk it. Still no egg Runner. -/
elab "#probe_app" : command => do
  let e := Sexp.app2 "*" (Sexp.atom "a") (Sexp.atom "2")
  logInfo m!"[E1.2 app] render = {e.render}, arity = {e.arity}, arg0 = {(e.arg 0).render}"

/-- Stage 3: the full egg Runner (equality saturation + extraction) at elab time. -/
elab "#probe_egg" : command => do
  let e := Sexp.app2 "/" (Sexp.app2 "*" (Sexp.atom "a") (Sexp.atom "2")) (Sexp.atom "2")
  let g := EggRun.run e
  logInfo m!"[E1.3 egg] {g.num_nodes} e-nodes, best = {g.best.render}"
