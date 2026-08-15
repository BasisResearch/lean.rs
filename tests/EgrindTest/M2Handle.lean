import EGraph
import Sexp

/-!
# M2 substrate: the incremental e-graph handle, driven from Lean

A direct smoke test of the driveable `EGraph` FFI handle (`rust/src/egrind.rs`) — the "incremental
e-graph handle" the plan defers from M1 and M2's saturating loop plugs into. Unlike the one-shot
`EggExpl.prove_with`, this handle is mutated in place across calls (`#[lean_io]` over a `RefCell`):
add terms, assert named ground facts, saturate, test e-class equality, and read an explanation.

Here we assert `a = b` and check that **congruence** then merges `f a` and `f b` — the core of
grind's congruence closure, now on a persistent egg e-graph — and that the explanation is
non-empty (the raw material for reconstruction).
-/

#eval show IO Unit from do
  let eg ← EGraph.new
  let a := Sexp.atom "a"
  let b := Sexp.atom "b"
  let fa := Sexp.app1 "f" a
  let fb := Sexp.app1 "f" b
  eg.add fa
  eg.add fb
  let firstReprs ← eg.class_reprs_delta
  let stableReprs ← eg.class_reprs_delta
  unless !firstReprs.isEmpty && stableReprs.isEmpty do
    throw (IO.userError "EGraph handle: representative delta did not stabilise")
  eg.assert "h" a b          -- a = b, named `h`
  eg.saturate               -- no static rules here; congruence closes on rebuild
  let mergedReprs ← eg.class_reprs_delta
  let eq ← eg.are_equal fa fb
  let expl ← eg.explain fa fb
  IO.println s!"f a = f b: {eq}; explained: proven={expl.proven} steps={expl.num_steps}"
  unless eq do throw (IO.userError "EGraph handle: congruence failed to merge f a and f b")
  unless !mergedReprs.isEmpty do
    throw (IO.userError "EGraph handle: representative delta missed a merge")
  unless expl.proven && expl.num_steps > 0 do
    throw (IO.userError "EGraph handle: no explanation for the merge")
