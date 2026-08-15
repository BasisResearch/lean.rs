/-
Exercises the Lean-facing nanoda kernel surface (`@[nanoda]` + `#certify_module`)
under `lake build`, which loads the precompiled `LeanRs` dynlibs so the
`@[extern]` certify calls dispatch into the Rust nanoda symbols.

`debug.skipKernelTC` turns Lean's built-in kernel off for the whole file, so the
declarations reach the environment unchecked and nanoda is the sole checker.
-/
import LeanRs

set_option debug.skipKernelTC true

-- `@[nanoda]` certifies each declaration as it is added; a rejection would be a
-- hard error here (so a green build is a passing nanoda check).
@[nanoda] def double (n : Nat) : Nat := n + n
@[nanoda] theorem double_eq (n : Nat) : double n = n + n := rfl

-- A nested inductive (auxiliary recursors included) checked as a whole module.
inductive Rose where
  | node : List Rose → Rose

def aRose : Rose := .node []

/-- info: nanoda certified 86 declarations -/
#guard_msgs in
#certify_module
