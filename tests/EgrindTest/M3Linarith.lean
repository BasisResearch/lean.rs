import Egrind

/-!
# M3 linarith — grind's linear-arithmetic solver, on the egg-backed shim

These goals close through grind's **vendored, unchanged** linear-arithmetic solver
(`Egrind.Grind.Arith.Linear`) driven over the shim (`Egrind.Grind.Shim`), with kernel-checked,
egg-oracle-free proofs. The solver runs grind's structure detection to synthesize the ordered-module
instances, reifies the ordering constraints, and runs a Fourier–Motzkin search; a closing proof is a
Farkas-style nonnegative combination over `Init.Grind.Ordered` lemmas — see
`experiments/M3_SHIM_DESIGN.md`.
-/

open Egrind

/-! ## Transitivity and bound combination over `Int`. -/

theorem lin_trans (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  egrind_linarith

theorem lin_trans_strict (a b c : Int) (h1 : a < b) (h2 : b ≤ c) : a < c := by
  egrind_linarith

theorem lin_trans_four (a b c d : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) : a ≤ d := by
  egrind_linarith

/-! ## Refutation of an inconsistent ordering-hypothesis set. -/

theorem lin_refute (a b : Int) (h1 : a ≤ b) (h2 : b < a) : False := by
  egrind_linarith

theorem lin_refute_chain (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by
  egrind_linarith

-- Unrelated goal, closed via `False.elim`.
theorem lin_refute_elim (a b : Int) (h1 : a ≤ b) (h2 : b < a) : (0 : Nat) = 5 := by
  egrind_linarith

/-! ## Proofs are axiom-clean: a Farkas combination over `Init.Grind.Ordered`, no egg oracle. -/

#print axioms lin_trans
#print axioms lin_trans_strict
#print axioms lin_refute
#print axioms lin_refute_chain

/-! ## Same goals through the integrated `egrind` tactic (linarith wired into `egrindCore`). -/

theorem lin_trans_egrind (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  egrind

#print axioms lin_trans_egrind

/-! ## Equality and disequality propagation for additive modules. -/

theorem lin_nat_module_comm (M : Type) [Lean.Grind.NatModule M] (a b : M) :
    a + b = b + a := by
  egrind_linarith

theorem lin_int_module_relation (M : Type) [Lean.Grind.IntModule M] (a b : M)
    (h : a + b = 0) : 3 • a - 7 • b = 9 • a + a := by
  egrind_linarith

theorem lin_nat_module_hypothesis (M : Type) [Lean.Grind.NatModule M] (x y : M)
    (h : x + x = y) (hne : 2 • x ≠ y) : False := by
  egrind_linarith

theorem lin_nat_module_atomic_endpoints (M : Type) [Lean.Grind.NatModule M]
    [Lean.Grind.AddRightCancel M] (x y z : M)
    (hxy : x + z = y) (hxz : x = z) (hne : 2 • x ≠ y) : False := by
  egrind_linarith

theorem lin_reverse_exchange (M : Type) [Lean.Grind.IntModule M] (f : M → Nat)
    (a : Int) (x : M) (h : x - a • x = 0) : f x = f (a • x) := by
  egrind

/-! ## Soundness: satisfiable ordering-hypothesis sets fail cleanly. -/

/-- error: egrind_linarith: the linarith solver derived no contradiction -/
#guard_msgs in
example (a b : Int) (h1 : a ≤ b) : b ≤ a := by
  egrind_linarith

/-- error: egrind_linarith: the linarith solver derived no contradiction -/
#guard_msgs in
example (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : c ≤ a := by
  egrind_linarith
