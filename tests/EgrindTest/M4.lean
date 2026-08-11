import Egrind

/-!
# M4 — axiom-cleanliness CI gate

The plan's M4 asks CI to **assert `#print axioms` cleanliness (no egg-specific axiom)** across the
solver suite. egrind reconstructs every closure as a kernel-checked term from the vendored solvers'
own `Init.Grind.*` lemmas + egg's replayed explanation — it never introduces a trusted `egg` oracle
axiom. This module turns that into an enforced gate: `#guard_msgs` pins the *exact* axiom set of one
representative theorem per solver, so if any egg-specific axiom (or a `sorryAx`) ever crept in, the
build would fail here.
-/

open Egrind

theorem m4_ac (a b : Nat) : a + b = b + a := by egrind_ac
theorem m4_ring (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by egrind_ring
theorem m4_linarith (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by egrind_linarith
theorem m4_cutsat (x : Int) (h : 2 * x = 1) : False := by egrind_cutsat
theorem m4_order (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by egrind_order

/-- info: 'm4_ac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m4_ac

/-- info: 'm4_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m4_ring

/-- info: 'm4_linarith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m4_linarith

/-- info: 'm4_cutsat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m4_cutsat

/-- info: 'm4_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m4_order
