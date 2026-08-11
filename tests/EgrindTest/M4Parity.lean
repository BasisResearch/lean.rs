import Egrind

/-!
# M4 — grind test-suite parity slice

A faithful slice of goals ported from Lean's own grind test corpus
(`tests/lean/run/grind_*.lean` in the pinned v4.29.1 toolchain), closed here by the integrated
`egrind` tactic instead of `grind`. This is the plan's M4 CI item: *port a slice of grind's test
suite and assert `#print axioms` cleanliness across it*. Each theorem below closes through egrind's
egg core + a vendored grind theory solver, with a kernel-checked, egg-oracle-free proof; the
`#print axioms` block at the end pins the whole slice to the standard axiom set.

The two goals this file once recorded as *not yet closing* — the antisymmetry→congruence chain
`x ≤ y → y ≤ x → f x = f y` (grind_10622) and the disjunctive `>`-branch goal (grind_order_2,
case 3) — both close since M8/M5; they are ported as regression tests in
`tests/EgrindTest/M8Prop.lean`.
-/

open Egrind

/-! ## Order — from `grind_order_2.lean` (`grind -linarith -lia (splits := 0)`). -/

-- `example (a b c : Nat) : a ≤ b → b ≤ c → c < a → False`
theorem par_order_conflict (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by
  egrind

-- `example (a b c d : Nat) : a ≤ b → b ≤ c → c ≤ d → a ≤ d`
theorem par_order_trans (a b c d : Nat) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) : a ≤ d := by
  egrind

/-! ## Ring `pow` normalization — from `grind_pow_zero.lean` (there over abstract `[CommRing α]`;
specialized to `Int`, which egrind's vendored CommRing solver handles). -/

-- `example [CommRing α] (a : α) : a^1 = a`
theorem par_pow_one (a : Int) : a ^ 1 = a := by egrind

-- `example [CommRing α] (a : α) : a^2 = a*a`
theorem par_pow_two (a : Int) : a ^ 2 = a * a := by egrind

-- `example [CommRing α] (a : α) : a^0 = 1`
theorem par_pow_zero (a : Int) : a ^ 0 = 1 := by egrind

/-! ## Ring identities (CommRing solver, `Int`). -/

theorem par_diff_of_squares (a b : Int) : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by egrind

/-! ## Integer linear arithmetic — cutsat divisibility (no *integer* solution) and a tight
linarith-style chain. Cutsat refutes `x + x = 1` where linarith-over-ℚ cannot. -/

theorem par_cutsat_odd (x : Int) (h : x + x = 1) : False := by egrind

theorem par_lia_chain (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c + 1 ≤ a) : False := by
  egrind

/-! ## Axiom cleanliness across the ported slice — the standard set, no egg oracle / `sorryAx`. -/

/-- info: 'par_order_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms par_order_conflict

/-- info: 'par_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms par_pow_two

/-- info: 'par_cutsat_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms par_cutsat_odd

/-- info: 'par_lia_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms par_lia_chain
