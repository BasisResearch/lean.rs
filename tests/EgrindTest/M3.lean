import Egrind

/-!
# M3 spike — grind's Order solver, run on the egg-backed shim

These goals close through grind's **vendored, unchanged** Order theory solver (`Egrind.Grind.Order`)
driven over the shim (`Egrind.Grind.Shim`) — the M3-B "`Goal`-over-egg shim" — with kernel-checked,
egg-oracle-free proofs. See `experiments/M3_SHIM_DESIGN.md`.
-/

open Egrind

-- Negative cycle over `Int`: `a ≤ b`, `b ≤ c`, `c < a` is unsatisfiable → `False`.
example (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by
  egrind_order

-- The strict edge can sit anywhere in the cycle.
example (a b c : Int) (h1 : a < b) (h2 : b ≤ c) (h3 : c ≤ a) : False := by
  egrind_order

-- A longer negative cycle.
example (a b c d : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d < a) : False := by
  egrind_order

-- Not a bare `False` goal: refutation closes it via `False.elim`.
example (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : (0 : Nat) = 1 := by
  egrind_order

-- The proofs use no egg oracle — only core + `Init.Grind.Order` lemmas.
theorem m3_neg_cycle (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by
  egrind_order

#print axioms m3_neg_cycle

-- Transitive positive goal: the driver extracts the stored shortest-path proof directly.
theorem m3_trans_le (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  egrind_order

theorem m3_preorder_trans {A : Type} [LE A] [Std.IsPreorder A]
    (a b c : A) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  egrind_order

-- Transitive strict goal.
theorem m3_trans_lt (a b c : Int) (h1 : a < b) (h2 : b ≤ c) : a < c := by
  egrind_order

#print axioms m3_trans_le

-- Same goals through the integrated `egrind` tactic (Order solver wired into egrindCore).
theorem m3_via_egrind (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by
  egrind

theorem m3_trans_via_egrind (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  egrind

#print axioms m3_via_egrind

/-! ## Soundness: satisfiable goals fail cleanly (the solver closes only real cycles). -/

/-- error: egrind_order: the Order solver derived no contradiction -/
#guard_msgs in
example (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : False := by
  egrind_order

/-- error: egrind_order: the Order solver derived no contradiction -/
#guard_msgs in
example (a b c : Int) (h1 : a ≤ b) : a ≤ c := by
  egrind_order

/-! ## egg↔solver equality exchange: a refutation routing through egg's congruence closure. -/

-- `x = y` gives `f x = f y` by egg congruence; only then is `a ≤ f x`, `f y < a` a negative cycle.
theorem m3_exchange (f : Int → Int) (x y a : Int)
    (hxy : x = y) (h1 : a ≤ f x) (h2 : f y < a) : False := by
  egrind_order

-- Same, through the integrated `egrind` tactic.
theorem m3_exchange_egrind (f : Int → Int) (x y a : Int)
    (hxy : x = y) (h1 : a ≤ f x) (h2 : f y < a) : False := by
  egrind

#print axioms m3_exchange

/-! ## Reverse exchange: the solver *derives* an equality (antisymmetry) and hands it back. -/

-- `a ≤ b, b ≤ a ⊢ a = b`: Order's equality propagation (`checkEq` + `eq_of_le_of_le`) derives it.
theorem m3_antisymm (a b : Int) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  egrind_order

theorem m3_antisymm_egrind (a b : Int) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  egrind

theorem m3_done_suffix {a b : Nat} (ha : 1 ≤ a) : (a - 1 + 1) * b = a * b := by
  egrind => done

#print axioms m3_antisymm
