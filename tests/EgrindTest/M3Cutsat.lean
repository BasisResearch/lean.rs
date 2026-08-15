import Egrind

/-!
# M3 cutsat — grind's integer-linear-arithmetic solver, on the egg-backed shim

These goals close through grind's **vendored, unchanged** cutsat solver
(`Egrind.Grind.Arith.Cutsat`) driven over the shim (`Egrind.Grind.Shim`), with kernel-checked,
egg-oracle-free proofs. The entire cutsat engine — reification, the integer search (tight bounds,
divisibility, branch/resolve), and `Int.Linear` Farkas/certificate proof reconstruction — runs on
the shim. See `experiments/FINDINGS.md` for the shim-fidelity cascade this required: `@[extern]`/
`@[export]` C-symbol renaming, hash-consed variable identity, the `le_norm_expr`/`not_le_norm_expr`
reflection bridge (`.coreExpr`) that lets a *raw* `a ≤ b` be fed without grind's `Simp.Arith.Int`
pre-normalizer, term internalization before equality feeding, and an `a < b ↦ a+1 ≤ b` conversion.
-/

open Egrind

/-! ## `≤` bound conflicts and transitive chains over `Int`. -/

theorem cut_bounds (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : False := by
  egrind_cutsat

theorem cut_chain (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c + 1 ≤ a) : False := by
  egrind_cutsat

/-! ## Strict `<` (converted to `a+1 ≤ b`). -/

theorem cut_lt_conflict (x : Int) (h1 : 0 < x) (h2 : x < 1) : False := by
  egrind_cutsat

theorem cut_lt_antisymm (a b : Int) (h1 : a < b) (h2 : b < a) : False := by
  egrind_cutsat

/-! ## Equalities — including cutsat's integer-unique power: `2*x = 1` has no *integer* solution
(linarith over ℚ cannot refute it; cutsat can, via divisibility). -/

theorem cut_two_x_eq_one (x : Int) (h : 2 * x = 1) : False := by
  egrind_cutsat

theorem cut_odd (x : Int) (h : x + x = 1) : False := by
  egrind_cutsat

/-! ## Goals proved by refuting their negation. -/

theorem cut_goal_le (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  egrind_cutsat

theorem cut_goal_lt (a b : Int) (h1 : a < b) : a < b + 1 := by
  egrind_cutsat

-- Unrelated goal, closed via `False.elim`.
theorem cut_elim (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : (0 : Nat) = 7 := by
  egrind_cutsat

/-! ## Proofs are axiom-clean: an `Int.Linear` certificate, no egg oracle. -/

#print axioms cut_bounds
#print axioms cut_lt_conflict
#print axioms cut_two_x_eq_one
#print axioms cut_goal_le

/-! ## Same goal through the integrated `egrind` tactic (cutsat wired into `egrindCore`). -/

theorem cut_two_x_eq_one_egrind (x : Int) (h : 2 * x = 1) : False := by
  egrind

theorem cut_nat_triangular_step (k : Nat) :
    k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
  egrind

theorem cut_sum_range (n : Nat) :
    (List.range (n + 1)).sum = n * (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ k ih => egrind [List.range_succ]

theorem cut_commring_instance_spelling (a b : Int)
    (h₁ : 2 ∣ a * b) (h₂ : 2 ∣ 2 * b * a + 1 - a * b) : False := by
  egrind

#print axioms cut_two_x_eq_one_egrind

/-! ## Variable-divisor value inference: a `_ % d` with a *variable* `d` whose bounds pin it to a
constant is closed by inferring `d = c` and substituting (`grind_linearize`). -/

theorem cut_var_divisor (a b c d : Nat) :
    b > 1 → d = 1 → b ≤ d + 1 → a % b = 1 → a = 2 * c → False := by
  egrind

/-! ## Soundness: satisfiable hypothesis sets fail cleanly. -/

/-- error: egrind_cutsat: the cutsat solver derived no contradiction -/
#guard_msgs in
example (x : Int) (h : 2 ≤ x) : False := by
  egrind_cutsat

/-- error: egrind_cutsat: the cutsat solver derived no contradiction -/
#guard_msgs in
example (x : Int) (h : 2 * x = 4) : False := by
  egrind_cutsat
