import Egrind

/-!
# M3 cutsat — grind's integer-linear-arithmetic solver, on the egg-backed shim

These goals close through grind's **vendored, unchanged** cutsat solver
(`Egrind.Grind.Arith.Cutsat`) driven over the shim (`Egrind.Grind.Shim`), with kernel-checked,
egg-oracle-free proofs. The entire cutsat engine — reification, the integer search (tight bounds,
branch/resolve), and Farkas/`Int.Linear` proof reconstruction — runs on the shim. See
`experiments/FINDINGS.md` for the four-layer shim-fidelity cascade this milestone required
(ineq normalization, `@[extern]`/`@[export]` C-symbol renaming, hash-consed variable identity, and
the `le_norm_expr` reflection bridge that lets a *raw* `a ≤ b` be fed without grind's
`Simp.Arith.Int` pre-normalizer).

**Scope (this milestone).** The `≤`-fragment over `Int`: bound conflicts, transitive chains, and
ordering goals proved by refuting their negation (`not_le_norm_expr`). Extending to strict `<`
(`propagateLt`, currently routed through the `ToInt` machinery) and equalities (`processNewEq`) is
the same reflection fix applied to `Lt`/`EqCnstr` — a follow-up of the identical pattern.
-/

open Egrind

/-! ## Bound conflicts and transitive chains over `Int`. -/

theorem cut_bounds (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : False := by
  egrind_cutsat

theorem cut_chain (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c + 1 ≤ a) : False := by
  egrind_cutsat

/-! ## Ordering goal proved by refuting its negation (`Classical.byContradiction`). -/

theorem cut_goal (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  egrind_cutsat

-- Unrelated goal, closed via `False.elim`.
theorem cut_elim (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : (0 : Nat) = 7 := by
  egrind_cutsat

/-! ## Proofs are axiom-clean: an `Int.Linear` Farkas certificate, no egg oracle. -/

#print axioms cut_bounds
#print axioms cut_chain
#print axioms cut_goal

/-! ## Same goal through the integrated `egrind` tactic (cutsat wired into `egrindCore`). -/

theorem cut_bounds_egrind (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : False := by
  egrind

#print axioms cut_bounds_egrind

/-! ## Soundness: satisfiable ordering-hypothesis sets fail cleanly. -/

/-- error: egrind_cutsat: the cutsat solver derived no contradiction -/
#guard_msgs in
example (x : Int) (h : 2 ≤ x) : False := by
  egrind_cutsat

/-- error: egrind_cutsat: the cutsat solver derived no contradiction -/
#guard_msgs in
example (a b : Int) (h1 : a ≤ b) : b ≤ a := by
  egrind_cutsat
