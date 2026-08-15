import Egrind

/-!
# M3 AC — grind's associative-commutative solver, run on the egg-backed shim

These goals close through grind's **vendored, unchanged** Knuth–Bendix completion core
(`Egrind.Grind.AC`) driven over the shim (`Egrind.Grind.Shim`), with kernel-checked, egg-oracle-free
proofs. The AC solver detects the operator from its `Std.Associative`/`Std.Commutative`/… instances,
reifies terms into `AC.Seq`, completes the fed equations into a canonical basis, and refutes a
disequality whose two sides normalize to the same sequence. Every closing proof is built from
`Init.Grind.AC` lemmas — see `experiments/M3_SHIM_DESIGN.md`.
-/

open Egrind

/-! ## Commutativity and associativity: closed purely from the operator's AC instances. -/

theorem ac_comm (a b : Nat) : a + b = b + a := by
  egrind_ac

theorem ac_assoc_comm (a b c : Nat) : (a + b) + c = c + (b + a) := by
  egrind_ac

-- Deeper reassociation + reordering.
theorem ac_reassoc (a b c d : Nat) : a + (b + (c + d)) = d + (c + (b + a)) := by
  egrind_ac

/-! ## Rewriting modulo AC: an equality hypothesis feeds the basis. -/

-- `a + b = c` lets `d + (b + a)` complete to `d + c`. Note `c` is atomic — it becomes an AC
-- variable only because it also appears as an operand of `+` in the goal.
theorem ac_rewrite (a b c d : Nat) (h : a + b = c) : d + (b + a) = d + c := by
  egrind_ac

/-! ## Refutation: a disequality hypothesis collapses under completion. -/

theorem ac_refute (a b : Nat) (h : a + b ≠ b + a) : False := by
  egrind_ac

-- Unrelated goal: refutation closes it via `False.elim`.
theorem ac_refute_elim (a b : Nat) (h : a + b ≠ b + a) : (0 : Nat) = 5 := by
  egrind_ac

/-! ## Associative-only (non-commutative) operator: the A-only completion path. -/

-- The operator carries only `Std.Associative` (supplied as a local instance), so completion runs
-- the non-commutative superposition/simplification path.
theorem ac_assoc_only (op : Nat → Nat → Nat) [Std.Associative op] (a b c : Nat) :
    op (op a b) c = op a (op b c) := by
  egrind_ac

/-! ## Proofs are axiom-clean: no egg oracle, only `Init.Grind.AC` lemmas + the standard axioms. -/

#print axioms ac_comm
#print axioms ac_assoc_comm
#print axioms ac_rewrite
#print axioms ac_refute

/-! ## Same goals through the integrated `egrind` tactic (AC wired into `egrindCore`). -/

theorem ac_comm_egrind (a b : Nat) : a + b = b + a := by
  egrind

theorem ac_rewrite_egrind (a b c d : Nat) (h : a + b = c) : d + (b + a) = d + c := by
  egrind

/-! ## Neutral element on a concrete operator: `max`'s identity `0` (from `LawfulIdentity max 0`)
must unify with the goal's own `0` through the shim's hash-cons — the `grind_ac_1`/`grind_ac_3`
neutral-element closures. -/

theorem ac_max_neutral (a b c : Nat) :
    max a (max b c) = max (max b 0) (max a c) := by
  egrind only

#print axioms ac_comm_egrind

/-! ## Soundness: satisfiable / underivable goals fail cleanly (the solver refutes only real
disequalities; it never closes a goal AC cannot justify). -/

/-- error: egrind_ac: the AC solver derived no contradiction -/
#guard_msgs in
example (a b : Nat) : a + b = a := by
  egrind_ac

/-- error: egrind_ac: the AC solver derived no contradiction -/
#guard_msgs in
example (a b : Nat) (h : a + b = b + a) : False := by
  egrind_ac
