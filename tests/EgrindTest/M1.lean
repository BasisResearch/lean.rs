import Egrind

/-!
# M1 acceptance: egg-backed equational reconstruction, kernel-checked

Goals here need real rewrite steps (commutativity, `*1`, `+0`), not just congruence. `egrind`
drives egg, then reconstructs a proof from egg's explanation chain by replaying it onto the
goal term (`Egrind.Reconstruct`). The kernel checks every one; `#print axioms` stays clean.
-/

set_option trace.Egrind true in
example (a b : Nat) : a * b = b * a := by egrind

example (a b : Nat) : a + b = b + a := by egrind
example (x : Nat) : x * 1 + 0 = x := by egrind
example (p q : Nat) : (p + q) * 1 = q + p := by egrind
example (a b : Nat) : (a * 1) * (b + 0) = b * a := by egrind

-- Reconstructed proofs carry no egg-specific axiom — the kernel checked the replayed chain.
theorem egrind_comm_clean (p q : Nat) : (p + q) * 1 = q + p := by egrind
#print axioms egrind_comm_clean

-- egg can *prove* `a * 2 / 2 = a` (rule `mul-div`), but that rule is conditional (`b ≠ 0`) and
-- has no unconditional Lean lemma yet, so egrind reports it cleanly rather than faking a proof.
-- Sourcing such rules (with their side conditions) from grind's DB is M1.C.
/-- error: egrind reconstruct: no Lean lemma for egg rule `mul-div` (conditional/DB rules are M1.C) -/
#guard_msgs in
example (a : Nat) : a * 2 / 2 = a := by egrind
