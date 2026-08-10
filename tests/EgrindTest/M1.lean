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

-- Goals needing a rule egrind hasn't sourced fail cleanly (no fake proof). `a * 2 / 2 = a` needs
-- a division lemma (conditional: `b ≠ 0`), which egrind doesn't source for M1, so egg leaves the
-- sides apart and egrind reports it.
/-- error: egrind: could not prove `a * 2 / 2 = a` (egg's e-graph left the sides in distinct e-classes) -/
#guard_msgs in
example (a : Nat) : a * 2 / 2 = a := by egrind

/-!
## Sourcing a *user* `@[grind]` lemma (the M1.C payoff)

egrind uses exactly the theorems the user tagged for grind — no `@[egg]` attribute. Here a
user-defined `@[grind]` equation over arbitrary functions is reified into an egg rewrite,
egg uses it, and reconstruction maps the step back to the user's theorem. -/
def foo (n : Nat) := n + 1
def bar (n : Nat) := n + 2

@[grind] theorem foo_bar (n : Nat) : foo (bar n) = bar (foo n) := by
  unfold foo bar; exact Nat.add_right_comm n 2 1

-- egrind picks `foo_bar` out of grind's DB (goal-relevant), rewrites with it, and reconstructs.
theorem egrind_uses_grind_lemma (x : Nat) : foo (bar x) = bar (foo x) := by egrind
#print axioms egrind_uses_grind_lemma  -- clean but for `foo_bar`'s own (axiom-free) proof

-- Two applications, at nested positions — egg finds them, reconstruction replays both.
example (x : Nat) : foo (bar (foo (bar x))) = bar (foo (bar (foo x))) := by egrind
