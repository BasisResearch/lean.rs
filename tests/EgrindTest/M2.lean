import Egrind

/-!
# M1.D acceptance: hypotheses and refutation (`False`), kernel-checked

egrind asserts local **equality hypotheses** into egg as ground rewrites, so it closes goals by
congruence-with-hypotheses (grind's core), and closes any goal by **refutation** when a
disequality hypothesis is contradicted. Every close is reconstructed and kernel-checked.
-/

-- Congruence over a hypothesis: `h : a = b` ⊢ `f a = f b`.
example (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := by egrind
example (f g : Nat → Nat) (a b : Nat) (h : a = b) : g (f a) = g (f b) := by egrind

-- Transitivity + congruence, all from hypotheses.
example (f : Nat → Nat) (a b c : Nat) (h1 : a = b) (h2 : b = c) : f a = f c := by egrind

-- Hypothesis + a sourced arithmetic identity together.
example (a b : Nat) (h : a = b) : a * 1 = b := by egrind

-- Refutation: a disequality contradicted by egg making the two sides equal → `False`.
example (f : Nat → Nat) (a b : Nat) (h : a = b) (hne : f a ≠ f b) : False := by egrind

-- Refutation closing a non-`False`, non-equality goal (via `False.elim`).
example (f : Nat → Nat) (a b : Nat) (h : a = b) (hne : f a ≠ f b) (P : Prop) : P := by egrind

-- Reconstructed proofs stay axiom-clean.
theorem egrind_hyp_clean (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := by egrind
#print axioms egrind_hyp_clean
