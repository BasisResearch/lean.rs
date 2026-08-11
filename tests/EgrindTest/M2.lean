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

/-! ## Case splitting on a disjunction hypothesis (M2)

egrind splits on an `Or` hypothesis and closes each branch, combining the per-branch proofs
(`cases` builds the `Or.elim`). Each branch uses the branch's equality via the hypothesis path. -/

-- Refutation under a disjunction: whichever branch holds, a disequality is contradicted.
example (f : Nat → Nat) (a b c : Nat)
    (h : a = b ∨ a = c) (h1 : f a ≠ f b) (h2 : f a ≠ f c) : False := by egrind

-- An equality goal provable in every branch.
example (f : Nat → Nat) (a b : Nat) (h : a = b ∨ a = b) : f a = f b := by egrind

-- Genuinely nested split: both disjunctions must be case-split (2×2 = 4 leaves), each leaf
-- contradicted by a different disequality.
example (g : Nat → Nat → Nat) (x y a b : Nat)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (h1 : g x y ≠ g a a) (h2 : g x y ≠ g a b)
    (h3 : g x y ≠ g b a) (h4 : g x y ≠ g b b) : False := by egrind

theorem egrind_split_clean (f : Nat → Nat) (a b c : Nat)
    (h : a = b ∨ a = c) (h1 : f a ≠ f b) (h2 : f a ≠ f c) : False := by egrind
#print axioms egrind_split_clean

/-! ## Conditional rewriting via one-round E-matching (M2)

egg alone can't apply a *conditional* rewrite (its side condition is opaque to the e-graph).
egrind instead E-matches conditional lemmas against the goal's subterms in Lean, discharges the
side condition (`decide`/assumption), and injects the resulting ground equality as a fact — so
`a * n / n = a` closes via `Nat.mul_div_cancel` with `0 < n` discharged. -/
example (a : Nat) : a * 2 / 2 = a := by egrind
example (a : Nat) : a * 5 / 5 = a := by egrind
example (a b : Nat) (h : a = b) : a * 3 / 3 = b := by egrind   -- condition + hypothesis together
