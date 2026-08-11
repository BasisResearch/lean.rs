import Egrind

/-!
# M2 remainder: saturating in-loop E-matching, forward rules, multi-pattern triggers

Beyond M1's single-shot close, `egrind` now *saturates*: it drives the persistent `EGraph`
handle across rounds, E-matching the theorems egg's static-rewrite model can't take — conditional
equations and **forward** (`→`) rules — in Lean, asserting each ground instance (with its real
proof) into the e-graph, until closure or a fixpoint. Every proof stays kernel-checked and
`#print axioms`-clean.
-/

open Egrind

/-! ## Forward rules (`→`) and multi-pattern triggers

A forward rule fires when its premises match — binding pattern variables *across several
hypotheses* (multi-pattern). The conclusion is established by forward-to-`True`: egrind asserts
`concl = True` and closes a bare propositional goal with `of_eq_true`. Transitivity of an
abstract relation is the canonical case: two premises `Rel a b`, `Rel b c` jointly bind `a b c`. -/

axiom Rel : Nat → Nat → Prop
@[grind] axiom rel_trans (a b c : Nat) : Rel a b → Rel b c → Rel a c

-- Multi-pattern forward: `rel_trans` triggers on the two hypotheses, binding `a b c`; the
-- conclusion `Rel a c` is closed by forward-to-`True`.
example (a b c : Nat) (h1 : Rel a b) (h2 : Rel b c) : Rel a c := by egrind

-- Forward **chaining** across rounds: round 1 derives `Rel a c`, which (as a derived fact) lets
-- `rel_trans` fire again with `h3 : Rel c d` to derive `Rel a d`.
example (a b c d : Nat) (h1 : Rel a b) (h2 : Rel b c) (h3 : Rel c d) : Rel a d := by egrind

theorem egrind_fwd_clean (a b c : Nat) (h1 : Rel a b) (h2 : Rel b c) : Rel a c := by egrind
-- No egg oracle: only `Rel`/`rel_trans` (this test's own abstract relation) and `propext`
-- (inherent to forward-to-`True`'s `Prop ↔ True` step, via `eq_true`/`of_eq_true` — a core Lean
-- axiom grind relies on too).
#print axioms egrind_fwd_clean

/-! ## Saturating chains of conditional equations

A conditional-equation instance derived in one round introduces new terms that trigger further
instances, closing goals that a single E-match round could not. -/

-- Two independent cancellations, then the outer one — chained conditional rewriting.
example (a : Nat) : (a * 2 / 2) * 3 / 3 = a := by egrind

-- Conditional cancellation composed with a hypothesis, under nesting.
example (a b : Nat) (h : a = b) : (a * 4 / 4) * 2 / 2 = b := by egrind
