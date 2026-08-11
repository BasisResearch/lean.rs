import Egrind

/-!
# M7 — E-matching completeness

Three extensions to egrind's in-loop E-matching:
- **(a) local hypotheses as E-match sources**: a conditional/forward hypothesis
  (`h : ∀ x, 0 < x → f x = x`, `h : ∀ x, P x → Q x`) E-matches exactly like a `@[grind]` lemma,
  its instances justified by `h` itself;
- **(b) stored-pattern matching**: DB theorems match via grind's *stored patterns*
  (multi-pattern, activation by pattern-head symbols) rather than only their conclusion's LHS;
- **(c) e-class E-matching**: egg's own `Pattern::search` finds triggers that exist only
  *inside* the e-graph (e-nodes spanning classes, built by congruence from separate
  hypotheses), invisible to any term-level subterm scan.
-/

set_option warn.sorry false

/-! ## (a) A local conditional-equation hypothesis E-matches like a DB lemma -/

theorem m7_hyp_cond (f : Nat → Nat) (h : ∀ x, 0 < x → f x = x) : f 5 = 5 := by
  egrind

/-! ## (a) A local forward hypothesis chains (with premises from other hypotheses) -/

theorem m7_hyp_fwd (P Q : Nat → Prop) (h : ∀ x, P x → Q x) (hp : P 3) (hq : ¬ Q 3) : False := by
  egrind

/-! ## (b) Stored-pattern matching: a multi-pattern `@[grind]` theorem still fires
(the premise-driven forward path and the stored goal-directed path both run) -/

axiom M7Rel : Nat → Nat → Prop
@[grind] axiom m7rel_trans (a b c : Nat) : M7Rel a b → M7Rel b c → M7Rel a c

theorem m7_stored_multi (a b c d : Nat)
    (h1 : M7Rel a b) (h2 : M7Rel b c) (h3 : M7Rel c d) : M7Rel a d := by
  egrind

/-! ## (c) e-class E-matching: the trigger `mf (mg c)` exists only inside the e-graph,
assembled by congruence from `a = mf b` and `b = mg c` — no goal/hypothesis subterm has that
shape, so only egg's `Pattern::search` can find it and fire the conditional lemma. -/

axiom mf : Nat → Nat
axiom mg : Nat → Nat
@[grind] axiom m7_fg (n : Nat) : 0 < n → mf (mg n) = n

theorem m7_eclass (a b c : Nat) (h0 : 0 < c)
    (h1 : a = mf b) (h2 : b = mg c) (h3 : a ≠ c) : False := by
  egrind

/-! ## Axiom cleanliness -/

/-- info: 'm7_hyp_cond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m7_hyp_cond

/-- info: 'm7_eclass' depends on axioms: [m7_fg, mf, mg, propext] -/
#guard_msgs in #print axioms m7_eclass
