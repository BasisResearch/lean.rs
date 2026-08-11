import Egrind

/-!
# M8 — propagation + solver↔egg breadth

Two halves:
- **Truth propagation, in-graph.** Every propositional fact is seeded into egg as `P = True`
  (`hn : ¬P` as `P = False`); the `True`/`False` connective rules (`true_and`, `false_or`, …)
  plus egg's congruence then do grind's upward/downward propagation (`Propagate.lean`) — e.g.
  `(a ∨ b) = True` with `a = False` collapses to `b = True` — and a merged `True`/`False`
  pair refutes outright.
- **Reverse solver→egg exchange.** Equalities a solver *derives* without closing (Order's
  antisymmetry `pushEq`) are asserted as hypotheses, so egg's congruence closure and the other
  solvers build on them.

The two goals `tests/EgrindTest/M4Parity.lean` recorded as *not yet closing* both close now
(the antisymmetry→congruence chain via the reverse exchange; the disjunctive `>`-branch goal
via M5's split machinery). All proofs remain kernel-checked and axiom-pinned.
-/

/-! ## M4Parity gap 1 (grind_10622): antisymmetry → congruence -/

theorem m8_antisymm_congr (x y : Nat) (f : Nat → Nat) : x ≤ y → y ≤ x → f x = f y := by
  egrind

/-! ## M4Parity gap 2 (grind_order_2 case 3): disjunctive order goal, `>`-branches -/

theorem m8_disj_order (a b : Nat) : a ≤ 5 → b ≤ 8 → a > 6 ∨ b > 10 → False := by
  egrind

/-! ## Downward propagation: `(a ∨ b) = True`, `a = False` ⟹ `b = True` -/

theorem m8_or_prop (a b : Prop) (h : a ∨ b) (hna : ¬a) (hnb : ¬b) : False := by
  egrind

/-! ## Upward propagation through ∧: components true ⟹ conjunction true -/

theorem m8_and_prop (a b : Prop) (ha : a) (hb : b) (hn : ¬(a ∧ b)) : False := by
  egrind

/-! ## Truth-value clash through congruence: `P x`, `x = y`, `¬P y` -/

theorem m8_congr_clash (P : Nat → Prop) (x y : Nat) (hp : P x) (hxy : x = y) (hn : ¬P y) :
    False := by
  egrind

/-! ## Axiom cleanliness -/

/-- info: 'm8_antisymm_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms m8_antisymm_congr

/-- info: 'm8_congr_clash' depends on axioms: [propext] -/
#guard_msgs in #print axioms m8_congr_clash
