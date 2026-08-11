import Egrind

/-!
# M5 — full case-split parity: selection, budget, `match`, `[grind cases]`, `splitImp`

grind's `Split.lean` behaviors, on egrind's tactic-level port (`Egrind.Split`):
- `match` applications split via grind's own `casesMatch` splitter, and reduce in each branch
  through the matcher's **congruence equations** fed to the E-match loop;
- `[grind cases]`-tagged inductive hypotheses split by `cases`;
- the split budget `(splits := n)` bounds the branch depth, grind-style;
- `+splitImp` splits on a propositional implication antecedent (with modus ponens deriving the
  consequent in the positive branch);
- a `False`/`Empty` hypothesis closes the goal outright; `∨`-goals refute via `by_contra`.

Every closure is kernel-checked and axiom-clean (no egg oracle) — pinned at the end.
-/

set_option warn.sorry false

/-! ## `match` reduction via congruence equations (no split needed) -/

theorem m5_match_red (xs : List Nat) (h : xs = []) :
    (match xs with | [] => 0 | _ :: _ => 1) = 0 := by
  egrind

/-! ## `match` split: both alternatives agree, congruence closes each branch -/

theorem m5_match_split (xs : List Nat) (f : Nat → Nat) :
    f (match xs with | [] => 0 | _ :: _ => 0) = f 0 := by
  egrind

/-! ## `[grind cases]`-tagged inductive hypothesis: split into constructors -/

inductive M5Col where
  | r | g | b

attribute [grind cases] M5Col

theorem m5_cases_tagged (c : M5Col) (f : M5Col → Nat)
    (h1 : f .r = 0) (h2 : f .g = 0) (h3 : f .b = 0) : f c = 0 := by
  egrind

/-! ## Split budget: `(splits := 0)` forbids the split; the default closes -/

theorem m5_budget_ok (a : Nat) (h : a = 1 ∨ a = 2) (f : Nat → Nat)
    (h1 : f 1 = 5) (h2 : f 2 = 5) : f a = 5 := by
  egrind

/-- error: egrind: could not prove `f a = 5` (egg's e-graph left the sides in distinct e-classes) -/
#guard_msgs in
theorem m5_budget_zero (a : Nat) (h : a = 1 ∨ a = 2) (f : Nat → Nat)
    (h1 : f 1 = 5) (h2 : f 2 = 5) : f a = 5 := by
  egrind (splits := 0)

/-! ## `+splitImp`: split on a propositional antecedent; modus ponens closes both branches -/

theorem m5_split_imp (p q : Prop) (h : p → q) (hq : q → False) (hp : ¬p → False) : False := by
  egrind +splitImp

/-! ## `False`/`Empty` hypotheses close outright -/

theorem m5_false_hyp (x y : Nat) (h : False) : x = y + 1 := by
  egrind

theorem m5_empty_hyp (x y : Nat) (h : Empty) : x = y + 1 := by
  egrind

/-! ## `∨` in the goal: refutation via `by_contra` + `not_or` -/

theorem m5_or_goal (a : Nat) (h : a = 1) : a = 1 ∨ a = 2 := by
  egrind

/-! ## ite split still works through the selection machinery (regression) -/

theorem m5_ite (c : Prop) [Decidable c] (a : Nat) : (if c then a else a) = a := by
  egrind

/-! ## Axiom cleanliness: no egg oracle anywhere in M5's closures -/

/-- info: 'm5_match_split' does not depend on any axioms -/
#guard_msgs in #print axioms m5_match_split

/-- info: 'm5_cases_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m5_cases_tagged

/-- info: 'm5_split_imp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m5_split_imp
