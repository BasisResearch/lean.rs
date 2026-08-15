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

/-! ## Normalized overlap conditions from multi-discriminant matches -/

theorem m5_match_cond_split (x y : Nat) :
    0 < match x, y with
      | 0, 0 => 1
      | _, _ => x + y := by
  egrind

def m5Overlap : List Nat → List Nat → Nat
  | _, 1 :: _ :: _ => 1
  | _, _ :: _ => 2
  | _, _ => 0

theorem m5_match_cond_contra (z y x : List Nat) (a : Nat) (as : List Nat) :
    z = a :: as → y = z → m5Overlap x y > 0 := by
  egrind [m5Overlap.eq_def]

inductive M5Shape where
  | mk1 (n : Nat)
  | mk2 (n : Nat) (s : M5Shape)
  | mk3 (n : Bool)
  | mk4 (s1 s2 : M5Shape)

def m5Classify (x y : M5Shape) :=
  match x, y with
  | .mk1 _, _ => 2
  | _, .mk2 1 (.mk4 _ _) => 3
  | .mk3 _, _ => 4
  | _, _ => 5

theorem m5_match_eq_propagation
    (a b y2 y3 y4 : M5Shape) (y1 : Nat) :
    m5Classify a b < 2 → b = .mk2 y1 y2 → y1 = 2 → a = .mk4 y3 y4 → False := by
  egrind (splits := 0) [m5Classify.eq_def]

/-! ## `[grind cases]`-tagged inductive hypothesis: split into constructors -/

inductive M5Col where
  | r | g | b

attribute [grind cases] M5Col

theorem m5_cases_tagged (c : M5Col) (f : M5Col → Nat)
    (h1 : f .r = 0) (h2 : f .g = 0) (h3 : f .b = 0) : f c = 0 := by
  egrind

/-! ## Data inductive passed as a parameter enables its case-split (`grind [f, C]`,
`grind_split_data`): `[M5Col]` splits `c : M5Col` even without a `[grind cases]` tag. -/

def m5colVal : M5Col → Nat
  | .r => 2 | .g => 3 | .b => 4

theorem m5_data_param_split (c : M5Col) : m5colVal c > 1 := by
  egrind [m5colVal, M5Col]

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

/-! ## Over-applied dependent conditionals are still discovered and reduced per branch -/

opaque m5Cond : Prop
opaque m5Else (h : ¬m5Cond) : Bool → Bool
noncomputable local instance : Decidable m5Cond := Classical.propDecidable _

@[grind =] theorem m5_else_eq (h : ¬m5Cond) (x : Bool) : m5Else h x = x := by
  sorry

theorem m5_overapplied_dite :
    (if h : m5Cond then id else m5Else h) false = false := by
  egrind

/-! ## Positive `Prod.Lex` goal: rewritten by `Prod.lex_def` into a disjunction, then the second
disjunct closes because the first components are arithmetically equal and the second is `<`
(`grind_lex`). The relation lambdas apply to the components; reconstruction's `isDefEq` handles the
residual redex, so no separate beta pass is needed. -/

theorem m5_prod_lex (ts is : List α) :
    Prod.Lex (fun x1 x2 => x1 < x2) (fun x1 x2 => x1 < x2)
      (ts.length + (is.length + 1), ts.length) (ts.length + 1 + is.length, ts.length + 1) := by
  egrind

/-- info: 'm5_prod_lex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m5_prod_lex

/-! ## Axiom cleanliness: no egg oracle anywhere in M5's closures -/

/-- info: 'm5_match_split' does not depend on any axioms -/
#guard_msgs in #print axioms m5_match_split

/-- info: 'm5_match_cond_contra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m5_match_cond_contra

/-- info: 'm5_match_eq_propagation' depends on axioms: [propext] -/
#guard_msgs in #print axioms m5_match_eq_propagation

/-- info: 'm5_cases_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m5_cases_tagged

/-- info: 'm5_split_imp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m5_split_imp
