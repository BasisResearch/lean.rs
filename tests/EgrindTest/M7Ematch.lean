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

/-! ## Dependent local specialization after equality substitution -/

opaque m7Dep (a : Array Bool) (i : Nat) (h : i < a.size) : Bool

theorem m7_dependent_local (a b : Array Bool) (i : Nat) (p : Prop)
    (h : p ∨ ∀ hi : i < a.size, m7Dep a i hi)
    (hb : i < b.size) (hab : a = b) (hnp : ¬p) : m7Dep b i hb := by
  egrind

/-! ## Tagged recursive equations match successor syntax reached through `n + 1` -/

opaque m7RecG : Nat → Nat

@[grind] def m7RecF (n : Nat) :=
  match n with
  | 0 => 10
  | k + 1 => m7RecG (m7RecF k)

theorem m7_tagged_recursion (y a : Nat)
    (h : m7RecF (y + 1) = a) : a = m7RecG (m7RecF y) := by
  egrind

/-! ## Heterogeneous DB instances survive matching and bridge graph equalities -/

opaque m7VApp (xs : Vector α n) (ys : Vector α m) : Vector α (n + m) :=
  Vector.append xs ys

@[grind =] theorem m7_vapp_assoc (a : Vector α n) (b : Vector α m)
    (c : Vector α k) : m7VApp a (m7VApp b c) ≍ m7VApp (m7VApp a b) c := by
  sorry

theorem m7_heq_bridge (a : Vector α n) (b : Vector α m) (c : Vector α k)
    (x1 : Vector α (n + m)) (x2 : Vector α ((n + m) + k))
    (x3 : Vector α (m + k)) (x4 : Vector α (n + (m + k)))
    (h1 : x1 = m7VApp a b) (h2 : x2 = m7VApp x1 c)
    (h3 : x3 = m7VApp b c) (h4 : x4 = m7VApp a x3) : x2 ≍ x4 := by
  egrind

/-! ## Subsingleton and local HEq closure -/

theorem m7_decidable_subsingleton (p : Prop) (h1 h2 : Decidable p) : h1 = h2 := by
  egrind

theorem m7_decidable_heq (p q : Prop) (h1 : Decidable p) (h2 : Decidable (p ∧ q))
    (h : p ↔ q) : h1 ≍ h2 := by
  egrind

theorem m7_local_heq_prop_eq (a1 a2 : α) (b1 b2 : β)
    (h1 : a1 ≍ b1) (h2 : a2 ≍ b2) : (a1 = a2) = (b2 = b1) := by
  egrind

theorem m7_cast_eq_heq (h : α = β) (a : α) (b : β)
    (hab : h ▸ a = b) : a ≍ b := by
  egrind

theorem m7_beq_symmetric_clash {alpha : Type u} [BEq alpha] [LawfulBEq alpha]
    (x : Nat) (a b : alpha)
    (h1 : x = if a == b then 2 else 1)
    (h2 : x = if b == a then 1 else 2) : False := by
  egrind

def M7Matrix (m n alpha : Type) : Type := m → n → alpha

theorem m7_target_dependent_eq (o : Type) (m n : o → Type) (alpha : Type)
    (M : (i : o) → M7Matrix (m i) (n i) alpha)
    (ii : o) (ix : n ii) (ji : o) (jx : m ji) (h : ii = ji) :
    M ji jx (cast (congrArg n h) ix) = M ii (cast (congrArg m h.symm) jx) ix := by
  egrind

/-! ## Normalized proposition equality and rule-generated constructor clashes -/

opaque m7Map {α β : Type} : (α → β) → List α → List β

@[grind] axiom m7Map_nil (f : α → β) : m7Map f [] = []

theorem m7_prop_eq_ctor_clash {f : α → β} :
    m7Map f [] = b :: l₂ ↔
      ∃ a l₁, ([] : List α) = a :: l₁ ∧ f a = b ∧ m7Map f l₁ = l₂ := by
  egrind

inductive M7Even : Nat → Prop
  | zero : M7Even 0
  | plusTwo {n} : M7Even n → M7Even (n + 2)

attribute [grind] M7Even.zero M7Even.plusTwo

theorem m7_configured_generation : M7Even 16 := by
  egrind (gen := 9) (ematch := 9)

/-! ## Indexed proposition contradictions and DB-cache invalidation across resets -/

reset_grind_attrs%

opaque M7CacheA : Nat → Prop
opaque M7CacheB : Nat → Prop
opaque M7CacheC : Nat → Prop
@[grind] axiom m7CacheA0 : M7CacheA 0
@[grind] axiom m7CacheB0 : M7CacheB 0
@[grind] axiom m7CacheC0 : M7CacheC 0

theorem m7_cache_warm : M7CacheA 0 := by
  egrind

reset_grind_attrs%

opaque M7Indexed : {n : Nat} → Fin (n + 1) → Prop
@[grind] axiom m7Indexed0 : @M7Indexed n 0

theorem m7_reset_cache_and_indexed_prop (a : Fin 3) : a = 0 → M7Indexed a := by
  egrind

theorem m7_exists_local_witness (p : Nat → Prop) (hx : x < n) (hn : ¬p x) :
    ∃ i, i < n ∧ ¬p i := by
  egrind

@[grind] def M7Bundle (p q : Prop) := p ∧ q

theorem m7_local_forall_materialization (p q : Nat → Prop)
    (h : ∀ x, M7Bundle (p x) (q x)) : q a := by
  egrind

/-! ## Function equalities and reducible constructor endpoints -/

def m7Succ (n : Nat) := n + 1

theorem m7_reducible_injective : Function.Injective m7Succ := by
  egrind

theorem m7_nested_function_equality (x y : Nat)
    (h : (fun (_ : True → Unit) (_ : Unit) => x + 1) =
      (fun _ _ => 1 + y)) : x = y := by
  egrind

/-! ## Recursive equation replay through metadata-wrapped terms -/

@[grind =] def M7RecZero : Nat → Nat
  | 0 => 0
  | n + 1 => M7RecZero n

theorem m7_recursive_equation_replay (n : Nat) (h : M7RecZero n = 0) :
    M7RecZero (n + 1) = 0 := by
  egrind [h]

def M7Beta (n : Nat) : Nat → Nat → Nat
  | a, b => match n with
    | 0 => 0
    | _ + 1 => a + b

theorem m7_constructor_subst_beta (x a b c : Nat)
    (hne : M7Beta x b c ≠ b + c) (hx : x = a + 1) : False := by
  egrind [M7Beta]

theorem m7_target_directed_function_equality (f g h : Nat → Nat → Nat)
    (hne : f 2 3 ≠ 5)
    (hg : g = fun x y => x + y)
    (hgh : g = h) (hfh : f = h) : False := by
  egrind

/-! ## Ground theorem instances feed theory solvers -/

opaque m7Pi : Rat

@[grind] axiom m7PiPos : 0 < m7Pi

theorem m7_explicit_ground_fact : 0 < 2 * m7Pi := by
  egrind only [m7PiPos]

theorem m7_tagged_ground_fact : 0 < 2 * m7Pi := by
  egrind

theorem m7_getElem_append_at_length {l : List α} {a : α} {i : Nat}
    (h : i = l.length) (w) : (l ++ [a])[i]'w = a := by
  egrind

theorem m7_drop_append_singleton_sum (xs : List Nat) (x i : Nat)
    (hi : i < (xs ++ [x]).length) (h : 1 ≤ (xs.drop i).sum + x) :
    1 ≤ ((xs ++ [x]).take (xs ++ [x]).length |>.drop i).sum := by
  egrind

def M7Implies (p q : Prop) : Prop := p → q

theorem m7_explicit_prop_definition (h : p → q) : M7Implies p q := by
  egrind [M7Implies]

/-! ## `grind_pattern` (`.user` kind) rearrangement lemma reaches the egg-rule path and installs
bidirectionally, so egg fires it in the direction the goal needs (`grind_shelf`). -/

opaque m7op : Nat → Nat → Nat
axiom m7op_distrib : ∀ {x y z : Nat}, m7op x (m7op y z) = m7op (m7op x y) (m7op x z)
grind_pattern m7op_distrib => m7op (m7op x y) (m7op x z)

theorem m7_user_pattern_rearrange (a b c : Nat) :
    m7op (m7op a b) (m7op a c) = m7op a (m7op b c) := by
  egrind

/-! ## M11 arithmetic premise oracle: a conditional local hypothesis whose order premise no other
hypothesis matches syntactically (`x < 10` normalizes to `x ≤ 9`) is discharged by linarith/cutsat. -/

theorem m7_cond_ord_premise (PP QQ : Nat → Nat) (a : Nat)
    (ih : ∀ x, x < 10 → PP x = QQ x) (ha : a < 10) (h : QQ a = 5) : PP a = 5 := by
  egrind

/-! ## Proof-argument dropping: `getElem` congruence over equal indices with *different* bound
proofs (`as[i]'h1` vs `as[j]'h2`) fires once `i = j` — the reifier drops proof positions
(`grind_ematch_theorem_activation`, `grind_mark_nested_proofs_bug`). -/

theorem m7_getElem_cong (as : Array Nat) (i j : Nat) (hi : i < as.size) (hj : j < as.size)
    (h : i = j) : as[i] = as[j] := by
  egrind

/-! ## Axiom cleanliness -/

/-- info: 'm7_hyp_cond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m7_hyp_cond

/-- info: 'm7_eclass' depends on axioms: [m7_fg, mf, mg, propext] -/
#guard_msgs in #print axioms m7_eclass

/-- info: 'm7_explicit_ground_fact' depends on axioms: [m7PiPos, propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m7_explicit_ground_fact

/-- info: 'm7_tagged_ground_fact' depends on axioms: [m7PiPos, propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m7_tagged_ground_fact
