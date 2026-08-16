import Egrind

/-!
# M9 — theory breadth: the Nat→Int bridge, truncated subtraction, structure eta

- **Nat→Int bridge**: every `Nat` arithmetic fact is mirrored into `Int` (grind's `toInt`
  route), normalized to linear form, and handed to the integer solvers — `Nat` bounds reasoning
  happens where cutsat/linarith live.
- **Truncated `Nat` subtraction**: conditional identities (`Nat.sub_add_cancel`, …) carry the
  `-`-containing facts the homomorphism can't lift.
- **Structure eta**: a projected variable of a single-constructor structure destructures
  (`x ↦ ⟨x.1, …⟩`), so componentwise facts (e.g. `Fin`'s bound) reach the solvers.
-/

/-! ## Nat bounds through the Int bridge -/

theorem m9_nat_bounds (x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ 0) : False := by
  egrind

theorem m9_nat_chain (a b c : Nat) (h1 : a < b) (h2 : b < c) : a + 2 ≤ c := by
  egrind

theorem m9_nat_parity (x y : Nat) (h1 : x + x = y) (h2 : y = 1) : False := by
  egrind

/-! ## Truncated subtraction via the conditional identities -/

theorem m9_nat_sub (a b : Nat) (ha : 1 ≤ a) : (a - 1 + 1) * b = a * b := by
  egrind

theorem m9_nat_pow_add (a b c : Nat) (h : a = b + c) :
    2 ^ a = 2 ^ b * 2 ^ c := by
  egrind

/-! ## Structure eta: `Fin`'s bound reaches the integer solvers after destructuring -/

theorem m9_fin_bound (n : Nat) (i : Fin n) (h : n ≤ i.val) : False := by
  egrind

/-! ## Structure projections through in-graph rewrites (`Prod.fst_swap` + proj-of-ctor) -/

theorem m9_prod_fst_swap (p : Nat × Bool) : (Prod.swap p).1 = p.2 := by
  egrind

theorem m9_prod_snd_swap (p : Nat × Bool) : (Prod.swap p).2 = p.1 := by
  egrind

/-! ## Subtype property extraction: a projected `t : {x // P x}` yields `t.property`, so a goal that
follows from the property closes (`grind_clear_error`). -/

def m9pos (as : List Nat) : { xs : List Nat // ∀ a, a ∈ xs → a > 0 } :=
  match as with
  | [] => ⟨[], by egrind⟩
  | _ :: as => ⟨(m9pos as).1, by egrind⟩

/-! ## M11 oracle + M8 equality-instance export → CommRing (`grind_issue_9125`): the conditional
`ih` E-matches (its `< n+1+1` premise discharged by cutsat), derives the symmetry `PP … = PP …`,
which the M8 export hands to the ring solver as a hypothesis, closing the coefficient identity. -/

theorem m9_ih_symmetry_ring {R : Type} [Lean.Grind.CommRing R] (PP : Nat → R → R → R) (n m : Nat)
    (ih : ∀ m' < n + 1 + 1, ∀ (x y : R), PP m' x y = PP m' y x) (hm : m < n.succ.succ) (x y : R) :
    ((x + y) ^ 2 - 1) * (y + 1) * (x + 1) * PP m (y + 2) (x + 2) =
    ((y + x) ^ 2 - 1) * (x + 1) * (y + 1) * PP m (x + 2) (y + 2) := by
  egrind

/-! ## Structure eta on non-variable terms: components equal ⇒ structures equal
(`grind_etaStruct`; the eta identity `t = ⟨t.1, t.2⟩` feeds egg's congruence). -/

opaque m9f2 (a : Nat) : Nat × Bool

theorem m9_prod_eta (a b : Nat) :
    (m9f2 a).1 = (m9f2 b).1 → (m9f2 a).2 = (m9f2 b).2 → m9f2 a = m9f2 b := by
  egrind

/-! ## egg↔solver bridge: a `@[grind ext]` structure equality reduces to projection components,
each normalized by the structure's `@[grind]` projection equations, then closed by the module
solver (`grind_9485`). -/

structure M9Wrap (G : Type) where p : G

@[ext, grind ext] theorem m9wrap_ext {G} {f g : M9Wrap G} (h : f.p = g.p) : f = g := by
  cases f; subst h; rfl

instance {G} [Add G] : Add (M9Wrap G) where add f g := ⟨f.p + g.p⟩
@[grind] theorem m9wrap_add_p {G} [Add G] (f g : M9Wrap G) : (f + g).p = f.p + g.p := rfl

theorem m9_wrap_add_assoc {G} [Lean.Grind.IntModule G] (f g h : M9Wrap G) :
    f + g + h = f + (g + h) := by
  egrind

/-! ## Div/mod via the omega-style defining constraints -/

theorem m9_mod_conflict (x : Int) (h : x % 2 = 1) (h2 : x = 4) : False := by
  egrind

theorem m9_mod_parity (n : Int) (h : n % 2 = 0) (h2 : n % 2 = 1) : False := by
  egrind

/-! ## Axiom cleanliness -/

/-- info: 'm9_nat_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m9_nat_bounds

/-- info: 'm9_nat_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms m9_nat_sub

/-! ## `@[grind inj]` injectivity: merged applications yield argument equalities -/

axiom m9f : Nat → Nat
@[grind inj] axiom m9f_inj : Function.Injective m9f

theorem m9_inj (a b : Nat) (h : m9f a = m9f b) (hne : a ≠ b) : False := by
  egrind

/-! ## Tagged aliases and negated order constraints -/

def M9Positive (x : Int) : Prop := 0 < x

@[grind =] theorem m9_positive_iff {x : Int} : M9Positive x ↔ 0 < x := Iff.rfl

theorem m9_negated_order_alias (X : Int → Int) (n : Int)
    (hnonneg : 0 ≤ X n) (hn : ¬M9Positive (X n)) :
    (if n = X n then 0 else 0) + X n = 0 := by
  egrind only [m9_positive_iff]

/-! ## Nullary-sibling constructor clash after E-match (`nil ≠ cons` via a rule RHS)

The nil side surfaces only as the E-matched RHS of `m9map_nil`; seeding `@List.nil`'s sibling
into the distinctness space arms the `nil ≠ cons` clash so the merge refutes. -/

opaque m9map {α β : Type} (f : α → β) (l : List α) : List β
@[grind] axiom m9map_nil {α β : Type} (f : α → β) : m9map f [] = []

theorem m9_nil_cons_clash {α β : Type} (f : α → β) (b : β) (l : List β) :
    m9map f [] = b :: l → False := by
  egrind

-- `m9map_nil` is the user-declared axiom the proof legitimately uses; no egg oracle appears.
/-- info: 'm9_nil_cons_clash' depends on axioms: [m9map_nil] -/
#guard_msgs in #print axioms m9_nil_cons_clash

/-! ## Bound-premise discharge through a derived equality (chained conditional-equational E-match)

`Array.getElem_set_ne`'s bound premise `j < (as.set i₁ v₁).size` closes only through the derived
`size_set` equality `(as.set i₁ v₁).size = as.size` (in egg, not the context); the egg-backed
order discharge composes it with the `j < as.size` hypothesis, letting the two-level `set` chain
propagate. -/

theorem m9_getElem_set_chain (as : Array Nat) (v₁ v₂ : Nat) (i₁ i₂ j : Nat)
    (hi1 : i₁ < as.size) (hi2 : i₂ < (as.set i₁ v₁ hi1).size)
    (hne1 : i₁ ≠ j) (hne2 : i₂ ≠ j)
    (hj : j < ((as.set i₁ v₁ hi1).set i₂ v₂ hi2).size) (ha : j < as.size) :
    ((as.set i₁ v₁ hi1).set i₂ v₂ hi2)[j] = as[j] := by
  egrind [Array.size_set, Array.getElem_set_self, Array.getElem_set_ne]

/-- info: 'm9_getElem_set_chain' depends on axioms: [propext] -/
#guard_msgs in #print axioms m9_getElem_set_chain
