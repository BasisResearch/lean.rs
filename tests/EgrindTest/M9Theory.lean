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

/-! ## Structure eta: `Fin`'s bound reaches the integer solvers after destructuring -/

theorem m9_fin_bound (n : Nat) (i : Fin n) (h : n ≤ i.val) : False := by
  egrind

/-! ## Structure projections through in-graph rewrites (`Prod.fst_swap` + proj-of-ctor) -/

theorem m9_prod_fst_swap (p : Nat × Bool) : (Prod.swap p).1 = p.2 := by
  egrind

theorem m9_prod_snd_swap (p : Nat × Bool) : (Prod.swap p).2 = p.1 := by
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
