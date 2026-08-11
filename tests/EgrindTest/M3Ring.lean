import Egrind

/-!
# M3 CommRing — grind's commutative-ring (Gröbner/Buchberger) solver, on the egg-backed shim

These goals close through grind's **vendored, unchanged** commutative-ring solver
(`Egrind.Grind.Arith.CommRing`) driven over the shim (`Egrind.Grind.Shim`), with kernel-checked,
egg-oracle-free proofs. The solver runs grind's own structure detection to synthesize the
`CommRing`/`IsCharP`/… instances for the operand type, reifies terms into polynomials, completes the
fed equations into a Gröbner basis by superposition, and refutes a disequality whose `lhs - rhs`
polynomial reduces to `0`. Every closing proof is a polynomial certificate built from
`Init.Grind.Ring` lemmas — see `experiments/M3_SHIM_DESIGN.md`.
-/

open Egrind

/-! ## Ring identities: closed by polynomial normalization (no hypotheses). -/

theorem ring_distrib (a b c : Int) : a * (b + c) = a * b + a * c := by
  egrind_ring

theorem ring_square (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  egrind_ring

theorem ring_diff_squares (a b : Int) : (a + b) * (a - b) = a * a - b * b := by
  egrind_ring

theorem ring_pow (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  egrind_ring

theorem ring_cube (a b : Int) : (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by
  egrind_ring

/-! ## Rewriting from ring-equation hypotheses (the fed equations enter the basis). -/

theorem ring_hyp_cong (a b c : Int) (h : a = b) : a * c = b * c := by
  egrind_ring

theorem ring_hyp_subst (x y : Int) (h : x = y + 1) : x * x = y * y + 2 * y + 1 := by
  egrind_ring

/-! ## Refutation: an inconsistent ring hypothesis set closes any goal. The sides are ring-operator
applications, so their atoms are internalized as ring variables and the two equations' difference
reduces to the constant `1 = 0`. -/

theorem ring_refute (a b : Int) (h1 : a + b = 1) (h2 : a + b = 2) : False := by
  egrind_ring

/-! ## Proofs are axiom-clean: a polynomial certificate over `Init.Grind.Ring`, no egg oracle. -/

#print axioms ring_distrib
#print axioms ring_square
#print axioms ring_pow
#print axioms ring_hyp_subst

/-! ## Same goals through the integrated `egrind` tactic (CommRing wired into `egrindCore`). -/

theorem ring_square_egrind (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  egrind

#print axioms ring_square_egrind

/-! ## Works over any commutative ring, not just `Int`. -/

theorem ring_generic {α : Type} [Lean.Grind.CommRing α] (a b : α) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  egrind_ring

/-! ## Soundness: non-identities / satisfiable hypotheses fail cleanly. -/

/-- error: egrind_ring: the CommRing solver derived no contradiction -/
#guard_msgs in
example (a b : Int) : a * b = a + b := by
  egrind_ring

/-- error: egrind_ring: the CommRing solver derived no contradiction -/
#guard_msgs in
example (a b c : Int) (h : a = b) : a * c = c := by
  egrind_ring
