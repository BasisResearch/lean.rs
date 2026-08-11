import Egrind

/-!
# M4 — grind-style solver-disable flags (`grind -ring -ac …` parity)

`egrind` accepts `-order`, `-ac`, `-ring`, `-linarith`, `-lia` to turn individual vendored theory
solvers off (all on by default), mirroring the flags that appear throughout grind's own test corpus
(e.g. `grind -linarith -lia`, `grind -ring -ac -linarith`). Flags compose with the egg runaway caps.
Disabling a solver is sound — egrind simply tries fewer closers.
-/

open Egrind

/-! ## Disabling *irrelevant* solvers still closes (the needed one stays on). -/

-- Order conflict with linear arith off (cf. `grind -linarith -lia`): the Order solver closes it.
theorem flag_order_only (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by
  egrind -linarith -lia

-- Cutsat divisibility with ring/ac/linarith off (cf. `grind -ring -ac -linarith`): `lia` closes it.
theorem flag_lia_only (x : Int) (h : x + x = 1) : False := by
  egrind -ring -ac -linarith -order

-- Flags compose with caps.
theorem flag_with_caps (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c + 1 ≤ a) : False := by
  egrind (iters := 500) -ring -ac -order

/-! ## The egg core (`trySaturateClose`) is independent of the theory-solver flags: a pure
congruence goal closes even with *every* theory solver disabled. -/

theorem flag_all_off_egg_core (a b : Nat) (f : Nat → Nat) (h : a = b) : f a = f b := by
  egrind -order -ac -ring -linarith -lia

/-! ## Disabling the *needed* solver makes the goal fail — the flag genuinely bites. -/

-- (M6 note: the old goal here, `(a+b)^2 = a^2 + 2ab + b^2`, is now closed by grind's
-- *normalizer* (`Simp.Arith`) before any solver runs — matching grind — so the `-ring` bite
-- test uses a substitution goal only the Gröbner engine closes.)
theorem flag_ring_on (x y : Int) (h : x = y + 1) : x * x = y * y + 2 * y + 1 := by
  egrind

/-- error: egrind: could not prove `x * x = y * y + 2 * y + 1` (egg's e-graph left the sides in distinct e-classes) -/
#guard_msgs in
example (x y : Int) (h : x = y + 1) : x * x = y * y + 2 * y + 1 := by
  egrind -ring
