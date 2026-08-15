import Egrind

/-!
# M4 — `only` mode and diagnostics parity

Two grind-parity ergonomics:

* **`egrind only`** suppresses the ambient `@[grind]` equational database — egg saturates with just
  the built-ins and the ground facts (hypotheses), mirroring `grind only`. Goals that need no library
  lemmas still close; it is a way to keep saturation focused (and sound: fewer rules → fewer proofs).
* **Diagnostics.** Setting `trace.Egrind` reports which path closed the goal (the egg core, a named
  theory solver, or a case split), the analogue of grind's trace output.
-/

open Egrind

/-! ## `only`: a congruence goal closes with no ambient `@[grind]` lemmas (just the hypothesis). -/

theorem only_congruence (a b : Nat) (f : Nat → Nat) (h : a = b) : f a = f b := by
  egrind only

-- `only` composes with caps and flags (grind's grammar: config before `only`).
theorem only_with_opts (a b : Nat) (f : Nat → Nat) (h : a = b) : f a = f b := by
  egrind (iters := 200) -lia only

/-! ## Diagnostics: `trace.Egrind` names the closing path. -/

/--
trace: [Egrind] asserting 3 Nat→Int image fact(s)
[Egrind] closed by the Order solver
-/
#guard_msgs in
set_option trace.Egrind true in
theorem diag_order (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by
  egrind

-- (M6 note: a single-hypothesis parity conflict like `x + x = 1` is now refuted by grind's
-- *normalizer* itself; with eager closed substitution, `y = 1` substitutes first and the
-- normalizer refutes the resulting `x + x = 1` directly — cutsat is no longer consulted.)
/--
trace: [Egrind] normalized goal/hypotheses (grind normExt + simprocs)
[Egrind] substituted a closed-equality hypothesis
[Egrind] normalization closed the goal (hypothesis became False)
-/
#guard_msgs in
set_option trace.Egrind true in
theorem diag_cutsat (x y : Int) (h1 : x + x = y) (h2 : y = 1) : False := by
  egrind

/--
trace: [Egrind] asserting 1 Nat→Int image fact(s)
[Egrind] closed via the egg saturation core
-/
#guard_msgs in
set_option trace.Egrind true in
theorem diag_egg_core (a b : Nat) (f g : Nat → Nat) (h : g a = g b) :
    f (g a) = f (g b) := by
  egrind
