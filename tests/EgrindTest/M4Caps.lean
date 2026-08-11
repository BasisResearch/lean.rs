import Egrind

/-!
# M4 — egg runaway caps as `egrind` tactic options

`egrind` accepts optional caps on egg's saturation `Runner`: `(iters := n)`, `(nodes := n)`,
`(timeout := s)`, in any order. Each overrides egg's default for that dimension; omitting one keeps
the default. Tighter caps are always **sound** — egg saturates less, so egrind proves fewer goals,
never a wrong one. These goals close through the egg-saturation path (`trySaturateClose`) with the
caps applied; proofs stay kernel-checked and egg-oracle-free.
-/

open Egrind

-- A generous explicit cap closes a congruence/equality goal (default path would too).
theorem caps_iters (a b : Nat) (f : Nat → Nat) (h : a = b) : f a = f b := by
  egrind (iters := 1000)

-- Caps compose, in any order.
theorem caps_all (a b : Nat) (f : Nat → Nat) (h : a = b) : f a = f b := by
  egrind (iters := 500) (nodes := 100000) (timeout := 10)

theorem caps_reorder (a b : Nat) (f : Nat → Nat) (h : a = b) : f a = f b := by
  egrind (timeout := 10) (nodes := 100000)

-- Refutation path under a cap.
theorem caps_refute (a b : Nat) (f : Nat → Nat) (h : a = b) (hne : f a ≠ f b) : False := by
  egrind (iters := 200)

-- Bare `egrind` (no caps) still parses and closes — the option list is optional.
theorem caps_none (a b : Nat) (f : Nat → Nat) (h : a = b) : f a = f b := by
  egrind

-- Proofs are axiom-clean under caps: no egg oracle introduced by the option plumbing. (This
-- congruence closure reconstructs to a pure `Eq`-rewrite term, needing no axioms at all.)
/-- info: 'caps_all' does not depend on any axioms -/
#guard_msgs in #print axioms caps_all
