import Egrind

/-!
# M0 acceptance: `by egrind` under plain `lake build`

These goals compile as part of `lake build` (the `EgrindTests` lib), which is the M0 packaging
acceptance: a downstream module drives the Rust/egg FFI at elaboration time — reify → egg
e-graph → e-class check → kernel-checked close — with no hand-run `lean --load-dynlib`.

M0 closes only the *congruence-trivial* case (egg merges the sides with no rewrite; the sound
proof is `rfl`, checked by the kernel). Equational-rewrite reconstruction is M1.
-/

-- Pure congruence: structurally identical after reification, closed by a checked `rfl`.
example (a : Nat) : a = a := by egrind
example (a b : Nat) : a + b = a + b := by egrind
example (f : Nat → Nat) (x : Nat) : f x = f x := by egrind
example (a b c : Nat) : a * b + c = a * b + c := by egrind

-- The DB-read prototype: print the `@[grind]` E-match patterns grind would use on this goal,
-- read from grind's live database via its public API (no `@[egg]` attribute). Diagnostic only,
-- so we follow it with the actual close.
example (a b : Nat) : a + b = a + b := by
  egrind_db
  egrind

-- The M0 proofs are kernel-checked and carry **no egg-specific axiom** — `egrind` closes via a
-- checked `rfl`, so this is as clean as `rfl` itself (`#print axioms` introduces none).
theorem egrind_congr_clean (f : Nat → Nat) (x : Nat) : f x = f x := by egrind
#print axioms egrind_congr_clean

-- False goals fail cleanly (no crash, no unchecked close): egg puts the two sides in distinct
-- e-classes and `egrind` reports that rather than closing. Asserted with `#guard_msgs`.
/-- error: egrind: egg could not prove the sides equal (distinct e-classes)
  LHS = 1
  RHS = 2 -/
#guard_msgs in
example : (1 : Nat) = 2 := by egrind
