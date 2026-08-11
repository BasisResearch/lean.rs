import Egrind

/-!
# M4 performance harness — `egrind`

8 × 6 = 48 goals that **both** grind and the integrated `egrind` close (order / bound /
cutsat / linarith / ring / AC fragments). Paired with `BenchGrind.lean` (identical goals, the
other tactic) so a clean re-elaboration of each isolates per-goal tactic cost.

**Measure** (the egg FFI is only linked under `lake build`, not the `lean` interpreter):
```
find .lake/build -path '*EgrindTest/BenchEgrind.*' -delete; time lake build EgrindTest.BenchEgrind
```
Subtract `BenchBase` (import-only) as the fixed floor. Measured at N=24 (144 goals):
grind ≈ 2.4 ms/goal, egrind ≈ 34 ms/goal (~14× — a constant factor, dominated by the egg
e-graph round-trip `trySaturateClose` runs on every goal before the theory solvers; not
pathological, and the coarse-grained batch handle keeps FFI off the per-merge hot path). See
`experiments/FINDINGS.md`.
-/
open Egrind
set_option maxHeartbeats 4000000
theorem b_ord_0 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by egrind
theorem b_bnd_0 (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : False := by egrind
theorem b_cut_0 (x : Int) (h : 2 * x = 1) : False := by egrind
theorem b_le3_0 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by egrind
theorem b_ring_0 (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by egrind
theorem b_acN_0 (a b : Nat) : a + b = b + a := by egrind
theorem b_ord_1 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by egrind
theorem b_bnd_1 (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : False := by egrind
theorem b_cut_1 (x : Int) (h : 2 * x = 1) : False := by egrind
theorem b_le3_1 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by egrind
theorem b_ring_1 (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by egrind
theorem b_acN_1 (a b : Nat) : a + b = b + a := by egrind
theorem b_ord_2 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by egrind
theorem b_bnd_2 (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : False := by egrind
theorem b_cut_2 (x : Int) (h : 2 * x = 1) : False := by egrind
theorem b_le3_2 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by egrind
theorem b_ring_2 (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by egrind
theorem b_acN_2 (a b : Nat) : a + b = b + a := by egrind
theorem b_ord_3 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by egrind
theorem b_bnd_3 (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : False := by egrind
theorem b_cut_3 (x : Int) (h : 2 * x = 1) : False := by egrind
theorem b_le3_3 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by egrind
theorem b_ring_3 (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by egrind
theorem b_acN_3 (a b : Nat) : a + b = b + a := by egrind
theorem b_ord_4 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by egrind
theorem b_bnd_4 (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : False := by egrind
theorem b_cut_4 (x : Int) (h : 2 * x = 1) : False := by egrind
theorem b_le3_4 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by egrind
theorem b_ring_4 (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by egrind
theorem b_acN_4 (a b : Nat) : a + b = b + a := by egrind
theorem b_ord_5 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by egrind
theorem b_bnd_5 (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : False := by egrind
theorem b_cut_5 (x : Int) (h : 2 * x = 1) : False := by egrind
theorem b_le3_5 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by egrind
theorem b_ring_5 (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by egrind
theorem b_acN_5 (a b : Nat) : a + b = b + a := by egrind
theorem b_ord_6 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by egrind
theorem b_bnd_6 (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : False := by egrind
theorem b_cut_6 (x : Int) (h : 2 * x = 1) : False := by egrind
theorem b_le3_6 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by egrind
theorem b_ring_6 (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by egrind
theorem b_acN_6 (a b : Nat) : a + b = b + a := by egrind
theorem b_ord_7 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : False := by egrind
theorem b_bnd_7 (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 0) : False := by egrind
theorem b_cut_7 (x : Int) (h : 2 * x = 1) : False := by egrind
theorem b_le3_7 (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by egrind
theorem b_ring_7 (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by egrind
theorem b_acN_7 (a b : Nat) : a + b = b + a := by egrind
