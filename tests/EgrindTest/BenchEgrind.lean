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
Subtract `BenchBase` (import-only) as the fixed floor. **After the M4 dispatch reorder** (the
theory solvers run *before* the egg core in `egrindCore` — see `Egrind/Tactic.lean`), on the
arithmetic fragment these goals live in, egrind ≈ **2–2.5 ms/goal**, on par with or faster than
grind (≈ 3–4.4 ms/goal); on a 240-goal amplified run egrind is 1.36 s vs grind 1.46–1.81 s over
the same ~0.75 s floor. The reorder removed the wasted per-goal egg round-trip that had made
egrind ~14× slower (~34 ms/goal): the egg core never closed these theory goals — it failed, then
a solver fired — so running it first was pure overhead. Congruence/equational goals still fall
through to the egg core unchanged (the solver guards bail cheaply). See `experiments/FINDINGS.md`.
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
