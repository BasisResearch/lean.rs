# M0 Vendoring Audit — grind source (Lean 4.29.1)

Which grind files egrind must **vendor** (copy into lean.rs and call directly, since they are
`private`/`module`-gated) vs. read through the **public** API. Pinned to
`leanprover/lean4:v4.29.1`; re-run on a toolchain bump (a CI drift check belongs here).

Source root: `$(lean --print-prefix)/src/lean/Lean/Meta/Tactic/Grind/` — 162 files, ~29.8K lines.

## 1. Public DB-access surface — **no vendoring needed**

The `@[grind]` annotation database, `normExt`, `casesTypes`, and `inj` sets are all reachable
through public API. egrind's M0 database-read prototype uses only these:

| Symbol | Location | Access |
|--------|----------|--------|
| `grindExt : Extension` | `Attr.lean:249` | `grindExt.getState (← getEnv)` |
| `EMatchTheorem` (all fields public) | `Extension.lean:113` | struct |
| `EMatchTheoremKind` (10 variants) | `Extension.lean:30` | enum |
| `ExtensionState` (`.ematch : Theorems EMatchTheorem`) | `Extension.lean:174` | struct |
| `InjectiveTheorem` | `Extension.lean:140` | struct |
| `normExt` (simp set) | `Attr.lean:16` | simp extension API |
| `CasesTypes` (`.casesMap : PHashMap Name Bool`) | `Extension.lean:12` | struct |
| `getExtensions` → `ExtensionStateArray` | `Types.lean:291` | function |

**Zero vendoring for database access.** (Verify these exact symbols against the toolchain
before relying on them — see the M0 DB-read prototype, which exercises them end to end.)

## 2. Theory-solver closure

Per-solver file/line counts and private-def density (the visibility edit burden):

| Component | Files | Lines | `private` defs | Notes |
|-----------|-------|-------|----------------|-------|
| Root Grind core | 63 | 13.9K | — | shared substrate |
| Arith shared support | 9–14 | ~1.4K | ~20 | Util, Types, reused by all arith |
| Linear (linarith) | 22 | 3.3K | 99 | StructId + PropagateEq heaviest |
| Cutsat | 20 | 4.7K | 121 | EqCnstr + Proof + ToInt heaviest |
| CommRing | 23 | 3.4K | 74 | RingM hierarchy well-encapsulated |
| Order | 7 | 1.4K | 6 | minimal edits — best candidate |
| AC | 13 | 1.7K | 68 | self-contained |

No circular dependencies between solvers; each can be vendored independently. Cross-links are
reuse, not hard deps (Linear reuses `CommRing.Reify`; Cutsat wraps `CommRing`; all use
`Arith.Util`/`Arith.Types`). **No solver's closure is unreasonable → no egg-native fallback is
forced at this stage** (the plan keeps that fallback in reserve, per-theory).

## 3. Visibility edits required

Moving files out of the `Lean` module system breaks three things:

- **`private def` → expose:** ~413 across the full set (see table). Most are internal helpers
  a vendored caller now needs.
- **`builtin_initialize` (16 declarations):** 9 root-level (`Attr.lean`, `Types.lean`,
  `EMatchTheorem.lean`, …), 5 per-solver type registrations, 4 `register_builtin_option`.
  Strategy: drop the `builtin_` wrapper, replace with ordinary `initialize` / lazy init.
- **Namespace/module path:** mechanical `Lean.Meta.Tactic.Grind.*` → `Egrind.Grind.*` rename
  across all vendored files.

## 4. Concrete copy lists

### M1 — e-graph reconstruction core (congruence + equational E-match), ~21 files, ~8.5K lines

Root: `Types.lean` (2,092 — types + `GrindM` monad, critical), `Proof.lean` (345),
`Core.lean` (374), `Internalize.lean` (664), `EMatch.lean` (966), `EMatchTheorem.lean` (550+),
`ProofUtil.lean`, `CheckResult.lean`, `Extension.lean`, `EMatchTheoremPtr.lean`.
Support: `Util.lean`, `Inv.lean`, `Ctor.lean`, `Beta.lean`, `Simp.lean`, `Canon.lean`,
`Diseq.lean`, `PP.lean`, `Action.lean`, `SimpUtil.lean`.

**Caveat for M1 design:** this is a large substrate. egrind's M1 does *not* reuse grind's
e-graph (egg replaces it); much of `Core`/`Internalize`/`EMatch` is grind's own congruence
core we are *replacing*. M1 should vendor the **proof helpers** (`Proof`, `ProofUtil`,
`Types` subset) and the **E-match theorem representation** (`EMatchTheorem`, `Extension`), not
grind's congruence engine. The reconstruction we need is "rule R at subterm → Lean rewrite",
which pulls in far less than the full 21-file set. Re-scope during M1.

### M3 — theory solvers (all recommend VENDOR)

Linear (22/3.3K), Cutsat (20/4.7K), CommRing (23/3.4K), Order (7/1.4K), AC (13/1.7K), plus
Arith shared support (9/1.4K). **M3 total ≈ 94 files, ~16K lines.**

## 5. Full vendor set

| Component | Files | Lines | private→public | builtin fix |
|-----------|-------|-------|----------------|-------------|
| M1 core | 21 | 8.5K | 45–50 | 2 |
| M3 Linear | 22 | 3.3K | 99 | 1 |
| M3 Cutsat | 20 | 4.7K | 121 | 1 |
| M3 CommRing | 23 | 3.4K | 74 | 1 |
| M3 Order | 7 | 1.4K | 6 | 1 |
| M3 AC | 13 | 1.7K | 68 | 1 |
| Arith support | 9 | 1.4K | 20 | 0 |
| **Full** | **~105** | **~24.5K** | **~413** | **7** |

## 6. Recommendations

1. **M0 DB read:** public `grindExt.getState` — no vendoring.
2. **M1:** vendor the *proof/theorem-representation* subset, not grind's congruence engine
   (egg replaces it). Re-scope the 21-file list down during M1.
3. **M3:** vendor all 5 solvers; closure is bounded and independent. Start with Order (6
   private defs) to shake out the visibility-edit tooling, then AC, then the arith trio.
4. **No fallback** to egg-native analysis is forced by closure size at this stage.
5. **CI drift check:** pin all vendored files to v4.29.1; on a bump, diff upstream and
   re-apply the visibility edits (script the private→public + namespace rename).
