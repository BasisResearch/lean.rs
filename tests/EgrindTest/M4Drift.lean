import Egrind

/-!
# M4 — vendored-source drift tripwire (in-suite)

The theory solvers under `Egrind/Grind/**` are *vendored* — transformed copies of grind's private
source, pinned to a toolchain version. This `#guard` fails the build if the active toolchain is not
the pinned `v4.29.1`, catching an accidental pin bump inside the ordinary test suite (the portable
complement to `scripts/check_vendor_drift.sh`, which additionally re-hashes the upstream grind
sources). On failure: run `scripts/check_vendor_drift.sh`; if upstream grind source changed, re-run
the vendor transforms (`scripts/vendor_*.sh`, `gen*.sh`), re-audit (`experiments/VENDORING_AUDIT.md`),
`--update` the manifest, and only then bump `lean-toolchain`.
-/

#guard Lean.version.major == 4 && Lean.version.minor == 29 && Lean.version.patch == 1
