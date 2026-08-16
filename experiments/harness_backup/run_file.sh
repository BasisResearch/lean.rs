#!/usr/bin/env bash
# Mathlib grind→egrind per-file experiment.
# For one Mathlib source file (relative path like Mathlib/Order/Foo.lean):
#   1. elaborate the ORIGINAL with `lake env lean` (grind, baseline) — timed
#   2. elaborate the SWAPPED copy (every tactic-position grind → egrind, Egrind imported,
#      lean.rs oleans on LEAN_PATH, FFI dylibs loaded) — timed
# Emits: "<bucket> <file> grind=<s> egrind=<s> :: <first error>"
set -uo pipefail
ML=/Users/kirancodes/Documents/code/mathlib4-egrind
LR=/Users/kirancodes/Documents/code/lean.rs
DY="$LR/rust/target/release/liblean_rs.dylib"
EG="$LR/.lake/build/lib/liblean__rs_Egrind.dylib"
rel="$1"; base="$(echo "$rel" | tr / _ | sed 's/\.lean$//')"
work="/tmp/mathlib_egrind/work/$base.lean"
mkdir -p /tmp/mathlib_egrind/work

cd "$ML"
# Baseline (original file, grind): mathlib files should elaborate from cache.
t0=$(date +%s.%N)
out0="$(timeout 300 lake env lean "$rel" 2>&1)"; rc0=$?
t1=$(date +%s.%N)
tg=$(echo "$t1 $t0" | awk '{printf "%.1f", $1-$2}')
if [ $rc0 -eq 124 ]; then echo "BASETIMEOUT $rel grind=300+ egrind=NA"; exit 0; fi
if echo "$out0" | grep -qE 'error(\([^)]+\))?:'; then
  echo "BASEFAIL $rel grind=$tg egrind=NA :: $(echo "$out0" | grep -m1 -E 'error(\([^)]+\))?:' | cut -c1-80)"
  exit 0
fi

# Swap via the shared transform (attribute-aware swap + module-strip + header insert).
perl /tmp/egrind_corpus/swap.pl < "$rel" > "$work"

export LEAN_PATH="$(lake env printenv LEAN_PATH):$LR/.lake/build/lib/lean"
t2=$(date +%s.%N)
out1="$(timeout 300 lean --load-dynlib="$DY" --load-dynlib="$EG" "$work" 2>&1)"; rc1=$?
t3=$(date +%s.%N)
te=$(echo "$t3 $t2" | awk '{printf "%.1f", $1-$2}')
if [ $rc1 -eq 124 ]; then echo "TIMEOUT $rel grind=$tg egrind=300+"; exit 0; fi
if echo "$out1" | grep -qE 'error(\([^)]+\))?:'; then
  reason="$(echo "$out1" | grep -m1 -E 'error(\([^)]+\))?:' | sed -E 's/.*error(\([^)]+\))?: //' | tr '\n' ' ' | cut -c1-70)"
  if   echo "$reason" | grep -qi "could not prove\|could not close"; then b=COVERAGE
  elif echo "$reason" | grep -qi "unexpected\|expected"; then b=SYNTAX
  else b=OTHER; fi
  echo "FAIL[$b] $rel grind=$tg egrind=$te :: $reason"
else
  echo "PASS $rel grind=$tg egrind=$te"
fi
