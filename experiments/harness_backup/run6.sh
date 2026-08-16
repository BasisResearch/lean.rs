#!/usr/bin/env bash
# Corpus sweep v3: swap.pl transform (attribute-aware swap + module-strip + header insert).
set -uo pipefail
f="$1"; base="$(basename "$f" .lean)"
LR=/Users/kirancodes/Documents/code/lean.rs
DY="$LR/rust/target/release/liblean_rs.dylib"
EG="$LR/.lake/build/lib/liblean__rs_Egrind.dylib"
work="/tmp/egrind_corpus/work6/$base.lean"
perl /tmp/egrind_corpus/swap.pl < "$f" > "$work"
cd "$LR"
out="$(timeout 60 lake env lean --load-dynlib="$DY" --load-dynlib="$EG" "$work" 2>&1)"; rc=$?
[ $rc -eq 124 ] && { echo "TIMEOUT $base"; exit 0; }
if echo "$out" | grep -qE 'error(\([^)]+\))?:'; then
  reason="$(echo "$out" | grep -m1 -E 'error(\([^)]+\))?:' | sed -E 's/.*error(\([^)]+\))?: //' | tr '\n' ' ' | cut -c1-70)"
  if   echo "$reason" | grep -qi "could not prove\|could not close"; then b=COVERAGE
  elif echo "$reason" | grep -qi "unexpected\|expected"; then b=SYNTAX
  elif echo "$reason" | grep -qi "guard_msgs\|docstring"; then b=GUARDMSG
  elif echo "$reason" | grep -qi "maximum recursion\|heartbeat\|deep recursion"; then b=HEARTBEAT
  else b=OTHER; fi
  echo "FAIL[$b] $base :: $reason"
else echo "PASS $base"; fi
