#!/usr/bin/env bash
set -uo pipefail
OUT="${1:-/tmp/egrind_corpus/full_now.txt}"
: > "$OUT"
cat /tmp/egrind_corpus/files.txt | xargs -P 6 -I{} /tmp/egrind_corpus/run6.sh {} >> "$OUT" 2>/dev/null
echo "=== SWEEP DONE ===" >> "$OUT"
echo "PASS: $(grep -c '^PASS' "$OUT")" >> "$OUT"
echo "GUARDMSG: $(grep -c 'FAIL\[GUARDMSG\]' "$OUT")" >> "$OUT"
echo "COVERAGE: $(grep -c 'FAIL\[COVERAGE\]' "$OUT")" >> "$OUT"
echo "TIMEOUT: $(grep -c '^TIMEOUT' "$OUT")" >> "$OUT"
echo "OTHER: $(grep -c 'FAIL\[OTHER\]' "$OUT")" >> "$OUT"
echo "SYNTAX: $(grep -c 'FAIL\[SYNTAX\]' "$OUT")" >> "$OUT"
