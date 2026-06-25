#!/usr/bin/env bash
#
# coverage.sh — how much of the leanrs.c shim surface is bound in Rust?
#
# The denominator is every exported symbol in native/leanrs.c, read from the
# compiled object with `nm` (not by parsing C). The numerator is the symbols the
# Rust side declares. Discipline:
#
#   * To COVER a shim function: declare it in a Rust `extern "C"` block using the
#     SAME name (the script greps `fn <name>` and `#[link_name = "<name>"]` in
#     rust/src). Writing the binding is the only bookkeeping.
#
#   * To SKIP a shim function on purpose: add a `// @nobind: <reason>` comment to
#     its definition line in native/leanrs.c. It leaves the denominator.
#
#   * Everything else is UNCOVERED — the worklist this script prints.
#
# Usage:
#   scripts/coverage.sh            summary + uncovered worklist
#   scripts/coverage.sh --covered  also list what is already bound
#   scripts/coverage.sh --quiet    just the percentage (for CI / a status line)
#
# Note: grep exits 1 on no-match, so this script deliberately does NOT use
# `set -e`; the one step that must succeed (compiling the shim) is checked.

cd "$(dirname "$0")/.." || exit 1
SHIM=native/leanrs.c
RUST_SRC=rust/src

[ -f "$SHIM" ] || { echo "no $SHIM" >&2; exit 1; }

# --- compile the shim fresh so the symbol list tracks edits ----------------------
obj="$(mktemp -t leanrs.XXXXXX)"; ccerr="$(mktemp -t leanrs-cc.XXXXXX)"
trap 'rm -f "$obj" "$ccerr"' EXIT
inc="$(lean --print-prefix)/include"
gmp="$(brew --prefix gmp 2>/dev/null || true)"
if ! cc -c "$SHIM" -o "$obj" -fPIC -DLEAN_USE_GMP \
        -I "$inc" ${gmp:+-I "$gmp/include"} 2>"$ccerr"; then
  echo "error: $SHIM does not compile — fix that first:" >&2
  sed 's/^/  /' "$ccerr" >&2
  exit 1
fi

# --- the three name sets (grep may exit 1; that is fine) -------------------------
# Exported (global text) symbols, macOS leading underscore stripped.
all_syms="$(nm -g "$obj" | grep ' T ' | sed 's/.* T _\{0,1\}//' | sort -u)"

# Symbols Rust declares: `fn name` plus any explicit `link_name = "name"`.
rust_decls="$(
  { grep -rhoE '\bfn[[:space:]]+[A-Za-z0-9_]+' "$RUST_SRC" 2>/dev/null | awk '{print $2}'
    grep -rhoE 'link_name[[:space:]]*=[[:space:]]*"[A-Za-z0-9_]+"' "$RUST_SRC" 2>/dev/null \
      | grep -oE '"[A-Za-z0-9_]+"' | tr -d '"'
  } | sort -u
)"

# Deliberately-skipped symbols: the last identifier before '(' on any @nobind line,
# intersected with real symbols so a typo cannot silently shrink the denominator.
skip_candidates="$(grep -E '@nobind' "$SHIM" 2>/dev/null | sed -E 's/\(.*//' \
                    | grep -oE '[A-Za-z_][A-Za-z0-9_]*' | sort -u)"
skips="$(comm -12 <(printf '%s\n' "$all_syms") <(printf '%s\n' "$skip_candidates") | grep .)"

# --- set arithmetic --------------------------------------------------------------
denom="$(comm -23 <(printf '%s\n' "$all_syms") <(printf '%s\n' "$skips") | grep .)"
covered="$(comm -12 <(printf '%s\n' "$denom") <(printf '%s\n' "$rust_decls") | grep .)"
uncovered="$(comm -23 <(printf '%s\n' "$denom") <(printf '%s\n' "$rust_decls") | grep .)"

count() { printf '%s\n' "$1" | grep -c . ; }
n_all=$(count "$all_syms"); n_skip=$(count "$skips")
n_den=$(count "$denom");    n_cov=$(count "$covered")
pct=$(awk -v c="$n_cov" -v d="$n_den" 'BEGIN{ printf "%.1f", (d? 100*c/d : 0) }')

if [ "${1:-}" = "--quiet" ]; then echo "${pct}%"; exit 0; fi

printf 'Rust coverage of the leanrs.c shim\n'
printf '  exported symbols : %d\n' "$n_all"
printf '  @nobind skipped  : %d\n' "$n_skip"
printf '  in scope (denom) : %d\n' "$n_den"
printf '  bound in Rust    : %d\n' "$n_cov"
printf '  COVERAGE         : %s%% (%d/%d)\n' "$pct" "$n_cov" "$n_den"

if [ "${1:-}" = "--covered" ]; then
  printf '\nBound (%d):\n' "$n_cov"
  printf '%s\n' "$covered" | grep . | sed 's/^/  ✓ /'
fi

printf '\nUncovered (%d):\n' "$((n_den - n_cov))"
printf '%s\n' "$uncovered" | grep . | sed 's/^/  · /'
