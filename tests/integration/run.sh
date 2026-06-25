#!/usr/bin/env bash
# Build + run every integration-test Lake project (each `require`s the parent
# `lean_rs` package as a path dependency and exercises the Rust FFI). Each project's
# `main` self-asserts and exits nonzero on failure, so we just check exit codes.
set -uo pipefail
cd "$(dirname "$0")"

projects=(custom_type handle egg)
fail=0

# Build the Rust lib (staticlib for `handle`, cdylib for the dynamic test) and generate
# the binding oleans from the `#[derive(LeanType)]`/`#[lean_export]` schemas — no `.lean`
# source. See rust/bin/gen_bindings.rs.
echo "=================================================================="
echo "=== building lean_rs (staticlib + cdylib) + generating bindings"
echo "=================================================================="
( cd ../../rust && cargo build --quiet --release 2>&1 ) | grep -vE 'ld64.lld: warning|^warning:' || true
[ "${PIPESTATUS[0]}" -eq 0 ] || { echo "--- rust build: FAIL"; exit 1; }
( cd ../../rust && cargo run --quiet --release --bin gen_bindings 2>&1 ) | grep -vE 'ld64.lld: warning|^warning:' || true
[ "${PIPESTATUS[0]}" -eq 0 ] || { echo "--- binding generation: FAIL"; exit 1; }

for proj in "${projects[@]}"; do
  echo "=================================================================="
  echo "=== $proj"
  echo "=================================================================="
  if ( cd "$proj" && lake build 2>&1 | grep -vE 'ld64.lld: warning|^info: stderr:' ) && \
     ( cd "$proj" && lake exe "$proj" ); then
    echo "--- $proj: PASS"
  else
    echo "--- $proj: FAIL"
    fail=1
  fi
done

# Dynamic binding path: run a `.lean` through the interpreter with the Rust code loaded as
# a shared library at runtime (`--load-dynlib`) — no static linking, no compiled consumer.
echo "=================================================================="
echo "=== dynamic (lean --load-dynlib liblean_rs.dylib)"
echo "=================================================================="
DYLIB="$(cd ../../rust && pwd)/target/release/liblean_rs.dylib"
BUILD_LIB="$(cd ../.. && pwd)/.lake/build/lib/lean"
TOOLCHAIN_LIB="$(lean --print-prefix)/lib/lean"
if [ -f "$DYLIB" ] && LEAN_PATH="$BUILD_LIB:$TOOLCHAIN_LIB" \
     lean --load-dynlib="$DYLIB" --run dynamic/Demo.lean 2>&1 | grep -vE 'ld64.lld: warning'; then
  echo "--- dynamic: PASS"
else
  echo "--- dynamic: FAIL"
  fail=1
fi

echo "=================================================================="
if [ "$fail" -eq 0 ]; then
  echo "integration: ALL PROJECTS PASSED"
else
  echo "integration: FAILURES"
fi
exit "$fail"
