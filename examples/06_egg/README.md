# 06 — The egg case study, both directions at once

The earlier examples each cross the boundary once. This one puts the whole bridge to
work on a real Rust library: [egg](https://docs.rs/egg), an equality-saturation engine.
An s-expression is written in Lean, sent to egg as a live Rust object, saturated, and
the result walked back, with no string parsing on either side.

The s-expression is not built by hand. `Sexp` and `EggRun` are Rust-generated bindings
with no `.lean` source. The `egglog!(…)` syntax is an elaboration macro. Lean parses it
and elaborates it into FFI constructor calls that build a live Rust `Sexp`, so the
embedded syntax goes straight to real objects.

```lean
import Sexp
import EggRun
import Notation

-- egglog!(…) is parsed by Lean and elaborated into Sexp constructor calls in Rust
def expr : Sexp := egglog!((+ (* 2 3) (* 2 3)))
```

That live object is handed to `EggRun.run`, which converts it to egg's `RecExpr`, runs
the rewrite rules, and extracts the simplest equivalent. The result comes back as a `Sexp`. Lean reads the s-expression encoding off the real
Rust object through its API (`is_atom`, `head`, `arity`, `arg`), never off a serialised
string.

The companion demo drives [egglog](https://github.com/egraphs-good/egglog), egg's
Datalog-flavoured successor, fully programmatically. Its datatype, rewrites, and input are built as real AST values with zero program text.
Lean walks its extracted `TermDag` back into a `Sexp` the same way.

## Run

```sh
cd tests/integration/egg
lake exe egg
# [egg] driving egg via embedded s-expression syntax (real objects, no string parsing)
#   ok   …
```

Or through the runner with the rest of the integration projects:

```sh
tests/integration/run.sh
# === egg
# --- egg: PASS
```
