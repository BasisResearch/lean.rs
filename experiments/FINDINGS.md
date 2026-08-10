# egrind prototype findings

Running log of experiments that ground the `egrind` plan. Each entry: the question, what
was tried, the result, and what it implies for the design.

## E1 — Is the egg/Rust FFI callable from the elaborator (compile time)?

**Yes, with `--load-dynlib`.** Confirmed egg equality saturation runs inside `#eval` /
elaboration: `(/ (* a 2) 2)` saturates to `a` (5 e-nodes, 3 e-classes) at compile time.

What we learned about the linking model, which the plan must respect:

- The compiled-`lake exe` path links `liblean_rs.a` into the final binary, so `main` gets the
  Rust code plus its module initializers for free. A tactic does **not** run in that binary;
  it runs in the `lean` elaborator while a downstream file compiles.
- For the interpreter to run an `@[extern]` binding, the native symbols must be loaded via
  `lean --load-dynlib=liblean_rs.dylib`. Proven by hand:
  - without the flag: `error: Could not find native implementation of external declaration
    'Sexp.atom'`.
  - with the flag: `#eval (Sexp.atom "hi").render` → `"hi"`; full `EggRun.run` → `a`.
- The Lake `precompileModules = true` attempt **segfaulted** (exit 139), not because egg is
  special — even a bare `Sexp.atom` crashed. Cause: `precompileModules` linked the *static*
  extern_lib into `Probe:shared`, so symbols resolved (no link error) but the Rust-side
  external-class registration / module initializer never ran, so the first handle allocation
  dereferenced an unregistered class. The fix direction is to have Lake `--load-dynlib` the
  real `liblean_rs.dylib` into the elaborator (cargo already emits the cdylib), rather than
  bake the archive into a precompiled module.

**Plan implication.** egrind's Lake integration must ship the FFI as a dynlib that Lake loads
into the elaborator for any module that uses the tactic (via a shared-library `extern_lib` +
`supportInterpreter`/precompiled-module loading). This is a packaging task, not a research
risk — the mechanism works today.

Artifacts: `e1_ffi_at_elab/` (the Lake `precompileModules` segfault, kept as the cautionary
case), and the hand-run `lean --load-dynlib` probes that succeed.

## E2 — Can we reify a real goal `Expr` into egg, and how do we test equivalence?

**Reification is small; the equivalence test is the subtle part.** A ~15-line `MetaM` walk
(`e2_reifier/Reify.lean`) turns goal `Expr`s into live `Sexp` handles: `HMul/HDiv/HAdd/HSub`
become `app2` nodes, `OfNat` literals and free variables become atoms. Driving egg on the
reified LHS worked first try:

- `a * 2 / 2 = a` → LHS `(/ (* a 2) 2)`, egg best `a`. ✓
- `x * 1 + 0 = x` → LHS `(+ (* x 1) 0)`, egg best `x`. ✓
- `(p + q) * 1 = q + p` → LHS `(* (+ p q) 1)`, egg best `(+ p q)`, RHS `(+ q p)`. **Reported
  NOT equal.** ✗

The third case is the finding. My check extracted a canonical form for the LHS and compared it
**syntactically** to the RHS. egg knows `(+ p q)` and `(+ q p)` are equal (commute-add), but
string equality of the extracted representative doesn't. A follow-up that extracted *both*
sides and compared (`best(L) == best(R)`) **also failed**: separate e-graphs break the
`AstSize` tie between `(+ p q)` and `(+ q p)` differently, so the canonical strings still
differ.

**Plan implication.** Equivalence must be tested by adding both sides to **one** e-graph and
comparing e-classes (`find(lhs) == find(rhs)`), never by extraction-and-compare. The existing
`EggRun.best` API is extraction-oriented and insufficient; egrind needs a proof-oriented API.
That requirement drove E3.

## E3 — Does egg give us enough to reconstruct a *sound* Lean proof?

**Yes.** Added an `EggProof` type (`rust/src/egg_demo.rs`): it adds both sides to one e-graph,
saturates, tests e-class equality, and on success captures egg's *explanation* via
`with_explanations_enabled()` + `explain_equivalence` (egg 0.9.5). Exposed across the FFI as a
handle (`proven`, `num_steps`, `step i`, `flat`). Probed at elaboration time
(`e3_explanations/Explain.lean`):

```
[commute]  (* (+ p q) 1) = (+ q p)  ->  proven=true, steps=3
    step 0: (* (+ p q) 1)
    step 1: (Rewrite=> mul-1 (+ p q))         forward  mul-1
    step 2: (Rewrite<= commute-add (+ q p))   backward commute-add
[muldiv]   (/ (* a 2) 2) = a  ->  proven=true, steps=2
    step 1: (Rewrite=> mul-div a)
[false]    (+ a 1) = a  ->  proven=false, steps=0   correctly rejected
```

The commutative case E2 got wrong is now proven, and the explanation is a **linear chain of
single-rule rewrites**, each carrying: the rule name (`mul-1`, `commute-add`, `mul-div`), the
direction (`=>` forward / `<=` backward = use the lemma's `.symm`), and the resulting term.

**Plan implication.** This is exactly the raw material for kernel-checked reconstruction. Map
each rule name to a Lean lemma, apply it at the indicated subterm via congruence, compose the
chain with `Eq.trans`, and the result is a real proof term the kernel checks — **no trusted
oracle needed**. The soundness path is open. The remaining engineering is turning "rule R,
direction D, at this subterm" into a precise congruence-addressed Lean rewrite.

## M0 — Packaging, database read, vendoring audit (all three landed)

**Packaging: `by egrind` works under plain `lake build`.** The FFI-at-elab-time path that E1
had to drive by hand (`lean --load-dynlib`) is now automatic. `lean_lib Egrind` with
`precompileModules := true` makes Lake build the tactic's modules as shared libraries with the
package `extern_lib`s linked in, and `--load-dynlib` them when elaborating dependents; the
`genBindings` custom target folds `gen_bindings` into the build (emitting the handle oleans
into the package lean-lib dir) and every FFI-importing lib lists it in `extraDepTargets`. A
clean `rm -rf .lake/build && lake build EgrindTests` reifies the goal, crosses into egg,
tests e-class equality, and closes — no hand-run steps.

- E1's `precompileModules` **segfault did not recur.** Two things that mattered: handle
  external-class registration is *lazy* (`OnceLock` on first use — no module initializer must
  run), and the cargo **cdylib is self-contained** (build.rs compiles the C shim in; it links
  `@rpath/libleanshared.dylib`), so the loaded symbols resolve against the elaborator's runtime.
- Clean-build gotcha: `gen_bindings`' embedded kernel fails to write oleans into a missing
  dir; the target must `createDirAll` the lean-lib dir first (it can run before any lean_lib).

**Database read: `egrind_db` prints a goal's grind patterns, no `@[egg]` attribute.** Reads
grind's live DB through **public** API only (`grindExt.getState`, `ExtensionState.ematch`,
`Theorems.getOrigins`/`find`, `EMatchTheorem.{origin,kind,patterns}`, `normExt.getTheorems`).
On `a + b = a + b` it reports 67 of 9737 `@[grind]` E-match theorems as relevant (shared
application head) and the 108-lemma `normExt` set. Gotchas: `Origin` is ambiguous with
`Simp.Origin` (qualify `Grind.Origin`); grind patterns are **open terms with loose bvars**, so
`ppExpr` panics (`loose bvar in expression`) — use grind's own `Grind.ppPattern`.

**Vendoring audit:** see `VENDORING_AUDIT.md`. DB access needs no vendoring; theory solvers
(M3) are ~94 files / 16K lines with ~413 `private→public` edits, no closure large enough to
force an egg-native fallback. Key re-scope for M1: vendor grind's *proof/theorem-representation*
helpers, **not** its congruence engine (egg replaces that).

**Soundness stance for M0.** `egrind` closes only the congruence-trivial case (egg merges the
sides with no rewrite → checked `rfl`; `#print axioms` clean). A goal egg closes *via rewrites*
is reported as "M1, not yet implemented" rather than closed with an unchecked term, and false
goals fail cleanly (distinct e-classes). The refutation/explanation reconstruction is M1.
