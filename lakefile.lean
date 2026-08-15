import Lake
open Lake DSL System

package lean_rs where

/-- Best-effort GMP include dir. Lean is built against GMP and the shim's bignum
    bridge (`-DLEAN_USE_GMP`) uses `gmp.h`. On macOS the header lives under the
    Homebrew prefix; on Linux it is on the default search path (so this returns
    nothing and the bare `#include <gmp.h>` resolves). -/
def gmpIncludeArgs : IO (Array String) := do
  try
    let r ← IO.Process.output { cmd := "brew", args := #["--prefix", "gmp"] }
    if r.exitCode == 0 then
      let inc := r.stdout.trimAscii.toString ++ "/include"
      if (← FilePath.pathExists ⟨inc ++ "/gmp.h"⟩) then
        return #["-I", inc]
  catch _ => pure ()
  -- No brew-provided GMP: accept a header on the default search path; otherwise fail
  -- the build *here*, naming the fix, instead of a cryptic `gmp.h not found` from cc.
  for p in ["/opt/homebrew/include/gmp.h", "/usr/local/include/gmp.h", "/usr/include/gmp.h"] do
    if (← FilePath.pathExists ⟨p⟩) then return #[]
  let fix := if Platform.isOSX then "`brew install gmp`"
             else "your distro's GMP dev package (e.g. `apt install libgmp-dev`)"
  throw <| IO.userError s!"lean_rs: GMP headers not found — the C shim's bignum bridge \
    (-DLEAN_USE_GMP) needs gmp.h. Fix: {fix}."

/-! ## The Rust staticlib

Build `rust/` with cargo and hand Lake the resulting `.a`. Every `extern_lib` in
this package is linked into the executables below, so `lean_rs_add` resolves. -/
extern_lib lean_rs_ffi pkg := do
  let manifest := pkg.dir / "rust" / "Cargo.toml"
  let libFile  := pkg.dir / "rust" / "target" / "release" / "liblean_rs.a"
  -- Track every `.rs` under rust/src (recursively), so a change in any module —
  -- not just lib.rs — triggers a cargo rebuild before relinking.
  let srcJob ← inputDir (pkg.dir / "rust" / "src") true fun p => p.extension == some "rs"
  buildFileAfterDep libFile srcJob fun _ => do
    proc { cmd := "cargo", args := #["build", "--release", "--manifest-path", manifest.toString] }

/-! ## The generic C shim -/
target leanrsO pkg : FilePath := do
  let oFile := pkg.buildDir / "native" / "leanrs.o"
  let src ← inputFile (pkg.dir / "native" / "leanrs.c") false
  let gmpInc ← gmpIncludeArgs
  buildO oFile src (#["-I", (← getLeanIncludeDir).toString] ++ gmpInc) #["-fPIC", "-O2", "-DLEAN_USE_GMP"] "cc"

extern_lib leanrs pkg := do
  let o ← fetch <| pkg.target ``leanrsO
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanrs") #[o]

/-! ## Generated handle bindings (`gen_bindings`)

Every `#[derive(LeanType)]` Rust handle (`Sexp`, `EggProof`, …) is exposed to Lean as a
binary `.olean` produced by the `gen_bindings` tool from the Rust-side schema — no `.lean`
source, so the binding can't drift from the type (see `rust/src/bindgen.rs`). We fold that
generation into the build: the `genBindings` target runs the tool into the package's Lean lib
dir (on Lake's import search path), and any lib that imports a handle lists it in
`extraDepTargets`, so `lake build` alone produces the oleans before those libs elaborate. -/
target genBindings pkg : FilePath := do
  let manifest := pkg.dir / "rust" / "Cargo.toml"
  let outDir   := pkg.leanLibDir
  -- A representative generated olean, used as this target's tracked output.
  let marker   := outDir / "Sexp.olean"
  let srcJob ← inputDir (pkg.dir / "rust" / "src") true fun p => p.extension == some "rs"
  buildFileAfterDep marker srcJob fun _ => do
    -- On a clean build this dir may not exist yet (genBindings can run before any lean_lib),
    -- and gen_bindings' embedded kernel fails to write oleans into a missing directory.
    IO.FS.createDirAll outDir
    -- `cargo run` builds gen_bindings (and the crate) as needed, then emits every handle's
    -- olean into `outDir`. Idempotent: reruns only when a `.rs` file changes.
    proc {
      cmd := "cargo"
      args := #["run", "--release", "--manifest-path", manifest.toString,
                "--bin", "gen_bindings", "--", outDir.toString]
    }

/-- The Lean support library: `#derive_repr` / `#derive_repr_def` macros that
    describe an inductive's layout to the Rust FFI side, plus the `@[nanoda]`
    attribute and `#certify_module` command (`LeanRs.Certify`). This is the
    importable surface (`LeanRs` + submodules).

    `precompileModules := true` builds it as a shared library with the package's
    `extern_lib`s linked in, so the IR interpreter can dispatch `@[nanoda]`'s
    `@[extern]` calls into the Rust nanoda symbols during elaboration (the
    `supportInterpreter` requirement for interpreted extern calls). -/
lean_lib LeanRs where
  precompileModules := true

/-! ## egrind (`experiments/EGRIND_PLAN.md`)

The egrind tactic drives the Rust/egg FFI *at elaboration time*, so any module that uses
`by egrind` must load the FFI's native symbols into the elaborator. `precompileModules := true`
makes Lake build this lib's modules as shared libraries (with the package's `extern_lib`s
linked in) and `--load-dynlib` them when elaborating dependents — the mechanism E1 identified.
`extraDepTargets` forces the generated `Sexp`/`EggProof` oleans to exist first. -/
lean_lib Egrind where
  precompileModules := true
  extraDepTargets := #[``genBindings]

/-- Downstream consumer of egrind, in-repo: the acceptance + M1–M4 goals (`tests/EgrindTest/*`)
compiled under plain `lake build`, exercising `by egrind` through the loaded FFI. A
`@[default_target]` so plain `lake build` (and thus CI) compiles the suite — this is what actually
*enforces* the `#guard_msgs` axiom-cleanliness gates and error/diagnostic assertions. -/
@[default_target]
lean_lib EgrindTests where
  srcDir := "tests"
  globs := #[.submodules `EgrindTest]
  precompileModules := true
  extraDepTargets := #[``genBindings]

/-- Exercises the Lean-facing nanoda surface (`@[nanoda]`, `#certify_module`) under
plain `lake build`: importing the precompiled `LeanRs` loads its dynlibs, so the
`@[extern]` certify calls resolve to the Rust nanoda symbols during elaboration. A
`@[default_target]`, so CI enforces the `#guard_msgs` certification assertion. -/
@[default_target]
lean_lib NanodaTests where
  srcDir := "tests"
  globs := #[.submodules `NanodaTest]
  precompileModules := true

@[default_target]
lean_exe lean_rs where
  root := `Main
