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
      return #["-I", r.stdout.trimAscii.toString ++ "/include"]
    else return #[]
  catch _ => return #[]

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

/-- The Lean support library: `#derive_repr` / `#derive_repr_def` macros that
    describe an inductive's layout to the Rust FFI side. This is the importable
    surface (`LeanRs` + `LeanRs.Repr`). -/
lean_lib LeanRs where

@[default_target]
lean_exe lean_rs where
  root := `Main
