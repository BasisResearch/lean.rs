//! Build script — only matters for `cargo test` / host binaries, *not* for the
//! staticlib Lake consumes.
//!
//! Under `lake exe`, Lake compiles `native/leanrs.c` and links the Lean runtime
//! itself; the crate's `.a` is just Rust objects. But `cargo test` produces a
//! standalone binary, so it must (a) carry the C shim and (b) link the Lean
//! runtime to resolve the `lean_*` symbols the shim calls. We do both here.
//!
//! `cargo:rustc-link-arg`/`-lib` apply to binaries and tests, never to a
//! staticlib (which has no final link step), so this is inert for Lake's build.

use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=../native/leanrs.c");
    println!("cargo:rerun-if-changed=build.rs");

    let prefix = lean_prefix();
    let gmp = gmp_prefix();

    // (a) Compile the C shim into a static lib linked into test/host binaries.
    let mut build = cc::Build::new();
    build
        .file("../native/leanrs.c")
        .include(format!("{prefix}/include"))
        .define("LEAN_USE_GMP", None);
    if let Some(g) = &gmp {
        build.include(format!("{g}/include"));
    }
    build.compile("leanrs");

    // (b) Link the Lean runtime (leanshared bundles it); rpath so it loads at
    //     test runtime. Search GMP too, in case the shim pulls libgmp directly.
    println!("cargo:rustc-link-search=native={prefix}/lib/lean");
    println!("cargo:rustc-link-lib=dylib=leanshared");
    // Expose the toolchain stdlib dir (Init.olean, Lean.olean, …) to tests: when
    // embedded in a plain binary, `lean_init_search_path` can't derive the builtin
    // path, so the kernel test puts this on `LEAN_PATH`.
    println!("cargo:rustc-env=LEAN_TOOLCHAIN_LIB={prefix}/lib/lean");
    // Bake the Lean version this crate is built for; compared at startup against the
    // version the linked C shim/runtime was compiled with (`lrs_lean_version`), so an
    // ABI-mismatched toolchain bump errors loudly instead of corrupting memory.
    println!("cargo:rustc-env=LEAN_RS_BUILD_LEAN_VERSION={}", lean_version(&prefix));
    println!("cargo:rustc-link-arg=-Wl,-rpath,{prefix}/lib/lean");
    if let Some(g) = &gmp {
        println!("cargo:rustc-link-search=native={g}/lib");
    }
}

/// The active Lean toolchain prefix (`lean --print-prefix`).
fn lean_prefix() -> String {
    let out = Command::new("lean")
        .arg("--print-prefix")
        .output()
        .expect("`lean --print-prefix` should run");
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

/// The toolchain's `LEAN_VERSION_STRING`, read from `include/lean/version.h` (the same
/// header the C shim compiles against).
fn lean_version(prefix: &str) -> String {
    let header = std::fs::read_to_string(format!("{prefix}/include/lean/version.h"))
        .expect("read lean/version.h from the toolchain");
    header
        .lines()
        .find_map(|l| l.strip_prefix("#define LEAN_VERSION_STRING "))
        .map(|v| v.trim().trim_matches('"').to_string())
        .expect("LEAN_VERSION_STRING in lean/version.h")
}

/// Homebrew's GMP prefix on macOS, if present (Linux usually has it on the path).
fn gmp_prefix() -> Option<String> {
    let out = Command::new("brew").args(["--prefix", "gmp"]).output().ok()?;
    out.status
        .success()
        .then(|| String::from_utf8(out.stdout).ok())
        .flatten()
        .map(|s| s.trim().to_string())
}
