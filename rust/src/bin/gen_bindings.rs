//! Generate the Lean binding `.olean`s for **every** `#[derive(LeanType)]` handle type
//! into the directory given as the first argument (default: the repo's Lake lib dir).
//!
//! The type list is not hardcoded: each handle type self-registers via the `inventory`
//! registry (see `lean_rs::bindgen`), so this tool discovers them all automatically. Each
//! binding is emitted as a binary `.olean` from the Rust-side schema — no `.lean` source.

fn main() {
    let out_dir = std::env::args()
        .nth(1)
        .unwrap_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/../.lake/build/lib/lean").to_string());

    // The generator drives an embedded Lean kernel: it needs the toolchain stdlib on
    // LEAN_PATH (the embedded runtime can't derive the builtin path; baked in by build.rs)
    // AND `out_dir`, so a type whose binding imports another already-generated binding (a
    // cross-handle reference) can resolve it.
    let toolchain_lib = env!("LEAN_TOOLCHAIN_LIB");
    // SAFETY: single-threaded main, set before any Lean init.
    unsafe { std::env::set_var("LEAN_PATH", format!("{out_dir}:{toolchain_lib}")) };

    let paths = lean_rs::bindgen::HandleSchema::generate_all(&out_dir)
        .expect("generate binding oleans");
    for path in paths {
        eprintln!("generated {path}");
    }

    // Verify every generated symbol (initializers, extern symbols, ___boxed wrappers)
    // resolves in the freshly built dylib — a missing one fails the build here, named,
    // instead of failing at Lean runtime. Path overridable as the second argument.
    let dylib = std::env::args().nth(2).unwrap_or_else(|| {
        let ext = if cfg!(target_os = "macos") { "dylib" } else { "so" };
        concat!(env!("CARGO_MANIFEST_DIR"), "/target/release/liblean_rs.").to_string() + ext
    });
    if std::path::Path::new(&dylib).exists() {
        let schemas = lean_rs::bindgen::all_schemas();
        match lean_rs::bindgen::verify_symbols(&dylib, &schemas) {
            Ok(n) => eprintln!("verified {n} binding symbols in {dylib}"),
            Err(e) => {
                eprintln!("binding verification FAILED: {e}");
                std::process::exit(1);
            }
        }
    } else {
        eprintln!("note: {dylib} not built; skipping symbol verification");
    }
}
