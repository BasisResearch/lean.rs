//! Certify an entire imported environment with the nanoda kernel.
//!
//! ```text
//! nanoda_check <Module> [num_threads] [--lean-path DIR]...
//! ```
//!
//! Brings up an embedded Lean, imports `<Module>` (loaded as `.olean`s off the
//! search path — add the library's build dirs with `--lean-path`), enumerates
//! *every* constant of the resulting environment, marshals them straight into
//! nanoda's structures, and type-checks the whole lot (with `num_threads`
//! nanoda workers). This is the whole-library path — e.g. `nanoda_check Mathlib
//! 8 --lean-path …/Mathlib/.lake/build/lib/lean --lean-path …/batteries/…`.
//!
//! All Lean work runs on one big-stack thread (deep dependency marshalling would
//! overflow the default stack), which parks rather than exits so the process can
//! `exit` without a mimalloc teardown crash.

use std::sync::mpsc;
use std::time::Instant;

use lean_rs::kernel::Kernel;

fn main() {
    let mut args = std::env::args().skip(1);
    let mut module = None;
    let mut num_threads = 8usize;
    let mut lean_paths: Vec<String> = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lean-path" => lean_paths.push(args.next().expect("--lean-path needs a DIR")),
            s if module.is_none() => module = Some(s.to_string()),
            s => num_threads = s.parse().unwrap_or(8),
        }
    }
    let module = module.unwrap_or_else(|| {
        eprintln!("usage: nanoda_check <Module> [num_threads] [--lean-path DIR]...");
        std::process::exit(2);
    });

    let (tx, rx) = mpsc::channel();
    std::thread::Builder::new()
        .name("lean-main".to_string())
        .stack_size(2 * 1024 * 1024 * 1024) // 2 GiB: deep dependency marshalling
        .spawn(move || {
            let result = run(&module, num_threads, &lean_paths);
            let _ = tx.send(result);
            loop {
                std::thread::park(); // never exit → no runtime teardown
            }
        })
        .expect("spawn lean-main");

    let ok = match rx.recv().expect("lean-main died") {
        Ok(()) => true,
        Err(e) => {
            eprintln!("FAILED: {e}");
            false
        }
    };
    std::process::exit(if ok { 0 } else { 1 });
}

fn run(module: &str, num_threads: usize, lean_paths: &[String]) -> Result<(), String> {
    let mut builder = Kernel::builder();
    for p in lean_paths {
        builder = builder.lean_path(p);
    }
    let mut k = builder.build();

    let t0 = Instant::now();
    eprintln!("importing {module} …");
    k.import(&[module]).map_err(|e| format!("import {module}: {e}"))?;
    eprintln!("imported in {:.1}s", t0.elapsed().as_secs_f64());

    eprintln!("marshalling + checking with {num_threads} nanoda threads …");
    let t1 = Instant::now();
    let (total, checked) = k.nanoda_certify_all(num_threads)?;
    let secs = t1.elapsed().as_secs_f64();
    eprintln!(
        "OK: nanoda checked {checked} declarations ({total} constants enumerated) in {secs:.1}s"
    );
    Ok(())
}
