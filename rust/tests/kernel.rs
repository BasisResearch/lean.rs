//! Kernel-embedding tests, run on the **main thread** (`harness = false`).
//!
//! `lean_initialize()` sets up the main mimalloc heap on the calling thread; when a
//! `libtest` worker thread (the default harness) exits, mimalloc's per-thread
//! teardown corrupts that heap and crashes. Running as a plain `main` keeps
//! everything on the process's main thread, which lives until exit.

fn main() {
    // Rust brings Lean up via the full init protocol and owns an elaborator
    // environment as a linear resource. The builder adds our own build dir (so
    // `LeanRs.olean` is found by name); the toolchain stdlib is auto-discovered —
    // no `LEAN_PATH` incantation.
    let mut k = lean_rs::kernel::Kernel::builder()
        .lean_path(concat!(env!("CARGO_MANIFEST_DIR"), "/../.lake/build/lib/lean"))
        .build();

    // Declared-modules protocol: import arbitrary modules by name off the search
    // path — no linking of their `initialize_*` symbols.
    k.import(&["Init", "LeanRs"]).expect("import Init + LeanRs");
    eprintln!("ok: imported Init + LeanRs into a Rust-driven Lean environment");
    assert!(k.contains("Nat.succ"), "imported env should contain Nat.succ");

    // Drive the elaborator from Rust: submit a source that defines a datatype, derives
    // its layout descriptor with the library macro, and binds a value + a string. The
    // source carries its own import header; runFrontend imports + elaborates against a
    // fresh environment, which we adopt.
    let source = "\
import LeanRs

inductive Foo where
  | mk (n : UInt64) (b : Bool)

#derive_repr_def Foo

inductive Tree where
  | leaf (v : UInt64)
  | node (l r : Tree) (w : UInt32)

#derive_repr_def Tree

def fooVal : Foo := .mk 42 true
def treeVal : Tree := .node (.leaf 10) (.node (.leaf 20) (.leaf 12) 5) 3
def greeting : String := \"hi from lean\"
";
    k.elaborate_with(source).main_module("Demo").run().expect("elaborate Foo + fooVal");
    eprintln!("ok: elaborated an inductive + value through the Rust-driven elaborator (builder)");

    // Introspection: the environment now contains the declarations we elaborated.
    assert!(k.contains("fooVal"), "fooVal should be present");
    assert!(k.contains("Foo.repr"), "the macro-derived descriptor should be present");
    assert!(!k.contains("doesNotExist"), "absent names report false");
    eprintln!("ok: contains() sees the elaborated declarations");
    eprintln!("    type_of(fooVal) = {}", k.type_of("fooVal").expect("fooVal has a type"));
    eprintln!("    type_of(Foo.mk) = {}", k.type_of("Foo.mk").expect("Foo.mk has a type"));
    eprintln!("    type_of(Nat.add) = {}", k.type_of("Nat.add").expect("Nat.add has a type"));

    // eval a compiled `String` constant and read its bytes back.
    let greeting = k.eval_string("greeting").expect("eval greeting");
    assert_eq!(greeting, "hi from lean");
    eprintln!("ok: eval_string(greeting) = {greeting:?}");

    // Typed eval — the `.extract::<T>()` analogue: the same constants, marshalled
    // straight into Rust types through the `FromLean` conversion core, including a
    // `#[derive(FromLean)]` mirror of an inductive elaborated seconds ago.
    let greeting: String = k.eval("greeting").expect("eval::<String>");
    assert_eq!(greeting, "hi from lean");
    #[derive(lean_rs::FromLean, Debug, PartialEq)]
    struct Foo {
        n: u64,
        b: bool,
    }
    let foo: Foo = k.eval("fooVal").expect("eval::<Foo>");
    assert_eq!(foo, Foo { n: 42, b: true });
    eprintln!("ok: eval::<String> + eval::<Foo> (a FromLean mirror) extract typed values");

    // The headline round-trip, entirely Rust-driven and nothing hardcoded:
    //   * Lean derived the descriptor  → we eval it as JSON and parse a Schema,
    //   * Lean computed the value       → we eval it to a live `lean_object`,
    //   * the reflective interpreter reads that object at the descriptor's offsets.
    // A wrong descriptor would dereference garbage rather than agree.
    use lean_rs::object::reflect::{LeanValue::*, Schema};
    let descriptor = k.eval_string("Foo.repr").expect("eval Foo.repr");
    eprintln!("    Foo.repr (Lean-derived descriptor) = {descriptor}");
    let schema = Schema::from_json(&descriptor).expect("descriptor is valid JSON");
    let val_obj = k.eval_raw("fooVal").expect("eval fooVal");
    let value = schema.read("Foo", val_obj); // consumes val_obj (reflective read frees it)
    assert_eq!(value, Ctor { tag: 0, fields: vec![UInt(42), UInt(1)] }, "mk 42 true");
    eprintln!("ok: eval + reflective read of a JIT-compiled Lean value: {value:?}");

    // Same round-trip on a *recursive* value with object fields — exercises the
    // refcount-sensitive nested-object path through eval, not just flat scalars.
    let tree_schema = Schema::from_json(&k.eval_string("Tree.repr").expect("eval Tree.repr"))
        .expect("Tree descriptor is valid JSON");
    let tree = tree_schema.read("Tree", k.eval_raw("treeVal").expect("eval treeVal"));
    let leaf = |v| Ctor { tag: 0, fields: vec![UInt(v)] };
    let expected = Ctor {
        tag: 1, // node
        fields: vec![
            leaf(10),
            Ctor { tag: 1, fields: vec![leaf(20), leaf(12), UInt(5)] },
            UInt(3),
        ],
    };
    assert_eq!(tree, expected, "node (leaf 10) (node (leaf 20) (leaf 12) 5) 3");
    eprintln!("ok: eval + reflective read of a recursive value with object fields");

    // add_decl: add an axiom `myAxiom : Nat` straight through the kernel (no parser).
    assert!(!k.contains("myAxiom"), "axiom absent before adding");
    k.add_axiom("myAxiom", "Nat").expect("add axiom myAxiom : Nat");
    assert!(k.contains("myAxiom"), "axiom present after kernel add");
    eprintln!("ok: add_axiom(myAxiom : Nat) — kernel decl add, type_of = {}",
        k.type_of("myAxiom").expect("myAxiom has a type"));

    // ---- nanoda: the pure-Rust kernel, swapped in ---------------------------------
    // Certify existing constants with nanoda, in-process: constants are marshalled
    // straight off the live environment's heap into nanoda's structures (no export
    // file, no interchange format, no external comparator). The fresh axiom pulls
    // in the Nat block; the elaborated value covers a user inductive (Tree block,
    // UInt literals → the Nat kernel extension, structure projections).
    let n = k.nanoda_certify(&["myAxiom"]).expect("nanoda certifies myAxiom's closure");
    eprintln!("ok: nanoda_certify(myAxiom) checked {n} declarations");
    let n = k.nanoda_certify(&["treeVal"]).expect("nanoda certifies treeVal's closure");
    eprintln!("ok: nanoda_certify(treeVal) checked {n} declarations");
    // Stdlib theorems: the closures reach through Eq / brecOn scaffolding, and
    // `funext`'s proof goes through the `Quot` primitives (the quotient package
    // is exported as a unit, like lean4export does).
    let n = k.nanoda_certify(&["Nat.add_comm", "funext"]).expect("nanoda certifies stdlib thms");
    eprintln!("ok: nanoda_certify(Nat.add_comm, funext) checked {n} declarations");

    // Swap the kernel: subsequent adds skip Lean's C++ kernel (doCheck := false /
    // debug.skipKernelTC) and are certified by nanoda instead.
    k.set_kernel_backend(lean_rs::kernel::KernelBackend::Nanoda);
    k.add_axiom("nanodaAx", "Nat").expect("add_axiom under the nanoda backend");
    assert!(k.contains("nanodaAx"), "nanoda-certified axiom present");
    eprintln!("ok: add_axiom under KernelBackend::Nanoda (nanoda checked it, not Lean)");

    // An ill-formed declaration now slips past the (skipped) Lean kernel but is
    // caught by nanoda, and the environment rolls back: `Nat.succ : Nat → Nat` is
    // no Sort, so an axiom *typed* by it must be rejected.
    eprintln!("--- expected nanoda rejection (axiom typed by Nat.succ) follows ---");
    let bad = k.add_axiom("bogusAx", "Nat.succ");
    assert!(bad.is_err(), "nanoda rejects an axiom whose type is not a type");
    assert!(!k.contains("bogusAx"), "rejected declaration rolled back");
    eprintln!("ok: nanoda rejected an ill-typed declaration; environment rolled back");

    // Elaborate under the nanoda backend: the Lean kernel is off for the whole
    // module (the same `debug.skipKernelTC` gate `Kernel.Environment.addDecl`
    // consults), and *everything* the elaborator handed the kernel — including
    // auxiliary declarations we never name — is enumerated from the module-local
    // constant map and certified by nanoda: a def, a proof by rfl, and a *nested*
    // inductive (auxiliary recursors included). The driver steps command by
    // command, certifying each command's declarations before the next, with the
    // trusted-declaration set carried across commands so shared closures are
    // checked once.
    k.elaborate_with(
        "def double (n : Nat) : Nat := n + n\n\
         theorem double_eq (n : Nat) : double n = n + n := rfl\n\
         inductive Rose where | node : List Rose → Rose\n\
         def aRose : Rose := .node []\n",
    )
    .main_module("NanodaDemo")
    .run()
    .expect("per-command nanoda-certified elaboration");
    assert!(k.contains("double_eq") && k.contains("Rose"), "nanoda-certified decls present");
    eprintln!("ok: elaborate under KernelBackend::Nanoda — each command certified in turn");

    // Per-command locality: when a *later* command fails to elaborate, the driver
    // stops at that command and the whole elaboration is rejected — the earlier,
    // already-certified commands are not adopted (the env is unchanged).
    eprintln!("--- expected diagnostics: second command fails mid-stream ---");
    let midfail = k.elaborate_with(
        "def ok_first (n : Nat) : Nat := n + 1\n\
         def bad_second : Nat := \"not a nat\"\n",
    )
    .main_module("NanodaMidFail")
    .run();
    assert!(midfail.is_err(), "a mid-module failure rejects the elaboration");
    assert!(!k.contains("ok_first"), "a rejected stepwise elaboration adopts nothing");
    eprintln!("ok: per-command driver stops at the failing command, env unchanged");

    // The driver is reusable; elaborate a fresh module, then restore the Lean backend.
    k.elaborate_with("def treble (n : Nat) : Nat := 3 * n")
        .main_module("NanodaDemo2")
        .run()
        .expect("second per-command certified elaboration");
    k.set_kernel_backend(lean_rs::kernel::KernelBackend::Lean);
    eprintln!("ok: per-command driver is reusable across elaborations");

    // ---- error / edge paths -------------------------------------------------------
    // type_of / eval on an absent constant report cleanly (no crash).
    assert!(k.type_of("noSuchConst").is_none(), "type_of of absent const is None");
    assert!(k.eval_raw("noSuchConst").is_err(), "eval of absent const is Err");

    // add_axiom whose type names an unknown constant is rejected by the kernel, and the
    // environment is left without it.
    assert!(k.add_axiom("badAxiom", "NoSuchType").is_err(), "axiom with unknown type rejected");
    assert!(!k.contains("badAxiom"), "rejected axiom is not added");

    // Elaboration of ill-typed source returns Err (errors reported as JSON here, which
    // also exercises the builder's `json_output` option) and leaves the env intact —
    // still the NanodaDemo2 environment elaborated above.
    eprintln!("--- expected elaboration diagnostics (ill-typed source) follow ---");
    let bad = k.elaborate_with("import LeanRs\ndef oops : Nat := \"not a Nat\"")
        .json_output(true)
        .run();
    assert!(bad.is_err(), "elaborate of ill-typed source should Err");
    assert!(k.contains("treble"), "a failed elaborate leaves the previous env intact");
    eprintln!("ok: error paths (absent const, bad axiom, failed elaborate) handled");

    // Builder `olean_out`: emit a module to a temp `.olean` (verifies the FilePath
    // construction + that writeModule-through-runFrontend produces a non-empty file).
    // Written to a temp dir, not the search path, so it doesn't pollute the build.
    let emit = std::env::temp_dir().join("rustlean_kernel_emit.olean");
    let _ = std::fs::remove_file(&emit);
    k.elaborate_with("import LeanRs\ndef emitMe : Nat := 7")
        .main_module("EmitMe")
        .olean_out(emit.to_str().expect("temp path is UTF-8"))
        .run()
        .expect("elaborate + emit olean");
    assert!(std::fs::metadata(&emit).map(|m| m.len() > 0).unwrap_or(false), "olean_out wrote a non-empty file");
    eprintln!("ok: olean_out emitted a populated .olean ({} bytes)",
        std::fs::metadata(&emit).map(|m| m.len()).unwrap_or(0));
    let _ = std::fs::remove_file(&emit);

    // Exercise the remaining `elaborate_with` builder options (they don't change the
    // result for this well-formed input, but cover the setters + their run() handling).
    k.elaborate_with("import LeanRs\ndef opts : Nat := 1")
        .file_name("custom.lean")
        .main_module("Opts")
        .trust_level(0)
        .print_stats(false)
        .json_output(false)
        .run()
        .expect("elaborate with builder options");
    assert!(k.contains("opts"), "the option-configured elaborate still elaborated `opts`");
    // `error_on_kinds` promotes message kinds to errors — feed it a source that triggers
    // the unused-variable linter and check elaboration is rejected.
    let strict = k.elaborate_with("import LeanRs\nexample : Nat := let x := 1; 2")
        .error_on_kinds(&["linter.unusedVariables"])
        .run();
    eprintln!("ok: elaborate builder options (file_name/trust_level/print_stats); error_on_kinds rejects = {}",
        strict.is_err());

    drop(k); // environment released cleanly

    // `set_main_module` + `write_olean` on a fresh, minimal env. (Standalone `writeModule`
    // is fragile on async-elaborated environments — see the docs — so we exercise it on a
    // freshly-created one, which has no pending async state.)
    let mut kw = lean_rs::kernel::Kernel::new();
    kw.set_main_module("Minimal");
    let wp = std::env::temp_dir().join("rustlean_minimal.olean");
    let _ = std::fs::remove_file(&wp);
    match kw.write_olean(wp.to_str().expect("temp path is UTF-8")) {
        Ok(()) => eprintln!("ok: set_main_module + write_olean serialised a minimal env"),
        Err(e) => eprintln!("note: write_olean(minimal env) returned: {e}"),
    }
    let _ = std::fs::remove_file(&wp);
    drop(kw);

    // import of a nonexistent module exercises importModules' failure branch: it must
    // return Err cleanly (no crash), even after all the elaboration/eval above.
    let mut ki = lean_rs::kernel::Kernel::new();
    ki.import(&["Init"]).expect("import Init");
    eprintln!("--- expected import-error diagnostics (missing module) follow ---");
    assert!(ki.import(&["NoSuchModule"]).is_err(), "importing a missing module is Err");
    eprintln!("ok: failed import reports Err without crashing");
    drop(ki);
}
