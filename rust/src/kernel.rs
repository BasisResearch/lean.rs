//! Embedding the Lean elaborator in Rust: a [`Kernel`] linear resource wrapping a
//! Lean `Environment`. Rust orchestrates the kernel directly through the
//! `lean_*` FFI entry points (whose signatures come from the shipped Lean source,
//! `src/lean/Lean/Environment.lean`) rather than calling a thin Lean wrapper.
//!
//! Foundation slice: init + environment lifecycle. The elaborator-driving
//! (`processCommands`) and `lean_eval_const` (which returns a live `lean_object`
//! the reflective interpreter can read) build on this.

use std::sync::Once;

use crate::raw::{self, Obj};

unsafe extern "C" {
    /// Full init — runtime + the Lean package's runtime support. Replaces
    /// `lean_initialize_runtime_module` for code that touches the `Lean` package.
    fn lean_initialize();
    /// The `Lean` module initializer: runs its `init` blocks, registering the
    /// env-extension registry and `IO.initializing` ref (the null ST ref that
    /// crashed `mk_empty_environment`). One arg (`builtin`), returns an IO result.
    fn initialize_Lean(builtin: u8) -> Obj;
    /// Leave the "initializing" phase, after which environments may be created.
    fn lean_io_mark_end_initialization();
    /// Create the global task manager (`g_task_manager`). The elaborator's default
    /// async mode spawns tasks; without this, the first spawn hits a runtime
    /// assertion (`g_task_manager` null). The generated Lean `main` calls this too.
    fn lean_init_task_manager();
    /// `mkEmptyEnvironment (trustLevel : UInt32) : IO Environment`.
    fn lean_mk_empty_environment(trust_level: u32, world: Obj) -> Obj;
    /// Populate the module search path from `LEAN_PATH` + the builtin (toolchain) path.
    fn lean_init_search_path(world: Obj) -> Obj;
    /// `Name.mkStr (pre : Name) (s : String) : Name` — safe name construction (hash).
    fn lean_name_mk_string(prefix: Obj, s: Obj) -> Obj;
    /// `importModules (imports) (opts) (trustLevel) (plugins) (leakEnv) (loadExts)
    /// (level) (arts) : IO Environment`. All 8 params are explicit at the FFI — Lean
    /// applies the defaults at the call site, so we supply them here.
    fn l_Lean_importModules(
        imports: Obj,
        opts: Obj,
        trust_level: u32,
        plugins: Obj,
        leak_env: u8,
        load_exts: u8,
        level: u8,
        arts: Obj,
        world: Obj,
    ) -> Obj;
    /// Print an IO error result to stderr (for diagnostics on import failure).
    fn lean_io_result_show_error(r: Obj);
    /// `Lean.writeModule (env) (fname : System.FilePath) : IO Unit` — serialise an
    /// environment to a `.olean` at `fname`. `env` consumed; `fname` consumed.
    fn l_Lean_writeModule(env: Obj, fname: Obj, world: Obj) -> Obj;
    /// `Lean.Environment.setMainModule (env) (m : Name) : Environment` — set the
    /// module name the env serialises under. Consumes `env` and `m`, returns new env.
    fn l_Lean_Environment_setMainModule(env: Obj, name: Obj) -> Obj;
    /// `@[extern "lean_eval_const"] evalConstCore (α) (env : @& Environment)
    /// (opts : @& Options) (constName : @& Name) : Except String α`. JIT-evaluates a
    /// *compiled* constant via the IR interpreter, returning its live runtime value as
    /// `α` (erased to a `lean_object`). All three args are borrowed (`@&`). Result is
    /// `Except`: `error`(tag 0) carries a `String`, `ok`(tag 1) carries the value.
    fn lean_eval_const(env: Obj, opts: Obj, name: Obj) -> Obj;
    /// `Lean.Environment.find? (env) (n : Name) (skipRealize : Bool) : Option
    /// ConstantInfo` — the *elaboration*-level lookup (the `@[export]
    /// lean_environment_find` is `Kernel.Environment.find?`, a different struct layout
    /// that crashes on our async `Lean.Environment`). Consumes `env` and `name`.
    fn l_Lean_Environment_find_x3f(env: Obj, name: Obj, skip_realize: u8) -> Obj;
    /// `Lean.Environment.contains (env) (n : Name) (skipRealize : Bool) : Bool` —
    /// elaboration-level membership. Consumes `env` and `name`; returns a `uint8`.
    fn l_Lean_Environment_contains(env: Obj, name: Obj, skip_realize: u8) -> u8;
    /// `ConstantInfo.type (info) : Expr` — the declared type. `info` borrowed.
    fn l_Lean_ConstantInfo_type(info: Obj) -> Obj;
    /// `Expr.const` smart constructor: `(name : Name) (levels : List Level) : Expr`.
    /// Computes the cached `Expr.Data` (hash/flags) that raw `alloc_ctor` would miss.
    fn lean_expr_mk_const(name: Obj, levels: Obj) -> Obj;
    /// `Lean.Environment.addDeclCore (env) (maxHeartbeats : USize) (decl : @&
    /// Declaration) (cancelTk? : @& Option IO.CancelToken) (doCheck : Bool) : Except
    /// Kernel.Exception Environment`. Unlike the raw `lean_elab_add_decl`, this also
    /// registers the new constants in the elaboration-visible maps, so `find?`/
    /// `contains` see them. `env` consumed; `decl`/`cancelTk?` borrowed. Result:
    /// `error`(0) = exception, `ok`(1) = new env.
    fn l_Lean_Environment_addDeclCore(
        env: Obj,
        max_heartbeats: usize,
        decl: Obj,
        cancel_tk: Obj,
        do_check: u8,
    ) -> Obj;
    /// `Expr.dbgToString (e : Expr) : String` — a structural rendering (no `MetaM`
    /// needed). Used as a fallback when surface-syntax pretty-printing fails. Only the
    /// boxed wrapper is exported; its ABI (boxed in/out) matches ours.
    #[link_name = "l_Lean_Expr_dbgToString___boxed"]
    fn l_Lean_Expr_dbgToString(e: Obj) -> Obj;
    /// `PrettyPrinter.ppExprLegacy (env) (mctx) (lctx) (opts) (e) : IO Format` — the
    /// surface-syntax pretty-printer that runs in plain `IO` (no `CoreM` driver), given
    /// the contexts explicitly. Consumes all five object args.
    fn l_Lean_PrettyPrinter_ppExprLegacy(
        env: Obj,
        mctx: Obj,
        lctx: Obj,
        opts: Obj,
        e: Obj,
        world: Obj,
    ) -> Obj;
    /// `Std.Format.pretty (f) (width) (indent) (column) : String` — render a `Format`
    /// to a string at the given width. `width`/`indent`/`column` are `Nat`s.
    fn l_Std_Format_pretty(f: Obj, width: Obj, indent: Obj, column: Obj) -> Obj;
    /// Empty `LocalContext`, a data-section global initialised by `initialize_Lean`.
    static l_Lean_LocalContext_empty: Obj;
    /// `Inhabited MetavarContext` instance. `Inhabited` is a 1-field class (a trivial
    /// wrapper), so this global *is* the empty `MetavarContext` value.
    static l_Lean_instInhabitedMetavarContext: Obj;
    /// `@[export] Options.getEmpty (_ : Unit) : Options` — Lean's own constructor for
    /// `Options.empty`. We call it rather than rebuild the nested
    /// `Options{map : NameMap, hasTrace}` → `TreeMap → DTreeMap → Impl.leaf` chain by
    /// hand (version-fragile). Takes a Unit (`box(0)`), returns an owned `Options`.
    fn lean_options_get_empty(unit: Obj) -> Obj;
    /// `Lean.Elab.runFrontend (input opts fileName mainModuleName trustLevel
    /// oleanFileName? ileanFileName? jsonOutput errorOnKinds plugins printStats
    /// setup?) : IO (Option Environment)`. Parses the source (imports come from its
    /// own header), elaborates every command, reports diagnostics to stderr itself,
    /// and yields `some env` on success or `none` if any command errored.
    fn l_Lean_Elab_runFrontend(
        input: Obj,
        opts: Obj,
        file_name: Obj,
        main_module: Obj,
        trust_level: u32,
        olean_file: Obj,
        ilean_file: Obj,
        json_output: u8,
        error_on_kinds: Obj,
        plugins: Obj,
        print_stats: u8,
        setup: Obj,
        world: Obj,
    ) -> Obj;
}

/// Build a Lean `String` from a Rust `&str`.
unsafe fn mk_string(s: &str) -> Obj {
    raw::lrs_mk_string_from_bytes(s.as_ptr() as *const _, s.len())
}

/// Copy a Lean `String` object's UTF-8 bytes into an owned Rust `String` (borrows
/// `s`; does not change its refcount). Lossy on invalid UTF-8 (Lean strings are
/// UTF-8, so this is a safety net, not an expected path).
unsafe fn read_string(s: Obj) -> String {
    let len = raw::lrs_string_size(s) - 1; // size counts the trailing NUL
    let bytes = core::slice::from_raw_parts(raw::lrs_string_cstr(s) as *const u8, len);
    String::from_utf8_lossy(bytes).into_owned()
}

/// Build an `Option System.FilePath` from an optional path. `FilePath` is a 1-field
/// wrapper over `String`, so it is represented as the `String` itself; `some` is the
/// `Option` ctor with tag 1 wrapping it, `none` is `box(0)`.
unsafe fn opt_filepath(path: Option<&str>) -> Obj {
    match path {
        None => raw::lrs_box(0),
        Some(p) => {
            let o = raw::lrs_alloc_ctor(1, 1, 0); // Option.some
            raw::lrs_ctor_set(o, 0, mk_string(p)); // FilePath ≡ its String
            o
        }
    }
}

/// Consume an owned, known-`ok` IO result and return its value as an *owned*
/// reference. The shim's getter borrows (it's `lean_io_result_get_value`), so we
/// must `inc` the value before releasing `res` — otherwise `dec(res)` can free the
/// value out from under us (a use-after-free).
unsafe fn io_take_value(res: Obj) -> Obj {
    let v = raw::lrs_io_result_get_value(res); // borrowed from res
    raw::lrs_inc(v); // take our own reference before res is dropped
    raw::lrs_dec(res);
    v
}

/// An empty `Options` (`{ map := ∅, hasTrace := false }`), built by Lean itself.
unsafe fn empty_options() -> Obj {
    lean_options_get_empty(raw::lrs_box(0))
}

/// An empty `NameMap`, extracted from an empty `Options` (its `map` field). The
/// element type is irrelevant at runtime for an empty tree, so this serves as the
/// empty `NameMap ImportArtifacts` that `importModules` wants for `arts`.
unsafe fn empty_namemap() -> Obj {
    let opts = empty_options();
    let map = raw::lrs_ctor_get(opts, 0); // borrowed field
    raw::lrs_inc(map); // take our own reference
    raw::lrs_dec(opts);
    map
}

/// Build a Lean `Name` from a dotted string, e.g. `"Lean.Elab"`.
unsafe fn mk_name(dotted: &str) -> Obj {
    let mut name = raw::lrs_box(0); // Name.anonymous
    for comp in dotted.split('.') {
        name = lean_name_mk_string(name, mk_string(comp)); // consumes both, returns extended Name
    }
    name
}

/// Build an `Import { module, importAll := false, isExported := true, isMeta := false }`.
/// Layout: one object field (the `Name`) + three `Bool` scalars packed at bytes 8/9/10.
unsafe fn mk_import(module: Obj) -> Obj {
    let o = raw::lrs_alloc_ctor(0, 1, 3);
    raw::lrs_ctor_set(o, 0, module); // module : Name
    raw::lrs_ctor_set_uint8(o, 8, 0); // importAll = false
    raw::lrs_ctor_set_uint8(o, 9, 1); // isExported = true
    raw::lrs_ctor_set_uint8(o, 10, 0); // isMeta = false
    o
}

/// Run the full Lean initialization protocol exactly once (as the generated
/// `main` does): `lean_initialize` → the `Lean` module initializer → mark end.
fn init_lean() {
    static INIT: Once = Once::new();
    INIT.call_once(|| unsafe {
        lean_initialize();
        let res = initialize_Lean(1 /* builtin */);
        assert!(raw::lrs_io_result_is_ok(res), "initialize_Lean failed");
        raw::lrs_dec(res);
        lean_init_task_manager(); // required before the elaborator spawns async tasks
        lean_io_mark_end_initialization();
        // Populate the module search path (reads `LEAN_PATH` + the toolchain path),
        // so `import` can find `.olean`s by name.
        let r = lean_init_search_path(raw::lrs_io_mk_world());
        assert!(raw::lrs_io_result_is_ok(r), "lean_init_search_path failed");
        raw::lrs_dec(r);
    });
}

/// A Lean elaborator `Environment`, owned as a linear resource — exactly one
/// `Kernel` owns the environment, and dropping it releases the reference.
pub struct Kernel {
    env: Obj,
}

/// Configures how the (once-per-process) Lean runtime is brought up — chiefly the
/// module search path. Obtained from [`Kernel::builder`]; [`build`](Self::build)
/// produces the kernel.
///
/// If `LEAN_PATH` is unset, the search path is **discovered**: any
/// [`lean_path`](Self::lean_path) overrides first, then the consumer's
/// `.lake/build/lib/lean` (when present under the working directory), then the
/// toolchain stdlib (probed via `lean --print-prefix`, falling back to the path baked
/// in at build time) — so embedders no longer hand-set the env var. Explicit
/// `lean_path` entries are prepended even when `LEAN_PATH` is set.
///
/// The runtime initialises once per process, so only the *first* kernel's
/// configuration takes effect; later builders reuse the existing runtime.
#[derive(Default)]
pub struct KernelBuilder {
    lean_path: Vec<String>,
}

impl KernelBuilder {
    /// Prepend a directory to the module search path (may be called repeatedly).
    pub fn lean_path(mut self, dir: impl Into<String>) -> Self {
        self.lean_path.push(dir.into());
        self
    }

    /// Compose the search path, bring the runtime up (once), and create a fresh
    /// empty environment.
    pub fn build(self) -> Kernel {
        let existing = std::env::var("LEAN_PATH").ok().filter(|p| !p.is_empty());
        if !self.lean_path.is_empty() || existing.is_none() {
            let mut parts = self.lean_path;
            match existing {
                Some(p) => parts.push(p),
                None => parts.extend(discovered_lean_path()),
            }
            // SAFETY: before any Lean init and (by contract) before the embedder
            // spawns threads — same discipline the hand-set incantation required.
            unsafe { std::env::set_var("LEAN_PATH", parts.join(":")) };
        }
        init_lean();
        unsafe {
            let res = lean_mk_empty_environment(0, raw::lrs_io_mk_world());
            assert!(raw::lrs_io_result_is_ok(res), "mkEmptyEnvironment failed");
            let env = io_take_value(res);
            Kernel { env }
        }
    }
}

/// The default module search path when the embedder set nothing: the consumer's Lake
/// build products (if any), then the toolchain stdlib — probed from the active `lean`
/// so an `elan` toolchain switch is honoured, with the build-time path as fallback
/// (`lean_init_search_path` cannot derive the builtin path inside an embedded binary).
fn discovered_lean_path() -> Vec<String> {
    let mut parts = Vec::new();
    for cand in [".lake/build/lib/lean", ".lake/build/lib"] {
        if std::path::Path::new(cand).is_dir() {
            parts.push(cand.to_string());
        }
    }
    let toolchain = std::process::Command::new("lean")
        .arg("--print-prefix")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|p| format!("{}/lib/lean", p.trim()))
        .unwrap_or_else(|| env!("LEAN_TOOLCHAIN_LIB").to_string());
    parts.push(toolchain);
    parts
}

impl Kernel {
    /// Configure runtime bring-up (search path overrides) before creating the kernel.
    pub fn builder() -> KernelBuilder {
        KernelBuilder::default()
    }

    /// Initialise Lean (once) and create a fresh empty environment, discovering the
    /// module search path if `LEAN_PATH` is unset (see [`KernelBuilder`]). Panics if
    /// Lean initialization fails (a should-never-happen after the init protocol).
    pub fn new() -> Self {
        Self::builder().build()
    }

    /// Import the named modules — loaded as `.olean`s off the search path (the
    /// declared-modules protocol) — replacing the environment with one that has
    /// them. This is how arbitrary client libraries are brought in: name them and
    /// point `LEAN_PATH` at their build dir; no linking of their symbols.
    pub fn import(&mut self, modules: &[&str]) -> Result<(), String> {
        unsafe {
            let mut imports = raw::lrs_mk_empty_array();
            for &m in modules {
                imports = raw::lrs_array_push(imports, mk_import(mk_name(m)));
            }
            let res = l_Lean_importModules(
                imports,
                empty_options(),             // opts = Options.empty (built by Lean)
                0,                           // trustLevel
                raw::lrs_mk_empty_array(), // plugins = #[]
                0,                           // leakEnv = false
                0,                           // loadExts = false
                2,                           // level = OLeanLevel.private (exported=0,server=1,private=2)
                empty_namemap(),             // arts = empty NameMap ImportArtifacts
                raw::lrs_io_mk_world(),
            );
            if raw::lrs_io_result_is_ok(res) {
                let env = io_take_value(res);
                raw::lrs_dec(self.env); // drop the empty environment we started with
                self.env = env;
                Ok(())
            } else {
                lean_io_result_show_error(res); // print the cause to stderr
                raw::lrs_dec(res);
                Err(format!("importModules {modules:?} failed"))
            }
        }
    }

    /// Serialise the current environment to a `.olean` file at `path`. The file is
    /// named for the environment's main module; importing that module name off the
    /// search path re-loads exactly these declarations — including ones added
    /// programmatically (e.g. via [`add_axiom`](Self::add_axiom)) with no `.lean`
    /// source. This is the foundation for emitting Lean bindings from Rust by binary
    /// serialisation rather than generated source.
    pub fn write_olean(&self, path: &str) -> Result<(), String> {
        unsafe {
            raw::lrs_inc(self.env); // writeModule consumes its env argument
            let res = l_Lean_writeModule(self.env, mk_string(path), raw::lrs_io_mk_world());
            if raw::lrs_io_result_is_ok(res) {
                raw::lrs_dec(res);
                Ok(())
            } else {
                lean_io_result_show_error(res);
                raw::lrs_dec(res);
                Err(format!("writeModule to {path:?} failed"))
            }
        }
    }

    /// Set the module name this environment serialises under (the name a consumer
    /// `import`s, and the basename of the written `.olean`).
    pub fn set_main_module(&mut self, name: &str) {
        unsafe {
            // setMainModule consumes its env arg and returns the updated one — move our
            // reference in and take the result.
            self.env = l_Lean_Environment_setMainModule(self.env, mk_name(name));
        }
    }

    /// Is a declaration with this name present in the environment?
    pub fn contains(&self, name: &str) -> bool {
        unsafe {
            raw::lrs_inc(self.env); // `contains` consumes its env argument
            let n = mk_name(name);
            l_Lean_Environment_contains(self.env, n, 1) != 0 // skipRealize = true
        }
    }

    /// The declared type of a constant, rendered to a structural string (via
    /// `Expr.dbgToString`), or `None` if the constant is absent. This is the debug
    /// rendering, not surface-syntax pretty-printing (which needs a `MetaM` context).
    pub fn type_of(&self, name: &str) -> Option<String> {
        unsafe {
            raw::lrs_inc(self.env); // `find?` consumes its env argument
            let n = mk_name(name);
            let info = l_Lean_Environment_find_x3f(self.env, n, 0); // Option ConstantInfo (owned)
            if raw::lrs_is_scalar(info) {
                raw::lrs_dec(info); // none
                return None;
            }
            let ci = raw::lrs_ctor_get(info, 0); // some info (borrowed field)
            raw::lrs_inc(ci); // own it before dropping the Option
            raw::lrs_dec(info);
            let ty = l_Lean_ConstantInfo_type(ci); // consumes ci, returns owned Expr
            Some(self.pretty_expr(ty)) // consumes ty
        }
    }

    /// Pretty-print an `Expr` (consumed) to surface syntax via `ppExprLegacy`, falling
    /// back to the structural `Expr.dbgToString` if the pretty-printer errors.
    unsafe fn pretty_expr(&self, e: Obj) -> String {
        raw::lrs_inc(e); // a spare reference for the fallback path
        raw::lrs_inc(self.env); // ppExprLegacy consumes env
        raw::lrs_inc(l_Lean_LocalContext_empty); // …and the contexts
        raw::lrs_inc(l_Lean_instInhabitedMetavarContext);
        let res = l_Lean_PrettyPrinter_ppExprLegacy(
            self.env,
            l_Lean_instInhabitedMetavarContext, // empty MetavarContext (Inhabited default)
            l_Lean_LocalContext_empty,          // empty LocalContext
            empty_options(),
            e, // consumes the original reference
            raw::lrs_io_mk_world(),
        );
        if raw::lrs_io_result_is_ok(res) {
            let fmt = io_take_value(res); // Format (owned)
            // pretty at width 120, indent 0, column 0
            let s = l_Std_Format_pretty(fmt, raw::lrs_box(120), raw::lrs_box(0), raw::lrs_box(0));
            let out = read_string(s);
            raw::lrs_dec(s);
            raw::lrs_dec(e); // drop the spare
            out
        } else {
            raw::lrs_dec(res);
            let s = l_Lean_Expr_dbgToString(e); // consumes the spare
            let out = read_string(s);
            raw::lrs_dec(s);
            out
        }
    }

    /// Evaluate a *compiled* constant by name to its live runtime value, returning the
    /// raw owned `lean_object`. The caller interprets it — e.g. a reflective read with
    /// a descriptor, or [`eval_string`](Self::eval_string) for a `String`. Errors if
    /// the constant is missing, not compiled, or otherwise not evaluable.
    ///
    /// Constants elaborated through [`elaborate`](Self::elaborate) are compiled by the
    /// frontend, so `def`s are evaluable; `noncomputable` ones are not.
    pub fn eval_raw(&self, name: &str) -> Result<Obj, String> {
        unsafe {
            let opts = empty_options();
            let n = mk_name(name);
            // env/opts/name are all borrowed (`@&`): the callee keeps none of them, so
            // we free the two we own (env is the kernel's) after the call.
            let res = lean_eval_const(self.env, opts, n);
            raw::lrs_dec(opts);
            raw::lrs_dec(n);
            // res : Except String α — error(tag 0) = String, ok(tag 1) = value.
            match raw::lrs_obj_tag(res) {
                0 => {
                    let msg = read_string(raw::lrs_ctor_get(res, 0));
                    raw::lrs_dec(res);
                    Err(msg)
                }
                _ => {
                    let val = raw::lrs_ctor_get(res, 0); // borrowed field
                    raw::lrs_inc(val);
                    raw::lrs_dec(res);
                    Ok(val)
                }
            }
        }
    }

    /// Evaluate a compiled constant and marshal it into `T` through the
    /// [`FromLean`](crate::marshal::FromLean) conversion core — PyO3's
    /// `.extract::<T>()` analogue:
    ///
    /// ```ignore
    /// let n: i64 = k.eval("answer")?;
    /// let xs: Vec<u64> = k.eval("someArray")?;
    /// let pair: (i64, String) = k.eval("aProd")?;
    /// let foo: Foo = k.eval("fooVal")?;   // any #[derive(FromLean)] mirror
    /// ```
    ///
    /// The constant's Lean type must be what `T` marshals from (the same contract as
    /// an `@[extern]` signature); use an *owned* `T` (not `&str`/`&Handle`).
    /// [`eval_raw`](Self::eval_raw) remains the untyped escape hatch.
    pub fn eval<T: crate::marshal::FromLean>(&self, name: &str) -> Result<T, String> {
        let val = self.eval_raw(name)?; // owned, boxed
        Ok(T::from_ffi(T::ffi_from_boxed(val)))
    }

    /// Evaluate a compiled constant of type `String` and copy its bytes out. Use for
    /// e.g. a `#derive_repr_def`-generated `T.repr` descriptor. (The constant must
    /// actually be a `String`; otherwise the read is meaningless.)
    pub fn eval_string(&self, name: &str) -> Result<String, String> {
        unsafe {
            let val = self.eval_raw(name)?;
            let s = read_string(val);
            raw::lrs_dec(val);
            Ok(s)
        }
    }

    /// Add an axiom `name : <typeConst>` directly through the kernel, bypassing the
    /// parser and elaborator. `type_const` names an existing constant used as the
    /// axiom's type (e.g. `"Nat"`). On success the environment is replaced with one
    /// containing the new axiom. This is the minimal `addDecl` path; constructing
    /// `Declaration`s with arbitrary `Expr` types/values needs a fuller `Expr` builder.
    pub fn add_axiom(&mut self, name: &str, type_const: &str) -> Result<(), String> {
        unsafe {
            // ConstantVal { name, levelParams := [], type := .const typeConst [] }
            let cv = raw::lrs_alloc_ctor(0, 3, 0);
            raw::lrs_ctor_set(cv, 0, mk_name(name));
            raw::lrs_ctor_set(cv, 1, raw::lrs_box(0)); // levelParams = []
            raw::lrs_ctor_set(cv, 2, lean_expr_mk_const(mk_name(type_const), raw::lrs_box(0)));
            // AxiomVal { toConstantVal := cv, isUnsafe := false } — `extends` stores the
            // parent as a sub-object field, not flattened.
            let av = raw::lrs_alloc_ctor(0, 1, 1);
            raw::lrs_ctor_set(av, 0, cv);
            raw::lrs_ctor_set_uint8(av, 8, 0); // isUnsafe = false (byte after 1 object ptr)
            // Declaration.axiomDecl av  (ctor index 0, one object field)
            let decl = raw::lrs_alloc_ctor(0, 1, 0);
            raw::lrs_ctor_set(decl, 0, av);

            raw::lrs_inc(self.env); // addDeclCore consumes its env argument
            let res = l_Lean_Environment_addDeclCore(
                self.env,
                0,    // unlimited heartbeats
                decl, // consumed by addDeclCore — must NOT dec it again below (was a double-free)
                raw::lrs_box(0), // cancelTk? = none
                1,                 // doCheck = true
            );
            // Except Kernel.Exception Environment — error(0) / ok(1).
            match raw::lrs_obj_tag(res) {
                1 => {
                    let env = raw::lrs_ctor_get(res, 0); // ok env (borrowed)
                    raw::lrs_inc(env);
                    raw::lrs_dec(res);
                    raw::lrs_dec(self.env);
                    self.env = env;
                    Ok(())
                }
                _ => {
                    raw::lrs_dec(res); // Kernel.Exception (not formatted here)
                    Err(format!("addDecl of axiom {name:?} : {type_const} rejected by the kernel"))
                }
            }
        }
    }

    /// Elaborate a batch of Lean commands with default settings. The `source` carries
    /// its own `import` header (e.g. `import LeanRs`), so this performs import +
    /// elaboration in one step and replaces the environment with the result. For
    /// non-default settings (module name, trust level, `.olean` output, …) use
    /// [`elaborate_with`](Self::elaborate_with).
    pub fn elaborate(&mut self, source: &str) -> Result<(), String> {
        self.elaborate_with(source).run()
    }

    /// Begin a configurable elaboration (builder). Set options with the chained
    /// methods on [`Elaborate`], then finish with [`Elaborate::run`]:
    ///
    /// ```no_run
    /// # fn f(k: &mut lean_rs::kernel::Kernel) -> Result<(), String> {
    /// k.elaborate_with("import LeanRs\n#check 1")
    ///     .main_module("Demo")
    ///     .json_output(true)
    ///     .run()
    /// # }
    /// ```
    pub fn elaborate_with<'k>(&'k mut self, source: &str) -> Elaborate<'k> {
        Elaborate {
            kernel: self,
            source: source.to_string(),
            file_name: "<rust>".to_string(),
            main_module: "Main".to_string(),
            trust_level: 0,
            json_output: false,
            print_stats: false,
            error_on_kinds: Vec::new(),
            olean_out: None,
            ilean_out: None,
        }
    }
}

/// A configurable elaboration over a [`Kernel`], created by
/// [`Kernel::elaborate_with`]. Every setter takes a semantic Rust type; the Lean-object
/// construction is internal. Terminate the chain with [`run`](Self::run), which
/// replaces the kernel's environment on success.
pub struct Elaborate<'k> {
    kernel: &'k mut Kernel,
    source: String,
    file_name: String,
    main_module: String,
    trust_level: u32,
    json_output: bool,
    print_stats: bool,
    error_on_kinds: Vec<String>,
    olean_out: Option<String>,
    ilean_out: Option<String>,
}

impl<'k> Elaborate<'k> {
    /// Source-file name used in diagnostic messages (default `"<rust>"`).
    pub fn file_name(mut self, name: &str) -> Self {
        self.file_name = name.to_string();
        self
    }

    /// Module name the source elaborates as — the dotted name reported in
    /// diagnostics and used for any `.olean`/`.ilean` output (default `"Main"`).
    pub fn main_module(mut self, name: &str) -> Self {
        self.main_module = name.to_string();
        self
    }

    /// Import trust level (default `0`). A higher level skips some `.olean`
    /// consistency checks when loading imports.
    pub fn trust_level(mut self, level: u32) -> Self {
        self.trust_level = level;
        self
    }

    /// Emit diagnostics as JSON lines on stderr instead of human-readable text
    /// (default `false`). This changes only the *diagnostic format* — the result is
    /// still an environment, never JSON. To read data out of the elaborated
    /// environment, evaluate a constant from it, not this flag.
    pub fn json_output(mut self, on: bool) -> Self {
        self.json_output = on;
        self
    }

    /// Print elaboration statistics to stderr after processing (default `false`).
    pub fn print_stats(mut self, on: bool) -> Self {
        self.print_stats = on;
        self
    }

    /// Message kinds to promote to hard errors (e.g. `"linter.unusedVariables"`).
    /// Each is parsed as a dotted `Name`.
    pub fn error_on_kinds(mut self, kinds: &[&str]) -> Self {
        self.error_on_kinds = kinds.iter().map(|s| s.to_string()).collect();
        self
    }

    /// Also serialise the resulting environment to this `.olean` path on success.
    pub fn olean_out(mut self, path: &str) -> Self {
        self.olean_out = Some(path.to_string());
        self
    }

    /// Also write the `.ilean` (server index) for the elaborated module to this path.
    pub fn ilean_out(mut self, path: &str) -> Self {
        self.ilean_out = Some(path.to_string());
        self
    }

    /// Run the elaboration. On success the kernel's environment is replaced with the
    /// elaborated one and `Ok(())` is returned; on any command error (already reported
    /// to stderr in the configured format) `Err` is returned and the environment is
    /// left unchanged.
    pub fn run(self) -> Result<(), String> {
        unsafe {
            // errorOnKinds : Array Name
            let mut error_on_kinds = raw::lrs_mk_empty_array();
            for kind in &self.error_on_kinds {
                error_on_kinds = raw::lrs_array_push(error_on_kinds, mk_name(kind));
            }
            let res = l_Lean_Elab_runFrontend(
                mk_string(&self.source),
                empty_options(),
                mk_string(&self.file_name),
                mk_name(&self.main_module),
                self.trust_level,
                opt_filepath(self.olean_out.as_deref()),
                opt_filepath(self.ilean_out.as_deref()),
                self.json_output as u8,
                error_on_kinds,
                raw::lrs_mk_empty_array(), // plugins = #[] (dynlibs; not exposed yet)
                self.print_stats as u8,
                raw::lrs_box(0), // setup? = none
                raw::lrs_io_mk_world(),
            );
            // runFrontend's IO action itself succeeds; failure is signalled by a
            // `none` Option value (errors were already reported to stderr).
            assert!(raw::lrs_io_result_is_ok(res), "runFrontend IO failed");
            let opt_env = io_take_value(res); // owned Option Environment
            if raw::lrs_is_scalar(opt_env) {
                // none = box(0): one or more commands errored (already reported).
                return Err("elaboration failed (see stderr)".to_string());
            }
            let env = raw::lrs_ctor_get(opt_env, 0); // some env (borrowed field)
            raw::lrs_inc(env);
            raw::lrs_dec(opt_env);
            raw::lrs_dec(self.kernel.env);
            self.kernel.env = env;
            Ok(())
        }
    }
}

impl Drop for Kernel {
    fn drop(&mut self) {
        unsafe { raw::lrs_dec(self.env) };
    }
}
