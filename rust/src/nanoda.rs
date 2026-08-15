//! Swap [nanoda](https://github.com/ammkrn/nanoda_lib) — a pure-Rust Lean 4
//! kernel — in for Lean's built-in C++ kernel, in-process.
//!
//! This is direct Rust↔Lean interop, no interchange format anywhere: the
//! marshaller walks `ConstantInfo`/`Expr`/`Level`/`Name` objects straight off
//! the Lean heap (raw ctor tags/fields) and interns them into nanoda's own
//! hash-consed DAG through the vendored crate's `build::EnvBuilder`, following
//! the transitive constant dependency closure. The finished environment is
//! checked by nanoda's type checker on a dedicated big-stack worker thread
//! (nanoda reports failure by panicking; the panic is caught at the join and
//! surfaced as an `Err` — only the built environment, plain Rust data, crosses
//! the thread boundary).
//!
//! The hook into Lean sits on the same gate Lean's own kernel calls go
//! through: `Kernel.Environment.addDecl` branches on `debug.skipKernelTC`, and
//! `Environment.addDeclCore` takes `doCheck`. Under
//! [`KernelBackend::Nanoda`](crate::kernel::KernelBackend) the
//! [`Kernel`](crate::kernel::Kernel) flips exactly those switches and routes
//! the checking here instead — for elaboration, everything the elaborator
//! handed the kernel (the module-local constant map, enumerated by
//! [`module_local_names`]) is certified, with rollback on rejection.
//!
//! Fidelity notes (loud seams, not silent gaps):
//! * `unsafe` declarations are skipped — the kernel proper never trusts them,
//!   and nanoda has no unsafe fragment.
//! * `partial` definitions are marshalled as *opaque* (checked once, never
//!   unfolded), matching how the kernel treats them for definitional equality;
//!   nanoda rejects the `partial` marker outright.
//! * mdata nodes are erased and `letE.nondep` is normalized to `false` — both
//!   are checker-irrelevant hints that would otherwise split the hash-consing.
//! * free variables / metavariables / level mvars in a type or value are a
//!   hard error — such a declaration is not kernel-checkable.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use nanoda_lib::build::{ConstructorDecl, EnvBuilder, InductiveBlockType, RecursorDecl};
use nanoda_lib::env::ReducibilityHint;
use nanoda_lib::expr::BinderStyle;
use nanoda_lib::util::{Config, ExportFile, ExprPtr, LevelPtr, NamePtr};
use num_bigint::BigUint;

use crate::kernel::{mk_name, mk_string, read_string};
use crate::raw::{self, Obj};

unsafe extern "C" {
    /// `Lean.Environment.find? (env) (n) (skipRealize) : Option ConstantInfo`.
    /// Consumes `env` and `n` (also declared in `kernel.rs`; same symbol).
    fn l_Lean_Environment_find_x3f(env: Obj, name: Obj, skip_realize: u8) -> Obj;
    /// `Name.mkStr (pre : Name) (s : String) : Name` — consumes both.
    fn lean_name_mk_string(prefix: Obj, s: Obj) -> Obj;
    /// `@[export] Environment.toKernelEnv : Environment → Kernel.Environment` —
    /// waits for pending async checking, then yields the kernel-facing
    /// environment (whose `constants : SMap` splits imported constants from
    /// module-local ones). Consumes `env`.
    fn lean_elab_environment_to_kernel_env(env: Obj) -> Obj;
    /// `@[export lean_environment_find] Kernel.Environment.find? (env) (n : Name)
    /// : Option ConstantInfo` — lookup on a *kernel* environment (a different
    /// struct from the async elaboration `Lean.Environment`, so this must not be
    /// called on the latter). Consumes `env` and `name`.
    fn lean_environment_find(env: Obj, name: Obj) -> Obj;
}

/// RAII ownership of a Lean object reference: `dec`'d exactly once on drop, so
/// early `?`-returns in the walkers cannot leak `find?` results.
struct Owned(Obj);

impl Owned {
    /// Borrow the wrapped object.
    fn get(&self) -> Obj {
        self.0
    }
}

impl Drop for Owned {
    fn drop(&mut self) {
        unsafe { raw::lrs_dec(self.0) }
    }
}

/// Read a `Nat` object that must fit `u64` (indices, arities, name components).
unsafe fn nat_u64(n: Obj) -> Result<u64, String> {
    if raw::lrs_nat_fits_u64(n) == 1 {
        Ok(raw::lrs_uint64_of_nat(n))
    } else {
        Err("Nat field exceeds u64 where a small number was expected".to_string())
    }
}

/// Read a `Nat` field that nanoda stores as `u16` (binder/param counts).
unsafe fn nat_u16(n: Obj) -> Result<u16, String> {
    u16::try_from(nat_u64(n)?).map_err(|_| "Nat field exceeds the checker's u16".to_string())
}

/// An arbitrary-precision `Nat` (borrowed) as a `BigUint`, for nat literals.
/// Small values go straight through; bignums are peeled in 10^18 chunks with
/// the runtime's own div/mod.
unsafe fn nat_biguint(n: Obj) -> BigUint {
    if raw::lrs_nat_fits_u64(n) == 1 {
        return BigUint::from(raw::lrs_uint64_of_nat(n));
    }
    const CHUNK: u64 = 1_000_000_000_000_000_000; // 10^18
    let base = Owned(raw::lrs_uint64_to_nat(CHUNK));
    let zero = Owned(raw::lrs_uint64_to_nat(0));
    // An owned copy of `n` to walk down (n + 0).
    let mut cur = Owned(raw::lrs_nat_add(n, zero.get()));
    let big_chunk = BigUint::from(CHUNK);
    let mut out = BigUint::ZERO;
    let mut scale = BigUint::from(1u8);
    while raw::lrs_nat_fits_u64(cur.get()) != 1 {
        let rem = Owned(raw::lrs_nat_mod(cur.get(), base.get()));
        out += BigUint::from(raw::lrs_uint64_of_nat(rem.get())) * &scale;
        scale *= &big_chunk;
        cur = Owned(raw::lrs_nat_div(cur.get(), base.get()));
    }
    out + BigUint::from(raw::lrs_uint64_of_nat(cur.get())) * scale
}

/// Collect the (borrowed) elements of a Lean `List` object.
unsafe fn list_items(mut l: Obj) -> Vec<Obj> {
    let mut items = Vec::new();
    while !raw::lrs_is_scalar(l) {
        items.push(raw::lrs_ctor_get(l, 0));
        l = raw::lrs_ctor_get(l, 1);
    }
    items
}

/// The nanoda spelling of a `BinderInfo` scalar.
fn binder_style(bi: u8) -> Result<BinderStyle, String> {
    match bi {
        0 => Ok(BinderStyle::Default),
        1 => Ok(BinderStyle::Implicit),
        2 => Ok(BinderStyle::StrictImplicit),
        3 => Ok(BinderStyle::InstanceImplicit),
        b => Err(format!("unexpected BinderInfo value {b}")),
    }
}

/// Dotted rendering of a `Name` object (diagnostics only).
unsafe fn name_string(n: Obj) -> String {
    if raw::lrs_is_scalar(n) {
        return String::new();
    }
    let pre = name_string(raw::lrs_ctor_get(n, 0));
    let comp = match raw::lrs_obj_tag(n) {
        1 => read_string(raw::lrs_ctor_get(n, 1)),
        _ => raw::lrs_uint64_of_nat(raw::lrs_ctor_get(n, 1)).to_string(),
    };
    if pre.is_empty() {
        comp
    } else {
        format!("{pre}.{comp}")
    }
}

/// Extend a (borrowed) `Name` with a string component, returning an owned name.
unsafe fn name_append(pre: Obj, s: &str) -> Owned {
    raw::lrs_inc(pre);
    Owned(lean_name_mk_string(pre, mk_string(s)))
}

/// The checker configuration for a kernel swap: both literal extensions on
/// (Lean's kernel has them), serial checking (we run on one worker thread),
/// and no axiom allow-list — the Lean kernel accepts any axiom the elaborator
/// hands it, so a drop-in replacement must too. Axiom *policy* stays with the
/// caller, who can inspect the environment.
fn swap_config() -> Config {
    swap_config_threads(0)
}

/// [`swap_config`] with an explicit checker thread count (nanoda checks the
/// declaration slices in parallel when `num_threads > 1`; used for the
/// whole-environment run).
fn swap_config_threads(num_threads: usize) -> Config {
    Config {
        export_file_path: None,
        use_stdin: false,
        permitted_axioms: None,
        unpermitted_axiom_hard_error: false,
        unsafe_permit_all_axioms: true,
        num_threads,
        nat_extension: true,
        string_extension: true,
        pp_declars: None,
        unknown_pp_declar_hard_error: false,
        pp_options: Default::default(),
        pp_output_path: None,
        pp_to_stdout: false,
        print_success_message: false,
        print_axioms: false,
    }
}

/// One marshalling pass over a live environment: walks constants' heap objects
/// and interns them into a nanoda [`EnvBuilder`], declarations in dependency
/// (= checking) order.
struct Marshal {
    /// The environment object, borrowed for the walk. When `kernel_env` is set
    /// this is a `Kernel.Environment` (looked up via `lean_environment_find`);
    /// otherwise a `Lean.Environment` (looked up via `Environment.find?`).
    env: Obj,
    /// Whether `env` is a (realized) kernel environment. The Lean-facing certify
    /// entry points convert to a kernel env first, so a mid-elaboration async
    /// environment is realized before it is marshalled.
    kernel_env: bool,
    b: EnvBuilder<'static>,
    /// Heap-pointer memo for expressions (over the builder's structural
    /// interning). Safe because every walked expression is borrowed from the
    /// environment and stays live for the whole marshalling pass; names are not
    /// memoized this way (they can be transient — see `name_ptr`).
    expr_memo: HashMap<usize, ExprPtr<'static>>,
    /// Constants already marshalled (or deliberately skipped).
    visited: HashSet<NamePtr<'static>>,
    /// Inductive (dotted name) → its recursors' live `Name` objects. Built for
    /// the whole-environment path by grouping every `recInfo` under the
    /// inductives in its `all` field — the reliable way to find an inductive's
    /// recursors (nested inductives have auxiliaries the `<ind>.rec_N` naming
    /// heuristic misses). Empty for the partial-closure paths, which fall back
    /// to [`probe_recursors`](Self::probe_recursors).
    rec_map: HashMap<String, Vec<Obj>>,
}

impl Marshal {
    fn new(env: Obj) -> Self {
        Self::with_env(env, false)
    }

    /// A marshaller over a realized `Kernel.Environment`.
    fn new_kernel(env: Obj) -> Self {
        Self::with_env(env, true)
    }

    /// A kernel-env marshaller whose finished environment checks with
    /// `num_threads` in parallel.
    fn new_kernel_threads(env: Obj, num_threads: usize) -> Self {
        let mut m = Self::with_env(env, true);
        m.b = EnvBuilder::new(swap_config_threads(num_threads));
        m
    }

    fn with_env(env: Obj, kernel_env: bool) -> Self {
        Marshal {
            env,
            kernel_env,
            b: EnvBuilder::new(swap_config()),
            expr_memo: HashMap::new(),
            visited: HashSet::new(),
            rec_map: HashMap::new(),
        }
    }

    // --- names -----------------------------------------------------------------

    unsafe fn name_ptr(&mut self, n: Obj) -> Result<NamePtr<'static>, String> {
        if raw::lrs_is_scalar(n) {
            return Ok(self.b.anonymous());
        }
        // NB: no heap-address memo here. Transient `Name` objects (`name_append`
        // probe candidates, `mk_name` dotted names) are freed after use and their
        // addresses reused, so an address→NamePtr cache returns stale pointers for
        // a *different* name at a recycled address. The builder's `name_str`/
        // `name_num` already dedup structurally, which is the correct memo.
        let pre = self.name_ptr(raw::lrs_ctor_get(n, 0))?;
        match raw::lrs_obj_tag(n) {
            1 => {
                let s = read_string(raw::lrs_ctor_get(n, 1));
                Ok(self.b.name_str(pre, s))
            }
            2 => Ok(self.b.name_num(pre, nat_u64(raw::lrs_ctor_get(n, 1))?)),
            t => Err(format!("unexpected Name ctor tag {t}")),
        }
    }

    // --- levels ----------------------------------------------------------------

    unsafe fn level_ptr(&mut self, l: Obj) -> Result<LevelPtr<'static>, String> {
        if raw::lrs_is_scalar(l) {
            return Ok(self.b.zero());
        }
        match raw::lrs_obj_tag(l) {
            1 => {
                let c = self.level_ptr(raw::lrs_ctor_get(l, 0))?;
                Ok(self.b.level_succ(c))
            }
            2 => {
                let a = self.level_ptr(raw::lrs_ctor_get(l, 0))?;
                let b = self.level_ptr(raw::lrs_ctor_get(l, 1))?;
                Ok(self.b.level_max(a, b))
            }
            3 => {
                let a = self.level_ptr(raw::lrs_ctor_get(l, 0))?;
                let b = self.level_ptr(raw::lrs_ctor_get(l, 1))?;
                Ok(self.b.level_imax(a, b))
            }
            4 => {
                let n = self.name_ptr(raw::lrs_ctor_get(l, 0))?;
                Ok(self.b.level_param(n))
            }
            5 => Err("level metavariable in a declaration — not kernel-checkable".to_string()),
            t => Err(format!("unexpected Level ctor tag {t}")),
        }
    }

    /// A declaration's `levelParams : List Name`, as nanoda uparams.
    unsafe fn uparams(&mut self, level_params: Obj) -> Result<nanoda_lib::util::LevelsPtr<'static>, String> {
        let mut names = Vec::new();
        for n in list_items(level_params) {
            names.push(self.name_ptr(n)?);
        }
        Ok(self.b.uparams(&names))
    }

    unsafe fn name_list(&mut self, names: Obj) -> Result<Vec<NamePtr<'static>>, String> {
        list_items(names).into_iter().map(|n| self.name_ptr(n)).collect()
    }

    // --- exprs -----------------------------------------------------------------

    /// The already-interned pointer of `e`'s `i`th object field (children are
    /// guaranteed interned before their parent's `Emit` runs).
    unsafe fn child(&self, e: Obj, i: u32) -> ExprPtr<'static> {
        let c = raw::lrs_ctor_get(e, i) as usize;
        *self.expr_memo.get(&c).expect("child interned before parent emit")
    }

    /// Walk an expression iteratively (proof terms nest too deep for the call
    /// stack). `Walk` visits a node, pushing `Emit` under its children so every
    /// child is interned before the parent is assembled; the `pending` set keeps
    /// shared DAG nodes from being expanded twice. `pending` is **local to this
    /// call**: marshalling a `const`/`proj` dependency re-enters `dump_constant`
    /// (and thus a nested `expr_ptr`), and Lean hash-conses expressions, so a
    /// shared node must not be treated as "in progress" across the nested call —
    /// only the interning memo (`expr_memo`) is shared, and that is monotone.
    unsafe fn expr_ptr(&mut self, root: Obj) -> Result<ExprPtr<'static>, String> {
        enum Task {
            Walk(Obj),
            Emit(Obj),
        }
        let mut pending: HashSet<usize> = HashSet::new();
        let mut stack = vec![Task::Walk(root)];
        while let Some(task) = stack.pop() {
            match task {
                Task::Walk(e) => {
                    let ptr = e as usize;
                    if self.expr_memo.contains_key(&ptr) || pending.contains(&ptr) {
                        continue;
                    }
                    match raw::lrs_obj_tag(e) {
                        0 | 3 | 4 | 9 => {
                            // leaves (bvar / sort / const / lit): intern in place
                            let p = self.marshal_leaf(e)?;
                            self.expr_memo.insert(ptr, p);
                        }
                        1 => return Err("free variable in a declaration — not kernel-checkable".into()),
                        2 => return Err("metavariable in a declaration — not kernel-checkable".into()),
                        5 => {
                            pending.insert(ptr);
                            stack.push(Task::Emit(e));
                            stack.push(Task::Walk(raw::lrs_ctor_get(e, 0)));
                            stack.push(Task::Walk(raw::lrs_ctor_get(e, 1)));
                        }
                        6 | 7 => {
                            pending.insert(ptr);
                            stack.push(Task::Emit(e));
                            stack.push(Task::Walk(raw::lrs_ctor_get(e, 1)));
                            stack.push(Task::Walk(raw::lrs_ctor_get(e, 2)));
                        }
                        8 => {
                            pending.insert(ptr);
                            stack.push(Task::Emit(e));
                            stack.push(Task::Walk(raw::lrs_ctor_get(e, 1)));
                            stack.push(Task::Walk(raw::lrs_ctor_get(e, 2)));
                            stack.push(Task::Walk(raw::lrs_ctor_get(e, 3)));
                        }
                        10 => {
                            // mdata: transparent — the node maps to its child
                            pending.insert(ptr);
                            stack.push(Task::Emit(e));
                            stack.push(Task::Walk(raw::lrs_ctor_get(e, 1)));
                        }
                        11 => {
                            // the projected structure's declaration is a checking
                            // dependency even though no `const` node names it
                            let ty_name = raw::lrs_ctor_get(e, 0);
                            self.dump_constant(ty_name)?;
                            pending.insert(ptr);
                            stack.push(Task::Emit(e));
                            stack.push(Task::Walk(raw::lrs_ctor_get(e, 2)));
                        }
                        t => return Err(format!("unexpected Expr ctor tag {t}")),
                    }
                }
                Task::Emit(e) => {
                    let ptr = e as usize;
                    let p = match raw::lrs_obj_tag(e) {
                        5 => {
                            let (f, a) = (self.child(e, 0), self.child(e, 1));
                            self.b.expr_app(f, a)
                        }
                        tag @ (6 | 7) => {
                            let n = self.name_ptr(raw::lrs_ctor_get(e, 0))?;
                            let (ty, body) = (self.child(e, 1), self.child(e, 2));
                            // layout: 3 obj fields, the u64 `data` computed field
                            // at 24, then `binderInfo` at 32
                            let bi = binder_style(raw::lrs_ctor_get_uint8(e, 32))?;
                            if tag == 6 {
                                self.b.expr_lambda(n, bi, ty, body)
                            } else {
                                self.b.expr_pi(n, bi, ty, body)
                            }
                        }
                        8 => {
                            let n = self.name_ptr(raw::lrs_ctor_get(e, 0))?;
                            let (ty, v, body) =
                                (self.child(e, 1), self.child(e, 2), self.child(e, 3));
                            // `nondep` normalized to false: a defeq-irrelevant
                            // hint that would otherwise split the hash-consing
                            self.b.expr_let(n, ty, v, body, false)
                        }
                        10 => self.child(e, 1),
                        11 => {
                            let n = self.name_ptr(raw::lrs_ctor_get(e, 0))?;
                            let i = nat_u64(raw::lrs_ctor_get(e, 1))? as usize;
                            let s = self.child(e, 2);
                            self.b.expr_proj(n, i, s)
                        }
                        t => return Err(format!("unexpected Expr ctor tag {t} at emit")),
                    };
                    pending.remove(&ptr);
                    self.expr_memo.insert(ptr, p);
                }
            }
        }
        Ok(*self.expr_memo.get(&(root as usize)).expect("root interned"))
    }

    /// Intern a childless-expr node (bvar / sort / const / lit). `const` nodes
    /// pull in the named constant's declaration first — this is where the
    /// dependency closure grows.
    unsafe fn marshal_leaf(&mut self, e: Obj) -> Result<ExprPtr<'static>, String> {
        match raw::lrs_obj_tag(e) {
            0 => {
                let i = nat_u64(raw::lrs_ctor_get(e, 0))?;
                let i = u16::try_from(i)
                    .map_err(|_| format!("de Bruijn index {i} exceeds the checker's u16"))?;
                Ok(self.b.expr_var(i))
            }
            3 => {
                let l = self.level_ptr(raw::lrs_ctor_get(e, 0))?;
                Ok(self.b.expr_sort(l))
            }
            4 => {
                let name = raw::lrs_ctor_get(e, 0);
                self.dump_constant(name)?;
                let n = self.name_ptr(name)?;
                let mut us = Vec::new();
                for l in list_items(raw::lrs_ctor_get(e, 1)) {
                    us.push(self.level_ptr(l)?);
                }
                let levels = self.b.levels(&us);
                Ok(self.b.expr_const(n, levels))
            }
            9 => {
                let lit = raw::lrs_ctor_get(e, 0);
                match raw::lrs_obj_tag(lit) {
                    0 => {
                        let n = nat_biguint(raw::lrs_ctor_get(lit, 0));
                        // the Nat kernel extension needs Nat's declaration
                        self.dump_constant_named("Nat", true)?;
                        self.b.expr_nat_lit(n).ok_or_else(|| "Nat extension off".to_string())
                    }
                    _ => {
                        let s = read_string(raw::lrs_ctor_get(lit, 0));
                        // the String kernel extension needs these two
                        self.dump_constant_named("Char.ofNat", true)?;
                        self.dump_constant_named("String.ofList", true)?;
                        self.b.expr_str_lit(s).ok_or_else(|| "String extension off".to_string())
                    }
                }
            }
            t => Err(format!("unexpected leaf Expr ctor tag {t}")),
        }
    }

    // --- constants -------------------------------------------------------------

    /// `Environment.find?` on a borrowed name; `Some` payload kept alive by the
    /// returned guard (the `ConstantInfo` is a borrowed field of it).
    unsafe fn find(&self, name: Obj) -> Option<Owned> {
        raw::lrs_inc(self.env);
        raw::lrs_inc(name);
        let opt = if self.kernel_env {
            lean_environment_find(self.env, name)
        } else {
            l_Lean_Environment_find_x3f(self.env, name, 1)
        };
        if raw::lrs_is_scalar(opt) {
            None
        } else {
            Some(Owned(opt))
        }
    }

    /// Marshal a constant (and, transitively, everything it depends on) by its
    /// dotted string name. With `if_present`, silently skip absent constants
    /// (the literal-extension deps).
    unsafe fn dump_constant_named(&mut self, dotted: &str, if_present: bool) -> Result<(), String> {
        let n = Owned(mk_name(dotted));
        if if_present && self.find(n.get()).is_none() {
            return Ok(());
        }
        self.dump_constant(n.get())
    }

    /// The heart of the closure marshaller: insert `name`'s declaration after
    /// all of its dependencies.
    unsafe fn dump_constant(&mut self, name: Obj) -> Result<(), String> {
        let nptr = self.name_ptr(name)?;
        if !self.visited.insert(nptr) {
            return Ok(()); // already dumped (or in progress) — guards all re-entry
        }
        let opt = self
            .find(name)
            .ok_or_else(|| format!("constant `{}` not found in environment", name_string(name)))?;
        let info = raw::lrs_ctor_get(opt.get(), 0); // ConstantInfo (borrowed from opt)
        let val = raw::lrs_ctor_get(info, 0); // the payload *Val (borrowed)
        match raw::lrs_obj_tag(info) {
            // axiomInfo
            0 => {
                self.visited.insert(nptr);
                if raw::lrs_ctor_get_uint8(val, 8) != 0 {
                    return Ok(()); // unsafe axiom: skipped
                }
                let cv = raw::lrs_ctor_get(val, 0);
                let ty = self.expr_ptr(raw::lrs_ctor_get(cv, 2))?;
                let ups = self.uparams(raw::lrs_ctor_get(cv, 1))?;
                self.b.add_axiom(nptr, ups, ty)
            }
            // defnInfo
            1 => {
                self.visited.insert(nptr);
                let safety = raw::lrs_ctor_get_uint8(val, 32); // 0 unsafe / 1 safe / 2 partial
                if safety == 0 {
                    return Ok(());
                }
                let cv = raw::lrs_ctor_get(val, 0);
                let ty = self.expr_ptr(raw::lrs_ctor_get(cv, 2))?;
                let ups = self.uparams(raw::lrs_ctor_get(cv, 1))?;
                if safety == 2 {
                    // `partial`: the kernel stores the type but does not check the
                    // value (the body is the compiler's unsafe recursion, e.g.
                    // `f._unsafe_rec`, which is skipped). Marshal as an axiom —
                    // trust the type, don't check the unsafe value — matching how
                    // the kernel treats a partial definition.
                    return self.b.add_axiom(nptr, ups, ty);
                }
                let value = self.expr_ptr(raw::lrs_ctor_get(val, 1))?;
                let hints = raw::lrs_ctor_get(val, 2);
                let hint = if raw::lrs_is_scalar(hints) {
                    match raw::lrs_obj_tag(hints) {
                        0 => ReducibilityHint::Opaque,
                        _ => ReducibilityHint::Abbrev,
                    }
                } else {
                    let h = raw::lrs_ctor_get_uint32(hints, 0);
                    ReducibilityHint::Regular(
                        u16::try_from(h)
                            .map_err(|_| format!("reducibility height {h} exceeds u16"))?,
                    )
                };
                self.b.add_definition(nptr, ups, ty, value, hint)
            }
            // thmInfo
            2 => {
                self.visited.insert(nptr);
                let cv = raw::lrs_ctor_get(val, 0);
                let ty = self.expr_ptr(raw::lrs_ctor_get(cv, 2))?;
                let value = self.expr_ptr(raw::lrs_ctor_get(val, 1))?;
                let ups = self.uparams(raw::lrs_ctor_get(cv, 1))?;
                self.b.add_theorem(nptr, ups, ty, value)
            }
            // opaqueInfo
            3 => {
                self.visited.insert(nptr);
                if raw::lrs_ctor_get_uint8(val, 24) != 0 {
                    return Ok(()); // unsafe opaque: skipped
                }
                let cv = raw::lrs_ctor_get(val, 0);
                let ty = self.expr_ptr(raw::lrs_ctor_get(cv, 2))?;
                let value = self.expr_ptr(raw::lrs_ctor_get(val, 1))?;
                let ups = self.uparams(raw::lrs_ctor_get(cv, 1))?;
                self.b.add_opaque(nptr, ups, ty, value)
            }
            // quotInfo: always the full Quot package, in order, after Eq
            4 => self.dump_quot_package(),
            // inductInfo: the whole mutual block as a unit
            5 => self.dump_inductive_block(val),
            // ctorInfo: defer to the parent inductive's block
            6 => {
                // ConstructorVal.isUnsafe is the byte after 5 object fields.
                if raw::lrs_ctor_get_uint8(val, 40) != 0 {
                    return Ok(()); // unsafe constructor: skipped with its block
                }
                let induct = raw::lrs_ctor_get(val, 1);
                self.dump_constant(induct)?;
                if !self.b.is_declared(nptr) {
                    return Err(format!(
                        "constructor `{}` was not covered by its inductive block",
                        name_string(name)
                    ));
                }
                Ok(())
            }
            // recInfo: defer to the blocks of the inductives it eliminates
            7 => {
                // RecursorVal.isUnsafe is the byte after 7 object fields and `k`.
                if raw::lrs_ctor_get_uint8(val, 57) != 0 {
                    return Ok(()); // unsafe recursor: skipped with its block
                }
                for ind in list_items(raw::lrs_ctor_get(val, 1)) {
                    self.dump_constant(ind)?;
                }
                if !self.b.is_declared(nptr) {
                    return Err(format!(
                        "recursor `{}` was not captured by its inductive block \
                         (unrecognized auxiliary recursor naming?)",
                        name_string(name)
                    ));
                }
                Ok(())
            }
            t => Err(format!("unexpected ConstantInfo ctor tag {t}")),
        }
    }

    /// `Eq` first, then `Quot` / `Quot.mk` / `Quot.lift` / `Quot.ind` — the
    /// fixed order nanoda's `check_quot` validates against.
    unsafe fn dump_quot_package(&mut self) -> Result<(), String> {
        self.dump_constant_named("Eq", false)?;
        let quot_names = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"];
        // Mark all four visited up front so their types' `Quot` references
        // don't re-enter this dump.
        let mut members = Vec::new();
        for q in quot_names {
            let n = Owned(mk_name(q));
            let nptr = self.name_ptr(n.get())?;
            let opt = self
                .find(n.get())
                .ok_or_else(|| format!("Quot package member `{q}` not found in environment"))?;
            self.visited.insert(nptr);
            members.push((nptr, opt));
        }
        for (i, (nptr, opt)) in members.iter().enumerate() {
            let info = raw::lrs_ctor_get(opt.get(), 0);
            if raw::lrs_obj_tag(info) != 4 {
                return Err(format!("`{}` is not a quotient primitive", quot_names[i]));
            }
            let val = raw::lrs_ctor_get(info, 0);
            let kind = raw::lrs_ctor_get_uint8(val, 8) as usize;
            if kind != i {
                return Err(format!("Quot package member `{}` has kind {kind}", quot_names[i]));
            }
            let cv = raw::lrs_ctor_get(val, 0);
            let ty = self.expr_ptr(raw::lrs_ctor_get(cv, 2))?;
            let ups = self.uparams(raw::lrs_ctor_get(cv, 1))?;
            self.b.add_quot(*nptr, ups, ty)?;
        }
        Ok(())
    }

    /// The recursors of an inductive block: from the prebuilt [`rec_map`] when
    /// available (whole-environment path — reliable for nested inductives),
    /// otherwise by name probing.
    unsafe fn block_recursors(
        &mut self,
        inds: &[Obj],
    ) -> Result<Vec<(NamePtr<'static>, Owned)>, String> {
        if self.rec_map.is_empty() {
            return self.probe_recursors(inds);
        }
        let mut found = Vec::new();
        let mut seen = HashSet::new();
        for &ind in inds {
            let rec_names = self.rec_map.get(&name_string(ind)).cloned().unwrap_or_default();
            for rec_name in rec_names {
                let nptr = self.name_ptr(rec_name)?;
                if seen.insert(nptr) {
                    let opt = self.find(rec_name).ok_or_else(|| {
                        format!("recursor `{}` not found in environment", name_string(rec_name))
                    })?;
                    found.push((nptr, opt));
                }
            }
        }
        Ok(found)
    }

    /// Kernel-generated recursors of a mutual block: `<ind>.rec` for each
    /// member, plus `<ind>.rec_<i>` auxiliaries from nested occurrences. Probed
    /// by name (the kernel is the only thing that mints recursors, and these
    /// are its only naming schemes); each hit is validated to be a `recInfo`.
    unsafe fn probe_recursors(
        &mut self,
        inds: &[Obj],
    ) -> Result<Vec<(NamePtr<'static>, Owned)>, String> {
        let mut found = Vec::new();
        let mut seen = HashSet::new();
        for &ind in inds {
            let mut i = 0u32;
            loop {
                let suffix = if i == 0 { "rec".to_string() } else { format!("rec_{i}") };
                let cand = name_append(ind, &suffix);
                let Some(opt) = self.find(cand.get()) else { break };
                if raw::lrs_obj_tag(raw::lrs_ctor_get(opt.get(), 0)) != 7 {
                    break; // name exists but is not a recursor — stop probing
                }
                let nptr = self.name_ptr(cand.get())?;
                if seen.insert(nptr) {
                    found.push((nptr, opt));
                }
                i += 1;
            }
        }
        Ok(found)
    }

    /// One block insert for the whole mutual family: every inductive in `all`,
    /// their constructors, and the block's recursors, checked by nanoda as a
    /// unit.
    unsafe fn dump_inductive_block(&mut self, base_val: Obj) -> Result<(), String> {
        // Fetch every inductive of the block.
        let all_names = list_items(raw::lrs_ctor_get(base_val, 3));
        let mut inds: Vec<(NamePtr<'static>, Owned)> = Vec::new();
        for &ind_name in &all_names {
            let nptr = self.name_ptr(ind_name)?;
            let opt = self.find(ind_name).ok_or_else(|| {
                format!("inductive `{}` not found in environment", name_string(ind_name))
            })?;
            let info = raw::lrs_ctor_get(opt.get(), 0);
            if raw::lrs_obj_tag(info) != 5 {
                return Err(format!("`{}` is not an inductive", name_string(ind_name)));
            }
            inds.push((nptr, opt));
        }
        // Unsafe blocks are skipped whole (mark members so references don't retry).
        let is_unsafe = inds.iter().any(|(_, opt)| {
            let val = raw::lrs_ctor_get(raw::lrs_ctor_get(opt.get(), 0), 0);
            raw::lrs_ctor_get_uint8(val, 49) != 0
        });
        // Constructors of every member, in declaration order.
        let mut ctors: Vec<(NamePtr<'static>, Owned)> = Vec::new();
        for (_, opt) in &inds {
            let val = raw::lrs_ctor_get(raw::lrs_ctor_get(opt.get(), 0), 0);
            for ctor_name in list_items(raw::lrs_ctor_get(val, 4)) {
                let cptr = self.name_ptr(ctor_name)?;
                let copt = self.find(ctor_name).ok_or_else(|| {
                    format!("constructor `{}` not found in environment", name_string(ctor_name))
                })?;
                if raw::lrs_obj_tag(raw::lrs_ctor_get(copt.get(), 0)) != 6 {
                    return Err(format!("`{}` is not a constructor", name_string(ctor_name)));
                }
                ctors.push((cptr, copt));
            }
        }
        // Mark all members — inductives, constructors, and recursors — visited
        // before walking any types (so references don't re-enter the dump) and
        // before the unsafe early-out (so an unsafe block's recursors, dumped as
        // roots, are skipped rather than reported as "not captured").
        let recs = self.block_recursors(&all_names)?;
        for (nptr, _) in inds.iter().chain(ctors.iter()).chain(recs.iter()) {
            self.visited.insert(*nptr);
        }
        if is_unsafe {
            return Ok(());
        }

        // Walk all types (external deps stream in first), then rec rule RHSs.
        let mut ind_decls = Vec::new();
        for (nptr, opt) in &inds {
            let val = raw::lrs_ctor_get(raw::lrs_ctor_get(opt.get(), 0), 0);
            let cv = raw::lrs_ctor_get(val, 0);
            let ty = self.expr_ptr(raw::lrs_ctor_get(cv, 2))?;
            let ups = self.uparams(raw::lrs_ctor_get(cv, 1))?;
            ind_decls.push(InductiveBlockType {
                name: *nptr,
                uparams: ups,
                ty,
                is_recursive: raw::lrs_ctor_get_uint8(val, 48) != 0,
                num_nested: nat_u16(raw::lrs_ctor_get(val, 5))?,
                num_params: nat_u16(raw::lrs_ctor_get(val, 1))?,
                num_indices: nat_u16(raw::lrs_ctor_get(val, 2))?,
                all_ind_names: self.name_list(raw::lrs_ctor_get(val, 3))?,
                all_ctor_names: self.name_list(raw::lrs_ctor_get(val, 4))?,
            });
        }
        let mut ctor_decls = Vec::new();
        for (nptr, opt) in &ctors {
            let val = raw::lrs_ctor_get(raw::lrs_ctor_get(opt.get(), 0), 0);
            let cv = raw::lrs_ctor_get(val, 0);
            let ty = self.expr_ptr(raw::lrs_ctor_get(cv, 2))?;
            let ups = self.uparams(raw::lrs_ctor_get(cv, 1))?;
            ctor_decls.push(ConstructorDecl {
                name: *nptr,
                uparams: ups,
                ty,
                inductive_name: self.name_ptr(raw::lrs_ctor_get(val, 1))?,
                ctor_idx: nat_u16(raw::lrs_ctor_get(val, 2))?,
                num_params: nat_u16(raw::lrs_ctor_get(val, 3))?,
                num_fields: nat_u16(raw::lrs_ctor_get(val, 4))?,
            });
        }
        let mut rec_decls = Vec::new();
        for (nptr, opt) in &recs {
            let val = raw::lrs_ctor_get(raw::lrs_ctor_get(opt.get(), 0), 0);
            let cv = raw::lrs_ctor_get(val, 0);
            let ty = self.expr_ptr(raw::lrs_ctor_get(cv, 2))?;
            let ups = self.uparams(raw::lrs_ctor_get(cv, 1))?;
            let mut rules = Vec::new();
            for rule in list_items(raw::lrs_ctor_get(val, 6)) {
                let ctor = self.name_ptr(raw::lrs_ctor_get(rule, 0))?;
                let nfields = nat_u16(raw::lrs_ctor_get(rule, 1))?;
                let rhs = self.expr_ptr(raw::lrs_ctor_get(rule, 2))?;
                rules.push((ctor, nfields, rhs));
            }
            rec_decls.push(RecursorDecl {
                name: *nptr,
                uparams: ups,
                ty,
                all_inductives: self.name_list(raw::lrs_ctor_get(val, 1))?,
                num_params: nat_u16(raw::lrs_ctor_get(val, 2))?,
                num_indices: nat_u16(raw::lrs_ctor_get(val, 3))?,
                num_motives: nat_u16(raw::lrs_ctor_get(val, 4))?,
                num_minors: nat_u16(raw::lrs_ctor_get(val, 5))?,
                rules,
                is_k: raw::lrs_ctor_get_uint8(val, 56) != 0,
            });
        }
        self.b.add_inductive_block(ind_decls, ctor_decls, rec_decls)
    }
}

/// Marshal the dependency closure of the dotted-named roots over a live
/// environment object (borrowed) into a checkable nanoda environment.
pub(crate) unsafe fn closure_of_roots(
    env: Obj,
    roots: &[&str],
) -> Result<ExportFile<'static>, String> {
    let mut m = Marshal::new(env);
    for root in roots {
        let n = Owned(mk_name(root));
        m.dump_constant(n.get())?;
    }
    Ok(m.b.finish())
}

/// Marshal the dependency closure of every constant the elaborator handed the
/// kernel for the current module — the keys of
/// `Kernel.Environment.constants.map₂` (`SMap` stage 2 holds the module-local
/// constants; stage 1 holds imports). This is what makes the swap transparent:
/// after elaboration, *all* new declarations are certified, with no need to
/// name roots. Returns the built environment and the number of module-local
/// constants found. (Names are consumed as live objects, not dotted strings —
/// private names carry numeric components that a string round-trip would
/// corrupt.)
pub(crate) unsafe fn closure_of_module_locals(
    env: Obj,
) -> Result<(ExportFile<'static>, usize), String> {
    let names = module_local_live_names(env)?;
    let mut m = Marshal::new(env);
    for n in &names {
        m.dump_constant(n.get())?;
    }
    Ok((m.b.finish(), names.len()))
}

/// The live `Name` objects of every module-local constant — the keys of
/// `Kernel.Environment.constants.map₂`. Kept as live objects (not dotted
/// strings) because private names carry numeric components a string round-trip
/// would corrupt.
unsafe fn module_local_live_names(env: Obj) -> Result<Vec<Owned>, String> {
    raw::lrs_inc(env); // toKernelEnv consumes its argument
    let kenv = Owned(lean_elab_environment_to_kernel_env(env));
    let constants = raw::lrs_ctor_get(kenv.get(), 0); // ConstMap = SMap Name ConstantInfo
    // SMap layout: obj fields map₁ (0), map₂ (1); `stage₁ : Bool` scalar at 16.
    if raw::lrs_ctor_get_uint8(constants, 16) != 0 {
        return Err(
            "environment is still in SMap stage 1 (no imports were loaded); \
             module-local constants cannot be distinguished"
                .to_string(),
        );
    }
    // `PersistentHashMap` is a single-field structure (`root : Node`), which
    // Lean erases — the map object IS its root node.
    let root = raw::lrs_ctor_get(constants, 1);
    let mut names = Vec::new();
    phashmap_keys(root, &mut names);
    Ok(names)
}

// --- per-command certification (the frontend-loop kernel swap) --------------

thread_local! {
    /// Declarations nanoda has already accepted during the current per-command
    /// elaboration, keyed by dotted name. Grown incrementally so each
    /// declaration is checked once, not on every command that shares its
    /// dependency closure.
    static TRUSTED: RefCell<HashSet<String>> = RefCell::new(HashSet::new());
}

/// Clear the trusted-declaration set at the start of a per-command certified
/// elaboration.
pub(crate) fn certify_reset() {
    TRUSTED.with(|t| t.borrow_mut().clear());
}

/// Certify the declarations the latest command added — those not yet trusted —
/// and their dependency closure with nanoda, growing the trusted set on
/// success. `Ok(n)` is the number of declarations checked this step; `Err` means
/// marshalling failed or nanoda rejected a declaration.
pub(crate) unsafe fn certify_delta(env: Obj) -> Result<usize, String> {
    let trusted = TRUSTED.with(|t| t.borrow().clone());
    // Marshal the *complete* module-local closure — the same self-contained
    // environment the batched path builds and nanoda is known to accept — rather
    // than rooting only the new declarations (a per-declaration sub-closure can
    // omit context a checker needs). Incrementality then comes entirely from the
    // trusting check, which skips re-checking declarations already accepted.
    let names = module_local_live_names(env)?;
    // Nothing new since last command? (all module-locals already trusted)
    if names.iter().all(|n| unsafe { trusted.contains(&name_string(n.get())) }) {
        return Ok(0);
    }
    let mut m = Marshal::new(env);
    for n in &names {
        m.dump_constant(n.get())?;
    }
    let ef = m.b.finish();
    let for_worker = trusted.clone();
    let checked = run_on_worker(move || ef.check_all_declars_trusting(&for_worker))
        .map_err(|e| format!("nanoda rejected the declaration: {e}"))?;
    let n = checked.len();
    TRUSTED.with(|t| t.borrow_mut().extend(checked));
    Ok(n)
}

/// Run `f` on the dedicated nanoda worker thread (256 MB stack for deep defeq
/// recursion), converting a panic — nanoda's way of signalling rejection — into
/// an `Err`. Only plain Rust data (the built `ExportFile`) crosses the boundary;
/// no Lean object does.
fn run_on_worker<T: Send + 'static>(
    f: impl FnOnce() -> T + Send + 'static,
) -> Result<T, String> {
    let worker = std::thread::Builder::new()
        .name("nanoda-check".to_string())
        .stack_size(256 * 1024 * 1024)
        .spawn(f)
        .map_err(|e| format!("failed to spawn nanoda worker: {e}"))?;
    worker.join().map_err(|panic| {
        panic
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_else(|| "(non-string panic payload)".to_string())
    })
}

/// Collect the keys of a `PersistentHashMap` node (depth ≤ 7 by construction).
/// `Node`: `entries (Array (Entry k v Node))` tag 0 / `collision (ks vs)` tag 1;
/// `Entry`: `entry k v` tag 0 / `ref node` tag 1 / `null` tag 2 (scalar).
unsafe fn phashmap_keys(node: Obj, out: &mut Vec<Owned>) {
    match raw::lrs_obj_tag(node) {
        0 => {
            let es = raw::lrs_ctor_get(node, 0);
            for i in 0..raw::lrs_array_size(es) {
                let e = Owned(raw::lrs_array_uget(es, i)); // owned element
                if raw::lrs_is_scalar(e.get()) {
                    continue; // Entry.null
                }
                match raw::lrs_obj_tag(e.get()) {
                    0 => {
                        let k = raw::lrs_ctor_get(e.get(), 0);
                        raw::lrs_inc(k);
                        out.push(Owned(k));
                    }
                    1 => phashmap_keys(raw::lrs_ctor_get(e.get(), 0), out),
                    _ => {}
                }
            }
        }
        1 => {
            let ks = raw::lrs_ctor_get(node, 0);
            for i in 0..raw::lrs_array_size(ks) {
                out.push(Owned(raw::lrs_array_uget(ks, i)));
            }
        }
        _ => {}
    }
}

// --- Lean-facing entry points (`@[nanoda]` / `#certify_module`) --------------
//
// These are called from *interpreted* Lean during elaboration, so they take the
// elaboration `Environment`, convert it to a realized `Kernel.Environment`
// (`toKernelEnv` waits for async checking), and marshal from that — a
// mid-elaboration async environment would otherwise yield declarations nanoda
// rejects. They return `IO (Except String α)`: the `IO` always succeeds and the
// `Except` carries the nanoda verdict, which the Lean handler turns into a
// `throwError` on rejection.

/// `Except.error msg` (ctor 0) / `Except.ok val` (ctor 1).
unsafe fn except_ok(val: Obj) -> Obj {
    let c = raw::lrs_alloc_ctor(1, 1, 0);
    raw::lrs_ctor_set(c, 0, val);
    c
}
unsafe fn except_err(msg: &str) -> Obj {
    let c = raw::lrs_alloc_ctor(0, 1, 0);
    raw::lrs_ctor_set(c, 0, mk_string(msg));
    c
}

/// Convert an elaboration `Environment` (borrowed) to a realized
/// `Kernel.Environment`, owned.
unsafe fn to_kernel_env(env: Obj) -> Owned {
    raw::lrs_inc(env); // toKernelEnv consumes its argument
    Owned(lean_elab_environment_to_kernel_env(env))
}

/// `@[nanoda]`: certify one declaration (borrowed `Name`) and its dependency
/// closure with nanoda, against the realized kernel environment.
/// `certifyEnvName (env) (name) : IO (Except String Unit)`.
#[no_mangle]
pub extern "C" fn lean_rs_certify_env_name(env: Obj, name: Obj, _world: Obj) -> Obj {
    let result = (|| unsafe {
        let kenv = to_kernel_env(env);
        let mut m = Marshal::new_kernel(kenv.get());
        m.dump_constant(name)?;
        check_with_nanoda(m.b.finish()).map(|_| ())
    })();
    let except = match result {
        Ok(()) => unsafe { except_ok(raw::lrs_box(0)) }, // Except.ok ()
        Err(msg) => unsafe { except_err(&msg) },
    };
    unsafe { raw::lrs_io_result_mk_ok(except) }
}

/// `#certify_module`: certify every module-local declaration (and its closure)
/// with nanoda. `certifyEnvModule (env) : IO (Except String Nat)` — the `Nat` is
/// the number of declarations checked.
#[no_mangle]
pub extern "C" fn lean_rs_certify_env_module(env: Obj, _world: Obj) -> Obj {
    let result = (|| unsafe {
        let kenv = to_kernel_env(env);
        let constants = raw::lrs_ctor_get(kenv.get(), 0);
        if raw::lrs_ctor_get_uint8(constants, 16) != 0 {
            return Err("environment is still in SMap stage 1 (no imports were \
                        loaded); module-local constants cannot be distinguished"
                .to_string());
        }
        let root = raw::lrs_ctor_get(constants, 1); // erased PersistentHashMap = its Node
        let mut names = Vec::new();
        phashmap_keys(root, &mut names);
        let mut m = Marshal::new_kernel(kenv.get());
        for n in &names {
            m.dump_constant(n.get())?;
        }
        check_with_nanoda(m.b.finish())
    })();
    let except = match result {
        Ok(n) => unsafe { except_ok(raw::lrs_uint64_to_nat(n as u64)) }, // Except.ok (n : Nat)
        Err(msg) => unsafe { except_err(&msg) },
    };
    unsafe { raw::lrs_io_result_mk_ok(except) }
}

/// Collect the keys of an `Std.HashMap` (the SMap's imported-constant map₁).
/// `HashMap { inner : DHashMap }` and `DHashMap { inner : Raw, wf : Prop }` are
/// single-runtime-field structures Lean erases, so the map object *is* its
/// `Raw`, whose `buckets : Array AssocList` is field 1 (after `size`).
/// `AssocList`: `nil` (scalar) / `cons key value tail` (tag 1, fields 0/1/2).
unsafe fn hashmap_keys(map: Obj, out: &mut Vec<Owned>) {
    let buckets = raw::lrs_ctor_get(map, 1); // Raw.buckets
    for i in 0..raw::lrs_array_size(buckets) {
        let mut al = Owned(raw::lrs_array_uget(buckets, i)); // owned bucket
        while !raw::lrs_is_scalar(al.get()) {
            // AssocList.cons key value tail
            let k = raw::lrs_ctor_get(al.get(), 0);
            raw::lrs_inc(k);
            out.push(Owned(k));
            let tail = raw::lrs_ctor_get(al.get(), 2);
            raw::lrs_inc(tail);
            al = Owned(tail);
        }
    }
}

/// Every constant name of a realized kernel environment — the keys of both SMap
/// stages (`map₁` imports + `map₂` module-locals). This is "the whole
/// environment": after `import Mathlib`, it is all of Mathlib.
unsafe fn all_const_names(kenv: Obj) -> Vec<Owned> {
    let constants = raw::lrs_ctor_get(kenv, 0); // ConstMap = SMap
    let mut names = Vec::new();
    hashmap_keys(raw::lrs_ctor_get(constants, 0), &mut names); // map₁ (imports)
    phashmap_keys(raw::lrs_ctor_get(constants, 1), &mut names); // map₂ (locals)
    names
}

/// Marshal the *entire* environment (every constant + its closure) into one
/// nanoda environment that checks with `num_threads` in parallel, and the count
/// of constants enumerated. This is the whole-environment certification path
/// (e.g. all of Mathlib).
pub(crate) unsafe fn closure_of_entire_env(
    env: Obj,
    num_threads: usize,
) -> Result<(ExportFile<'static>, usize), String> {
    let kenv = to_kernel_env(env);
    let names = all_const_names(kenv.get());
    let total = names.len();
    let mut m = Marshal::new_kernel_threads(kenv.get(), num_threads);
    // Build the recursor map: group every `recInfo` under the inductives in its
    // `all` field. Recursor names are live objects kept alive by `names`.
    for n in &names {
        if let Some(opt) = m.find(n.get()) {
            let info = raw::lrs_ctor_get(opt.get(), 0);
            if raw::lrs_obj_tag(info) == 7 {
                let recval = raw::lrs_ctor_get(info, 0);
                for ind in list_items(raw::lrs_ctor_get(recval, 1)) {
                    m.rec_map.entry(name_string(ind)).or_default().push(n.get());
                }
            }
        }
    }
    for n in &names {
        m.dump_constant(n.get())?;
    }
    Ok((m.b.finish(), total))
}

/// Check a built environment with nanoda. Returns the number of declarations
/// checked (the full closure, dependencies included).
///
/// nanoda signals rejection by panicking (asserts deep in its checker), and its
/// defeq recursion wants a big stack — so this runs on a dedicated worker
/// thread and converts a panic at the join into an `Err`. The environment is
/// plain Rust data; no Lean object crosses the thread boundary.
pub(crate) fn check_with_nanoda(export_file: ExportFile<'static>) -> Result<usize, String> {
    run_on_worker(move || {
        let n = export_file.declars.len();
        export_file.check_all_declars(); // panics on any failed declaration
        n
    })
    .map_err(|msg| format!("nanoda rejected the declarations: {msg}"))
}
