//! Generate an importable `.olean` of Lean bindings for a Rust handle type.
//!
//! The binding is produced by elaborating **ephemeral, schema-derived** Lean source
//! through the embedded [`Kernel`] (runFrontend → `olean_out`) — no `.lean` file is ever
//! written, so the binding cannot drift from the Rust type; the build artifact is the
//! binary `.olean`. The opaque type uses the standard `NonemptyType` idiom, and each
//! exposed Rust member becomes an `@[extern]` `opaque`.
//!
//! A [`HandleSchema`] is a type name plus a list of [`Member`]s. `#[derive(LeanType)]`
//! contributes field accessors + a constructor; `#[lean_export]` on an `impl` contributes
//! methods (which may take `&self`, return the handle type or a scalar, and be `IO`).

use crate::kernel::Kernel;
use crate::marshal::paren;

/// A non-`self` parameter of an exposed member: Lean name and Lean type.
#[derive(Clone)]
pub struct Param {
    pub name: String,
    pub lean_type: String,
    /// Passed by borrow (`@&`) — true for handle parameters (another opaque type).
    pub borrowed: bool,
    /// Modules the binding must `import` to name `lean_type` (from the marshal trait's
    /// `IMPORTS`; empty for builtins).
    pub imports: Vec<String>,
}

/// One exposed member of a handle type — a constructor, accessor, or method.
#[derive(Clone)]
pub struct Member {
    /// The Lean-side name, e.g. `mk`, `x`, `push`.
    pub lean_name: String,
    /// The Rust `#[no_mangle]` symbol it binds to, e.g. `lean_rs_stack_push`.
    pub extern_symbol: String,
    /// Whether it takes the handle as a borrowed first argument (`false` = constructor).
    pub takes_self: bool,
    /// Non-`self` parameters.
    pub params: Vec<Param>,
    /// The Lean return type (without any `IO` wrapper), e.g. `Stack`, `Int64`, `Unit`.
    pub ret_lean: String,
    /// Modules the binding must `import` to name `ret_lean` (see [`Param::imports`]).
    pub ret_imports: Vec<String>,
    /// Whether the member is effectful (mutates/reads interior state) → wrapped in `IO`.
    pub io: bool,
}

/// The binding schema for one Rust handle type.
pub struct HandleSchema {
    pub type_name: String,
    pub members: Vec<Member>,
}

impl HandleSchema {
    /// A schema for `type_name` with no members yet (members are added by the derive and
    /// `#[lean_export]`-generated `lean_schema`/`__lean_methods`).
    pub fn new(type_name: impl Into<String>) -> Self {
        HandleSchema { type_name: type_name.into(), members: Vec::new() }
    }

    /// Append members (e.g. the methods from a `#[lean_export] impl`). Chainable.
    pub fn with_members(mut self, more: impl IntoIterator<Item = Member>) -> Self {
        self.members.extend(more);
        self
    }

    /// Other modules this type's members refer to (each param/return type's declared
    /// `IMPORTS`, minus this type itself) — its olean must `import` them.
    pub fn referenced_handles(&self) -> std::collections::BTreeSet<String> {
        let mut refs = std::collections::BTreeSet::new();
        for m in &self.members {
            for t in m.ret_imports.iter().chain(m.params.iter().flat_map(|p| p.imports.iter())) {
                if *t != self.type_name {
                    refs.insert(t.clone());
                }
            }
        }
        refs
    }

    /// Render the ephemeral Lean source: the opaque type + one `@[extern] opaque` per
    /// member.
    pub fn to_lean_source(&self) -> String {
        let ty = &self.type_name;
        let mut s = String::new();
        s.push_str("import Init\n");
        for imp in self.referenced_handles() {
            s.push_str(&format!("import {imp}\n")); // a member references this handle type
        }
        s.push('\n');
        // Opaque, inhabited type (the `NonemptyType` idiom) — values come only from extern.
        s.push_str(&format!("opaque {ty}Impl : NonemptyType\n"));
        s.push_str(&format!("def {ty} : Type := {ty}Impl.type\n"));
        s.push_str(&format!("instance : Nonempty {ty} := {ty}Impl.property\n\n"));
        for m in &self.members {
            let mut sig = String::new();
            if m.takes_self {
                sig.push_str(&format!("(self : @& {ty}) "));
            }
            for p in &m.params {
                let amp = if p.borrowed { "@& " } else { "" };
                sig.push_str(&format!("({} : {}{}) ", p.name, amp, paren(&p.lean_type)));
            }
            let ret = if m.io { format!("IO {}", paren(&m.ret_lean)) } else { m.ret_lean.clone() };
            s.push_str(&format!(
                "@[extern \"{sym}\"]\nopaque {ty}.{name} {sig}: {ret}\n\n",
                sym = m.extern_symbol,
                name = m.lean_name,
            ));
        }
        // The `__repr__` parity move: a `to_string (self : @& T) : String` member (the
        // conventional export of a Rust `Display` impl) becomes the Lean `ToString`
        // instance, so `toString h` and string interpolation work on the handle.
        let has_to_string = self.members.iter().any(|m| {
            m.lean_name == "to_string"
                && m.takes_self
                && m.params.is_empty()
                && m.ret_lean == "String"
                && !m.io
        });
        if has_to_string {
            s.push_str(&format!("instance : ToString {ty} := ⟨{ty}.to_string⟩\n\n"));
        }
        s
    }

    /// Generate `<out_dir>/<TypeName>.olean` for every registered handle type, in
    /// dependency order (a type that another references is generated first, so its olean
    /// exists to be imported).
    pub fn generate_all(out_dir: &str) -> Result<Vec<String>, String> {
        use std::collections::HashSet;
        let schemas = all_schemas();
        let names: HashSet<&str> = schemas.iter().map(|s| s.type_name.as_str()).collect();
        let mut order: Vec<&HandleSchema> = Vec::new();
        let mut done: HashSet<String> = HashSet::new();
        loop {
            let mut progressed = false;
            for s in &schemas {
                if done.contains(&s.type_name) {
                    continue;
                }
                let ready = s
                    .referenced_handles()
                    .iter()
                    .filter(|d| names.contains(d.as_str()))
                    .all(|d| done.contains(d));
                if ready {
                    order.push(s);
                    done.insert(s.type_name.clone());
                    progressed = true;
                }
            }
            if order.len() == schemas.len() {
                break;
            }
            if !progressed {
                // A dependency cycle (or unresolved ref) — emit the rest as-is.
                for s in &schemas {
                    if done.insert(s.type_name.clone()) {
                        order.push(s);
                    }
                }
                break;
            }
        }
        // One kernel serves every type: `runFrontend` elaborates each source against a
        // fresh env from its own import header, so reuse is safe and skips the
        // per-type spin-up.
        let mut k = Kernel::new();
        order.iter().map(|s| s.generate_olean_with(&mut k, out_dir)).collect()
    }

    /// Generate `<out_dir>/<TypeName>.olean` and return its path. The `.olean`'s module
    /// name is `TypeName`, so a consumer `import`s it by that name off the search path.
    pub fn generate_olean(&self, out_dir: &str) -> Result<String, String> {
        self.generate_olean_with(&mut Kernel::new(), out_dir)
    }

    /// Generate through an existing kernel, **incrementally**: the rendered source is
    /// snapshotted next to the `.olean` (`<TypeName>.olean.src`), and when it is
    /// byte-identical to the last run — the schema didn't change — elaboration is
    /// skipped entirely. The snapshot is a cache key, not a source of truth; the
    /// `.olean` is still elaborated only from the in-memory schema.
    pub fn generate_olean_with(&self, k: &mut Kernel, out_dir: &str) -> Result<String, String> {
        let path = format!("{out_dir}/{}.olean", self.type_name);
        let source = self.to_lean_source();
        let snapshot = format!("{path}.src");
        if std::path::Path::new(&path).exists()
            && std::fs::read_to_string(&snapshot).ok().as_deref() == Some(source.as_str())
        {
            return Ok(path); // unchanged schema — reuse the existing binding
        }
        k.elaborate_with(&source)
            .main_module(&self.type_name)
            .olean_out(&path)
            .run()?;
        let _ = std::fs::write(&snapshot, &source); // best-effort cache
        Ok(path)
    }
}

/// Lean's C-symbol mangling for one name component: `_` → `__` (mirrors the macros).
fn mangle(s: &str) -> String {
    s.replace('_', "__")
}

/// Verify that every symbol the generated bindings will call actually resolves in the
/// built library: `initialize_<TypeName>`, each member's compiled `extern_symbol`, and
/// its interpreter `l_<Type>_<member>___boxed` wrapper. Closes the
/// links-fine-fails-at-runtime hole — a missing symbol fails the *build*, named.
/// Returns the number of symbols checked.
pub fn verify_symbols(dylib_path: &str, schemas: &[HandleSchema]) -> Result<usize, String> {
    let lib = unsafe { libloading::Library::new(dylib_path) }
        .map_err(|e| format!("cannot open `{dylib_path}` to verify bindings: {e}"))?;
    let mut checked = 0;
    let mut resolve = |sym: &str, what: &str| -> Result<(), String> {
        let cname = format!("{sym}\0");
        unsafe { lib.get::<*const ()>(cname.as_bytes()) }.map_err(|_| {
            format!(
                "generated binding refers to {what} `{sym}`, but it does not resolve \
                 in `{dylib_path}` — the Lean side would fail at runtime"
            )
        })?;
        checked += 1;
        Ok(())
    };
    for s in schemas {
        resolve(&format!("initialize_{}", s.type_name), "module initializer")?;
        for m in &s.members {
            resolve(&m.extern_symbol, "extern symbol")?;
            let boxed = format!("l_{}_{}___boxed", mangle(&s.type_name), mangle(&m.lean_name));
            resolve(&boxed, "interpreter wrapper")?;
        }
    }
    Ok(checked)
}

// ---------------------------------------------------------------------------------
// Compile-time registry: each `#[derive(LeanType)]` type submits a `SchemaReg` and each
// `#[lean_export] impl` submits a `MethodsReg`. `all_schemas` collects + merges them so
// the generator discovers every handle type without an explicit list.
// ---------------------------------------------------------------------------------

/// A handle type's base schema (opaque type + derived constructor/accessor members).
pub struct SchemaReg {
    pub schema: fn() -> HandleSchema,
}
inventory::collect!(SchemaReg);

/// The `#[lean_export]` method members for a type, keyed by type name.
pub struct MethodsReg {
    pub type_name: &'static str,
    pub methods: fn() -> Vec<Member>,
}
inventory::collect!(MethodsReg);

/// Every registered handle type's full schema, with `#[lean_export]` methods merged in.
pub fn all_schemas() -> Vec<HandleSchema> {
    inventory::iter::<SchemaReg>()
        .map(|reg| {
            let mut schema = (reg.schema)();
            for m in inventory::iter::<MethodsReg>() {
                if m.type_name == schema.type_name {
                    schema.members.extend((m.methods)());
                }
            }
            schema
        })
        .collect()
}
