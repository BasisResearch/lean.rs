//! `#[derive(LeanType)]` — expose a Rust struct to Lean as an opaque handle.
//!
//! From `#[derive(LeanType)] struct Point { x: i64, y: i64 }` this generates everything
//! the hand-written `Point` in `lean_rs::handle` had:
//!   * a `LeanHandle` impl (per-type external-object class storage),
//!   * `#[no_mangle]` constructor + per-field accessors (the `@[extern]` symbols),
//!   * `initialize_<TypeName>` (so a compiled consumer importing the generated `.olean`
//!     links — a pure-`.olean` binding ships no compiled object),
//!   * `fn lean_schema()` returning the binding schema the olean generator consumes.
//!
//! The generated code refers to the support crate as `::lean_rs` (which re-exports the
//! needed items), so it works both inside `lean_rs` (via `extern crate self as lean_rs`)
//! and in downstream crates that depend on it.

use proc_macro::TokenStream;
use quote::{format_ident, quote};
use syn::{parse_macro_input, spanned::Spanned, Data, DeriveInput, Fields};

/// The `Ident` of a simple path type (`Stack`, `i64`, `Self`), if it is one.
fn type_ident(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Path(tp) => Some(tp.path.segments.last()?.ident.to_string()),
        _ => None,
    }
}

/// Is this the `String` type?
fn is_string_type(ty: &syn::Type) -> bool {
    matches!(type_ident(ty).as_deref(), Some("String"))
}

/// If `ty` is a borrowed handle parameter (`&T` for some other opaque handle type `T`),
/// return `T`. Excludes `&str` and `&<scalar>` — those aren't handles.
fn handle_param_type(ty: &syn::Type) -> Option<syn::Type> {
    let syn::Type::Reference(r) = ty else { return None };
    let elem = &*r.elem;
    let name = type_ident(elem)?;
    if name == "str" || is_string_type(elem) || lean_type_of(elem).is_some() {
        return None;
    }
    Some(elem.clone())
}

/// The `lean_rs::handle::take_*` / `box_*` conversion helpers for a scalar Lean type — used
/// by the `___boxed` interpreter wrappers (`take_*` unboxes + consumes a boxed argument,
/// `box_*` boxes a return value).
fn scalar_conv(lean_type: &str) -> Option<(proc_macro2::Ident, proc_macro2::Ident)> {
    let suffix = match lean_type {
        "Int64" => "int64",
        "UInt64" => "uint64",
        "Int32" => "int32",
        "UInt32" => "uint32",
        "Int16" => "int16",
        "UInt16" => "uint16",
        "Int8" => "int8",
        "UInt8" => "uint8",
        "Bool" => "bool",
        "Float" => "float",
        _ => return None,
    };
    Some((format_ident!("take_{}", suffix), format_ident!("box_{}", suffix)))
}

/// A compile error as a token stream (for early `return` from the macros).
fn compile_err(span: proc_macro2::Span, msg: &str) -> TokenStream {
    syn::Error::new(span, msg).to_compile_error().into()
}

/// Lean's C-symbol name mangling for an identifier component: `_` → `__` (so it is
/// distinguishable from the single `_` that separates namespace components).
fn mangle(s: &str) -> String {
    s.replace('_', "__")
}

/// The Lean interpreter's boxed-wrapper symbol for `Type.member`: `l_<Type>_<member>___boxed`
/// with each name component mangled.
fn boxed_symbol(type_name: &str, member: &str) -> proc_macro2::Ident {
    format_ident!("l_{}_{}___boxed", mangle(type_name), mangle(member))
}

/// Map a supported Rust field type to its Lean type name. The Rust type is reused
/// verbatim in the generated FFI signatures, so it must be ABI-compatible with Lean's.
fn lean_type_of(ty: &syn::Type) -> Option<&'static str> {
    let syn::Type::Path(tp) = ty else { return None };
    let ident = tp.path.segments.last()?.ident.to_string();
    Some(match ident.as_str() {
        "i8" => "Int8",
        "i16" => "Int16",
        "i32" => "Int32",
        "i64" => "Int64",
        "u8" => "UInt8",
        "u16" => "UInt16",
        "u32" => "UInt32",
        "u64" => "UInt64",
        "bool" => "Bool",
        "f64" => "Float",
        _ => return None,
    })
}

/// `Point` → `point`, `MyType` → `my_type`.
fn to_snake(name: &str) -> String {
    let mut out = String::new();
    for (i, ch) in name.char_indices() {
        if ch.is_uppercase() && i != 0 {
            out.push('_');
        }
        out.extend(ch.to_lowercase());
    }
    out
}

#[proc_macro_derive(LeanType)]
pub fn derive_lean_type(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let ty = input.ident.clone();
    let ty_str = ty.to_string();
    let prefix = format!("lean_rs_{}", to_snake(&ty_str));

    // A handle is just an opaque box around any Rust value, so the derive works for
    // structs *and* enums. Named struct fields get auto-accessors + a `mk` constructor;
    // everything else (tuple/unit structs, enums) registers only the opaque type, and its
    // constructors/methods come from `#[lean_export]`.
    let fields: Vec<syn::Field> = match &input.data {
        Data::Struct(s) => match &s.fields {
            Fields::Named(named) => named.named.iter().cloned().collect(),
            _ => Vec::new(), // tuple/unit struct — no auto accessors
        },
        Data::Enum(_) => Vec::new(), // enum — opaque value, members via `#[lean_export]`
        Data::Union(_) => {
            return syn::Error::new(ty.span(), "LeanType cannot be derived for unions")
                .to_compile_error()
                .into()
        }
    };

    // Classify fields: only those with a Lean-mappable type get an auto-accessor; a
    // constructor `mk` is generated only when *every* field is mappable (otherwise the
    // type is constructed via `#[lean_export]` methods).
    let mut idents = Vec::new();
    let mut rust_types = Vec::new();
    let mut lean_types = Vec::new();
    let mut name_strs = Vec::new();
    let mut all_mappable = true;
    for f in &fields {
        match lean_type_of(&f.ty) {
            Some(lean) => {
                let id = f.ident.clone().unwrap();
                name_strs.push(id.to_string());
                idents.push(id);
                rust_types.push(f.ty.clone());
                lean_types.push(lean);
            }
            None => all_mappable = false,
        }
    }
    let gen_mk = all_mappable && !fields.is_empty();

    let init_fn = format_ident!("initialize_{}", ty);
    let getter_fns: Vec<_> = idents.iter().map(|id| format_ident!("{}_{}", prefix, id)).collect();
    let getter_syms: Vec<String> = idents.iter().map(|id| format!("{}_{}", prefix, id)).collect();
    // Lean-mangled aliases (`l_<Type>_<member>`): the *interpreter* resolves bindings by
    // this name (its fallback when there is no compiled module), so exporting it too makes
    // the same `.dylib` work under `lean --load-dynlib` (the dynamic path), not only when
    // statically linked.
    // `___boxed` interpreter wrappers (see `lean_export`): the accessor boxes its scalar
    // result; `mk` unboxes each boxed field argument.
    let getter_boxed_fns: Vec<_> =
        idents.iter().map(|id| boxed_symbol(&ty_str, &id.to_string())).collect();
    let getter_box_fns: Vec<_> = lean_types.iter().map(|lt| scalar_conv(lt).unwrap().1).collect();
    let field_take_fns: Vec<_> = lean_types.iter().map(|lt| scalar_conv(lt).unwrap().0).collect();

    let getters = quote! {
        #(
            #[no_mangle]
            pub extern "C" fn #getter_fns(handle: ::lean_rs::Obj) -> #rust_types {
                // SAFETY: the `@[extern]` signature on the Lean side guarantees `handle`
                // is a live external object created for this type.
                unsafe { <#ty as ::lean_rs::handle::LeanHandle>::from_lean(handle) }.#idents
            }
            #[no_mangle]
            pub extern "C" fn #getter_boxed_fns(handle: ::lean_rs::Obj) -> ::lean_rs::Obj {
                ::lean_rs::handle::#getter_box_fns(#getter_fns(handle))
            }
        )*
    };

    // Optional constructor `T.mk (fields…) : T`.
    let mk_sym = format!("{prefix}_mk");
    let mk_fn = format_ident!("{}_mk", prefix);
    let mk_boxed_fn = boxed_symbol(&ty_str, "mk");
    let mk_item = if gen_mk {
        quote! {
            #[no_mangle]
            pub extern "C" fn #mk_fn(#(#idents: #rust_types),*) -> ::lean_rs::Obj {
                <#ty as ::lean_rs::handle::LeanHandle>::into_lean(#ty { #(#idents),* })
            }
            #[no_mangle]
            pub extern "C" fn #mk_boxed_fn(#(#idents: ::lean_rs::Obj),*) -> ::lean_rs::Obj {
                #mk_fn(#( ::lean_rs::handle::#field_take_fns(#idents) ),*)
            }
        }
    } else {
        quote! {}
    };
    let mk_member = if gen_mk {
        quote! {
            members.push(::lean_rs::bindgen::Member {
                lean_name: "mk".to_string(),
                extern_symbol: #mk_sym.to_string(),
                takes_self: false,
                params: ::std::vec![ #( ::lean_rs::bindgen::Param {
                    name: #name_strs.to_string(), lean_type: #lean_types.to_string(), borrowed: false,
                } ),* ],
                ret_lean: #ty_str.to_string(),
                io: false,
            });
        }
    } else {
        quote! {}
    };

    let expanded = quote! {
        impl ::lean_rs::handle::LeanHandle for #ty {
            fn class_slot() -> &'static ::std::sync::OnceLock<usize> {
                static SLOT: ::std::sync::OnceLock<usize> = ::std::sync::OnceLock::new();
                &SLOT
            }
        }

        #mk_item
        #getters

        /// Module initializer for the generated binding `.olean` (see `lean_rs::handle`).
        #[no_mangle]
        pub extern "C" fn #init_fn(builtin: u8, _world: ::lean_rs::Obj) -> ::lean_rs::Obj {
            static INITIALIZED: ::std::sync::atomic::AtomicBool =
                ::std::sync::atomic::AtomicBool::new(false);
            ::lean_rs::handle::run_module_init(builtin, &INITIALIZED)
        }

        impl #ty {
            /// The binding schema (type + derived constructor/accessor members) the olean
            /// generator consumes. Extend with `#[lean_export]` methods via
            /// `HandleSchema::with_members(Self::__lean_methods())`.
            pub fn lean_schema() -> ::lean_rs::bindgen::HandleSchema {
                let mut members: ::std::vec::Vec<::lean_rs::bindgen::Member> = ::std::vec::Vec::new();
                #mk_member
                #(
                    members.push(::lean_rs::bindgen::Member {
                        lean_name: #name_strs.to_string(),
                        extern_symbol: #getter_syms.to_string(),
                        takes_self: true,
                        params: ::std::vec![],
                        ret_lean: #lean_types.to_string(),
                        io: false,
                    });
                )*
                ::lean_rs::bindgen::HandleSchema { type_name: #ty_str.to_string(), members }
            }
        }

        // Self-register so the binding generator discovers this type automatically.
        ::lean_rs::inventory::submit! {
            ::lean_rs::bindgen::SchemaReg { schema: || <#ty>::lean_schema() }
        }
    };
    expanded.into()
}

/// `#[lean_export]` on an `impl` block — expose its `pub` methods to Lean.
///
/// Each `pub fn` becomes an `@[extern]` `opaque`:
///   * no `self`            → a constructor (`fn empty() -> Stack`),
///   * `&self` + value ret  → a method (`fn len(&self) -> i64`, `fn push(&self, v: i64) -> Stack`),
///   * `#[lean_io]`         → an effectful method wrapped in `IO` (reads/writes interior
///                            state, e.g. behind a `RefCell`); return `()` → `IO Unit`,
///                            a scalar → `IO Int64`/`IO UInt64`.
///
/// Returning `Self`/the impl type yields a fresh handle; scalar returns cross unboxed.
/// Non-`self` scalar params are passed straight through. Pair with `#[derive(LeanType)]`
/// (for the opaque-type registration) and merge in the generator via
/// `Type::lean_schema().with_members(Type::__lean_methods())`.
#[proc_macro_attribute]
pub fn lean_export(_attr: TokenStream, item: TokenStream) -> TokenStream {
    let input = parse_macro_input!(item as syn::ItemImpl);
    let self_ty = (*input.self_ty).clone();
    let Some(ty_name) = type_ident(&self_ty) else {
        return syn::Error::new(input.self_ty.span(), "#[lean_export] needs a simple named type")
            .to_compile_error()
            .into();
    };
    let prefix = format!("lean_rs_{}", to_snake(&ty_name));

    let mut externs = Vec::new();
    let mut member_pushes = Vec::new();
    let mut cleaned_items = Vec::new();

    for it in &input.items {
        let syn::ImplItem::Fn(f) = it else {
            cleaned_items.push(it.clone());
            continue;
        };
        // Strip our helper attribute `#[lean_io]` from the re-emitted method.
        let mut io = false;
        let mut cleaned = f.clone();
        cleaned.attrs.retain(|a| {
            if a.path().is_ident("lean_io") {
                io = true;
                false
            } else {
                true
            }
        });
        cleaned_items.push(syn::ImplItem::Fn(cleaned));

        if !matches!(f.vis, syn::Visibility::Public(_)) {
            continue; // only `pub` methods are exposed
        }

        let method = f.sig.ident.clone();
        let method_str = method.to_string();
        let sym = format!("{prefix}_{method_str}");
        let sym_fn = format_ident!("{}_{}", prefix, method);
        let takes_self = matches!(f.sig.inputs.first(), Some(syn::FnArg::Receiver(_)));

        // ---- classify params: scalar (unboxed), String, or a borrowed handle (`&T`) -
        let mut p_idents = Vec::new();
        let mut p_lean = Vec::new();
        let mut p_borrowed = Vec::new();
        let mut lean_rs_param_sig = Vec::new(); // `#id: T` (scalar) or `#id: Obj`
        let mut lean_rs_conv = Vec::new(); // String / handle arg conversion inside lean_rs fn
        let mut boxed_arg = Vec::new(); // arg passed from the ___boxed wrapper to lean_rs
        for arg in f.sig.inputs.iter() {
            let syn::FnArg::Typed(pt) = arg else { continue };
            let syn::Pat::Ident(pi) = &*pt.pat else {
                return compile_err(pt.span(), "#[lean_export] params must be plain identifiers");
            };
            let id = pi.ident.clone();
            if is_string_type(&pt.ty) {
                p_lean.push("String".to_string());
                p_borrowed.push(false);
                lean_rs_param_sig.push(quote! { #id: ::lean_rs::Obj });
                lean_rs_conv.push(quote! { let #id = ::lean_rs::handle::take_string(#id); });
                boxed_arg.push(quote! { #id });
            } else if let Some(htype) = handle_param_type(&pt.ty) {
                // a borrowed handle `&T`: read the external object as `&T` (no consume).
                let hname = type_ident(&htype).unwrap();
                p_lean.push(hname);
                p_borrowed.push(true);
                lean_rs_param_sig.push(quote! { #id: ::lean_rs::Obj });
                lean_rs_conv.push(quote! {
                    let #id = unsafe { <#htype as ::lean_rs::handle::LeanHandle>::from_lean(#id) };
                });
                boxed_arg.push(quote! { #id });
            } else if let Some(lt) = lean_type_of(&pt.ty) {
                let (take_fn, _) = scalar_conv(lt).unwrap();
                let ty = (*pt.ty).clone();
                p_lean.push(lt.to_string());
                p_borrowed.push(false);
                lean_rs_param_sig.push(quote! { #id: #ty });
                boxed_arg.push(quote! { ::lean_rs::handle::#take_fn(#id) });
            } else {
                return compile_err(pt.ty.span(), "#[lean_export] params must be scalar, String, or `&Handle`");
            }
            p_idents.push(id);
        }

        // ---- classify return -------------------------------------------------------
        let ret_ty = match &f.sig.output {
            syn::ReturnType::Default => None,
            syn::ReturnType::Type(_, t) => Some((**t).clone()),
        };
        let ret_name = ret_ty.as_ref().and_then(type_ident);
        let ret_is_string = ret_ty.as_ref().map(is_string_type).unwrap_or(false);
        let ret_scalar = ret_ty.as_ref().and_then(|t| lean_type_of(t));
        // Any non-scalar, non-String, non-unit return is treated as a handle of *some*
        // `LeanHandle` type — `Self`, this type, or another exposed type (e.g. a method
        // returning a different handle). `into_lean` resolves on the return type.
        let ret_is_handle = ret_ty.is_some() && !ret_is_string && ret_scalar.is_none();
        let into_lean_ty: Option<syn::Type> = if !ret_is_handle {
            None
        } else if ret_name.as_deref() == Some("Self") {
            Some(self_ty.clone()) // concrete impl type (the externs are free fns, no `Self`)
        } else {
            ret_ty.clone()
        };
        let ret_lean: String = if ret_ty.is_none() {
            "Unit".to_string()
        } else if ret_is_handle {
            match ret_name.as_deref() {
                Some("Self") => ty_name.clone(),
                Some(n) => n.to_string(),
                None => return compile_err(f.sig.output.span(), "unsupported #[lean_export] return type"),
            }
        } else if ret_is_string {
            "String".to_string()
        } else {
            ret_scalar.unwrap().to_string()
        };
        if ret_ty.is_none() && !io {
            return compile_err(f.sig.span(), "a Unit-returning #[lean_export] method must be #[lean_io]");
        }

        // A 0-arg, non-`self`, non-`IO` member is niladic, which Lean would compile as a
        // cached *constant* — but `@[extern]` constants miscompile. Give it a `Unit`
        // parameter so it is a genuine function (`Foo.bar ()` at the call site).
        let needs_unit = !takes_self && p_idents.is_empty() && !io;

        let recv_stmt = if takes_self {
            quote! { let __recv = unsafe { <#self_ty as ::lean_rs::handle::LeanHandle>::from_lean(__self) }; }
        } else {
            quote! {}
        };
        let call_expr = if takes_self {
            quote! { __recv.#method(#(#p_idents),*) }
        } else {
            quote! { <#self_ty>::#method(#(#p_idents),*) }
        };

        // How to turn the method's result into the lean_rs fn's return value.
        let ret_expr = if io {
            if ret_ty.is_none() {
                quote! { { let _: () = __result; ::lean_rs::handle::io_ok_unit() } }
            } else if ret_is_handle {
                let h = into_lean_ty.as_ref().unwrap();
                quote! { ::lean_rs::handle::io_ok_obj(<#h as ::lean_rs::handle::LeanHandle>::into_lean(__result)) }
            } else if ret_is_string {
                quote! { ::lean_rs::handle::io_ok_obj(::lean_rs::handle::box_string(&__result)) }
            } else {
                let (_, box_fn) = scalar_conv(ret_scalar.unwrap()).unwrap();
                quote! { ::lean_rs::handle::io_ok_obj(::lean_rs::handle::#box_fn(__result)) }
            }
        } else if ret_is_handle {
            let h = into_lean_ty.as_ref().unwrap();
            quote! { <#h as ::lean_rs::handle::LeanHandle>::into_lean(__result) }
        } else if ret_is_string {
            quote! { ::lean_rs::handle::box_string(&__result) }
        } else {
            quote! { __result } // raw scalar (compiled ABI passes scalars unboxed)
        };
        // The lean_rs fn returns a boxed object for everything except a non-IO scalar.
        let ret_rust_ffi = if !io && ret_scalar.is_some() && !ret_is_handle && !ret_is_string {
            let t = ret_ty.clone().unwrap();
            quote! { #t }
        } else {
            quote! { ::lean_rs::Obj }
        };

        // Assemble the two signatures: the lean_rs fn (compiled ABI) and the ___boxed
        // wrapper (interpreter ABI — every argument and result fully boxed).
        let mut lean_rs_sig = Vec::new();
        let mut boxed_sig = Vec::new();
        let mut boxed_call = Vec::new();
        if takes_self {
            lean_rs_sig.push(quote! { __self: ::lean_rs::Obj });
            boxed_sig.push(quote! { __self: ::lean_rs::Obj });
            boxed_call.push(quote! { __self });
        }
        lean_rs_sig.extend(lean_rs_param_sig);
        for id in &p_idents {
            boxed_sig.push(quote! { #id: ::lean_rs::Obj });
        }
        boxed_call.extend(boxed_arg);
        if io {
            lean_rs_sig.push(quote! { __world: ::lean_rs::Obj });
            boxed_sig.push(quote! { __world: ::lean_rs::Obj });
            boxed_call.push(quote! { __world });
        } else if needs_unit {
            lean_rs_sig.push(quote! { _unit: ::lean_rs::Obj });
            boxed_sig.push(quote! { _unit: ::lean_rs::Obj });
            boxed_call.push(quote! { _unit });
        }

        // The interpreter resolves `@[extern]` bindings by the Lean-mangled `___boxed`
        // name; this wrapper boxes/unboxes every value automatically (handles, scalars,
        // strings, IO), so the same `.dylib` works under `--load-dynlib`.
        let boxed_fn = boxed_symbol(&ty_name, &method_str);
        let box_ret = if !io && ret_scalar.is_some() && !ret_is_handle && !ret_is_string {
            let (_, box_fn) = scalar_conv(ret_scalar.unwrap()).unwrap();
            quote! { ::lean_rs::handle::#box_fn(__r) }
        } else {
            quote! { __r }
        };

        externs.push(quote! {
            #[no_mangle]
            pub extern "C" fn #sym_fn(#(#lean_rs_sig),*) -> #ret_rust_ffi {
                #recv_stmt
                #(#lean_rs_conv)*
                let __result = #call_expr;
                #ret_expr
            }
            #[no_mangle]
            pub extern "C" fn #boxed_fn(#(#boxed_sig),*) -> ::lean_rs::Obj {
                let __r = #sym_fn(#(#boxed_call),*);
                #box_ret
            }
        });

        let p_names: Vec<String> = p_idents.iter().map(|i| i.to_string()).collect();
        // The synthetic Unit parameter (for niladic constructors) is appended in the Lean
        // signature too, so the call site is `Foo.bar ()`.
        let unit_member_param = if needs_unit {
            quote! { params.push(::lean_rs::bindgen::Param { name: "_u".to_string(), lean_type: "Unit".to_string(), borrowed: false }); }
        } else {
            quote! {}
        };
        member_pushes.push(quote! {
            members.push({
                let mut params: ::std::vec::Vec<::lean_rs::bindgen::Param> = ::std::vec![
                    #( ::lean_rs::bindgen::Param { name: #p_names.to_string(), lean_type: #p_lean.to_string(), borrowed: #p_borrowed } ),*
                ];
                #unit_member_param
                ::lean_rs::bindgen::Member {
                    lean_name: #method_str.to_string(),
                    extern_symbol: #sym.to_string(),
                    takes_self: #takes_self,
                    params,
                    ret_lean: #ret_lean.to_string(),
                    io: #io,
                }
            });
        });
    }

    let attrs = &input.attrs;
    let (impl_generics, _, where_clause) = input.generics.split_for_impl();
    quote! {
        #(#attrs)*
        impl #impl_generics #self_ty #where_clause {
            #(#cleaned_items)*
        }

        #(#externs)*

        impl #self_ty {
            /// The `#[lean_export]` method members, merged into the schema by the generator.
            pub fn __lean_methods() -> ::std::vec::Vec<::lean_rs::bindgen::Member> {
                let mut members: ::std::vec::Vec<::lean_rs::bindgen::Member> = ::std::vec::Vec::new();
                #(#member_pushes)*
                members
            }
        }

        // Register these methods so the generator merges them into the type's schema.
        ::lean_rs::inventory::submit! {
            ::lean_rs::bindgen::MethodsReg { type_name: #ty_name, methods: || <#self_ty>::__lean_methods() }
        }
    }
    .into()
}
