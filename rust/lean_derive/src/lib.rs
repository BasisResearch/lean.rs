//! `#[derive(LeanType)]` — expose a Rust struct to Lean as an opaque handle.
//!
//! From `#[derive(LeanType)] struct Point { x: i64, y: i64 }` this generates everything
//! the hand-written `Point` in `lean_rs::handle` had:
//!   * a `LeanHandle` impl (per-type external-object class storage),
//!   * `FromLean`/`IntoLean` marshal impls (`&Point` as a borrowed parameter, `Point` as
//!     an owned return), so the type plugs into the trait-driven `#[lean_export]` codegen,
//!   * `#[no_mangle]` constructor + per-field accessors (the `@[extern]` symbols),
//!   * `initialize_<TypeName>` (so a compiled consumer importing the generated `.olean`
//!     links — a pure-`.olean` binding ships no compiled object),
//!   * `fn lean_schema()` returning the binding schema the olean generator consumes.
//!
//! The generated code refers to the support crate as `::lean_rs` (which re-exports the
//! needed items), so it works both inside `lean_rs` (via `extern crate self as lean_rs`)
//! and in downstream crates that depend on it.
//!
//! **What is marshallable is decided by the `lean_rs::marshal` traits, not here.** The
//! macros emit code that uses `FromLean` (parameters) and `IntoLean` (returns); an
//! unsupported type fails with rustc's ordinary trait-bound error, and new conversions
//! are added as trait impls with no macro change.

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

/// Is this field type eligible for an auto-generated accessor? (Scalars only: accessors
/// copy the field out; heap fields are exposed via `#[lean_export]` methods instead.)
/// Purely an *eligibility* filter — the emitted code goes through the marshal traits.
fn is_scalar_field(ty: &syn::Type) -> bool {
    matches!(
        type_ident(ty).as_deref(),
        Some("i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "bool" | "f64")
    )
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

/// If `ty` is (syntactically) `Result<T, E>`, return `(T, E)`. The error mapping needs
/// the `Ok`/`Err` split at expansion time, so `Result` must be written out (no aliases).
fn result_parts(ty: &syn::Type) -> Option<(syn::Type, syn::Type)> {
    let syn::Type::Path(tp) = ty else { return None };
    let seg = tp.path.segments.last()?;
    if seg.ident != "Result" {
        return None;
    }
    let syn::PathArguments::AngleBracketed(ab) = &seg.arguments else { return None };
    let mut types = ab.args.iter().filter_map(|a| match a {
        syn::GenericArgument::Type(t) => Some(t.clone()),
        _ => None,
    });
    let ok = types.next()?;
    let err = types.next()?;
    Some((ok, err))
}

/// Is this the unit type `()`?
fn is_unit_type(ty: &syn::Type) -> bool {
    matches!(ty, syn::Type::Tuple(t) if t.elems.is_empty())
}

/// Replace a top-level `Self` with the concrete impl type (the generated externs are
/// free functions, where `Self` does not resolve).
fn subst_self(ty: &syn::Type, self_ty: &syn::Type) -> syn::Type {
    if type_ident(ty).as_deref() == Some("Self") {
        self_ty.clone()
    } else {
        ty.clone()
    }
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

    // Classify fields: only scalar-typed ones get an auto-accessor; a constructor `mk` is
    // generated only when *every* field is scalar (otherwise the type is constructed via
    // `#[lean_export]` methods).
    let mut idents = Vec::new();
    let mut rust_types = Vec::new();
    let mut name_strs = Vec::new();
    let mut all_mappable = true;
    for f in &fields {
        if is_scalar_field(&f.ty) {
            let id = f.ident.clone().unwrap();
            name_strs.push(id.to_string());
            idents.push(id);
            rust_types.push(f.ty.clone());
        } else {
            all_mappable = false;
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

    let getters = quote! {
        #(
            #[no_mangle]
            pub extern "C" fn #getter_fns(
                handle: ::lean_rs::Obj,
            ) -> <#rust_types as ::lean_rs::marshal::IntoLean>::Ffi {
                // SAFETY: the `@[extern]` signature on the Lean side guarantees `handle`
                // is a live external object created for this type.
                let __v = unsafe { <#ty as ::lean_rs::handle::LeanHandle>::from_lean(handle) }.#idents;
                <#rust_types as ::lean_rs::marshal::IntoLean>::into_ffi(__v)
            }
            #[no_mangle]
            pub extern "C" fn #getter_boxed_fns(handle: ::lean_rs::Obj) -> ::lean_rs::Obj {
                <#rust_types as ::lean_rs::marshal::IntoLean>::ffi_into_boxed(#getter_fns(handle))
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
            pub extern "C" fn #mk_fn(
                #(#idents: <#rust_types as ::lean_rs::marshal::FromLean>::Ffi),*
            ) -> ::lean_rs::Obj {
                <#ty as ::lean_rs::handle::LeanHandle>::into_lean(#ty {
                    #(#idents: <#rust_types as ::lean_rs::marshal::FromLean>::from_ffi(#idents)),*
                })
            }
            #[no_mangle]
            pub extern "C" fn #mk_boxed_fn(#(#idents: ::lean_rs::Obj),*) -> ::lean_rs::Obj {
                #mk_fn(#( <#rust_types as ::lean_rs::marshal::FromLean>::ffi_from_boxed(#idents) ),*)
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
                    name: #name_strs.to_string(),
                    lean_type: <#rust_types as ::lean_rs::marshal::FromLean>::lean_name(),
                    borrowed: <#rust_types as ::lean_rs::marshal::FromLean>::BORROWED,
                    imports: <#rust_types as ::lean_rs::marshal::FromLean>::imports(),
                } ),* ],
                ret_lean: #ty_str.to_string(),
                ret_imports: ::std::vec::Vec::new(),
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

        // The marshal impls: a handle crosses the boundary as a borrowed parameter
        // (`&T`, Lean keeps ownership → `@&` in the signature) and as an owned return
        // (`T`, moved into a fresh external object). Owned `T` *parameters* stay
        // unimplemented on purpose — Lean cannot hand over exclusive ownership of a
        // possibly-shared external object.
        impl ::lean_rs::marshal::IntoLean for #ty {
            type Ffi = ::lean_rs::Obj;
            fn lean_name() -> ::std::string::String {
                #ty_str.to_string()
            }
            fn imports() -> ::std::vec::Vec<::std::string::String> {
                ::std::vec![#ty_str.to_string()]
            }
            fn into_ffi(self) -> ::lean_rs::Obj {
                <#ty as ::lean_rs::handle::LeanHandle>::into_lean(self)
            }
            fn ffi_into_boxed(v: ::lean_rs::Obj) -> ::lean_rs::Obj {
                v
            }
        }
        impl<'a> ::lean_rs::marshal::FromLean for &'a #ty {
            type Ffi = ::lean_rs::Obj;
            const BORROWED: bool = true;
            fn lean_name() -> ::std::string::String {
                #ty_str.to_string()
            }
            fn imports() -> ::std::vec::Vec<::std::string::String> {
                ::std::vec![#ty_str.to_string()]
            }
            fn from_ffi(v: ::lean_rs::Obj) -> Self {
                // SAFETY: the `@[extern]` signature guarantees `v` is a live external
                // object created for this type (its Lean type is the opaque `#ty`).
                unsafe { <#ty as ::lean_rs::handle::LeanHandle>::from_lean(v) }
            }
            fn ffi_from_boxed(o: ::lean_rs::Obj) -> ::lean_rs::Obj {
                o // borrowed (`@&`): the caller keeps the reference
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
                        ret_lean: <#rust_types as ::lean_rs::marshal::IntoLean>::lean_name(),
                        ret_imports: <#rust_types as ::lean_rs::marshal::IntoLean>::imports(),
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

/// One constructor of a mirrored inductive, as seen by `#[derive(FromLean)]`: the
/// Rust-side name plus each field's (optional) ident and type.
struct MirrorCtor {
    name: String,
    variant: Option<syn::Ident>, // `None` for a struct (constructed as `Ty { … }`)
    fields: Vec<(Option<syn::Ident>, syn::Type)>,
    named: bool,
}

/// `#[derive(FromLean)]` — a **typed, checked reader** for a Rust type mirroring a Lean
/// inductive (the `FromPyObject` analogue). See `lean_rs::object::typed` for the runtime.
///
/// Works on an enum whose variants mirror the Lean constructors in declaration order
/// (field types: `u8`…`u64`, `i8`…`i64`, `bool`, `f64`, `usize`, `String`,
/// `Box<Mirror>`/another mirror), on a struct (a single-`mk` Lean structure), and on a
/// fieldless enum (a Lean *enum inductive*, unboxed to a `uintN`). Generates:
///   * `FromLeanInductive` — `from_lean_checked(descriptor_json, obj)` verifies the
///     `#derive_repr_def` descriptor against the mirror before touching memory,
///   * `LeanField` — so mirrors nest as constructor fields,
///   * `marshal::FromLean` — so a mirror is usable where the `@[extern]` signature
///     already pins the Lean type (a by-value parameter, typed eval).
#[proc_macro_derive(FromLean)]
pub fn derive_from_lean(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let ty = input.ident.clone();
    let ty_str = ty.to_string();

    let field_list = |fields: &Fields| -> (Vec<(Option<syn::Ident>, syn::Type)>, bool) {
        match fields {
            Fields::Named(n) => {
                (n.named.iter().map(|f| (f.ident.clone(), f.ty.clone())).collect(), true)
            }
            Fields::Unnamed(u) => (u.unnamed.iter().map(|f| (None, f.ty.clone())).collect(), false),
            Fields::Unit => (Vec::new(), false),
        }
    };

    let ctors: Vec<MirrorCtor> = match &input.data {
        Data::Enum(e) => e
            .variants
            .iter()
            .map(|v| {
                let (fields, named) = field_list(&v.fields);
                MirrorCtor {
                    name: v.ident.to_string(),
                    variant: Some(v.ident.clone()),
                    fields,
                    named,
                }
            })
            .collect(),
        Data::Struct(s) => {
            let (fields, named) = field_list(&s.fields);
            vec![MirrorCtor { name: "mk".to_string(), variant: None, fields, named }]
        }
        Data::Union(_) => {
            return compile_err(ty.span(), "FromLean cannot be derived for unions");
        }
    };

    // A Lean *enum inductive* (≥2 constructors, all nullary) is unboxed to a `uintN`;
    // mirror that representation exactly.
    let is_enum_inductive = ctors.len() >= 2 && ctors.iter().all(|c| c.fields.is_empty());

    // `Ty::Variant`/`Ty::Variant { f: …, }`/`Ty::Variant(…)`/`Ty { … }` construction for
    // constructor `c`, with each field read from its slot.
    let construct = |c: &MirrorCtor| -> proc_macro2::TokenStream {
        let path = match &c.variant {
            Some(v) => quote! { #ty::#v },
            None => quote! { #ty },
        };
        if c.fields.is_empty() {
            return path;
        }
        let reads = c.fields.iter().enumerate().map(|(i, (id, ft))| {
            let read = quote! {
                <#ft as ::lean_rs::object::typed::LeanField>::read_field(o, __layout.slots[#i])
            };
            match id {
                Some(id) => quote! { #id: #read },
                None => read,
            }
        });
        if c.named || c.variant.is_none() {
            quote! { #path { #(#reads),* } }
        } else {
            quote! { #path( #(#reads),* ) }
        }
    };

    let ctor_names: Vec<&str> = ctors.iter().map(|c| c.name.as_str()).collect();
    let ctor_field_types: Vec<Vec<&syn::Type>> =
        ctors.iter().map(|c| c.fields.iter().map(|(_, t)| t).collect()).collect();
    let all_field_types: Vec<&syn::Type> = ctors.iter().flat_map(|c| &c.fields).map(|(_, t)| t).collect();

    let expected_repr = quote! {
        fn expected_repr() -> ::lean_rs::object::descriptor::TypeRepr {
            ::lean_rs::object::descriptor::TypeRepr {
                name: <Self as ::lean_rs::object::typed::FromLeanInductive>::lean_type_name(),
                ctors: ::std::vec![ #(
                    ::lean_rs::object::descriptor::CtorRepr {
                        name: #ctor_names.to_string(),
                        fields: ::std::vec![ #(
                            <#ctor_field_types as ::lean_rs::object::typed::LeanField>::field_repr()
                        ),* ],
                    }
                ),* ],
            }
        }
    };

    let read_arms = ctors.iter().enumerate().map(|(i, c)| {
        let tag = i as u32;
        let body = construct(c);
        if c.fields.is_empty() {
            quote! { #tag => #body, }
        } else {
            quote! { #tag => {
                let __layout = __repr.ctors[#i].layout();
                #body
            } }
        }
    });
    let read_borrowed = quote! {
        unsafe fn read_borrowed(o: ::lean_rs::Obj) -> Self {
            let __repr = <Self as ::lean_rs::object::typed::FromLeanInductive>::expected_repr();
            match ::lean_rs::object::typed::ctor_tag(o) {
                #(#read_arms)*
                t => ::std::panic!(
                    "constructor tag {t} out of range for `{}`",
                    <Self as ::lean_rs::object::typed::FromLeanInductive>::lean_type_name()),
            }
        }
    };

    // For a plain (ctor-object) mirror the descriptor is required and verified; an
    // enum-inductive mirror is verified when its descriptor is present (as a field its
    // unboxed width is what the parent's descriptor pins).
    let check_body = if is_enum_inductive {
        quote! {
            if schema.get(&__name).is_some() {
                ::lean_rs::object::typed::check_type_repr(
                    schema, &<Self as ::lean_rs::object::typed::FromLeanInductive>::expected_repr())?;
            }
            Ok(())
        }
    } else {
        quote! {
            ::lean_rs::object::typed::check_type_repr(
                schema, &<Self as ::lean_rs::object::typed::FromLeanInductive>::expected_repr())?;
            #( <#all_field_types as ::lean_rs::object::typed::LeanField>::check_schema(schema, visited)?; )*
            Ok(())
        }
    };

    // The unboxed width of an enum inductive, and its `extern "C"` type.
    let enum_width: u32 =
        if ctors.len() <= 256 { 1 } else if ctors.len() <= 65536 { 2 } else { 4 };
    let (enum_ffi, enum_take): (syn::Type, proc_macro2::Ident) = match enum_width {
        1 => (syn::parse_quote!(u8), format_ident!("take_uint8")),
        2 => (syn::parse_quote!(u16), format_ident!("take_uint16")),
        _ => (syn::parse_quote!(u32), format_ident!("take_uint32")),
    };

    let lean_field_impl = if is_enum_inductive {
        quote! {
            impl ::lean_rs::object::typed::LeanField for #ty {
                fn field_repr() -> ::lean_rs::object::descriptor::FieldRepr {
                    ::lean_rs::object::descriptor::FieldRepr::UInt(#enum_width)
                }
                unsafe fn read_field(parent: ::lean_rs::Obj, slot: ::lean_rs::object::layout::Slot) -> #ty {
                    let t = ::lean_rs::object::typed::read_uint_field(parent, slot.loc(), #enum_width);
                    <#ty>::__lean_from_tag(t as u32)
                }
            }
        }
    } else {
        quote! {
            impl ::lean_rs::object::typed::LeanField for #ty {
                fn field_repr() -> ::lean_rs::object::descriptor::FieldRepr {
                    ::lean_rs::object::descriptor::FieldRepr::Object(
                        <#ty as ::lean_rs::object::typed::FromLeanInductive>::lean_type_name())
                }
                fn check_schema(
                    schema: &::lean_rs::object::reflect::Schema,
                    visited: &mut ::std::vec::Vec<::std::string::String>,
                ) -> ::std::result::Result<(), ::std::string::String> {
                    <#ty as ::lean_rs::object::typed::FromLeanInductive>::check_schema(schema, visited)
                }
                unsafe fn read_field(parent: ::lean_rs::Obj, slot: ::lean_rs::object::layout::Slot) -> #ty {
                    <#ty as ::lean_rs::object::typed::FromLeanInductive>::read_borrowed(
                        ::lean_rs::object::typed::object_field(parent, slot))
                }
            }
        }
    };

    // An enum inductive crosses the compiled ABI *unboxed* (`uintN`); everything else
    // as a boxed object.
    let marshal_impl = if is_enum_inductive {
        quote! {
            impl ::lean_rs::marshal::FromLean for #ty {
                type Ffi = #enum_ffi;
                fn lean_name() -> ::std::string::String { #ty_str.to_string() }
                fn from_ffi(v: #enum_ffi) -> #ty { <#ty>::__lean_from_tag(v as u32) }
                fn ffi_from_boxed(o: ::lean_rs::Obj) -> #enum_ffi {
                    ::lean_rs::handle::#enum_take(o)
                }
            }
        }
    } else {
        quote! {
            impl ::lean_rs::marshal::FromLean for #ty {
                type Ffi = ::lean_rs::Obj;
                fn lean_name() -> ::std::string::String { #ty_str.to_string() }
                fn from_ffi(o: ::lean_rs::Obj) -> #ty {
                    ::lean_rs::object::typed::take_inductive::<#ty>(o)
                }
                fn ffi_from_boxed(o: ::lean_rs::Obj) -> ::lean_rs::Obj { o }
            }
        }
    };

    // `__lean_from_tag` — shared tag→variant table for the enum-inductive impls.
    let from_tag_impl = if is_enum_inductive {
        let arms = ctors.iter().enumerate().map(|(i, c)| {
            let tag = i as u32;
            let v = c.variant.as_ref().unwrap();
            quote! { #tag => #ty::#v, }
        });
        quote! {
            impl #ty {
                #[doc(hidden)]
                pub fn __lean_from_tag(t: u32) -> #ty {
                    match t {
                        #(#arms)*
                        t => ::std::panic!("tag {t} out of range for `{}`", #ty_str),
                    }
                }
            }
        }
    } else {
        quote! {}
    };

    quote! {
        #from_tag_impl

        impl ::lean_rs::object::typed::FromLeanInductive for #ty {
            fn lean_type_name() -> ::std::string::String {
                #ty_str.to_string()
            }
            #expected_repr
            fn check_schema(
                schema: &::lean_rs::object::reflect::Schema,
                visited: &mut ::std::vec::Vec<::std::string::String>,
            ) -> ::std::result::Result<(), ::std::string::String> {
                let __name = <Self as ::lean_rs::object::typed::FromLeanInductive>::lean_type_name();
                if visited.iter().any(|v| v == &__name) {
                    return Ok(()); // a recursive/mutually-recursive mirror already in flight
                }
                visited.push(__name.clone());
                #check_body
            }
            #read_borrowed
        }

        #lean_field_impl
        #marshal_impl
    }
    .into()
}

/// How a method's return crosses the boundary (after the `Result`/`Self` rewrites).
struct RetSpec {
    /// The `Ok`/value type, `None` for unit (`()` or no return type).
    val_ty: Option<syn::Type>,
    /// `Result<T, E>` — map `Err` to `IO.Error`/`Except.error` instead of aborting.
    fallible: bool,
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
/// Parameter and return types are marshalled through the `lean_rs::marshal` traits
/// (`FromLean` for parameters, `IntoLean` for returns) — an unsupported type is an
/// ordinary rustc trait-bound error. Returning `Self`/the impl type yields a fresh
/// handle; scalar returns cross unboxed.
///
/// **Errors don't abort.** A `Result<T, E: Display>` return maps `Err` to a catchable
/// error: under `#[lean_io]` the binding stays `IO T` and `Err` becomes
/// `IO.Error.userError`; a pure method becomes `Except String T`. A Rust panic is
/// caught at the boundary: in an `IO` (or `Except`) context it surfaces as a catchable
/// error carrying the panic message; a pure non-`Result` method aborts the process
/// *cleanly* (message first) rather than unwinding into Lean's frames — return
/// `Result` from anything that can panic.
///
/// Pair with `#[derive(LeanType)]` (for the opaque-type registration) and merge in the
/// generator via `Type::lean_schema().with_members(Type::__lean_methods())`.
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

        // ---- parameters: everything goes through `FromLean` -----------------------
        let mut p_idents = Vec::new();
        let mut p_types = Vec::new(); // the Rust type as written (`i64`, `String`, `&Stack`)
        for arg in f.sig.inputs.iter() {
            let syn::FnArg::Typed(pt) = arg else { continue };
            let syn::Pat::Ident(pi) = &*pt.pat else {
                return compile_err(pt.span(), "#[lean_export] params must be plain identifiers");
            };
            p_idents.push(pi.ident.clone());
            p_types.push((*pt.ty).clone());
        }

        // ---- return: unit / T / Result<T, E>, with `Self` made concrete -----------
        let ret_spec = match &f.sig.output {
            syn::ReturnType::Default => RetSpec { val_ty: None, fallible: false },
            syn::ReturnType::Type(_, t) => match result_parts(t) {
                Some((ok, _err)) => RetSpec {
                    val_ty: (!is_unit_type(&ok)).then(|| subst_self(&ok, &self_ty)),
                    fallible: true,
                },
                None => RetSpec {
                    val_ty: (!is_unit_type(t)).then(|| subst_self(t, &self_ty)),
                    fallible: false,
                },
            },
        };
        if ret_spec.val_ty.is_none() && !ret_spec.fallible && !io {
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

        // Turn a success value `__v : T` (or `()` for unit) into the payload Lean sees.
        let val_ty = &ret_spec.val_ty;
        let ok_boxed = match val_ty {
            Some(t) => quote! {
                <#t as ::lean_rs::marshal::IntoLean>::ffi_into_boxed(
                    <#t as ::lean_rs::marshal::IntoLean>::into_ffi(__v))
            },
            None => quote! { { let _: () = __v; ::lean_rs::handle::box_unit() } },
        };

        // The method result → the extern fn's return value, and how a caught panic maps.
        let (ret_expr, ret_rust_ffi, panic_expr) = match (io, ret_spec.fallible, val_ty) {
            // IO, infallible
            (true, false, None) => (
                quote! { { let __v = __result; let _: () = __v; ::lean_rs::handle::io_ok_unit() } },
                quote! { ::lean_rs::Obj },
                quote! { ::lean_rs::handle::io_err_string(&::lean_rs::handle::panic_message(__p)) },
            ),
            (true, false, Some(_)) => (
                quote! { { let __v = __result; ::lean_rs::handle::io_ok_obj(#ok_boxed) } },
                quote! { ::lean_rs::Obj },
                quote! { ::lean_rs::handle::io_err_string(&::lean_rs::handle::panic_message(__p)) },
            ),
            // IO, Result<T, E>: Err → IO.Error.userError
            (true, true, _) => (
                quote! {
                    match __result {
                        Ok(__v) => {
                            let __ok = #ok_boxed;
                            ::lean_rs::handle::io_ok_obj(__ok)
                        }
                        Err(__e) => ::lean_rs::handle::io_err_string(&__e.to_string()),
                    }
                },
                quote! { ::lean_rs::Obj },
                quote! { ::lean_rs::handle::io_err_string(&::lean_rs::handle::panic_message(__p)) },
            ),
            // pure, Result<T, E>: `Except String T`
            (false, true, _) => (
                quote! {
                    match __result {
                        Ok(__v) => {
                            let __ok = #ok_boxed;
                            ::lean_rs::handle::except_ok(__ok)
                        }
                        Err(__e) => ::lean_rs::handle::except_err_string(&__e.to_string()),
                    }
                },
                quote! { ::lean_rs::Obj },
                quote! { ::lean_rs::handle::except_err_string(&::lean_rs::handle::panic_message(__p)) },
            ),
            // pure, plain T: unboxed at the compiled ABI; a panic cannot become a value,
            // so abort cleanly (unwinding into Lean's frames is UB).
            (false, false, Some(t)) => (
                quote! { <#t as ::lean_rs::marshal::IntoLean>::into_ffi(__result) },
                quote! { <#t as ::lean_rs::marshal::IntoLean>::Ffi },
                quote! { ::lean_rs::handle::abort_on_panic(__p, #sym) },
            ),
            (false, false, None) => unreachable!("rejected above: pure unit return"),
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
        for (id, t) in p_idents.iter().zip(p_types.iter()) {
            lean_rs_sig.push(quote! { #id: <#t as ::lean_rs::marshal::FromLean>::Ffi });
            boxed_sig.push(quote! { #id: ::lean_rs::Obj });
            boxed_call.push(quote! { <#t as ::lean_rs::marshal::FromLean>::ffi_from_boxed(#id) });
        }
        if io {
            lean_rs_sig.push(quote! { __world: ::lean_rs::Obj });
            boxed_sig.push(quote! { __world: ::lean_rs::Obj });
            boxed_call.push(quote! { __world });
        } else if needs_unit {
            lean_rs_sig.push(quote! { _unit: ::lean_rs::Obj });
            boxed_sig.push(quote! { _unit: ::lean_rs::Obj });
            boxed_call.push(quote! { _unit });
        }
        let param_convs: Vec<_> = p_idents
            .iter()
            .zip(p_types.iter())
            .map(|(id, t)| quote! { let #id = <#t as ::lean_rs::marshal::FromLean>::from_ffi(#id); })
            .collect();

        // The interpreter resolves `@[extern]` bindings by the Lean-mangled `___boxed`
        // name; this wrapper boxes/unboxes every value automatically (handles, scalars,
        // strings, IO), so the same `.dylib` works under `--load-dynlib`.
        let boxed_fn = boxed_symbol(&ty_name, &method_str);
        let box_ret = match (io, ret_spec.fallible, val_ty) {
            (false, false, Some(t)) => {
                quote! { <#t as ::lean_rs::marshal::IntoLean>::ffi_into_boxed(__r) }
            }
            _ => quote! { __r }, // IO / Except results are already boxed objects
        };

        externs.push(quote! {
            #[no_mangle]
            pub extern "C" fn #sym_fn(#(#lean_rs_sig),*) -> #ret_rust_ffi {
                // Panics must not unwind into Lean's frames: catch at the boundary and
                // surface as a catchable error (IO/Except) or a clean abort (pure).
                // Raw `Obj` pointers aren't `UnwindSafe`; the closure only moves them
                // across, so the assertion is sound.
                match ::std::panic::catch_unwind(::std::panic::AssertUnwindSafe(|| {
                    #recv_stmt
                    #(#param_convs)*
                    let __result = #call_expr;
                    #ret_expr
                })) {
                    Ok(__ret) => __ret,
                    Err(__p) => #panic_expr,
                }
            }
            #[no_mangle]
            pub extern "C" fn #boxed_fn(#(#boxed_sig),*) -> ::lean_rs::Obj {
                let __r = #sym_fn(#(#boxed_call),*);
                #box_ret
            }
        });

        let p_names: Vec<String> = p_idents.iter().map(|i| i.to_string()).collect();
        // The Lean-side types are read from the marshal traits at *generator runtime*
        // (not macro-time strings), so the rendered `.olean` cannot drift from the impls.
        let ret_fields = match (ret_spec.fallible, io, val_ty) {
            (false, _, None) => quote! {
                let __ret_lean = "Unit".to_string();
                let __ret_imports: ::std::vec::Vec<::std::string::String> = ::std::vec![];
            },
            (false, _, Some(t)) | (true, true, Some(t)) => quote! {
                let __ret_lean = <#t as ::lean_rs::marshal::IntoLean>::lean_name();
                let __ret_imports: ::std::vec::Vec<::std::string::String> =
                    <#t as ::lean_rs::marshal::IntoLean>::imports();
            },
            (true, true, None) => quote! {
                let __ret_lean = "Unit".to_string();
                let __ret_imports: ::std::vec::Vec<::std::string::String> = ::std::vec![];
            },
            // pure fallible: the binding's type is `Except String T`
            (true, false, Some(t)) => quote! {
                let __ret_lean = ::std::format!(
                    "Except String {}",
                    ::lean_rs::marshal::paren(&<#t as ::lean_rs::marshal::IntoLean>::lean_name()));
                let __ret_imports: ::std::vec::Vec<::std::string::String> =
                    <#t as ::lean_rs::marshal::IntoLean>::imports();
            },
            (true, false, None) => quote! {
                let __ret_lean = "Except String Unit".to_string();
                let __ret_imports: ::std::vec::Vec<::std::string::String> = ::std::vec![];
            },
        };
        // The synthetic Unit parameter (for niladic constructors) is appended in the Lean
        // signature too, so the call site is `Foo.bar ()`.
        let unit_member_param = if needs_unit {
            quote! { params.push(::lean_rs::bindgen::Param {
                name: "_u".to_string(), lean_type: "Unit".to_string(), borrowed: false,
                imports: ::std::vec![],
            }); }
        } else {
            quote! {}
        };
        member_pushes.push(quote! {
            members.push({
                let mut params: ::std::vec::Vec<::lean_rs::bindgen::Param> = ::std::vec![
                    #( ::lean_rs::bindgen::Param {
                        name: #p_names.to_string(),
                        lean_type: <#p_types as ::lean_rs::marshal::FromLean>::lean_name(),
                        borrowed: <#p_types as ::lean_rs::marshal::FromLean>::BORROWED,
                        imports: <#p_types as ::lean_rs::marshal::FromLean>::imports(),
                    } ),*
                ];
                #unit_member_param
                #ret_fields
                ::lean_rs::bindgen::Member {
                    lean_name: #method_str.to_string(),
                    extern_symbol: #sym.to_string(),
                    takes_self: #takes_self,
                    params,
                    ret_lean: __ret_lean,
                    ret_imports: __ret_imports,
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
