//! Reflective marshalling: read/build *any* inductive from its [descriptor](super::descriptor), with
//! no per-type Rust code. This is the generalisation of the hand-written
//! specimens — the same refcount rules (borrow-read + a single root `dec`; build
//! children-first), but driven by data instead of `match` arms.
//!
//! A [`Schema`] is a set of [`TypeRepr`]s keyed by name — the contract shared with
//! the Lean side. Lean emits it (in whatever encoding; JSON via serde is provided
//! here), and the interpreter walks it.

use std::collections::HashMap;

use super::descriptor::{FieldRepr, TypeRepr};
use crate::raw::{self, Obj};

/// A generic Lean value: a constructor (its `cidx` tag and field values) or a
/// scalar leaf. The descriptor says how to interpret each field.
#[derive(Clone, Debug, PartialEq)]
pub enum LeanValue {
    Ctor { tag: u32, fields: Vec<LeanValue> },
    UInt(u64),
    USize(usize),
    Float(f64),
}

/// The set of type descriptors the interpreter marshals against.
pub struct Schema(HashMap<String, TypeRepr>);

impl Schema {
    /// Build from a list of type descriptors.
    pub fn new(types: Vec<TypeRepr>) -> Self {
        Schema(types.into_iter().map(|t| (t.name.clone(), t)).collect())
    }

    /// Decode from JSON (one transport encoding of the descriptor contract). Two forms:
    ///
    /// * the **versioned envelope** `#derive_repr_def` emits —
    ///   `{"v":1,"hash":"…","types":[…]}` — whose layout hash (constructor names, field
    ///   kinds, order; see [`layout_fingerprint`](super::descriptor::layout_fingerprint))
    ///   is recomputed here and verified, so a stale or drifted descriptor is an `Err`
    ///   instead of a read of garbage at wrong offsets;
    /// * a legacy bare array of type descriptors (no hash to verify).
    pub fn from_json(json: &str) -> Result<Self, String> {
        use super::descriptor::layout_fingerprint;
        let v: serde_json::Value =
            serde_json::from_str(json).map_err(|e| format!("descriptor JSON: {e}"))?;
        let types: Vec<TypeRepr> = if v.is_array() {
            serde_json::from_value(v).map_err(|e| format!("descriptor JSON: {e}"))?
        } else {
            let version = v.get("v").and_then(|x| x.as_u64());
            if version != Some(1) {
                return Err(format!(
                    "unsupported descriptor version {version:?} (this lean_rs reads v1)"
                ));
            }
            let expected = v
                .get("hash")
                .and_then(|x| x.as_str())
                .ok_or("descriptor envelope has no `hash`")?
                .to_string();
            let types: Vec<TypeRepr> = v
                .get("types")
                .cloned()
                .ok_or("descriptor envelope has no `types`")
                .and_then(|t| serde_json::from_value(t).map_err(|_| "malformed `types`"))
                .map_err(|e| format!("descriptor JSON: {e}"))?;
            let actual = layout_fingerprint(&types);
            if actual != expected {
                return Err(format!(
                    "descriptor layout hash mismatch (Lean emitted {expected}, this \
                     lean_rs computes {actual}): the descriptor emitter and the Rust \
                     interpreter disagree about the layout contract — refusing to read"
                ));
            }
            types
        };
        Ok(Schema::new(types))
    }

    /// Look up a type's descriptor by name (the typed reader's checked lookup).
    pub fn get(&self, name: &str) -> Option<&TypeRepr> {
        self.0.get(name)
    }

    fn ty(&self, name: &str) -> &TypeRepr {
        self.0
            .get(name)
            .unwrap_or_else(|| panic!("type `{name}` not in schema"))
    }

    /// Read an *owned* Lean object of type `name` into a generic value, consuming
    /// it (one `dec` at the root frees the whole tree; the value owns no refs).
    pub fn read(&self, name: &str, o: Obj) -> LeanValue {
        let v = unsafe { self.read_borrowed(name, o) };
        unsafe { raw::lrs_dec(o) };
        v
    }

    /// Borrow-read `o` (no refcount change) into plain data.
    ///
    /// # Safety
    /// `o` must be a live Lean object whose runtime type is `name`.
    unsafe fn read_borrowed(&self, name: &str, o: Obj) -> LeanValue {
        // `is_scalar` first: a nullary constructor is `lean_box(cidx)`, an
        // immediate — `obj_tag`/`ctor_get` would dereference garbage.
        if raw::lrs_is_scalar(o) {
            return LeanValue::Ctor { tag: raw::lrs_unbox(o) as u32, fields: Vec::new() };
        }
        let tag = raw::lrs_obj_tag(o);
        let ctor = &self.ty(name).ctors[tag as usize];
        let layout = ctor.layout();
        // The slot's kind always matches the field's repr (`plan_layout` produces
        // them together), so `loc` is the accessor's index/offset and the field's
        // repr alone picks which accessor to call — no mismatch arm needed.
        let fields = ctor
            .fields
            .iter()
            .zip(&layout.slots)
            .map(|(f, slot)| {
                let loc = slot.loc();
                match f {
                    FieldRepr::Object(fname) => {
                        self.read_borrowed(fname, raw::lrs_ctor_get(o, loc)) // borrowed child
                    }
                    FieldRepr::USize => LeanValue::USize(raw::lrs_ctor_get_usize(o, loc)),
                    FieldRepr::UInt(n) => LeanValue::UInt(read_uint(o, loc, *n)),
                    FieldRepr::Float => LeanValue::Float(raw::lrs_ctor_get_float(o, loc)),
                }
            })
            .collect();
        LeanValue::Ctor { tag, fields }
    }

    /// Build an *owned* Lean object of type `name` from a generic value (rc=1).
    pub fn build(&self, name: &str, val: &LeanValue) -> Obj {
        let LeanValue::Ctor { tag, fields } = val else {
            panic!("build expects a constructor value");
        };
        let ctor = &self.ty(name).ctors[*tag as usize];
        if ctor.is_nullary() {
            // nullary constructor: lean_box(cidx)
            return unsafe { raw::lrs_box(*tag as usize) };
        }
        let layout = ctor.layout();
        // Build object-field children FIRST — so a panic can never observe a
        // half-built constructor, and every step after `alloc_ctor` is infallible.
        let children: Vec<Option<Obj>> = ctor
            .fields
            .iter()
            .zip(fields)
            .map(|(f, fv)| match f {
                FieldRepr::Object(fname) => Some(self.build(fname, fv)),
                _ => None,
            })
            .collect();
        unsafe {
            let o = raw::lrs_alloc_ctor(*tag, layout.num_objs, layout.scalar_bytes);
            for (idx, ((f, fv), slot)) in
                ctor.fields.iter().zip(fields).zip(&layout.slots).enumerate()
            {
                let loc = slot.loc();
                match (f, fv) {
                    (FieldRepr::Object(_), _) => {
                        raw::lrs_ctor_set(o, loc, children[idx].unwrap()); // transfers ownership
                    }
                    (FieldRepr::USize, LeanValue::USize(v)) => raw::lrs_ctor_set_usize(o, loc, *v),
                    (FieldRepr::UInt(n), LeanValue::UInt(v)) => write_uint(o, loc, *n, *v),
                    (FieldRepr::Float, LeanValue::Float(v)) => raw::lrs_ctor_set_float(o, loc, *v),
                    // The value's shape doesn't match the field's repr (a malformed
                    // input value). The object arm above can't reach here.
                    _ => panic!("value does not match field repr {f:?}"),
                }
            }
            o
        }
    }
}

unsafe fn read_uint(o: Obj, off: u32, size: u32) -> u64 {
    match size {
        1 => raw::lrs_ctor_get_uint8(o, off) as u64,
        2 => raw::lrs_ctor_get_uint16(o, off) as u64,
        4 => raw::lrs_ctor_get_uint32(o, off) as u64,
        8 => raw::lrs_ctor_get_uint64(o, off),
        _ => unreachable!("unsupported scalar width {size}"),
    }
}

unsafe fn write_uint(o: Obj, off: u32, size: u32, v: u64) {
    match size {
        1 => raw::lrs_ctor_set_uint8(o, off, v as u8),
        2 => raw::lrs_ctor_set_uint16(o, off, v as u16),
        4 => raw::lrs_ctor_set_uint32(o, off, v as u32),
        8 => raw::lrs_ctor_set_uint64(o, off, v),
        _ => unreachable!("unsupported scalar width {size}"),
    }
}
