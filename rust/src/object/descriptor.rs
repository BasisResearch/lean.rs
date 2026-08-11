//! The **representation descriptor** — the in-memory form of the per-type metadata
//! the Lean side will emit (the future JSON), and the input the reflective
//! interpreter will drive marshalling from.
//!
//! It encodes exactly the reference manual's rules
//! (`Manual/Language/InductiveTypes.lean`):
//! - A constructor with **no relevant parameters** is `lean_box(cidx)` — a tagged
//!   scalar ([`CtorRepr::is_nullary`]).
//! - A constructor **with** relevant parameters is a `lean_ctor_object` whose
//!   fields follow the three-group layout ([`CtorRepr::layout`]).
//! - An **enum inductive** (≥2 constructors, all nullary) is special-cased by the
//!   compiler to an unboxed `uintN` ([`TypeRepr::is_enum`]) — it marshals as a
//!   scalar, not through the ctor path.
//!
//! Trivial-wrapper resolution (`Int64`→`UInt(8)`, `Char`→`UInt(4)`, `ISize`→
//! `USize`, …) is assumed already applied when the descriptor is built, per the
//! manual's "trivial wrapper types count as their underlying wrapped type" rule.

use serde::{Deserialize, Serialize};

use super::layout::{plan_layout, FieldKind, Layout};

/// The representation of one relevant constructor field. This is the contract
/// shared with the Lean side; JSON (via serde) is just one encoding of it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum FieldRepr {
    /// A non-scalar `lean_object *` field, tagged with the field's Lean type name
    /// (so the reflective interpreter can recurse): Nat, String, an inductive, …
    Object(String),
    /// A `USize` field (pointer-sized).
    USize,
    /// An unboxed integer of the given byte width (1, 2, 4, or 8).
    UInt(u32),
    /// A `Float` — 8 bytes, but read/written with the float accessor.
    Float,
}

impl FieldRepr {
    /// The layout classification of this field (size-based; `Float` is 8 bytes).
    pub fn kind(&self) -> FieldKind {
        match self {
            FieldRepr::Object(_) => FieldKind::Object,
            FieldRepr::USize => FieldKind::USize,
            FieldRepr::UInt(n) => FieldKind::Scalar(*n),
            FieldRepr::Float => FieldKind::Scalar(8),
        }
    }
}

/// One constructor: its name (for diagnostics) and relevant fields in declaration
/// order. Its tag (`cidx`) is its index within [`TypeRepr::ctors`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CtorRepr {
    pub name: String,
    pub fields: Vec<FieldRepr>,
}

impl CtorRepr {
    /// No relevant parameters ⇒ encoded as `lean_box(cidx)`.
    pub fn is_nullary(&self) -> bool {
        self.fields.is_empty()
    }

    /// The field placement for this constructor's object representation.
    pub fn layout(&self) -> Layout {
        let kinds: Vec<FieldKind> = self.fields.iter().map(|f| f.kind()).collect();
        plan_layout(&kinds)
    }
}

/// An inductive type's representation: its constructors, indexed by `cidx`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeRepr {
    pub name: String,
    pub ctors: Vec<CtorRepr>,
}

impl TypeRepr {
    /// An *enum inductive* — at least 2 constructors, all nullary — which the
    /// compiler represents as an unboxed `uintN` (e.g. `Bool` → `uint8_t`), *not*
    /// as a `lean_object`. Such a type marshals through the scalar path, not the
    /// constructor path below.
    pub fn is_enum(&self) -> bool {
        self.ctors.len() >= 2 && self.ctors.iter().all(CtorRepr::is_nullary)
    }

    /// A *trivial wrapper* — exactly one constructor with exactly one relevant
    /// field — represented identically to that field's type (zero overhead).
    pub fn is_trivial_wrapper(&self) -> bool {
        self.ctors.len() == 1 && self.ctors[0].fields.len() == 1
    }
}

/// The **layout fingerprint** of a schema: FNV-1a 64 (hex) over a canonical rendering
/// of constructor names, field kinds, and order. The Lean side (`LeanRs/Repr.lean`)
/// computes the same fingerprint over the same canonical form and embeds it in the
/// descriptor JSON; [`Schema::from_json`](super::reflect::Schema::from_json) recomputes
/// it from the parsed content, so a descriptor whose two halves disagree (a stale
/// string, a drifted emitter/interpreter pair) is an `Err`, never a garbage read.
///
/// Canonical form: types joined by `|`; a type is `Name[ctor;ctor;…]`; a ctor is
/// `name(tok,tok,…)`; field tokens are `o:Name` (object), `z` (USize), `u<width>`
/// (unboxed int), `f` (Float).
pub fn layout_fingerprint(types: &[TypeRepr]) -> String {
    let canonical = types
        .iter()
        .map(|t| {
            let ctors = t
                .ctors
                .iter()
                .map(|c| {
                    let fields = c
                        .fields
                        .iter()
                        .map(|f| match f {
                            FieldRepr::Object(n) => format!("o:{n}"),
                            FieldRepr::USize => "z".to_string(),
                            FieldRepr::UInt(n) => format!("u{n}"),
                            FieldRepr::Float => "f".to_string(),
                        })
                        .collect::<Vec<_>>()
                        .join(",");
                    format!("{}({fields})", c.name)
                })
                .collect::<Vec<_>>()
                .join(";");
            format!("{}[{ctors}]", t.name)
        })
        .collect::<Vec<_>>()
        .join("|");
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in canonical.as_bytes() {
        h = (h ^ *b as u64).wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("{h:016x}")
}

#[cfg(test)]
mod tests {
    use super::{CtorRepr, FieldRepr::*, TypeRepr};
    use crate::object::layout::Slot;

    fn ctor(name: &str, fields: &[super::FieldRepr]) -> CtorRepr {
        CtorRepr { name: name.into(), fields: fields.to_vec() }
    }

    #[test]
    fn node_descriptor_layouts() {
        // inductive Node | leaf (UInt64) | branch (Node) (Node) (UInt32)
        let node = TypeRepr {
            name: "Node".into(),
            ctors: vec![
                ctor("leaf", &[UInt(8)]),
                ctor("branch", &[Object("Node".into()), Object("Node".into()), UInt(4)]),
            ],
        };
        assert!(!node.is_enum());
        assert!(!node.is_trivial_wrapper());

        let leaf = node.ctors[0].layout();
        assert_eq!(leaf.num_objs, 0);
        assert_eq!(leaf.slots[0], Slot::Scalar(0)); // value @ byte 0

        let branch = node.ctors[1].layout();
        assert_eq!(branch.num_objs, 2);
        assert_eq!(branch.slots[0], Slot::Object(0));
        assert_eq!(branch.slots[1], Slot::Object(1));
        assert_eq!(branch.slots[2], Slot::Scalar(16)); // weight @ 2*8
        assert_eq!(branch.scalar_bytes, 4);
    }

    #[test]
    fn layout_with_usize_and_float_fields() {
        // A ctor mixing every field group: object, USize, Float (8), UInt32.
        let c = ctor("mk", &[Object("Array".into()), USize, Float, UInt(4)]);
        let l = c.layout();
        assert_eq!(l.num_objs, 1);
        assert_eq!(l.slots[0], Slot::Object(0));
        assert_eq!(l.slots[1], Slot::USize(1)); // slot n+0
        assert_eq!(l.slots[2], Slot::Scalar(16)); // Float, base (1obj+1usize)*8
        assert_eq!(l.slots[3], Slot::Scalar(24)); // UInt32 after the 8-byte Float
        assert_eq!(l.scalar_bytes, 8 + 8 + 4); // usize word + float + u32
    }

    #[test]
    fn classifies_enum_and_wrapper() {
        // Bool-like: all nullary, ≥2 ctors → enum inductive (unboxed uintN).
        let boolish = TypeRepr {
            name: "Bool".into(),
            ctors: vec![ctor("false", &[]), ctor("true", &[])],
        };
        assert!(boolish.is_enum());

        // Single ctor, single field → trivial wrapper (e.g. Int64 over UInt64).
        let wrapper =
            TypeRepr { name: "Int64".into(), ctors: vec![ctor("mk", &[UInt(8)])] };
        assert!(wrapper.is_trivial_wrapper());
        assert!(!wrapper.is_enum());

        // Option: one nullary + one with fields → neither.
        let option = TypeRepr {
            name: "Option".into(),
            ctors: vec![ctor("none", &[]), ctor("some", &[Object("Nat".into())])],
        };
        assert!(!option.is_enum());
        assert!(!option.is_trivial_wrapper());
        assert!(option.ctors[0].is_nullary());
    }
}
