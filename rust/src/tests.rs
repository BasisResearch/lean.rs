//! Unit tests, run against a live Lean runtime.
//!
//! Allocating a Lean object (a `String`, a bignum `Nat`/`Int`) needs the runtime
//! up. `cargo test` runs each `#[test]` on its own thread, so [`lean`] initialises
//! the runtime once globally and each *other* thread's heap once. Call it at the
//! top of every test that touches a `lean_object`.

use std::cell::Cell;
use std::sync::{Once, OnceLock};
use std::thread::ThreadId;

use crate::object::{LeanArray, LeanInt, LeanNat, LeanString, Nat};
use crate::scalar::{Char, Scalar};
use crate::raw;

/// Bring the Lean runtime up for the current test thread.
fn lean() {
    static GLOBAL: Once = Once::new();
    static PRIMARY: OnceLock<ThreadId> = OnceLock::new();
    GLOBAL.call_once(|| {
        unsafe { raw::lrs_init_runtime() };
        let _ = PRIMARY.set(std::thread::current().id());
    });
    // Per-thread heap init, once per thread. The thread that ran the global init
    // was already initialised by it, so skip that one.
    thread_local!(static DONE: Cell<bool> = const { Cell::new(false) });
    DONE.with(|done| {
        if !done.get() {
            if std::thread::current().id() != *PRIMARY.get().unwrap() {
                unsafe { raw::lrs_init_thread() };
            }
            done.set(true);
        }
    });
}

// ----------------------------------------------------------------------------- Nat

#[test]
fn nat_roundtrip_small() {
    lean();
    for n in [0u64, 1, 2, 41, 1_000_000, (1u64 << 62)] {
        assert_eq!(LeanNat::from_u64(n).to_u64(), n, "roundtrip {n}");
        assert_eq!(LeanNat::from_u64(n).try_to_u64(), Some(n));
    }
}

#[test]
fn nat_roundtrip_boundary_uses_mpz() {
    lean();
    // 2^63 .. u64::MAX are stored as GMP bignums but still fit a u64.
    for n in [1u64 << 63, (1u64 << 63) + 1, u64::MAX] {
        assert_eq!(LeanNat::from_u64(n).try_to_u64(), Some(n), "boundary {n}");
    }
}

#[test]
fn nat_too_big_does_not_fit() {
    lean();
    // u64::MAX squared ~ 2^128 — a real bignum, well past u64.
    let max = LeanNat::from_u64(u64::MAX);
    let huge = &max * &max;
    assert_eq!(huge.try_to_u64(), None);
    // to_u64 truncates (no panic) for the out-of-range case.
    let _ = huge.to_u64();
}

#[test]
fn nat_arithmetic_operators() {
    lean();
    let a = LeanNat::from_u64(20);
    let b = LeanNat::from_u64(22);
    assert_eq!((&a + &b).to_u64(), 42); // by reference, operands kept
    assert_eq!((&a * &b).to_u64(), 440);
    // Nat subtraction truncates at 0 (Lean semantics).
    assert_eq!((LeanNat::from_u64(5) - LeanNat::from_u64(10)).to_u64(), 0);
    // by value consumes operands:
    assert_eq!((a + b).to_u64(), 42);
}

#[test]
fn nat_ordering() {
    lean();
    assert_eq!(LeanNat::from_u64(7), LeanNat::from_u64(7));
    assert_ne!(LeanNat::from_u64(7), LeanNat::from_u64(8));
    assert!(LeanNat::from_u64(7) < LeanNat::from_u64(8));
    assert!(LeanNat::from_u64(9) > LeanNat::from_u64(8));
    assert!(LeanNat::from_u64(7) <= LeanNat::from_u64(7)); // exercises cmp's Equal arm
    // bignums compare too:
    let big = &LeanNat::from_u64(u64::MAX) * &LeanNat::from_u64(2);
    assert!(big > LeanNat::from_u64(u64::MAX));
}

// ----------------------------------------------------------------------------- Int

#[test]
fn int_roundtrip() {
    lean();
    for n in [0i64, 1, -1, 7, -7, i64::MAX, i64::MIN] {
        assert_eq!(LeanInt::from_i64(n).to_i64(), n, "roundtrip {n}");
        assert_eq!(LeanInt::from_i64(n).try_to_i64(), Some(n));
    }
}

#[test]
fn int_neg_and_arithmetic_operators() {
    lean();
    assert_eq!((-LeanInt::from_i64(7)).to_i64(), -7);
    assert_eq!((-LeanInt::from_i64(-7)).to_i64(), 7);
    let a = LeanInt::from_i64(-100);
    let b = LeanInt::from_i64(58);
    assert_eq!((&a + &b).to_i64(), -42);
    assert_eq!((&a - &b).to_i64(), -158);
    assert_eq!((&a * &b).to_i64(), -5800);
}

#[test]
fn int_ordering() {
    lean();
    assert_eq!(LeanInt::from_i64(-3), LeanInt::from_i64(-3));
    assert!(LeanInt::from_i64(-3) < LeanInt::from_i64(2));
    assert!(LeanInt::from_i64(5) > LeanInt::from_i64(-5));
}

#[test]
fn int_too_big_does_not_fit() {
    lean();
    let max = LeanInt::from_i64(i64::MAX);
    let huge = &max * &max; // ~2^126
    assert_eq!(huge.try_to_i64(), None);
    assert_eq!((-&huge).try_to_i64(), None);
}

// -------------------------------------------------------------------------- String

#[test]
fn string_roundtrip_ascii() {
    lean();
    let s = LeanString::new("hello");
    assert_eq!(s.as_str().unwrap(), "hello");
    assert_eq!(s.bytes(), b"hello");
    assert_eq!(s.len(), 5);
    assert!(!s.is_empty());
}

#[test]
fn string_utf8_bytes_vs_codepoints() {
    lean();
    let s = LeanString::new("héllo"); // 'é' is 2 UTF-8 bytes
    assert_eq!(s.as_str().unwrap(), "héllo");
    assert_eq!(s.bytes().len(), 6);
    assert_eq!(s.len(), 5);
}

#[test]
fn string_empty_and_embedded_nul() {
    lean();
    assert!(LeanString::new("").is_empty());
    // Lean strings are byte-accurate and NUL-safe.
    let s = LeanString::new("a\0b");
    assert_eq!(s.bytes(), b"a\0b");
    assert_eq!(s.as_str().unwrap(), "a\0b");
}

// -------------------------------------------------------------------------- handle

#[test]
fn clone_then_drop_is_balanced() {
    lean();
    // Clone bumps the refcount, each Drop releases one; this must not double-free.
    let s = LeanString::new("refcount");
    let c1 = s.clone();
    let c2 = c1.clone();
    assert_eq!(c2.as_str().unwrap(), "refcount");
    drop(c1);
    drop(c2);
    assert_eq!(s.as_str().unwrap(), "refcount"); // original still valid
}

// -------------------------------------------------------------------------- Scalar

#[test]
fn handle_debug_shows_pointer() {
    lean();
    let s = LeanString::new("x");
    assert!(format!("{s:?}").starts_with("LeanObject(0x"));
}

// (Kernel embedding is tested in `tests/kernel.rs` with `harness = false` — it must
// run on the main thread; see that file.)

#[test]
fn char_roundtrip() {
    // Pure value type — no runtime needed.
    assert_eq!(Char::new('é').get(), Some('é'));
    assert_eq!(Char::from('A').get(), Some('A'));
}

#[test]
fn scalar_lean_names() {
    assert_eq!(u64::LEAN, "UInt64");
    assert_eq!(bool::LEAN, "Bool");
    assert_eq!(f64::LEAN, "Float");
    assert_eq!(i32::LEAN, "Int32");
    assert_eq!(Char::LEAN, "Char");
}

// --------------------------------------------------------------------------- Array

#[test]
fn array_build_read_and_bounds() {
    lean();
    let a: LeanArray<Nat> = (0..5).map(LeanNat::from_u64).collect();
    assert_eq!(a.len(), 5);
    assert!(!a.is_empty());
    assert_eq!(a.get(0).unwrap().to_u64(), 0);
    assert_eq!(a.get(4).unwrap().to_u64(), 4);
    assert!(a.get(5).is_none()); // out of bounds
}

#[test]
fn array_new_push_default() {
    lean();
    let a = LeanArray::<Nat>::default();
    assert!(a.is_empty());
    let a = a.push(LeanNat::from_u64(42)).push(LeanNat::from_u64(43));
    assert_eq!(a.len(), 2);
    assert_eq!(a.get(1).unwrap().to_u64(), 43);
}

#[test]
fn array_downcast_checks_array_ness_only() {
    use crate::object::{Array, Unknown};
    lean();
    // Array-ness is checkable: an erased array downcasts back.
    let a: LeanArray<Nat> = (0..3).map(LeanNat::from_u64).collect();
    assert!(a.erase().downcast::<Array<Unknown>>().is_ok());
    // A non-array does not.
    assert!(LeanString::new("x").erase().downcast::<Array<Unknown>>().is_err());
}

// --------------------------------------------------- reflective marshalling (descriptor-driven)
//
// The reflective interpreter (`object::reflect`) is the only marshaller now: a single
// descriptor-driven implementation handles every inductive. These tests exercise it on
// representative shapes (recursion, nullary ctors, every scalar group) by building a real
// `lean_object` and reading it back. The *independent* cross-check — where Lean builds the
// value and Rust reads it reflectively, so a layout bug segfaults rather than agrees — is
// the job of `Main.lean` and the `tests/integration/` consumer projects.

#[test]
fn schema_verifies_versioned_envelope() {
    use crate::object::descriptor::{layout_fingerprint, TypeRepr};
    use crate::object::reflect::Schema;
    let types_json = r#"[{"name":"Node","ctors":[
        {"name":"leaf","fields":[{"uint":8}]},
        {"name":"branch","fields":[{"object":"Node"},{"object":"Node"},{"uint":4}]}]}]"#;
    let types: Vec<TypeRepr> = serde_json::from_str(types_json).unwrap();
    let hash = layout_fingerprint(&types);
    // A well-formed envelope round-trips…
    let good = format!(r#"{{"v":1,"hash":"{hash}","types":{types_json}}}"#);
    assert!(Schema::from_json(&good).is_ok());
    // …a tampered hash is refused before any object memory could be touched…
    let bad = format!(r#"{{"v":1,"hash":"0000000000000000","types":{types_json}}}"#);
    let Err(err) = Schema::from_json(&bad) else { panic!("tampered hash accepted") };
    assert!(err.contains("layout hash mismatch"), "unexpected error: {err}");
    // …an unknown envelope version too, and the legacy bare array still parses.
    let vfuture = format!(r#"{{"v":2,"hash":"{hash}","types":{types_json}}}"#);
    let Err(err) = Schema::from_json(&vfuture) else { panic!("future version accepted") };
    assert!(err.contains("version"), "unexpected error: {err}");
    assert!(Schema::from_json(types_json).is_ok());
}

#[test]
fn schema_decodes_from_descriptor_json() {
    use crate::object::descriptor::{FieldRepr, TypeRepr};
    // The encoding the Lean side must emit (JSON is one transport of the contract).
    let types: Vec<TypeRepr> = serde_json::from_str(
        r#"[{"name":"X","ctors":[{"name":"mk","fields":["usize",{"uint":4},"float",{"object":"Y"}]}]}]"#,
    )
    .unwrap();
    assert_eq!(
        types[0].ctors[0].fields,
        vec![FieldRepr::USize, FieldRepr::UInt(4), FieldRepr::Float, FieldRepr::Object("Y".into())]
    );
}

#[test]
fn reflective_recursion_object_and_scalar() {
    use crate::object::reflect::{LeanValue::*, Schema};
    lean();
    // inductive Node | leaf (UInt64) | branch (Node) (Node) (UInt32) — recursion plus a
    // ctor mixing two object fields and a scalar (the full constructor ABI).
    let schema = Schema::from_json(
        r#"[{"name":"Node","ctors":[
              {"name":"leaf","fields":[{"uint":8}]},
              {"name":"branch","fields":[{"object":"Node"},{"object":"Node"},{"uint":4}]}
           ]}]"#,
    )
    .unwrap();
    // branch(leaf 10, branch(leaf 20, leaf 12, 5), 3)
    let leaf = |v| Ctor { tag: 0, fields: vec![UInt(v)] };
    let tree = Ctor {
        tag: 1,
        fields: vec![
            leaf(10),
            Ctor { tag: 1, fields: vec![leaf(20), leaf(12), UInt(5)] },
            UInt(3),
        ],
    };
    let obj = schema.build("Node", &tree); // reflective build → real lean_object
    assert_eq!(schema.read("Node", obj), tree); // reflective read round-trips it
}

#[test]
fn reflective_nullary_ctor_and_recursion() {
    use crate::object::reflect::{LeanValue::*, Schema};
    lean();
    // inductive Lst | nil | cons (head : UInt64) (tail : Lst)
    let schema = Schema::from_json(
        r#"[{"name":"Lst","ctors":[
              {"name":"nil","fields":[]},
              {"name":"cons","fields":[{"uint":8},{"object":"Lst"}]}
           ]}]"#,
    )
    .unwrap();
    // cons 7 (cons 42 nil) — exercises nullary `nil` (lean_box 0), recursion, the
    // is_scalar read dispatch, and mixed scalar+object fields.
    let lst = Ctor {
        tag: 1,
        fields: vec![
            UInt(7),
            Ctor { tag: 1, fields: vec![UInt(42), Ctor { tag: 0, fields: vec![] }] },
        ],
    };
    let obj = schema.build("Lst", &lst);
    assert_eq!(schema.read("Lst", obj), lst);
}

#[test]
fn reflective_all_scalar_kinds_selfconsistent() {
    use crate::object::reflect::{LeanValue, LeanValue::*, Schema};
    lean();
    // structure Flat where big:USize a:UInt64 b:UInt32 c:UInt16 d:UInt8 f:Float
    let schema = Schema::from_json(
        r#"[{"name":"Flat","ctors":[{"name":"mk","fields":[
              "usize",{"uint":8},{"uint":4},{"uint":2},{"uint":1},"float"
           ]}]}]"#,
    )
    .unwrap();
    let v: LeanValue = Ctor {
        tag: 0,
        fields: vec![USize(999), UInt(1 << 40), UInt(1 << 20), UInt(1024), UInt(200), Float(3.5)],
    };
    let obj = schema.build("Flat", &v); // reflective build → real lean_object
    assert_eq!(schema.read("Flat", obj), v); // reflective read round-trips it
}

/// Exercise the generic FFI entry point Lean calls — `lean_rs_reflect_roundtrip`,
/// where the descriptor crosses as a `String` and the value as an object. This is
/// the Rust-unit-test half; `Main.lean` drives the same extern with a Lean-derived
/// descriptor and a Lean-constructed value (the full FFI loop, no subprocess).
#[test]
fn reflect_roundtrip_extern() {
    use crate::object::reflect::{LeanValue::*, Schema};
    use crate::object::LeanString;
    lean();
    let repr = r#"[{"name":"Node","ctors":[
        {"name":"leaf","fields":[{"uint":8}]},
        {"name":"branch","fields":[{"object":"Node"},{"object":"Node"},{"uint":4}]}]}]"#;
    let schema = Schema::from_json(repr).unwrap();
    // branch(leaf 10, leaf 20, 5)
    let tree = Ctor {
        tag: 1,
        fields: vec![
            Ctor { tag: 0, fields: vec![UInt(10)] },
            Ctor { tag: 0, fields: vec![UInt(20)] },
            UInt(5),
        ],
    };
    let result = crate::lean_rs_reflect_roundtrip(
        LeanString::new(repr),
        LeanString::new("Node"),
        schema.build("Node", &tree),
    );
    assert_eq!(schema.read("Node", result), tree);
}

// --------------------------------------------------- marshal roundtrip properties
//
// Boundary roundtrips over the conversion core: value → `IntoLean` (boxed, as the
// interpreter ABI would see it) → `FromLean` → value, across randomized inputs. The
// property is exactness — the boxed Lean object must carry every bit back.

/// Roundtrip one value through the boxed boundary (interpreter ABI) and back.
fn marshal_roundtrip<T>(v: T)
where
    T: crate::marshal::IntoLean + crate::marshal::FromLean + Clone + PartialEq + std::fmt::Debug,
{
    use crate::marshal::{FromLean, IntoLean};
    let boxed = <T as IntoLean>::ffi_into_boxed(v.clone().into_ffi());
    let back = <T as FromLean>::from_ffi(<T as FromLean>::ffi_from_boxed(boxed));
    assert_eq!(v, back);
}

/// A tiny deterministic generator (xorshift64*), so failures replay exactly.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn string(&mut self) -> String {
        let len = (self.next() % 12) as usize;
        (0..len)
            .map(|_| {
                // Mixed ASCII + multibyte, exercising UTF-8 length handling.
                const ALPHA: &[char] = &['a', 'Z', '0', ' ', 'λ', '→', '∀', '🦀'];
                ALPHA[(self.next() % ALPHA.len() as u64) as usize]
            })
            .collect()
    }
}

#[test]
fn marshal_roundtrip_properties() {
    lean();
    let mut r = Rng(0x1234_5678_9abc_def1);
    for _ in 0..200 {
        // Scalars at full range (casts keep exactly the type's bits).
        marshal_roundtrip(r.next() as i64);
        marshal_roundtrip(r.next() as u8);
        marshal_roundtrip(r.next() % 2 == 0);
        marshal_roundtrip((r.next() >> 12) as f64 * 1.5); // finite floats
        marshal_roundtrip(r.string());
        // Containers, including empty/None edges.
        let vec: Vec<i64> = (0..r.next() % 8).map(|_| r.next() as i64).collect();
        marshal_roundtrip(vec);
        marshal_roundtrip(if r.next() % 2 == 0 { None } else { Some(r.string()) });
        // Tuples and nesting: Option<Vec<(u32, String)>> crosses as
        // `Option (Array (Prod UInt32 String))`.
        marshal_roundtrip((r.next() as i64, (r.next() % 2 == 0, r.string())));
        let nested: Option<Vec<(u32, String)>> = if r.next() % 4 == 0 {
            None
        } else {
            Some((0..r.next() % 4).map(|_| (r.next() as u32, r.string())).collect())
        };
        marshal_roundtrip(nested);
    }
}

// --------------------------------------------------- typed reading (#[derive(FromLean)])
//
// The typed derive replaces the dynamically-typed `LeanValue` for the common case: a
// Rust enum/struct mirroring one specific Lean inductive. The tests build real
// `lean_object`s with the reflective builder (already pinned to Lean's layout by the
// custom_type integration test) and read them back *typed and checked*.

/// Mirrors `inductive Node | leaf (UInt64) | branch (Node) (Node) (UInt32)`.
#[derive(crate::FromLean, Debug, PartialEq)]
enum Node {
    Leaf { v: u64 },
    Branch { l: Box<Node>, r: Box<Node>, w: u32 },
}

const NODE_REPR: &str = r#"[{"name":"Node","ctors":[
    {"name":"leaf","fields":[{"uint":8}]},
    {"name":"branch","fields":[{"object":"Node"},{"object":"Node"},{"uint":4}]}]}]"#;

#[test]
fn typed_read_recursive_enum() {
    use crate::object::reflect::{LeanValue::*, Schema};
    use crate::object::typed::FromLeanInductive;
    lean();
    let schema = Schema::from_json(NODE_REPR).unwrap();
    // branch(leaf 10, branch(leaf 20, leaf 12, 5), 3), built as a real lean_object.
    let leaf = |v| Ctor { tag: 0, fields: vec![UInt(v)] };
    let tree = Ctor {
        tag: 1,
        fields: vec![
            leaf(10),
            Ctor { tag: 1, fields: vec![leaf(20), leaf(12), UInt(5)] },
            UInt(3),
        ],
    };
    let obj = schema.build("Node", &tree);
    let typed = Node::from_lean_checked(NODE_REPR, obj).unwrap();
    assert_eq!(
        typed,
        Node::Branch {
            l: Box::new(Node::Leaf { v: 10 }),
            r: Box::new(Node::Branch {
                l: Box::new(Node::Leaf { v: 20 }),
                r: Box::new(Node::Leaf { v: 12 }),
                w: 5,
            }),
            w: 3,
        }
    );
}

/// Mirrors a 3-constructor Lean *enum inductive* (unboxed `uint8`).
#[derive(crate::FromLean, Debug, PartialEq)]
enum Color {
    Red,
    Green,
    Blue,
}

/// Mirrors `structure Sprite where id:USize x:UInt32 scale:Float color:Color name:String`
/// — every field group at once: USize, scalar, Float, an unboxed enum field, an object.
#[derive(crate::FromLean, Debug, PartialEq)]
struct Sprite {
    id: usize,
    x: u32,
    scale: f64,
    color: Color,
    name: String,
}

const SPRITE_REPR: &str = r#"[{"name":"Sprite","ctors":[{"name":"mk","fields":[
    "usize",{"uint":4},"float",{"uint":1},{"object":"String"}]}]}]"#;

#[test]
fn typed_read_struct_with_enum_and_string_fields() {
    use crate::object::reflect::Schema;
    use crate::object::typed::FromLeanInductive;
    use crate::raw;
    lean();
    let schema = Schema::from_json(SPRITE_REPR).unwrap();
    // The reflective builder has no string leaf, so build the ctor by hand at the
    // descriptor's layout (object field first, then usize/scalars).
    let layout = schema.get("Sprite").unwrap().ctors[0].layout();
    let obj = unsafe {
        let o = raw::lrs_alloc_ctor(0, layout.num_objs, layout.scalar_bytes);
        raw::lrs_ctor_set(o, 0, crate::handle::box_string("hero"));
        raw::lrs_ctor_set_usize(o, layout.slots[0].loc(), 99);
        raw::lrs_ctor_set_uint32(o, layout.slots[1].loc(), 1024);
        raw::lrs_ctor_set_float(o, layout.slots[2].loc(), 1.5);
        raw::lrs_ctor_set_uint8(o, layout.slots[3].loc(), 2); // Color.blue
        o
    };
    // Silence the unused-variant lint: these mirror Lean tags 0/1.
    let _ = (Color::Red, Color::Green);
    let typed = Sprite::from_lean_checked(SPRITE_REPR, obj).unwrap();
    assert_eq!(
        typed,
        Sprite { id: 99, x: 1024, scale: 1.5, color: Color::Blue, name: "hero".to_string() }
    );
}

#[test]
fn typed_read_rejects_mismatched_descriptor() {
    use crate::object::reflect::Schema;
    use crate::object::typed::FromLeanInductive;
    lean();
    // The Lean side says `leaf` carries a 4-byte scalar; the Rust mirror expects 8.
    // The checked reader must refuse — this exact drift is a garbage read otherwise.
    let drifted = r#"[{"name":"Node","ctors":[
        {"name":"leaf","fields":[{"uint":4}]},
        {"name":"branch","fields":[{"object":"Node"},{"object":"Node"},{"uint":4}]}]}]"#;
    let schema = Schema::from_json(NODE_REPR).unwrap();
    let obj = schema.build(
        "Node",
        &crate::object::reflect::LeanValue::Ctor {
            tag: 0,
            fields: vec![crate::object::reflect::LeanValue::UInt(10)],
        },
    );
    let err = Node::from_lean_checked(drifted, obj).unwrap_err();
    assert!(err.contains("field layout mismatch"), "unexpected error: {err}");
    // A wrong ctor count is caught too (and named).
    let fewer = r#"[{"name":"Node","ctors":[{"name":"leaf","fields":[{"uint":8}]}]}]"#;
    let obj2 = schema.build(
        "Node",
        &crate::object::reflect::LeanValue::Ctor {
            tag: 0,
            fields: vec![crate::object::reflect::LeanValue::UInt(10)],
        },
    );
    let err2 = Node::from_lean_checked(fewer, obj2).unwrap_err();
    assert!(err2.contains("constructors"), "unexpected error: {err2}");
}

#[test]
#[should_panic(expected = "build expects a constructor value")]
fn reflective_build_rejects_non_ctor_value() {
    use crate::object::reflect::{LeanValue::*, Schema};
    lean();
    let schema =
        Schema::from_json(r#"[{"name":"F","ctors":[{"name":"mk","fields":["usize"]}]}]"#).unwrap();
    let _ = schema.build("F", &UInt(5)); // top-level value must be a constructor
}

#[test]
#[should_panic(expected = "value does not match field repr")]
fn reflective_build_rejects_malformed_value() {
    use crate::object::reflect::{LeanValue::*, Schema};
    lean();
    let schema =
        Schema::from_json(r#"[{"name":"F","ctors":[{"name":"mk","fields":["usize"]}]}]"#).unwrap();
    // The field is a USize, but we hand it a UInt — build must reject it.
    let _ = schema.build("F", &Ctor { tag: 0, fields: vec![UInt(5)] });
}

// ------------------------------------------------------------- Option (inductive)

#[test]
fn option_some_none_roundtrip() {
    use crate::object::LeanOption;
    lean();
    // some 7 -> ctor object; destructure back.
    let s = LeanOption::some(LeanNat::from_u64(7));
    assert_eq!(s.into_option().unwrap().to_u64(), 7);
    // none -> lean_box(0); destructures to None.
    let n: LeanOption<Nat> = LeanOption::none();
    assert!(n.into_option().is_none());
}

#[test]
fn option_from_rust_option() {
    use crate::object::LeanOption;
    lean();
    let some: LeanOption<Nat> = Some(LeanNat::from_u64(99)).into();
    assert_eq!(some.into_option().unwrap().to_u64(), 99);
    let none: LeanOption<Nat> = None.into();
    assert!(none.into_option().is_none());
    // and the reverse conversion (LeanOption -> Rust Option)
    let back: Option<LeanNat> = LeanOption::some(LeanNat::from_u64(3)).into();
    assert_eq!(back.unwrap().to_u64(), 3);
}

#[test]
fn unit_is_box_zero() {
    use crate::object::LeanUnit;
    lean();
    // Unit is lean_box(0): a scalar, so its handle drops as a no-op.
    let u = LeanUnit::new();
    assert!(unsafe { crate::raw::lrs_is_scalar(u.as_raw()) });
    let _: LeanUnit = ().into();
    let _ = LeanUnit::default();
}

// ------------------------------------------------------------------- parse / downcast

#[test]
fn downcast_parse_and_recover() {
    use crate::object::Str; // marker, re-exported at the `object` level
    lean();
    // A String, type-erased to Unknown, parses back to a typed LeanString.
    let erased = LeanString::new("hi").erase();
    let parsed = erased.downcast::<Str>();
    assert!(parsed.is_ok());
    assert_eq!(parsed.unwrap().as_str().unwrap(), "hi");

    // A Nat is not a String: downcast fails and hands the original handle back
    // (Err) instead of consuming it. The recovered handle is a live owned
    // Unknown — here, the scalar Nat 5 — and it's released automatically by Drop
    // when it goes out of scope (no manual `dec`/`drop` needed).
    let not_a_string = LeanNat::from_u64(5).erase();
    let recovered = not_a_string.downcast::<Str>().unwrap_err();
    assert!(unsafe { crate::raw::lrs_is_scalar(recovered.as_raw()) });
}

