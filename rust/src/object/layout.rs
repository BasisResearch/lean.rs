//! The constructor **layout algorithm**, per the Lean reference manual
//! (`Manual/Language/InductiveTypes.lean`, "inductive-types-ffi").
//!
//! A `lean_ctor_object`'s relevant fields are stored in three groups, in this
//! memory order, each group in *declaration order*:
//!
//! 1. **Non-scalar** fields (`lean_object *`) — indices `0..num_objs`, via
//!    `lean_ctor_get(o, i)`.
//! 2. **`USize`** fields — pointer-sized slots, via `lean_ctor_get_usize(o, n+i)`
//!    where `n = num_objs`.
//! 3. **Other scalar** fields, **sorted by decreasing size** (ties keep
//!    declaration order) — via `lean_ctor_get_uintN(o, off)`, where `off` is the
//!    byte offset starting at `(num_objs + num_usize) * sizeof(void*)`.
//!
//! Packing the size-3 group largest-first from that 8-aligned base keeps every
//! field naturally aligned. [`plan_layout`] reproduces this exactly; the
//! `layout_matches_manual_example` test pins it to the manual's worked `struct S`.
//!
//! (Trivial wrapper types — `Int64`, `Char`, `ISize`, … — count as their wrapped
//! type here; callers pass the already-resolved [`FieldKind`].)

/// Pointer / slot size on the 64-bit targets Lean assumes (`sizeof(void*)`).
const PTR: u32 = 8;

/// A constructor field, classified for layout (trivial wrappers already resolved).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldKind {
    /// A non-scalar `lean_object *` field (Nat, String, Array, another inductive…).
    Object,
    /// A `USize` field (pointer-sized, slot-addressed).
    USize,
    /// Another scalar field of the given byte width (1, 2, 4, or 8; `Float` is 8).
    Scalar(u32),
}

/// Where a field ends up in the constructor object.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    /// Object field at this index — `lean_ctor_get(o, i)` / `lean_ctor_set`.
    Object(u32),
    /// `USize` field at this slot index — `lean_ctor_get_usize(o, slot)`.
    USize(u32),
    /// Scalar field at this byte offset — `lean_ctor_get_uintN(o, off)`.
    Scalar(u32),
}

impl Slot {
    /// The accessor's second argument, whichever group this is: an object index, a
    /// USize slot index, or a scalar byte offset. (Which accessor to call is
    /// decided by the field's repr, which always matches this slot's kind.)
    pub fn loc(self) -> u32 {
        match self {
            Slot::Object(i) | Slot::USize(i) | Slot::Scalar(i) => i,
        }
    }
}

/// The computed placement of a constructor's fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    /// Number of object fields — the `num_objs` argument to `alloc_ctor`.
    pub num_objs: u32,
    /// Total bytes of scalar storage (USize slots + other scalars) — the
    /// `scalar_sz` argument to `alloc_ctor`.
    pub scalar_bytes: u32,
    /// Placement of each input field, in the original declaration order.
    pub slots: Vec<Slot>,
}

/// Compute the layout of a constructor from its fields, matching the manual's
/// three-group ordering rule.
pub fn plan_layout(fields: &[FieldKind]) -> Layout {
    let num_objs = fields.iter().filter(|f| matches!(f, FieldKind::Object)).count() as u32;
    let num_usize = fields.iter().filter(|f| matches!(f, FieldKind::USize)).count() as u32;

    // Group 3: other scalars, with original positions, packed largest-first.
    // `sort_by` is stable, so equal-size fields keep their declaration order.
    let mut scalars: Vec<(usize, u32)> = fields
        .iter()
        .enumerate()
        .filter_map(|(i, f)| match f {
            FieldKind::Scalar(sz) => Some((i, *sz)),
            _ => None,
        })
        .collect();
    scalars.sort_by(|a, b| b.1.cmp(&a.1));

    // Byte offsets start after the object pointers AND the USize slots.
    let base = (num_objs + num_usize) * PTR;
    let mut off = base;
    let mut scalar_off = vec![0u32; fields.len()];
    for (orig_i, sz) in &scalars {
        scalar_off[*orig_i] = off;
        off += sz;
    }

    let mut obj_idx = 0u32;
    let mut usize_idx = 0u32;
    let slots = fields
        .iter()
        .enumerate()
        .map(|(i, f)| match f {
            FieldKind::Object => {
                let s = Slot::Object(obj_idx);
                obj_idx += 1;
                s
            }
            FieldKind::USize => {
                let s = Slot::USize(num_objs + usize_idx); // slot index n+i
                usize_idx += 1;
                s
            }
            FieldKind::Scalar(_) => Slot::Scalar(scalar_off[i]),
        })
        .collect();

    Layout {
        num_objs,
        // USize slots occupy `num_usize` pointer-sized words; then the byte-offset
        // scalars occupy `off - base` bytes.
        scalar_bytes: num_usize * PTR + (off - base),
        slots,
    }
}

#[cfg(test)]
mod tests {
    use super::{plan_layout, FieldKind::*, Slot};

    /// Byte-exact reproduction of the reference manual's worked `struct S`
    /// (`Manual/Language/InductiveTypes.lean`, the "inductive-types-ffi" example),
    /// with `sizeof(void*) == 8`. Fields, in declaration order:
    ///   ptr Array, usize, u64, {u64//_}, Float(8), Bool(1), u16, u8, u64, usize,
    ///   Char(4), u32, u16
    #[test]
    fn layout_matches_manual_example() {
        let l = plan_layout(&[
            Object,     // 0  S.ptr_1
            USize,      // 1  S.usize_1
            Scalar(8),  // 2  S.sc64_1
            Scalar(8),  // 3  S.sc64_2  (trivial wrapper over UInt64)
            Scalar(8),  // 4  S.sc64_3  (Float)
            Scalar(1),  // 5  S.sc8_1   (Bool)
            Scalar(2),  // 6  S.sc16_1
            Scalar(1),  // 7  S.sc8_2
            Scalar(8),  // 8  S.sc64_4
            USize,      // 9  S.usize_2
            Scalar(4),  // 10 S.sc32_1  (Char)
            Scalar(4),  // 11 S.sc32_2
            Scalar(2),  // 12 S.sc16_2
        ]);

        assert_eq!(l.num_objs, 1);
        // object + 2 usize → byte base = sizeof(void*)*3 = 24
        assert_eq!(l.slots[0], Slot::Object(0));
        assert_eq!(l.slots[1], Slot::USize(1)); // n + 0
        assert_eq!(l.slots[9], Slot::USize(2)); // n + 1
        // 8-byte group, declaration order: sc64_1, sc64_2, sc64_3, sc64_4
        assert_eq!(l.slots[2], Slot::Scalar(24));
        assert_eq!(l.slots[3], Slot::Scalar(32));
        assert_eq!(l.slots[4], Slot::Scalar(40));
        assert_eq!(l.slots[8], Slot::Scalar(48));
        // 4-byte group: sc32_1 (Char), sc32_2
        assert_eq!(l.slots[10], Slot::Scalar(56));
        assert_eq!(l.slots[11], Slot::Scalar(60));
        // 2-byte group: sc16_1, sc16_2
        assert_eq!(l.slots[6], Slot::Scalar(64));
        assert_eq!(l.slots[12], Slot::Scalar(66));
        // 1-byte group: sc8_1, sc8_2
        assert_eq!(l.slots[5], Slot::Scalar(68));
        assert_eq!(l.slots[7], Slot::Scalar(69));
        // scalar storage = 2 usize words (16) + 46 bytes of other scalars
        assert_eq!(l.scalar_bytes, 16 + 46);
    }
}
