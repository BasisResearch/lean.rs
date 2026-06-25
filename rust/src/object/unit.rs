//! Lean `Unit`/`PUnit` and other *irrelevant* values (`Sort u`, `Prop`, …) that
//! are not statically erased: at the FFI boundary they are a `lean_object*` with
//! the runtime value `lean_box(0)`.

use super::{lean_type, LeanObject};
use crate::raw;

/// Type-level marker for a Lean `Unit`-like (irrelevant) value.
pub enum Unit {}

lean_type!(Unit);

/// A Lean `Unit`, the `lean_box(0)` value.
pub type LeanUnit = LeanObject<Unit>;

impl LeanUnit {
    /// The unit value, `lean_box(0)`.
    pub fn new() -> Self {
        unsafe { LeanObject::from_raw(raw::lrs_box(0)) }
    }
}

impl Default for LeanUnit {
    fn default() -> Self {
        Self::new()
    }
}

impl From<()> for LeanUnit {
    fn from(_: ()) -> Self {
        LeanUnit::new()
    }
}
