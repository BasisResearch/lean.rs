//! Lean `String` — read and build.

use super::{lean_type, Checkable, LeanObject};
use crate::raw::{self, Obj};

/// Type-level marker for a Lean `String`.
pub enum Str {}

lean_type!(Str);
impl Checkable for Str {
    fn matches_heap(o: Obj) -> bool {
        unsafe { raw::lrs_is_string(o) }
    }
}

/// A Lean `String`, statically known.
pub type LeanString = LeanObject<Str>;

impl LeanString {
    /// Build a Lean `String` from a Rust string slice (NUL-safe, UTF-8).
    pub fn new(s: &str) -> Self {
        let ptr = unsafe { raw::lrs_mk_string_from_bytes(s.as_ptr() as *const _, s.len()) };
        unsafe { LeanObject::from_raw(ptr) }
    }

    /// Borrow the UTF-8 bytes (no trailing NUL). Infallible — the type tag proves
    /// this is a Lean `String`.
    pub fn bytes(&self) -> &[u8] {
        unsafe {
            let len = raw::lrs_string_size(self.as_raw()) - 1; // drop trailing NUL
            core::slice::from_raw_parts(raw::lrs_string_cstr(self.as_raw()) as *const u8, len)
        }
    }

    /// Borrow the contents as `&str` (Lean strings are UTF-8).
    pub fn as_str(&self) -> Result<&str, core::str::Utf8Error> {
        core::str::from_utf8(self.bytes())
    }

    /// Length in Unicode codepoints (not bytes).
    pub fn len(&self) -> usize {
        unsafe { raw::lrs_string_len(self.as_raw()) }
    }

    /// Whether the string is empty.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}
