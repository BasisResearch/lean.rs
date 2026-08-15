//! Raw FFI surface for the Lean runtime, as re-exported by `native/leanrs.c`.
//!
//! Every Lean heap value is a `lean_object`. At the ABI level all the lean.h
//! aliases (`lean_obj_res`, `b_lean_obj_arg`, `b_lean_obj_res`, …) are just
//! `lean_object *`, so on the Rust side they are all [`Obj`]. The `b_` (borrowed)
//! vs owned distinction is a refcounting *discipline*, not an ABI difference:
//!
//!   * An **owned** `Obj` (argument or result) carries a reference count you must
//!     account for — consume it, return it, or [`lrs_dec`] it exactly once.
//!   * A **borrowed** `Obj` you may read but must not `dec`; the caller still owns it.
//!
//! Declarations here are deliberately thin — one `extern "C"` line per shim symbol,
//! same name as in `leanrs.c` (so `scripts/coverage.sh` counts it). Build the
//! safe, ergonomic wrappers on top, in `lib.rs`.
#![allow(dead_code)] // this is an exposed surface; not every symbol is bound yet

use core::ffi::{c_char, c_uint, c_void};

/// Opaque Lean external-object class descriptor (`lean_external_class`): a pair of
/// finalizer + foreach function pointers, created by [`lean_register_external_class`].
#[repr(C)]
pub struct LeanExternalClass {
    _data: (),
    _marker: core::marker::PhantomData<(*mut u8, core::marker::PhantomPinned)>,
}

/// Finalizer for an external object's data pointer (called when its refcount hits 0).
pub type ExternalFinalize = extern "C" fn(*mut c_void);
/// GC traversal of `lean_object`s reachable from the data (no-op for pure-Rust data).
pub type ExternalForeach = extern "C" fn(*mut c_void, Obj);

/// The opaque Lean heap object — the thing a `lean_object *` points at. Raw:
/// inc/dec are explicit at this layer and owned-vs-borrowed is just discipline.
/// The safe, refcount-owning wrapper is [`crate::object::LeanObject`].
///
/// This is the Nomicon's opaque-FFI form. The private zero-sized `_data` makes
/// the type impossible to construct outside this module; the `PhantomData<(*mut
/// u8, PhantomPinned)>` marker makes it `!Send`, `!Sync`, and `!Unpin` — the
/// right semantics for a foreign object Rust must not move, share across threads,
/// or assume anything about.
#[repr(C)]
pub struct RawLeanObject {
    _data: (),
    _marker: core::marker::PhantomData<(*mut u8, core::marker::PhantomPinned)>,
}

/// Raw pointer to a Lean object — the wire type crossing FFI (owned *or*
/// borrowed; the ABI does not distinguish). Just a convenience alias for the
/// extern declarations below.
pub type Obj = *mut RawLeanObject;

unsafe extern "C" {
    // --- refcounting: every owned Obj must be released exactly once --------------
    pub fn lrs_inc(o: Obj);
    pub fn lrs_dec(o: Obj);

    // --- scalars / boxing -------------------------------------------------------
    /// Is `o` a tagged immediate (a small scalar) rather than a heap pointer?
    pub fn lrs_is_scalar(o: Obj) -> bool;
    pub fn lrs_box(n: usize) -> Obj;
    pub fn lrs_unbox(o: Obj) -> usize;
    pub fn lrs_box_uint32(v: u32) -> Obj;
    pub fn lrs_unbox_uint32(o: Obj) -> u32;
    pub fn lrs_box_uint64(v: u64) -> Obj;
    pub fn lrs_unbox_uint64(o: Obj) -> u64;
    pub fn lrs_box_float(v: f64) -> Obj;
    pub fn lrs_unbox_float(o: Obj) -> f64;

    // --- inspection -------------------------------------------------------------
    pub fn lrs_obj_tag(o: Obj) -> c_uint;
    pub fn lrs_is_ctor(o: Obj) -> bool;
    pub fn lrs_is_string(o: Obj) -> bool;
    pub fn lrs_is_array(o: Obj) -> bool;

    // --- arrays -----------------------------------------------------------------
    /// Number of elements. Borrowed arg.
    pub fn lrs_array_size(a: Obj) -> usize;
    /// Element `i` (no bounds check). Returns an *owned* ref (already inc'd). Borrowed array.
    pub fn lrs_array_uget(a: Obj, i: usize) -> Obj;
    /// A fresh empty array (owned).
    pub fn lrs_mk_empty_array() -> Obj;
    /// Append `v` to `a`; consumes both (owned args), returns the owned result.
    pub fn lrs_array_push(a: Obj, v: Obj) -> Obj;

    // --- strings (read) ---------------------------------------------------------
    /// Pointer to the UTF-8 bytes (NUL-terminated). Borrowed; valid while `o` lives.
    pub fn lrs_string_cstr(o: Obj) -> *const c_char;
    /// Byte length *including* the trailing NUL (so the data is `size - 1` bytes).
    pub fn lrs_string_size(o: Obj) -> usize;
    /// Length in Unicode codepoints.
    pub fn lrs_string_len(o: Obj) -> usize;

    // --- strings (build) --------------------------------------------------------
    /// Build a Lean `String` from `sz` UTF-8 bytes (NUL-safe). Returns an owned obj.
    pub fn lrs_mk_string_from_bytes(s: *const c_char, sz: usize) -> Obj;

    // --- Nat --------------------------------------------------------------------
    /// `u64 -> Nat` (owned result). Small values stay tagged scalars.
    pub fn lrs_uint64_to_nat(a: u64) -> Obj;
    /// `Nat -> u64`, *truncating* if the Nat exceeds `u64` (no check). Borrowed arg.
    pub fn lrs_uint64_of_nat(a: Obj) -> u64;
    /// Does this `Nat` fit in a `u64`? (1 = yes.) Borrowed arg.
    pub fn lrs_nat_fits_u64(a: Obj) -> u8;
    /// `Nat` arithmetic. Borrowed args, owned result. (`sub` truncates at 0.)
    pub fn lrs_nat_add(a: Obj, b: Obj) -> Obj;
    pub fn lrs_nat_sub(a: Obj, b: Obj) -> Obj;
    pub fn lrs_nat_mul(a: Obj, b: Obj) -> Obj;
    /// `Nat` division / modulus (Lean semantics: `x / 0 = 0`, `x % 0 = x`).
    pub fn lrs_nat_div(a: Obj, b: Obj) -> Obj;
    pub fn lrs_nat_mod(a: Obj, b: Obj) -> Obj;
    /// `Nat` decidable equality / less-than (1 = true). Borrowed args.
    pub fn lrs_nat_dec_eq(a: Obj, b: Obj) -> u8;
    pub fn lrs_nat_dec_lt(a: Obj, b: Obj) -> u8;

    // --- Int --------------------------------------------------------------------
    /// `i64 -> Int` (owned result).
    pub fn lrs_int64_to_int(n: i64) -> Obj;
    /// `Int -> i64`, *truncating* if it does not fit (no check). Borrowed arg.
    pub fn lrs_int64_of_int(a: Obj) -> i64;
    /// Does this `Int` fit in an `i64`? (1 = yes.) Borrowed arg.
    pub fn lrs_int_fits_i64(a: Obj) -> u8;
    /// `Int` arithmetic. Borrowed args, owned result.
    pub fn lrs_int_neg(a: Obj) -> Obj;
    pub fn lrs_int_add(a: Obj, b: Obj) -> Obj;
    pub fn lrs_int_sub(a: Obj, b: Obj) -> Obj;
    pub fn lrs_int_mul(a: Obj, b: Obj) -> Obj;
    /// `Int` decidable equality / less-than (1 = true). Borrowed args.
    pub fn lrs_int_dec_eq(a: Obj, b: Obj) -> u8;
    pub fn lrs_int_dec_lt(a: Obj, b: Obj) -> u8;

    // --- constructors -----------------------------------------------------------
    /// Allocate a ctor object: `tag`, `num_objs` object fields, `scalar_sz` bytes of
    /// scalar fields. rc=1, fields UNINITIALISED — set all of them before use.
    pub fn lrs_alloc_ctor(tag: c_uint, num_objs: c_uint, scalar_sz: c_uint) -> Obj;
    /// Object field `i` (0..num_objs). `get` is *borrowed*; `set` *takes ownership* of `v`.
    pub fn lrs_ctor_get(o: Obj, i: c_uint) -> Obj;
    pub fn lrs_ctor_set(o: Obj, i: c_uint, v: Obj);
    /// Scalar fields, addressed by *byte offset* from the field-area start (i.e.
    /// `(num_objs+num_usize)*8 + packed_offset`). No refcounting (plain bytes).
    pub fn lrs_ctor_get_uint8(o: Obj, offset: c_uint) -> u8;
    pub fn lrs_ctor_set_uint8(o: Obj, offset: c_uint, v: u8);
    pub fn lrs_ctor_get_uint16(o: Obj, offset: c_uint) -> u16;
    pub fn lrs_ctor_set_uint16(o: Obj, offset: c_uint, v: u16);
    pub fn lrs_ctor_get_uint32(o: Obj, offset: c_uint) -> u32;
    pub fn lrs_ctor_set_uint32(o: Obj, offset: c_uint, v: u32);
    pub fn lrs_ctor_get_uint64(o: Obj, offset: c_uint) -> u64;
    pub fn lrs_ctor_set_uint64(o: Obj, offset: c_uint, v: u64);
    /// `USize` fields, addressed by *slot index* `num_objs + i` (not a byte offset).
    pub fn lrs_ctor_get_usize(o: Obj, slot: c_uint) -> usize;
    pub fn lrs_ctor_set_usize(o: Obj, slot: c_uint, v: usize);
    /// `Float` fields (8 bytes), addressed by byte offset like the other scalars.
    pub fn lrs_ctor_get_float(o: Obj, offset: c_uint) -> f64;
    pub fn lrs_ctor_set_float(o: Obj, offset: c_uint, v: f64);

    // --- closure application ----------------------------------------------------
    /// Apply a closure to one argument (consumes both, owned result). Partial
    /// application when the closure's arity exceeds 1; used to invoke a constant
    /// fetched from the IR interpreter one argument at a time, then run the
    /// resulting `IO` action by applying the world token.
    pub fn lrs_apply_1(f: Obj, a1: Obj) -> Obj;

    // --- IO ---------------------------------------------------------------------
    pub fn lrs_io_mk_world() -> Obj;
    pub fn lrs_io_result_mk_ok(a: Obj) -> Obj;
    /// Wrap an `IO.Error` as the `error` case of an `IO α` result. Consumes `e`.
    pub fn lrs_io_result_mk_error(e: Obj) -> Obj;
    /// `IO.Error.userError` of a message `String`. Consumes `str`.
    pub fn lrs_mk_io_user_error(str: Obj) -> Obj;
    /// Is an `IO α` result `ok`? Borrowed arg.
    pub fn lrs_io_result_is_ok(r: Obj) -> bool;
    /// Take the value out of an `ok` IO result (owned, inc'd). Borrowed arg.
    pub fn lrs_io_result_get_value(r: Obj) -> Obj;

    // --- version pinning ---------------------------------------------------------
    /// The Lean version the C shim was *compiled* against (`LEAN_VERSION_STRING`), i.e.
    /// the runtime actually linked. Compared at startup against the version the Rust
    /// side was built for, so an ABI-mismatched toolchain bump errors instead of
    /// corrupting memory.
    pub fn lrs_lean_version() -> *const c_char;

    // --- embedding: runtime init (host/test fixtures, not used under `lake exe`) -
    /// Initialise the Lean runtime once, globally (also inits the calling thread).
    pub fn lrs_init_runtime();
    /// Initialise the current thread's heap (for threads other than the init one).
    pub fn lrs_init_thread();
    /// Tear down the current thread's heap.
    pub fn lrs_finalize_thread();

    // --- external objects: wrap a foreign (Rust) pointer as a lean_object ---------
    /// Register an external-object class (`lean_register_external_class`); `LEAN_EXPORT`
    /// in the runtime, callable directly. The class pointer is process-stable.
    pub fn lean_register_external_class(
        finalize: ExternalFinalize,
        foreach: ExternalForeach,
    ) -> *mut LeanExternalClass;
    /// Box a foreign `data` pointer as a lean external object of class `cls`.
    pub fn lrs_alloc_external(cls: *mut LeanExternalClass, data: *mut c_void) -> Obj;
    /// Borrow the foreign pointer inside an external object.
    pub fn lrs_get_external_data(o: Obj) -> *mut c_void;
}
