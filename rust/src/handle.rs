//! Exposing live Rust values to Lean as **opaque handles** (Lean external objects).
//!
//! A Rust value is boxed and wrapped in a `lean_object` of a per-type external class.
//! Lean holds it opaquely; generated `@[extern]` accessors call back in to read fields
//! without copying. The Rust value's lifetime is tied to the Lean object: when Lean's
//! refcount reaches 0, the class finalizer drops the `Box`.
//!
//! This is the Rust half of the static binding path — paired with a generated `.olean`
//! that declares the opaque type + accessor signatures (see `bindgen`). The hand-written
//! `Point` below is the worked example the `#[derive(LeanType)]` macro will emit.

use core::ffi::c_void;
use std::sync::OnceLock;

use crate::raw::{self, LeanExternalClass, Obj};

/// Finalizer: reclaim the `Box<T>` that [`LeanHandle::into_lean`] leaked.
extern "C" fn finalize_drop<T>(data: *mut c_void) {
    // SAFETY: `data` is exactly the pointer `Box::into_raw(Box::<T>::new(..))` produced.
    unsafe { drop(Box::from_raw(data as *mut T)) };
}

/// GC traversal: a pure-Rust value owns no `lean_object`s, so there is nothing to visit.
extern "C" fn foreach_noop(_data: *mut c_void, _child: Obj) {}

/// A Rust type that can be held by Lean as an opaque external object.
///
/// Implementors supply only `class_slot` (per-type one-time storage for the registered
/// class); the macro generates it as a private `static OnceLock`.
pub trait LeanHandle: Sized + 'static {
    /// Per-type storage for the lazily-registered external class pointer (as `usize`,
    /// since a raw pointer isn't `Sync`). Must return the *same* slot every call.
    fn class_slot() -> &'static OnceLock<usize>;

    /// The process-stable external-object class for `Self`, registered once on first use
    /// (the Lean runtime is always up by the time an accessor/constructor runs).
    fn class() -> *mut LeanExternalClass {
        let slot = Self::class_slot();
        let p = slot.get_or_init(|| unsafe {
            raw::lean_register_external_class(finalize_drop::<Self>, foreach_noop) as usize
        });
        *p as *mut LeanExternalClass
    }

    /// Move `self` into a fresh **owned** Lean external object (handed to Lean).
    fn into_lean(self) -> Obj {
        let ptr = Box::into_raw(Box::new(self)) as *mut c_void;
        unsafe { raw::lrs_alloc_external(Self::class(), ptr) }
    }

    /// Borrow the Rust value inside a Lean external object.
    ///
    /// # Safety
    /// `o` must be a live external object created for `Self` (the generated `@[extern]`
    /// signature guarantees this at the boundary: the argument's Lean type is `Self`).
    unsafe fn from_lean<'a>(o: Obj) -> &'a Self {
        &*(raw::lrs_get_external_data(o) as *const Self)
    }
}

// ---------------------------------------------------------------------------------
// Module-initializer support (used by macro-generated `initialize_<Module>` symbols).
// ---------------------------------------------------------------------------------

unsafe extern "C" {
    /// The `Init` module initializer (every generated binding imports `Init`).
    fn initialize_Init(builtin: u8, world: Obj) -> Obj;
}

/// The body of a generated `initialize_<Module>`. A pure-`.olean` binding ships no
/// compiled object, so the Rust staticlib provides the symbol Lean's compiled importer
/// links against. The module is only `@[extern]`/opaque decls (no Lean closures to
/// register), so chaining its import (`Init`) and returning `ok` is sufficient.
/// `initialized` makes it idempotent (a module may be initialized via several paths).
pub fn run_module_init(builtin: u8, initialized: &std::sync::atomic::AtomicBool) -> Obj {
    use std::sync::atomic::Ordering;
    unsafe {
        if initialized.swap(true, Ordering::SeqCst) {
            return raw::lrs_io_result_mk_ok(raw::lrs_box(0));
        }
        // Fail at startup, not mid-marshal: the linked runtime must be the Lean version
        // this crate's ABI assumptions were built against.
        if let Err(e) = lean_version_check() {
            return raw::lrs_io_result_mk_error(raw::lrs_mk_io_user_error(box_string(&e)));
        }
        let res = initialize_Init(builtin, raw::lrs_io_mk_world());
        if !raw::lrs_io_result_is_ok(res) {
            return res; // propagate Init's initialization error
        }
        raw::lrs_dec(res);
        raw::lrs_io_result_mk_ok(raw::lrs_box(0))
    }
}

/// Compare the Lean version this crate was **built** for against the version the linked
/// runtime (via the C shim) was **compiled** with. A mismatch means the two halves were
/// produced by different toolchains — an ABI hazard that should error at startup, not
/// corrupt memory mid-marshal. Checked by every generated module initializer; embedders
/// can call it directly after bringing the runtime up.
pub fn lean_version_check() -> Result<(), String> {
    let built_for = env!("LEAN_RS_BUILD_LEAN_VERSION");
    let linked = unsafe { core::ffi::CStr::from_ptr(raw::lrs_lean_version()) }
        .to_string_lossy()
        .into_owned();
    if built_for == linked {
        Ok(())
    } else {
        Err(format!(
            "lean_rs was built for Lean {built_for}, but the linked Lean runtime is \
             {linked}; rebuild the Rust bindings against the active toolchain"
        ))
    }
}

/// `IO`-result helpers for macro-generated `#[lean_export] #[lean_io]` methods: wrap a
/// value as `EStateM.Result.ok` (what an `@[extern] : IO α` symbol returns).
pub fn io_ok_unit() -> Obj {
    unsafe { raw::lrs_io_result_mk_ok(raw::lrs_box(0)) }
}
/// `ok` of an already-built object (e.g. a handle): `IO <HandleType>`.
pub fn io_ok_obj(o: Obj) -> Obj {
    unsafe { raw::lrs_io_result_mk_ok(o) }
}
/// `ok` of a boxed 64-bit scalar: `IO Int64`/`IO UInt64` (the value is `lean_box_uint64`'d).
pub fn io_ok_u64(v: u64) -> Obj {
    unsafe { raw::lrs_io_result_mk_ok(raw::lrs_box_uint64(v)) }
}

// ---------------------------------------------------------------------------------
// Error results (the M2 story): `Err` and caught panics surface as catchable Lean
// errors — `IO.Error.userError` under `#[lean_io]`, `Except.error` for pure methods —
// instead of aborting the process.
// ---------------------------------------------------------------------------------

/// `IO.Error.userError msg` wrapped as the `error` case of an `IO α` result — what an
/// `@[extern] : IO α` symbol returns on failure (`Err` of a `Result` / a caught panic).
pub fn io_err_string(msg: &str) -> Obj {
    unsafe { raw::lrs_io_result_mk_error(raw::lrs_mk_io_user_error(box_string(msg))) }
}

/// `Except.ok payload` (constructor tag 1, one object field). Consumes `payload`.
pub fn except_ok(payload: Obj) -> Obj {
    unsafe {
        let o = raw::lrs_alloc_ctor(1, 1, 0);
        raw::lrs_ctor_set(o, 0, payload);
        o
    }
}

/// `Except.error msg` for an `Except String α` return (constructor tag 0).
pub fn except_err_string(msg: &str) -> Obj {
    unsafe {
        let o = raw::lrs_alloc_ctor(0, 1, 0);
        raw::lrs_ctor_set(o, 0, box_string(msg));
        o
    }
}

/// The boxed `Unit.unit` (also `PUnit`/trivial ctor payloads).
pub fn box_unit() -> Obj {
    unsafe { raw::lrs_box(0) }
}

/// The message a panic payload carries (`panic!("…")` yields `&str` or `String`).
pub fn panic_message(p: Box<dyn std::any::Any + Send>) -> String {
    match p.downcast::<String>() {
        Ok(s) => *s,
        Err(p) => match p.downcast::<&'static str>() {
            Ok(s) => (*s).to_string(),
            Err(_) => "Rust panic with a non-string payload".to_string(),
        },
    }
}

/// A caught panic in a **pure, non-`Result`** extern has no error channel to surface
/// through, and unwinding into Lean's frames is UB — abort cleanly, message first.
pub fn abort_on_panic(p: Box<dyn std::any::Any + Send>, symbol: &str) -> ! {
    eprintln!("fatal: Rust panic in `{symbol}` (a pure `@[extern]` binding): {}", panic_message(p));
    eprintln!("note: return `Result<T, E>` from methods that can panic, so the error becomes catchable in Lean");
    std::process::abort()
}

// ---------------------------------------------------------------------------------
// Box/unbox conversions for the interpreter's fully-boxed calling convention. The
// macro-generated `l_*___boxed` wrappers use these: `take_*` unboxes an *owned* boxed
// argument and releases it; `box_*` boxes a return value. Scalars cross unboxed at the
// compiled ABI but boxed at the interpreter ABI — these bridge the two.
// ---------------------------------------------------------------------------------

/// Generate a `take`/`box` pair for an integer-like type. `take` unboxes + `dec`s the
/// owned argument (a no-op `dec` for tagged scalars); `box` boxes the value.
macro_rules! int_conv {
    ($take:ident, $box:ident, $rt:ty, $unbox:ident, $boxf:ident, $bt:ty) => {
        #[doc = concat!("Unbox + consume an owned boxed `", stringify!($rt), "` argument.")]
        pub fn $take(o: Obj) -> $rt {
            let v = unsafe { raw::$unbox(o) } as $rt;
            unsafe { raw::lrs_dec(o) };
            v
        }
        #[doc = concat!("Box a `", stringify!($rt), "` return value.")]
        pub fn $box(v: $rt) -> Obj {
            unsafe { raw::$boxf(v as $bt) }
        }
    };
}

int_conv!(take_int64, box_int64, i64, lrs_unbox_uint64, lrs_box_uint64, u64);
int_conv!(take_uint64, box_uint64, u64, lrs_unbox_uint64, lrs_box_uint64, u64);
int_conv!(take_int32, box_int32, i32, lrs_unbox_uint32, lrs_box_uint32, u32);
int_conv!(take_uint32, box_uint32, u32, lrs_unbox_uint32, lrs_box_uint32, u32);
int_conv!(take_int16, box_int16, i16, lrs_unbox, lrs_box, usize);
int_conv!(take_uint16, box_uint16, u16, lrs_unbox, lrs_box, usize);
int_conv!(take_int8, box_int8, i8, lrs_unbox, lrs_box, usize);
int_conv!(take_uint8, box_uint8, u8, lrs_unbox, lrs_box, usize);

/// Unbox + consume an owned boxed `Float`.
pub fn take_float(o: Obj) -> f64 {
    let v = unsafe { raw::lrs_unbox_float(o) };
    unsafe { raw::lrs_dec(o) };
    v
}
/// Box a `Float` return value.
pub fn box_float(v: f64) -> Obj {
    unsafe { raw::lrs_box_float(v) }
}

/// Unbox + consume an owned boxed `Bool` (a tagged `0`/`1`).
pub fn take_bool(o: Obj) -> bool {
    let v = unsafe { raw::lrs_unbox(o) } != 0;
    unsafe { raw::lrs_dec(o) };
    v
}
/// Box a `Bool` return value.
pub fn box_bool(v: bool) -> Obj {
    unsafe { raw::lrs_box(v as usize) }
}

/// Read + consume an owned Lean `String` argument into an owned Rust `String`.
pub fn take_string(o: Obj) -> String {
    let s = unsafe { read_string(o) };
    unsafe { raw::lrs_dec(o) };
    s
}
/// Build a Lean `String` return value from a Rust string.
pub fn box_string(s: &str) -> Obj {
    unsafe { raw::lrs_mk_string_from_bytes(s.as_ptr() as *const core::ffi::c_char, s.len()) }
}

/// Read a Lean `String` object into a Rust `String` **without consuming it** (borrows
/// `o` — for reading a string out of a constructor field the parent still owns).
pub fn peek_string(o: Obj) -> String {
    unsafe { read_string(o) }
}

/// Read a Lean `String` object's UTF-8 bytes into a Rust `String` (borrows `o`).
unsafe fn read_string(o: Obj) -> String {
    let len = raw::lrs_string_size(o) - 1; // size counts the trailing NUL
    let bytes = core::slice::from_raw_parts(raw::lrs_string_cstr(o) as *const u8, len);
    String::from_utf8_lossy(bytes).into_owned()
}

// ---------------------------------------------------------------------------------
// Worked example: `Point { x, y }` — `#[derive(LeanType)]` generates the `LeanHandle`
// impl, the `lean_rs_point_{mk,x,y}` accessors, `initialize_Point`, and `lean_schema()`
// (exactly the boilerplate this module previously spelled out by hand).
// ---------------------------------------------------------------------------------

/// A plain Rust value, exposed to Lean as an opaque handle by the derive.
#[derive(crate::LeanType)]
pub struct Point {
    pub x: i64,
    pub y: i64,
}

/// A second handle type with mixed field types (`UInt32` + `Bool`) — shows the derive is
/// not `Point`-specific and maps each Rust field type to its Lean counterpart.
#[derive(crate::LeanType)]
pub struct Rect {
    pub w: u32,
    pub h: u32,
    pub filled: bool,
}

// ---------------------------------------------------------------------------------
// Complex heap objects + methods (the `#[lean_export]` story).
// ---------------------------------------------------------------------------------

/// A heap-backed (`Vec`) handle with **functional** methods: each returns a *fresh*
/// handle, so the type stays pure for Lean. The derive registers the opaque type (its
/// `Vec<i64>` field has no Lean accessor); `#[lean_export]` exposes the methods.
#[derive(crate::LeanType)]
pub struct Stack {
    items: Vec<i64>,
}

#[crate::lean_export]
impl Stack {
    /// `Stack.empty : Stack`
    pub fn empty() -> Stack {
        Stack { items: Vec::new() }
    }
    /// `Stack.push (self : @& Stack) (v : Int64) : Stack` — returns a new stack.
    pub fn push(&self, v: i64) -> Stack {
        let mut items = self.items.clone();
        items.push(v);
        Stack { items }
    }
    /// `Stack.len (self : @& Stack) : Int64`
    pub fn len(&self) -> i64 {
        self.items.len() as i64
    }
    /// `Stack.sum (self : @& Stack) : Int64`
    pub fn sum(&self) -> i64 {
        self.items.iter().sum()
    }
    /// `Stack.peek (self : @& Stack) : Except String Int64` — top element, or
    /// `Except.error` when empty (a pure `Result` return maps to `Except String`).
    pub fn peek(&self) -> Result<i64, String> {
        self.items.last().copied().ok_or_else(|| "peek: empty stack".to_string())
    }
    /// `Stack.of_array (xs : Array Int64) : Stack` — a `Vec` parameter crosses as `Array`.
    pub fn of_array(items: Vec<i64>) -> Stack {
        Stack { items }
    }
    /// `Stack.to_array (self : @& Stack) : Array Int64` — and back.
    pub fn to_array(&self) -> Vec<i64> {
        self.items.clone()
    }
    /// `Stack.top (self : @& Stack) : Option Int64` — `Option` maps to Lean's `Option`.
    pub fn top(&self) -> Option<i64> {
        self.items.last().copied()
    }
    /// `Stack.len_sum (self : @& Stack) : Prod Int64 Int64` — a tuple return is a `Prod`.
    pub fn len_sum(&self) -> (i64, i64) {
        (self.items.len() as i64, self.items.iter().sum())
    }
    /// `Stack.describe (self : @& Stack) (name : @& String) : String` — a `&str`
    /// parameter borrows the Lean string's bytes in place (no copy).
    pub fn describe(&self, name: &str) -> String {
        format!("{name}: {:?}", self.items)
    }
    /// `Stack.to_string (self : @& Stack) : String` — the conventional export of the
    /// `Display` impl below; the generated `.olean` turns it into a `ToString Stack`
    /// instance (the `__repr__` analogue), so `toString s` works in Lean.
    pub fn to_string(&self) -> String {
        format!("{self}") // via `Display` (the inherent name does not shadow `format!`)
    }
}

impl std::fmt::Display for Stack {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Stack{:?}", self.items)
    }
}

/// A `RefCell`-backed handle with **effectful** (`IO`) methods: real interior mutation of
/// a live Rust value, driven from Lean. Demonstrates a pointer/cell to mutable state.
#[derive(crate::LeanType)]
pub struct Counter {
    count: std::cell::RefCell<i64>,
}

#[crate::lean_export]
impl Counter {
    /// `Counter.new (start : Int64) : Counter`
    pub fn new(start: i64) -> Counter {
        Counter { count: std::cell::RefCell::new(start) }
    }
    /// `Counter.incr (self : @& Counter) : IO Unit` — mutate in place.
    #[lean_io]
    pub fn incr(&self) {
        *self.count.borrow_mut() += 1;
    }
    /// `Counter.add (self : @& Counter) (n : Int64) : IO Unit`
    #[lean_io]
    pub fn add(&self, n: i64) {
        *self.count.borrow_mut() += n;
    }
    /// `Counter.get (self : @& Counter) : IO Int64` — read the live (mutable) value.
    #[lean_io]
    pub fn get(&self) -> i64 {
        *self.count.borrow()
    }
    /// `Counter.withdraw (self : @& Counter) (n : Int64) : IO Int64` — an `IO` method
    /// whose `Err` surfaces as a catchable `IO.Error.userError`.
    #[lean_io]
    pub fn withdraw(&self, n: i64) -> Result<i64, String> {
        let mut c = self.count.borrow_mut();
        if *c < n {
            return Err(format!("insufficient count: have {}, need {n}", *c));
        }
        *c -= n;
        Ok(*c)
    }
    /// `Counter.assert_positive (self : @& Counter) : IO Unit` — *panics* when the count
    /// is ≤ 0; the panic is caught at the boundary and surfaces as a catchable `IO.Error`.
    #[lean_io]
    pub fn assert_positive(&self) {
        let c = *self.count.borrow();
        if c <= 0 {
            panic!("count must be positive, got {c}");
        }
    }
}

/// An **enum** handle — `#[derive(LeanType)]` works for enums too (the value is held
/// opaquely; the variants need no Lean representation). Constructors and queries come from
/// `#[lean_export]`, exactly as for a struct with private fields.
#[derive(crate::LeanType)]
pub enum Json {
    Null,
    Num(f64),
    Bool(bool),
}

#[crate::lean_export]
impl Json {
    /// `Json.null : Json`
    pub fn null() -> Json {
        Json::Null
    }
    /// `Json.num (n : Float) : Json`
    pub fn num(n: f64) -> Json {
        Json::Num(n)
    }
    /// `Json.bool (b : Bool) : Json`
    pub fn bool(b: bool) -> Json {
        Json::Bool(b)
    }
    /// `Json.is_null (self : @& Json) : Bool`
    pub fn is_null(&self) -> bool {
        matches!(self, Json::Null)
    }
    /// `Json.as_num (self : @& Json) : Float` — the number, or 0 for other variants.
    pub fn as_num(&self) -> f64 {
        match self {
            Json::Num(n) => *n,
            _ => 0.0,
        }
    }
}
