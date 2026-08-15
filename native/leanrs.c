/* leanrs.c — the ONE generic C shim for Lean <-> Rust.
 *
 * Most of the lean.h accessor API is `static inline`, so it has no linkable symbol and
 * Rust cannot call it directly. This file is compiled once against lean.h and re-exports
 * the operations the safe Rust core needs as real `extern "C"` symbols. It is generic:
 * all per-binding glue lives in Rust, not here. Targets 64-bit only
 * (sizeof(size_t) == sizeof(void*)), which the Lean reference manual assumes.
 */
#include <lean/lean.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#ifdef LEAN_USE_GMP
#include <lean/lean_gmp.h>  /* lean_extract_mpz_value, mpz_* (for bignum Nat/Int) */
#endif

/* ===== Embedding: runtime initialisation =====
 * For host programs (and the Rust test fixtures) that allocate Lean objects
 * outside a `lake exe`. These entrypoints are exported by libleanshared but not
 * declared in the public headers, so we declare them. Bring the runtime up with
 * lrs_init_runtime() once globally, and lrs_init_thread() once per additional
 * thread (the thread that ran lrs_init_runtime is already initialised). */
void lean_initialize_runtime_module(void);
void lean_initialize_thread(void);
void lean_finalize_thread(void);
void lrs_init_runtime(void)    { lean_initialize_runtime_module(); }
void lrs_init_thread(void)     { lean_initialize_thread(); }
void lrs_finalize_thread(void) { lean_finalize_thread(); }

/* The Lean version this shim was COMPILED against (lean/version.h). The Rust side
 * bakes its own expected version at build time and compares at startup, so an
 * ABI-mismatched toolchain bump errors loudly instead of corrupting memory. */
const char* lrs_lean_version(void) { return LEAN_VERSION_STRING; }



uint64_t lrs_closure_max_args() { return LEAN_CLOSURE_MAX_ARGS; }
uint64_t lrs_object_size_delta() { return LEAN_OBJECT_SIZE_DELTA; }
uint64_t lrs_max_small_object_size() { return LEAN_MAX_SMALL_OBJECT_SIZE; }


// #define LEAN_BYTE(Var, Index) *(((uint8_t*)&Var)+Index)

uint64_t lrs_maxctortag() { return LeanMaxCtorTag; }
uint64_t lrs_promise() { return LeanPromise; }
uint64_t lrs_closure() { return LeanClosure; }
uint64_t lrs_array() { return LeanArray; }
uint64_t lrs_structarray() { return LeanStructArray; }
uint64_t lrs_scalararray() { return LeanScalarArray; }
uint64_t lrs_string() { return LeanString; }
uint64_t lrs_mpz() { return LeanMPZ; }
uint64_t lrs_thunk() { return LeanThunk; }
uint64_t lrs_task() { return LeanTask; }
uint64_t lrs_ref() { return LeanRef; }
uint64_t lrs_external() { return LeanExternal; }
uint64_t lrs_reserved() { return LeanReserved; }

uint64_t lrs_max_ctor_fields() { return LEAN_MAX_CTOR_FIELDS; }
uint64_t lrs_max_ctor_scalars_size() { return LEAN_MAX_CTOR_SCALARS_SIZE; }

bool lrs_is_big_object_tag(uint8_t tag) { return lean_is_big_object_tag(tag); }


/*
Lean object header.

The reference counter `m_rc` field also encodes whether the object is single threaded (> 0), multi threaded (< 0), or
reference counting is not needed (== 0). We don't use reference counting for objects stored in compact regions, or
marked as persistent.

For "small" objects stored in compact regions, the field `m_cs_sz` contains the object size. For "small" objects not
stored in compact regions, we use the page information to retrieve its size so that we can reuse
`m_cs_sz` to store the deletion list inline. Using the page information is not an option with
mimalloc, so there we always use `m_cs_sz`; reusing it for the deletion list is fine in this case as
we do not need the size after an object has been marked for deletion (see `lean_free_small_object`).

During deallocation and 64-bit machines, the fields `m_rc` and `m_cs_sz` store the next object in the deletion TODO list.
These two fields together have 48-bits, and this is enough for modern computers.
In 32-bit machines, the field `m_rc` is sufficient.

The field `m_other` is used to store the number of fields in a constructor object and the element size in a scalar array.
*/
/* typedef struct { */
/*     int      m_rc; */
/*     unsigned m_cs_sz:16; */
/*     unsigned m_other:8; */
/*     unsigned m_tag:8; */
/* } lean_object; */


bool lrs_is_scalar(lean_object * o) { return lean_is_scalar(o); }
lean_object * lrs_box(size_t n) { return lean_box(n); }
size_t lrs_unbox(lean_object * o) { return lean_unbox(o); }


bool lrs_usize_mul_would_overflow(size_t a, size_t b) { return lean_usize_mul_would_overflow(a, b); }

bool lrs_usize_add_would_overflow(size_t a, size_t b) { return lean_usize_add_would_overflow(a, b); }

size_t lrs_usize_mul_checked(size_t a, size_t b) { return lean_usize_mul_checked(a, b); }


size_t lrs_usize_add_checked(size_t a, size_t b) { return lean_usize_add_checked(a, b); }

size_t lrs_align(size_t v, size_t a) { return lean_align(v, a); }

unsigned lrs_get_slot_idx(unsigned sz) { return lean_get_slot_idx(sz); }



lean_object *lrs_alloc_small_object(unsigned sz) { return lean_alloc_small_object(sz); }

lean_object * lrs_alloc_ctor_memory(unsigned sz) { return lean_alloc_ctor_memory( sz); }

unsigned lrs_small_object_size(lean_object * o) { return lean_small_object_size(o); }
void lrs_free_small_object(lean_object * o) { return lean_free_small_object(o); }

uint8_t lrs_ptr_tag(lean_object * o) { return lean_ptr_tag(o); }

unsigned lrs_ptr_other(lean_object * o) { return lean_ptr_other(o); }

bool lrs_is_mt(lean_object * o) { return lean_is_mt(o); }

bool lrs_is_st(lean_object * o) { return lean_is_st(o); }

/* We never update the reference counter of objects stored in compact regions and allocated at initialization time. */
bool lrs_is_persistent(lean_object * o) { return lean_is_persistent(o); }

bool lrs_has_rc(lean_object * o) { return lean_has_rc(o); }

/* static inline  * lean_get_rc_mt_addr(lean_object* o) { */
/*     return (_Atomic(int)*)(&(o->m_rc)); */
/* } */

void lrs_inc_ref_n(lean_object * o, size_t n) { return lean_inc_ref_n(o, n); }

void lrs_inc_ref(lean_object * o) { return lean_inc_ref(o); }

void lrs_dec_ref(lean_object * o) { return lean_dec_ref(o); }

void lrs_inc(lean_object * o) { return lean_inc(o); }
void lrs_inc_n(lean_object * o, size_t n) { return lean_inc_n(o, n); }
void lrs_dec(lean_object * o) { return lean_dec(o); }

bool lrs_is_ctor(lean_object * o) { return lean_is_ctor(o); }
bool lrs_is_closure(lean_object * o) { return lean_is_closure(o); }
bool lrs_is_array(lean_object * o) { return lean_is_array(o); }
bool lrs_is_sarray(lean_object * o) { return lean_is_sarray(o); }
bool lrs_is_string(lean_object * o) { return lean_is_string(o); }
bool lrs_is_mpz(lean_object * o) { return lean_is_mpz(o); }
bool lrs_is_thunk(lean_object * o) { return lean_is_thunk(o); }
bool lrs_is_task(lean_object * o) { return lean_is_task(o); }
bool lrs_is_promise(lean_object * o) { return lean_is_promise(o); }
bool lrs_is_external(lean_object * o) { return lean_is_external(o); }
bool lrs_is_ref(lean_object * o) { return lean_is_ref(o); }

unsigned lrs_obj_tag(lean_object * o) { return lean_obj_tag(o); }

lean_ctor_object * lrs_to_ctor(lean_object * o) { return lean_to_ctor(o); }
lean_closure_object * lrs_to_closure(lean_object * o) { return lean_to_closure(o); }
lean_array_object * lrs_to_array(lean_object * o) { return lean_to_array(o); }
lean_sarray_object * lrs_to_sarray(lean_object * o) { return lean_to_sarray(o); }
lean_string_object * lrs_to_string(lean_object * o) { return lean_to_string(o); }
lean_thunk_object * lrs_to_thunk(lean_object * o) { return lean_to_thunk(o); }
lean_task_object * lrs_to_task(lean_object * o) { return lean_to_task(o); }
lean_promise_object * lrs_to_promise(lean_object * o) { return lean_to_promise(o); }
lean_ref_object * lrs_to_ref(lean_object * o) { return lean_to_ref(o); }
lean_external_object * lrs_to_external(lean_object * o) { return lean_to_external(o); }

bool lrs_is_exclusive(lean_object * o) { return lean_is_exclusive(o); }

uint8_t lrs_is_exclusive_obj(lean_object * o) { return lean_is_exclusive_obj(o); }

bool lrs_is_shared(lean_object * o) { return lean_is_shared(o); }

void lrs_set_st_header(lean_object * o, unsigned tag, unsigned other) { return lean_set_st_header(o, tag, other); }

/* Remark: we don't need a reference counter for objects that are not stored in the heap.
   Thus, we use the area to store the object size for small objects. */
void lrs_set_non_heap_header(lean_object * o, size_t sz, unsigned tag, unsigned other) { return lean_set_non_heap_header(o, sz, tag, other); }

/* `lean_set_non_heap_header` for (potentially) big objects such as arrays and strings. */
void lrs_set_non_heap_header_for_big(lean_object * o, unsigned tag, unsigned other) { return lean_set_non_heap_header_for_big(o, tag, other); }

/* Constructor objects */

unsigned lrs_ctor_num_objs(lean_object * o) { return lean_ctor_num_objs(o); }

lean_object ** lrs_ctor_obj_cptr(lean_object * o) { return lean_ctor_obj_cptr(o); }

uint8_t * lrs_ctor_scalar_cptr(lean_object * o) { return lean_ctor_scalar_cptr(o); }

lean_object * lrs_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz) { return lean_alloc_ctor(tag, num_objs, scalar_sz); }

b_lean_obj_res lrs_ctor_get(b_lean_obj_arg o, unsigned i) { return lean_ctor_get(o, i); }

void lrs_ctor_set(b_lean_obj_arg o, unsigned i, lean_obj_arg v) { return lean_ctor_set(o, i, v); }

void lrs_ctor_set_tag(b_lean_obj_arg o, uint8_t new_tag) { return lean_ctor_set_tag(o, new_tag); }

void lrs_ctor_release(b_lean_obj_arg o, unsigned i) { return lean_ctor_release(o, i); }

size_t lrs_ctor_get_usize(b_lean_obj_arg o, unsigned i) { return lean_ctor_get_usize(o, i); }

uint8_t lrs_ctor_get_uint8(b_lean_obj_arg o, unsigned offset) { return lean_ctor_get_uint8(o, offset); }

uint16_t lrs_ctor_get_uint16(b_lean_obj_arg o, unsigned offset) { return lean_ctor_get_uint16(o, offset); }

uint32_t lrs_ctor_get_uint32(b_lean_obj_arg o, unsigned offset) { return lean_ctor_get_uint32(o, offset); }

uint64_t lrs_ctor_get_uint64(b_lean_obj_arg o, unsigned offset) { return lean_ctor_get_uint64(o, offset); }

double lrs_ctor_get_float(b_lean_obj_arg o, unsigned offset) { return lean_ctor_get_float(o, offset); }

float lrs_ctor_get_float32(b_lean_obj_arg o, unsigned offset) { return lean_ctor_get_float32(o, offset); }

void lrs_ctor_set_usize(b_lean_obj_arg o, unsigned i, size_t v) { return lean_ctor_set_usize(o, i, v); }

void lrs_ctor_set_uint8(b_lean_obj_arg o, unsigned offset, uint8_t v) { return lean_ctor_set_uint8(o, offset, v); }

void lrs_ctor_set_uint16(b_lean_obj_arg o, unsigned offset, uint16_t v) { return lean_ctor_set_uint16(o, offset, v); }

void lrs_ctor_set_uint32(b_lean_obj_arg o, unsigned offset, uint32_t v) { return lean_ctor_set_uint32(o, offset, v); }

void lrs_ctor_set_uint64(b_lean_obj_arg o, unsigned offset, uint64_t v) { return lean_ctor_set_uint64(o, offset, v); }

void lrs_ctor_set_float(b_lean_obj_arg o, unsigned offset, double v) { return lean_ctor_set_float(o, offset, v); }

void lrs_ctor_set_float32(b_lean_obj_arg o, unsigned offset, float v) { return lean_ctor_set_float32(o, offset, v); }

/* Closures */

void * lrs_closure_fun(lean_object * o) { return lean_closure_fun(o); }
unsigned lrs_closure_arity(lean_object * o) { return lean_closure_arity(o); }
unsigned lrs_closure_num_fixed(lean_object * o) { return lean_closure_num_fixed(o); }
lean_object ** lrs_closure_arg_cptr(lean_object * o) { return lean_closure_arg_cptr(o); }
lean_obj_res lrs_alloc_closure(void * fun, unsigned arity, unsigned num_fixed) { return lean_alloc_closure(fun, arity, num_fixed); }
b_lean_obj_res lrs_closure_get(b_lean_obj_arg o, unsigned i) { return lean_closure_get(o, i); }
void lrs_closure_set(u_lean_obj_arg o, unsigned i, lean_obj_arg a) { return lean_closure_set(o, i, a); }
size_t lrs_closure_byte_size(lean_object * o) { return lean_closure_byte_size(o); }

size_t lrs_closure_data_byte_size(lean_object * o) { return lean_closure_data_byte_size(o); }


/* Arrays of objects (low level API) */
lean_obj_res lrs_alloc_array(size_t size, size_t capacity) { return lean_alloc_array(size, capacity); }
size_t lrs_array_size(b_lean_obj_arg o) { return lean_array_size(o); }
size_t lrs_array_capacity(b_lean_obj_arg o) { return lean_array_capacity(o); }
size_t lrs_array_byte_size(lean_object * o) { return lean_array_byte_size(o); }
size_t lrs_array_data_byte_size(lean_object * o) { return lean_array_data_byte_size(o); }
lean_object ** lrs_array_cptr(lean_object * o) { return lean_array_cptr(o); }
void lrs_array_set_size(u_lean_obj_arg o, size_t sz) { return lean_array_set_size(o, sz); }
b_lean_obj_res lrs_array_get_core(b_lean_obj_arg o, size_t i) { return lean_array_get_core(o, i); }
void lrs_array_set_core(u_lean_obj_arg o, size_t i, lean_obj_arg v) { return lean_array_set_core(o, i, v); }

/* Arrays of objects (high level API) */
lean_object * lrs_array_sz(lean_obj_arg a) { return lean_array_sz(a); }

lean_object * lrs_array_get_size(b_lean_obj_arg a) { return lean_array_get_size(a); }

lean_object * lrs_mk_empty_array() { return lean_mk_empty_array(); }

lean_object * lrs_mk_empty_array_with_capacity(b_lean_obj_arg capacity) { return lean_mk_empty_array_with_capacity(capacity); }

lean_object * lrs_array_uget(b_lean_obj_arg a, size_t i) { return lean_array_uget(a, i); }
/* Append `v` to `a`, returning the extended array. Consumes both (owned args). */
lean_object * lrs_array_push(lean_obj_arg a, lean_obj_arg v) { return lean_array_push(a, v); }

b_lean_obj_res lrs_array_uget_borrowed(b_lean_obj_arg a, size_t i) { return lean_array_uget_borrowed(a, i); }

lean_obj_res lrs_array_fget(b_lean_obj_arg a, b_lean_obj_arg i) { return lean_array_fget(a, i); }

lean_obj_res lrs_array_fget_borrowed(b_lean_obj_arg a, b_lean_obj_arg i) { return lean_array_fget_borrowed(a, i); }

lean_object * lrs_array_get(lean_obj_arg def_val, b_lean_obj_arg a, b_lean_obj_arg i) { return lean_array_get(def_val, a, i); }

lean_object * lrs_array_get_borrowed(lean_obj_arg def_val, b_lean_obj_arg a, b_lean_obj_arg i) { return lean_array_get_borrowed(def_val, a, i); }

lean_obj_res lrs_ensure_exclusive_array(lean_obj_arg a) { return lean_ensure_exclusive_array(a); }

lean_object * lrs_array_uset(lean_obj_arg a, size_t i, lean_obj_arg v) { return lean_array_uset(a, i, v); }

lean_object * lrs_array_fset(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) { return lean_array_fset(a, i, v); }


lean_object * lrs_array_set(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) { return lean_array_set(a, i, v); }

lean_object * lrs_array_pop(lean_obj_arg a) { return lean_array_pop(a); }

lean_object * lrs_array_uswap(lean_obj_arg a, size_t i, size_t j) { return lean_array_uswap(a, i, j); }

lean_object * lrs_array_fswap(lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j) { return lean_array_fswap(a, i, j); }

lean_object * lrs_array_swap(lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j) { return lean_array_swap(a, i, j); }

/* Array of scalars */

bool lrs_alloc_sarray_would_overflow(unsigned elem_size, size_t capacity) { return lean_alloc_sarray_would_overflow(elem_size, capacity); }

lean_obj_res lrs_alloc_sarray(unsigned elem_size, size_t size, size_t capacity) { return lean_alloc_sarray(elem_size, size, capacity); }
unsigned lrs_sarray_elem_size(lean_object * o) { return lean_sarray_elem_size(o); }
size_t lrs_sarray_capacity(lean_object * o) { return lean_sarray_capacity(o); }
size_t lrs_sarray_byte_size(lean_object * o) { return lean_sarray_byte_size(o); }
size_t lrs_sarray_size(b_lean_obj_arg o) { return lean_sarray_size(o); }
size_t lrs_sarray_data_byte_size(lean_object * o) { return lean_sarray_data_byte_size(o); }
void lrs_sarray_set_size(u_lean_obj_arg o, size_t sz) { return lean_sarray_set_size(o, sz); }
uint8_t* lrs_sarray_cptr(lean_object * o) { return lean_sarray_cptr(o); }

/* Remark: expand sarray API after we add better support in the compiler */


lean_obj_res lrs_mk_empty_byte_array(b_lean_obj_arg capacity) { return lean_mk_empty_byte_array(capacity); }

lean_obj_res lrs_byte_array_size(b_lean_obj_arg a) { return lean_byte_array_size(a); }
uint8_t lrs_byte_array_uget(b_lean_obj_arg a, size_t i) { return lean_byte_array_uget(a, i); }
uint8_t lrs_byte_array_get(b_lean_obj_arg a, b_lean_obj_arg i) { return lean_byte_array_get(a, i); }
uint8_t lrs_byte_array_fget(b_lean_obj_arg a, b_lean_obj_arg i) { return lean_byte_array_fget(a, i); }

lean_object * lrs_byte_array_uset(lean_obj_arg a, size_t i, uint8_t v) { return lean_byte_array_uset(a, i, v); }

lean_obj_res lrs_byte_array_set(lean_obj_arg a, b_lean_obj_arg i, uint8_t b) { return lean_byte_array_set(a, i, b); }

lean_obj_res lrs_byte_array_fset(lean_obj_arg a, b_lean_obj_arg i, uint8_t b) { return lean_byte_array_fset(a, i, b); }

/* FloatArray (special case of Array of Scalars) */

lean_obj_res lrs_mk_empty_float_array(b_lean_obj_arg capacity) { return lean_mk_empty_float_array(capacity); }

lean_obj_res lrs_float_array_size(b_lean_obj_arg a) { return lean_float_array_size(a); }

double * lrs_float_array_cptr(b_lean_obj_arg a) { return lean_float_array_cptr(a); }

double lrs_float_array_uget(b_lean_obj_arg a, size_t i) { return lean_float_array_uget(a, i); }

double lrs_float_array_fget(b_lean_obj_arg a, b_lean_obj_arg i) { return lean_float_array_fget(a, i); }

double lrs_float_array_get(b_lean_obj_arg a, b_lean_obj_arg i) { return lean_float_array_get(a, i); }


lean_obj_res lrs_float_array_uset(lean_obj_arg a, size_t i, double d) { return lean_float_array_uset(a, i, d); }

lean_obj_res lrs_float_array_fset(lean_obj_arg a, b_lean_obj_arg i, double d) { return lean_float_array_fset(a, i, d); }

lean_obj_res lrs_float_array_set(lean_obj_arg a, b_lean_obj_arg i, double d) { return lean_float_array_set(a, i, d); }

/* Strings */

lean_obj_res lrs_alloc_string(size_t size, size_t capacity, size_t len) { return lean_alloc_string(size, capacity, len); }
/* Build a Lean String from a byte buffer (NUL-safe: reads exactly `sz` bytes, validates UTF-8). */
lean_obj_res lrs_mk_string_from_bytes(char const * s, size_t sz) { return lean_mk_string_from_bytes(s, sz); }
size_t lrs_string_capacity(lean_object * o) { return lean_string_capacity(o); }
size_t lrs_string_byte_size(lean_object * o) { return lean_string_byte_size(o); }
/* instance : inhabited char := ⟨'A'⟩ */
uint32_t lrs_char_default_value() { return lean_char_default_value(); }
char const * lrs_string_cstr(b_lean_obj_arg o) { return lean_string_cstr(o); }
size_t lrs_string_size(b_lean_obj_arg o) { return lean_string_size(o); }
size_t lrs_string_len(b_lean_obj_arg o) { return lean_string_len(o); }
size_t lrs_string_data_byte_size(lean_object * o) { return lean_string_data_byte_size(o); }
lean_obj_res lrs_string_length(b_lean_obj_arg s) { return lean_string_length(s); }
uint32_t lrs_string_utf8_get_fast(b_lean_obj_arg s, b_lean_obj_arg i) { return lean_string_utf8_get_fast(s, i); }
uint8_t lrs_string_get_byte_fast(b_lean_obj_arg s, b_lean_obj_arg i) { return lean_string_get_byte_fast(s, i); }

lean_obj_res lrs_string_utf8_next_fast(b_lean_obj_arg s, b_lean_obj_arg i) { return lean_string_utf8_next_fast(s, i); }

uint8_t lrs_string_utf8_at_end(b_lean_obj_arg s, b_lean_obj_arg i) { return lean_string_utf8_at_end(s, i); }
lean_obj_res lrs_string_utf8_byte_size(b_lean_obj_arg s) { return lean_string_utf8_byte_size(s); }
bool lrs_string_eq(b_lean_obj_arg s1, b_lean_obj_arg s2) { return lean_string_eq(s1, s2); }
bool lrs_string_ne(b_lean_obj_arg s1, b_lean_obj_arg s2) { return lean_string_ne(s1, s2); }
uint8_t lrs_string_dec_eq(b_lean_obj_arg s1, b_lean_obj_arg s2) { return lean_string_dec_eq(s1, s2); }
uint8_t lrs_string_dec_lt(b_lean_obj_arg s1, b_lean_obj_arg s2) { return lean_string_dec_lt(s1, s2); }

/* Thunks */

lean_obj_res lrs_mk_thunk(lean_obj_arg c) { return lean_mk_thunk(c); }

/* Thunk.pure : A -> Thunk A */
lean_obj_res lrs_thunk_pure(lean_obj_arg v) { return lean_thunk_pure(v); }


b_lean_obj_res lrs_thunk_get(b_lean_obj_arg t) { return lean_thunk_get(t); }

/* Primitive for implementing Thunk.get : Thunk A -> A */
lean_obj_res lrs_thunk_get_own(b_lean_obj_arg t) { return lean_thunk_get_own(t); }

/* Tasks */

/* Run a closure `Unit -> A` as a `Task A` */
lean_obj_res lrs_task_spawn(lean_obj_arg c, lean_obj_arg prio) { return lean_task_spawn(c, prio); }
/* Convert a value `a : A` into `Task A` */
/* Task.bind (x : Task A) (f : A -> Task B) (prio : Nat) (sync : Bool) : Task B */
lean_obj_res lrs_task_bind(lean_obj_arg x, lean_obj_arg f, lean_obj_arg prio, uint8_t sync) { return lean_task_bind(x, f, prio, sync); }
/* Task.map (f : A -> B) (t : Task A) (prio : Nat) (sync : Bool) : Task B */
lean_obj_res lrs_task_map(lean_obj_arg f, lean_obj_arg t, lean_obj_arg prio, uint8_t sync) { return lean_task_map(f, t, prio, sync); }
/* Primitive for implementing Task.get : Task A -> A */
lean_obj_res lrs_task_get_own(lean_obj_arg t) { return lean_task_get_own(t); }



lean_object * lrs_alloc_external(lean_external_class * cls, void * data) { return lean_alloc_external(cls, data); }

lean_external_class * lrs_get_external_class(lean_object * o) { return lean_get_external_class(o); }

void * lrs_get_external_data(lean_object * o) { return lean_get_external_data(o); }

lean_object * lrs_set_external_data(lean_object * o, void * data) { return lean_set_external_data(o, data); }

/* Natural numbers */

uint64_t lrs_max_small_nat() { return LEAN_MAX_SMALL_NAT; }

lean_obj_res lrs_nat_add(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_add(a1, a2); }

lean_obj_res lrs_nat_sub(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_sub(a1, a2); }

lean_obj_res lrs_nat_mul(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_mul(a1, a2); }

lean_obj_res lrs_nat_div(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_div(a1, a2); }

// assumes that a1 % a2 = 0
lean_obj_res lrs_nat_div_exact(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_div_exact(a1, a2); }

lean_obj_res lrs_nat_mod(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_mod(a1, a2); }

bool lrs_nat_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_eq(a1, a2); }

uint8_t lrs_nat_dec_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_dec_eq(a1, a2); }

bool lrs_nat_ne(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_ne(a1, a2); }

bool lrs_nat_le(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_le(a1, a2); }

uint8_t lrs_nat_dec_le(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_dec_le(a1, a2); }

bool lrs_nat_lt(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_lt(a1, a2); }

uint8_t lrs_nat_dec_lt(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_dec_lt(a1, a2); }

lean_obj_res lrs_nat_land(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_land(a1, a2); }

lean_obj_res lrs_nat_lor(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_lor(a1, a2); }

lean_obj_res lrs_nat_lxor(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_lxor(a1, a2); }


lean_obj_res lrs_nat_shiftr(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_nat_shiftr(a1, a2); }

/* Integers */

uint64_t lrs_max_small_int() { return LEAN_MAX_SMALL_INT; }
uint64_t lrs_min_small_int() { return LEAN_MIN_SMALL_INT; }

lean_obj_res lrs_int_to_int(int n) { return lean_int_to_int(n); }

lean_obj_res lrs_int64_to_int(int64_t n) { return lean_int64_to_int(n); }
/* Does this Int fit in an i64? A tagged scalar always does; a bignum fits iff
 * INT64_MIN <= v <= INT64_MAX. (LP64: `long` is 64-bit, so the limits fit.) */
uint8_t lrs_int_fits_i64(b_lean_obj_arg n) {
  if (lean_is_scalar(n)) return 1;
#ifdef LEAN_USE_GMP
  mpz_t v, lo, hi; mpz_init(v); mpz_init(lo); mpz_init(hi);
  lean_extract_mpz_value(n, v);
  mpz_set_si(lo, INT64_MIN);
  mpz_set_si(hi, INT64_MAX);
  uint8_t fits = mpz_cmp(v, lo) >= 0 && mpz_cmp(v, hi) <= 0;
  mpz_clear(v); mpz_clear(lo); mpz_clear(hi);
  return fits;
#else
  return 0;
#endif
}

int64_t lrs_scalar_to_int64(b_lean_obj_arg a) { return lean_scalar_to_int64(a); }

int lrs_scalar_to_int(b_lean_obj_arg a) { return lean_scalar_to_int(a); }

lean_obj_res lrs_nat_to_int(lean_obj_arg a) { return lean_nat_to_int(a); }

lean_obj_res lrs_int_neg(b_lean_obj_arg a) { return lean_int_neg(a); }

lean_obj_res lrs_int_neg_succ_of_nat(lean_obj_arg a) { return lean_int_neg_succ_of_nat(a); }

lean_obj_res lrs_int_add(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_add(a1, a2); }

lean_obj_res lrs_int_sub(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_sub(a1, a2); }

lean_obj_res lrs_int_mul(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_mul(a1, a2); }

lean_obj_res lrs_int_div(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_div(a1, a2); }

lean_obj_res lrs_int_div_exact(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_div_exact(a1, a2); }

lean_obj_res lrs_int_mod(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_mod(a1, a2); }

/*
lean_int_ediv and lean_int_emod implement "Euclidean" division and modulus using the
algorithm in:
  Division and Modulus for Computer Scientists
  Daan Leijen
  https://www.microsoft.com/en-us/research/publication/division-and-modulus-for-computer-scientists/

*/

lean_obj_res lrs_int_ediv(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_ediv(a1, a2); }

lean_obj_res lrs_int_emod(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_emod(a1, a2); }

bool lrs_int_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_eq(a1, a2); }

bool lrs_int_ne(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_ne(a1, a2); }

bool lrs_int_le(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_le(a1, a2); }

bool lrs_int_lt(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_lt(a1, a2); }

lean_obj_res lrs_int_to_nat(lean_obj_arg a) { return lean_int_to_nat(a); }

lean_obj_res lrs_nat_abs(b_lean_obj_arg i) { return lean_nat_abs(i); }

uint8_t lrs_int_dec_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_dec_eq(a1, a2); }

uint8_t lrs_int_dec_le(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_dec_le(a1, a2); }

uint8_t lrs_int_dec_lt(b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_int_dec_lt(a1, a2); }

uint8_t lrs_int_dec_nonneg(b_lean_obj_arg a) { return lean_int_dec_nonneg(a); }

/* Bool */

uint8_t lrs_bool_to_uint8(uint8_t a) { return lean_bool_to_uint8(a); }
uint16_t lrs_bool_to_uint16(uint8_t a) { return lean_bool_to_uint16(a); }
uint32_t lrs_bool_to_uint32(uint8_t a) { return lean_bool_to_uint32(a); }
uint64_t lrs_bool_to_uint64(uint8_t a) { return lean_bool_to_uint64(a); }
size_t lrs_bool_to_usize(uint8_t a) { return lean_bool_to_usize(a); }
uint8_t lrs_bool_to_int8(uint8_t a) { return lean_bool_to_int8(a); }
uint16_t lrs_bool_to_int16(uint8_t a) { return lean_bool_to_int16(a); }
uint32_t lrs_bool_to_int32(uint8_t a) { return lean_bool_to_int32(a); }
uint64_t lrs_bool_to_int64(uint8_t a) { return lean_bool_to_int64(a); }
size_t lrs_bool_to_isize(uint8_t a) { return lean_bool_to_isize(a); }


/* UInt8 */

uint8_t lrs_uint8_of_nat(b_lean_obj_arg a) { return lean_uint8_of_nat(a); }
/* Remark: the following function is used to implement the constructor `UInt8.mk`. We can't annotate constructors with `@&` */
uint8_t lrs_uint8_of_nat_mk(lean_obj_arg a) { return lean_uint8_of_nat_mk(a); }
lean_obj_res lrs_uint8_to_nat(uint8_t a) { return lean_uint8_to_nat(a); }
uint8_t lrs_uint8_add(uint8_t a1, uint8_t a2) { return lean_uint8_add(a1, a2); }
uint8_t lrs_uint8_sub(uint8_t a1, uint8_t a2) { return lean_uint8_sub(a1, a2); }
uint8_t lrs_uint8_mul(uint8_t a1, uint8_t a2) { return lean_uint8_mul(a1, a2); }
uint8_t lrs_uint8_div(uint8_t a1, uint8_t a2) { return lean_uint8_div(a1, a2); }
uint8_t lrs_uint8_mod(uint8_t a1, uint8_t a2) { return lean_uint8_mod(a1, a2); }
uint8_t lrs_uint8_land(uint8_t a, uint8_t b) { return lean_uint8_land(a, b); }
uint8_t lrs_uint8_lor(uint8_t a, uint8_t b) { return lean_uint8_lor(a, b); }
uint8_t lrs_uint8_xor(uint8_t a, uint8_t b) { return lean_uint8_xor(a, b); }
uint8_t lrs_uint8_shift_left(uint8_t a, uint8_t b) { return lean_uint8_shift_left(a, b); }
uint8_t lrs_uint8_shift_right(uint8_t a, uint8_t b) { return lean_uint8_shift_right(a, b); }
uint8_t lrs_uint8_complement(uint8_t a) { return lean_uint8_complement(a); }
uint8_t lrs_uint8_neg(uint8_t a) { return lean_uint8_neg(a); }
uint8_t lrs_uint8_log2(uint8_t a) { return lean_uint8_log2(a); }
uint8_t lrs_uint8_dec_eq(uint8_t a1, uint8_t a2) { return lean_uint8_dec_eq(a1, a2); }
uint8_t lrs_uint8_dec_lt(uint8_t a1, uint8_t a2) { return lean_uint8_dec_lt(a1, a2); }
uint8_t lrs_uint8_dec_le(uint8_t a1, uint8_t a2) { return lean_uint8_dec_le(a1, a2); }


/* UInt8 -> other */
uint16_t lrs_uint8_to_uint16(uint8_t a) { return lean_uint8_to_uint16(a); }
uint32_t lrs_uint8_to_uint32(uint8_t a) { return lean_uint8_to_uint32(a); }
uint64_t lrs_uint8_to_uint64(uint8_t a) { return lean_uint8_to_uint64(a); }
size_t lrs_uint8_to_usize(uint8_t a) { return lean_uint8_to_usize(a); }

/* UInt16 */
uint16_t lrs_uint16_of_nat(b_lean_obj_arg a) { return lean_uint16_of_nat(a); }
/* Remark: the following function is used to implement the constructor `UInt16.mk`. We can't annotate constructors with `@&` */
uint16_t lrs_uint16_of_nat_mk(lean_obj_arg a) { return lean_uint16_of_nat_mk(a); }
lean_obj_res lrs_uint16_to_nat(uint16_t a) { return lean_uint16_to_nat(a); }
uint16_t lrs_uint16_add(uint16_t a1, uint16_t a2) { return lean_uint16_add(a1, a2); }
uint16_t lrs_uint16_sub(uint16_t a1, uint16_t a2) { return lean_uint16_sub(a1, a2); }
uint16_t lrs_uint16_mul(uint16_t a1, uint16_t a2) { return lean_uint16_mul(a1, a2); }
uint16_t lrs_uint16_div(uint16_t a1, uint16_t a2) { return lean_uint16_div(a1, a2); }
uint16_t lrs_uint16_mod(uint16_t a1, uint16_t a2) { return lean_uint16_mod(a1, a2); }
uint16_t lrs_uint16_land(uint16_t a, uint16_t b) { return lean_uint16_land(a, b); }
uint16_t lrs_uint16_lor(uint16_t a, uint16_t b) { return lean_uint16_lor(a, b); }
uint16_t lrs_uint16_xor(uint16_t a, uint16_t b) { return lean_uint16_xor(a, b); }
uint16_t lrs_uint16_shift_left(uint16_t a, uint16_t b) { return lean_uint16_shift_left(a, b); }
uint16_t lrs_uint16_shift_right(uint16_t a, uint16_t b) { return lean_uint16_shift_right(a, b); }
uint16_t lrs_uint16_complement(uint16_t a) { return lean_uint16_complement(a); }
uint16_t lrs_uint16_neg(uint16_t a) { return lean_uint16_neg(a); }
uint16_t lrs_uint16_log2(uint16_t a) { return lean_uint16_log2(a); }
uint8_t lrs_uint16_dec_eq(uint16_t a1, uint16_t a2) { return lean_uint16_dec_eq(a1, a2); }
uint8_t lrs_uint16_dec_lt(uint16_t a1, uint16_t a2) { return lean_uint16_dec_lt(a1, a2); }
uint8_t lrs_uint16_dec_le(uint16_t a1, uint16_t a2) { return lean_uint16_dec_le(a1, a2); }

/* UInt16 -> other */
uint8_t lrs_uint16_to_uint8(uint16_t a) { return lean_uint16_to_uint8(a); }
uint32_t lrs_uint16_to_uint32(uint16_t a) { return lean_uint16_to_uint32(a); }
uint64_t lrs_uint16_to_uint64(uint16_t a) { return lean_uint16_to_uint64(a); }
size_t lrs_uint16_to_usize(uint16_t a) { return lean_uint16_to_usize(a); }

/* UInt32 */

uint32_t lrs_uint32_of_nat(b_lean_obj_arg a) { return lean_uint32_of_nat(a); }
/* Remark: the following function is used to implement the constructor `UInt32.mk`. We can't annotate constructors with `@&` */
uint32_t lrs_uint32_of_nat_mk(lean_obj_arg a) { return lean_uint32_of_nat_mk(a); }
lean_obj_res lrs_uint32_to_nat(uint32_t a) { return lean_uint32_to_nat(a); }
uint32_t lrs_uint32_add(uint32_t a1, uint32_t a2) { return lean_uint32_add(a1, a2); }
uint32_t lrs_uint32_sub(uint32_t a1, uint32_t a2) { return lean_uint32_sub(a1, a2); }
uint32_t lrs_uint32_mul(uint32_t a1, uint32_t a2) { return lean_uint32_mul(a1, a2); }
uint32_t lrs_uint32_div(uint32_t a1, uint32_t a2) { return lean_uint32_div(a1, a2); }
uint32_t lrs_uint32_mod(uint32_t a1, uint32_t a2) { return lean_uint32_mod(a1, a2); }
uint32_t lrs_uint32_land(uint32_t a, uint32_t b) { return lean_uint32_land(a, b); }
uint32_t lrs_uint32_lor(uint32_t a, uint32_t b) { return lean_uint32_lor(a, b); }
uint32_t lrs_uint32_xor(uint32_t a, uint32_t b) { return lean_uint32_xor(a, b); }
uint32_t lrs_uint32_shift_left(uint32_t a, uint32_t b) { return lean_uint32_shift_left(a, b); }
uint32_t lrs_uint32_shift_right(uint32_t a, uint32_t b) { return lean_uint32_shift_right(a, b); }
uint32_t lrs_uint32_complement(uint32_t a) { return lean_uint32_complement(a); }
uint32_t lrs_uint32_neg(uint32_t a) { return lean_uint32_neg(a); }
uint32_t lrs_uint32_log2(uint32_t a) { return lean_uint32_log2(a); }
uint8_t lrs_uint32_dec_eq(uint32_t a1, uint32_t a2) { return lean_uint32_dec_eq(a1, a2); }
uint8_t lrs_uint32_dec_lt(uint32_t a1, uint32_t a2) { return lean_uint32_dec_lt(a1, a2); }
uint8_t lrs_uint32_dec_le(uint32_t a1, uint32_t a2) { return lean_uint32_dec_le(a1, a2); }

/* UInt32 -> other */
uint8_t lrs_uint32_to_uint8(uint32_t a) { return lean_uint32_to_uint8(a); }
uint16_t lrs_uint32_to_uint16(uint32_t a) { return lean_uint32_to_uint16(a); }
uint64_t lrs_uint32_to_uint64(uint32_t a) { return lean_uint32_to_uint64(a); }
size_t lrs_uint32_to_usize(uint32_t a) { return lean_uint32_to_usize(a); }


/* UInt64 */

lean_obj_res lrs_uint64_to_nat(uint64_t a) { return lean_uint64_to_nat(a); }
/* Does this Nat fit in a u64? A tagged scalar always does (<= 2^63-1); a bignum
 * fits iff its magnitude is <= 64 bits. Nat is non-negative, so no sign check. */
uint8_t lrs_nat_fits_u64(b_lean_obj_arg n) {
  if (lean_is_scalar(n)) return 1;
#ifdef LEAN_USE_GMP
  mpz_t v; mpz_init(v);
  lean_extract_mpz_value(n, v);
  uint8_t fits = mpz_sizeinbase(v, 2) <= 64;
  mpz_clear(v);
  return fits;
#else
  return 0;
#endif
}
uint64_t lrs_uint64_of_nat(b_lean_obj_arg a) { return lean_uint64_of_nat(a); }
/* Remark: the following function is used to implement the constructor `UInt64.mk`. We can't annotate constructors with `@&` */
uint64_t lrs_uint64_of_nat_mk(lean_obj_arg a) { return lean_uint64_of_nat_mk(a); }
uint64_t lrs_uint64_add(uint64_t a1, uint64_t a2) { return lean_uint64_add(a1, a2); }
uint64_t lrs_uint64_sub(uint64_t a1, uint64_t a2) { return lean_uint64_sub(a1, a2); }
uint64_t lrs_uint64_mul(uint64_t a1, uint64_t a2) { return lean_uint64_mul(a1, a2); }
uint64_t lrs_uint64_div(uint64_t a1, uint64_t a2) { return lean_uint64_div(a1, a2); }
uint64_t lrs_uint64_mod(uint64_t a1, uint64_t a2) { return lean_uint64_mod(a1, a2); }
uint64_t lrs_uint64_land(uint64_t a, uint64_t b) { return lean_uint64_land(a, b); }
uint64_t lrs_uint64_lor(uint64_t a, uint64_t b) { return lean_uint64_lor(a, b); }
uint64_t lrs_uint64_xor(uint64_t a, uint64_t b) { return lean_uint64_xor(a, b); }
uint64_t lrs_uint64_shift_left(uint64_t a, uint64_t b) { return lean_uint64_shift_left(a, b); }
uint64_t lrs_uint64_shift_right(uint64_t a, uint64_t b) { return lean_uint64_shift_right(a, b); }
uint64_t lrs_uint64_complement(uint64_t a) { return lean_uint64_complement(a); }
uint64_t lrs_uint64_neg(uint64_t a) { return lean_uint64_neg(a); }
uint64_t lrs_uint64_log2(uint64_t a) { return lean_uint64_log2(a); }
uint8_t lrs_uint64_dec_eq(uint64_t a1, uint64_t a2) { return lean_uint64_dec_eq(a1, a2); }
uint8_t lrs_uint64_dec_lt(uint64_t a1, uint64_t a2) { return lean_uint64_dec_lt(a1, a2); }
uint8_t lrs_uint64_dec_le(uint64_t a1, uint64_t a2) { return lean_uint64_dec_le(a1, a2); }
uint64_t lrs_uint64_mix_hash(uint64_t h, uint64_t k) { return lean_uint64_mix_hash(h, k); }

/* UInt64 -> other */
uint8_t lrs_uint64_to_uint8(uint64_t a) { return lean_uint64_to_uint8(a); }
uint16_t lrs_uint64_to_uint16(uint64_t a) { return lean_uint64_to_uint16(a); }
uint32_t lrs_uint64_to_uint32(uint64_t a) { return lean_uint64_to_uint32(a); }
size_t lrs_uint64_to_usize(uint64_t a) { return lean_uint64_to_usize(a); }

/* USize */

size_t lrs_usize_of_nat(b_lean_obj_arg a) { return lean_usize_of_nat(a); }
/* Remark: the following function is used to implement the constructor `USize.mk`. We can't annotate constructors with `@&` */
size_t lrs_usize_of_nat_mk(lean_obj_arg a) { return lean_usize_of_nat_mk(a); }
size_t lrs_usize_add(size_t a1, size_t a2) { return lean_usize_add(a1, a2); }
size_t lrs_usize_sub(size_t a1, size_t a2) { return lean_usize_sub(a1, a2); }
size_t lrs_usize_mul(size_t a1, size_t a2) { return lean_usize_mul(a1, a2); }
size_t lrs_usize_div(size_t a1, size_t a2) { return lean_usize_div(a1, a2); }
size_t lrs_usize_mod(size_t a1, size_t a2) { return lean_usize_mod(a1, a2); }
size_t lrs_usize_land(size_t a, size_t b) { return lean_usize_land(a, b); }
size_t lrs_usize_lor(size_t a, size_t b) { return lean_usize_lor(a, b); }
size_t lrs_usize_xor(size_t a, size_t b) { return lean_usize_xor(a, b); }
size_t lrs_usize_shift_left(size_t a, size_t b) { return lean_usize_shift_left(a, b); }
size_t lrs_usize_shift_right(size_t a, size_t b) { return lean_usize_shift_right(a, b); }
size_t lrs_usize_complement(size_t a) { return lean_usize_complement(a); }
size_t lrs_usize_neg(size_t a) { return lean_usize_neg(a); }
size_t lrs_usize_log2(size_t a) { return lean_usize_log2(a); }
uint8_t lrs_usize_dec_eq(size_t a1, size_t a2) { return lean_usize_dec_eq(a1, a2); }
uint8_t lrs_usize_dec_lt(size_t a1, size_t a2) { return lean_usize_dec_lt(a1, a2); }
uint8_t lrs_usize_dec_le(size_t a1, size_t a2) { return lean_usize_dec_le(a1, a2); }



/* usize -> other */
uint8_t lrs_usize_to_uint8(size_t a) { return lean_usize_to_uint8(a); }
uint16_t lrs_usize_to_uint16(size_t a) { return lean_usize_to_uint16(a); }
uint32_t lrs_usize_to_uint32(size_t a) { return lean_usize_to_uint32(a); }
uint64_t lrs_usize_to_uint64(size_t a) { return lean_usize_to_uint64(a); }

/*
 * Previously we compiled all files with -fwrapv so in the following section all potential UB that
 * may arise from signed overflow is forced to match 2's complement behavior. However, this requires
 * everyone including `lean.h` to also compile with this setting to avoid violating the one
 * definition rule, and also makes it impossible to run the clang sanitizer (which considers
 * -fwrapv a feature for graceful failures, not to mark things as intended).
 *
 * To avoid integer promotion from small unsigned types to `int` in the `mul` functions, we add a
 * `1U *` term as recommended by https://stackoverflow.com/a/31083928/102441. This is optimized out,
 * but forces a cast to _at least_ `unsigned int`, without having to implicitly assume that this is
 * `uint32_t`.
 *
 * We rely on the implementation defined behavior of gcc/clang to apply reduction mod
 * 2^N when casting to an integer type of size N:
 * https://gcc.gnu.org/onlinedocs/gcc/Integers-implementation.html#Integers-implementation
 * Unfortunately LLVM does not yet document their implementation defined behavior but it is
 * most likely fine to rely on the fact that GCC and LLVM match on this:
 * https://github.com/llvm/llvm-project/issues/11644
 */

/* Int8 */
uint8_t lrs_int8_of_int(b_lean_obj_arg a) { return lean_int8_of_int(a); }

uint8_t lrs_int8_of_nat(b_lean_obj_arg a) { return lean_int8_of_nat(a); }

lean_obj_res lrs_int8_to_int(uint8_t a) { return lean_int8_to_int(a); }

uint8_t lrs_int8_neg(uint8_t a) { return lean_int8_neg(a); }

uint8_t lrs_int8_add(uint8_t a1, uint8_t a2) { return lean_int8_add(a1, a2); }

uint8_t lrs_int8_sub(uint8_t a1, uint8_t a2) { return lean_int8_sub(a1, a2); }

uint8_t lrs_int8_mul(uint8_t a1, uint8_t a2) { return lean_int8_mul(a1, a2); }

uint8_t lrs_int8_div(uint8_t a1, uint8_t a2) { return lean_int8_div(a1, a2); }

uint8_t lrs_int8_mod(uint8_t a1, uint8_t a2) { return lean_int8_mod(a1, a2); }

uint8_t lrs_int8_land(uint8_t a1, uint8_t a2) { return lean_int8_land(a1, a2); }

uint8_t lrs_int8_lor(uint8_t a1, uint8_t a2) { return lean_int8_lor(a1, a2); }

uint8_t lrs_int8_xor(uint8_t a1, uint8_t a2) { return lean_int8_xor(a1, a2); }

uint8_t lrs_int8_shift_right(uint8_t a1, uint8_t a2) { return lean_int8_shift_right(a1, a2); }

uint8_t lrs_int8_shift_left(uint8_t a1, uint8_t a2) { return lean_int8_shift_left(a1, a2); }

uint8_t lrs_int8_complement(uint8_t a) { return lean_int8_complement(a); }

uint8_t lrs_int8_abs(uint8_t a) { return lean_int8_abs(a); }

uint8_t lrs_int8_dec_eq(uint8_t a1, uint8_t a2) { return lean_int8_dec_eq(a1, a2); }

uint8_t lrs_int8_dec_lt(uint8_t a1, uint8_t a2) { return lean_int8_dec_lt(a1, a2); }

uint8_t lrs_int8_dec_le(uint8_t a1, uint8_t a2) { return lean_int8_dec_le(a1, a2); }

/* Int8 -> other */
uint16_t lrs_int8_to_int16(uint8_t a) { return lean_int8_to_int16(a); }
uint32_t lrs_int8_to_int32(uint8_t a) { return lean_int8_to_int32(a); }
uint64_t lrs_int8_to_int64(uint8_t a) { return lean_int8_to_int64(a); }
size_t lrs_int8_to_isize(uint8_t a) { return lean_int8_to_isize(a); }


/* Int16 */
uint16_t lrs_int16_of_int(b_lean_obj_arg a) { return lean_int16_of_int(a); }

uint16_t lrs_int16_of_nat(b_lean_obj_arg a) { return lean_int16_of_nat(a); }

lean_obj_res lrs_int16_to_int(uint16_t a) { return lean_int16_to_int(a); }

uint16_t lrs_int16_neg(uint16_t a) { return lean_int16_neg(a); }

uint16_t lrs_int16_add(uint16_t a1, uint16_t a2) { return lean_int16_add(a1, a2); }

uint16_t lrs_int16_sub(uint16_t a1, uint16_t a2) { return lean_int16_sub(a1, a2); }

uint16_t lrs_int16_mul(uint16_t a1, uint16_t a2) { return lean_int16_mul(a1, a2); }

uint16_t lrs_int16_div(uint16_t a1, uint16_t a2) { return lean_int16_div(a1, a2); }

uint16_t lrs_int16_mod(uint16_t a1, uint16_t a2) { return lean_int16_mod(a1, a2); }

uint16_t lrs_int16_land(uint16_t a1, uint16_t a2) { return lean_int16_land(a1, a2); }

uint16_t lrs_int16_lor(uint16_t a1, uint16_t a2) { return lean_int16_lor(a1, a2); }

uint16_t lrs_int16_xor(uint16_t a1, uint16_t a2) { return lean_int16_xor(a1, a2); }

uint16_t lrs_int16_shift_right(uint16_t a1, uint16_t a2) { return lean_int16_shift_right(a1, a2); }

uint16_t lrs_int16_shift_left(uint16_t a1, uint16_t a2) { return lean_int16_shift_left(a1, a2); }

uint16_t lrs_int16_complement(uint16_t a) { return lean_int16_complement(a); }

uint16_t lrs_int16_abs(uint16_t a) { return lean_int16_abs(a); }

uint8_t lrs_int16_dec_eq(uint16_t a1, uint16_t a2) { return lean_int16_dec_eq(a1, a2); }

uint8_t lrs_int16_dec_lt(uint16_t a1, uint16_t a2) { return lean_int16_dec_lt(a1, a2); }

uint8_t lrs_int16_dec_le(uint16_t a1, uint16_t a2) { return lean_int16_dec_le(a1, a2); }

/* Int16 -> other */
uint8_t lrs_int16_to_int8(uint16_t a) { return lean_int16_to_int8(a); }
uint32_t lrs_int16_to_int32(uint16_t a) { return lean_int16_to_int32(a); }
uint64_t lrs_int16_to_int64(uint16_t a) { return lean_int16_to_int64(a); }
size_t lrs_int16_to_isize(uint16_t a) { return lean_int16_to_isize(a); }

/* Int32 */
uint32_t lrs_int32_of_int(b_lean_obj_arg a) { return lean_int32_of_int(a); }

uint32_t lrs_int32_of_nat(b_lean_obj_arg a) { return lean_int32_of_nat(a); }

lean_obj_res lrs_int32_to_int(uint32_t a) { return lean_int32_to_int(a); }

uint32_t lrs_int32_neg(uint32_t a) { return lean_int32_neg(a); }

uint32_t lrs_int32_add(uint32_t a1, uint32_t a2) { return lean_int32_add(a1, a2); }

uint32_t lrs_int32_sub(uint32_t a1, uint32_t a2) { return lean_int32_sub(a1, a2); }

uint32_t lrs_int32_mul(uint32_t a1, uint32_t a2) { return lean_int32_mul(a1, a2); }

uint32_t lrs_int32_div(uint32_t a1, uint32_t a2) { return lean_int32_div(a1, a2); }

uint32_t lrs_int32_mod(uint32_t a1, uint32_t a2) { return lean_int32_mod(a1, a2); }

uint32_t lrs_int32_land(uint32_t a1, uint32_t a2) { return lean_int32_land(a1, a2); }

uint32_t lrs_int32_lor(uint32_t a1, uint32_t a2) { return lean_int32_lor(a1, a2); }

uint32_t lrs_int32_xor(uint32_t a1, uint32_t a2) { return lean_int32_xor(a1, a2); }

uint32_t lrs_int32_shift_right(uint32_t a1, uint32_t a2) { return lean_int32_shift_right(a1, a2); }

uint32_t lrs_int32_shift_left(uint32_t a1, uint32_t a2) { return lean_int32_shift_left(a1, a2); }

uint32_t lrs_int32_complement(uint32_t a) { return lean_int32_complement(a); }

uint32_t lrs_int32_abs(uint32_t a) { return lean_int32_abs(a); }

uint8_t lrs_int32_dec_eq(uint32_t a1, uint32_t a2) { return lean_int32_dec_eq(a1, a2); }

uint8_t lrs_int32_dec_lt(uint32_t a1, uint32_t a2) { return lean_int32_dec_lt(a1, a2); }

uint8_t lrs_int32_dec_le(uint32_t a1, uint32_t a2) { return lean_int32_dec_le(a1, a2); }

/* Int32 -> other */
uint8_t lrs_int32_to_int8(uint32_t a) { return lean_int32_to_int8(a); }
uint16_t lrs_int32_to_int16(uint32_t a) { return lean_int32_to_int16(a); }
uint64_t lrs_int32_to_int64(uint32_t a) { return lean_int32_to_int64(a); }
size_t lrs_int32_to_isize(uint32_t a) { return lean_int32_to_isize(a); }

/* Int64 */
uint64_t lrs_int64_of_int(b_lean_obj_arg a) { return lean_int64_of_int(a); }

uint64_t lrs_int64_of_nat(b_lean_obj_arg a) { return lean_int64_of_nat(a); }

lean_obj_res lrs_int64_to_int_sint(uint64_t a) { return lean_int64_to_int_sint(a); }

uint64_t lrs_int64_neg(uint64_t a) { return lean_int64_neg(a); }

uint64_t lrs_int64_add(uint64_t a1, uint64_t a2) { return lean_int64_add(a1, a2); }

uint64_t lrs_int64_sub(uint64_t a1, uint64_t a2) { return lean_int64_sub(a1, a2); }

uint64_t lrs_int64_mul(uint64_t a1, uint64_t a2) { return lean_int64_mul(a1, a2); }

uint64_t lrs_int64_div(uint64_t a1, uint64_t a2) { return lean_int64_div(a1, a2); }

uint64_t lrs_int64_mod(uint64_t a1, uint64_t a2) { return lean_int64_mod(a1, a2); }

uint64_t lrs_int64_land(uint64_t a1, uint64_t a2) { return lean_int64_land(a1, a2); }

uint64_t lrs_int64_lor(uint64_t a1, uint64_t a2) { return lean_int64_lor(a1, a2); }

uint64_t lrs_int64_xor(uint64_t a1, uint64_t a2) { return lean_int64_xor(a1, a2); }

uint64_t lrs_int64_shift_right(uint64_t a1, uint64_t a2) { return lean_int64_shift_right(a1, a2); }

uint64_t lrs_int64_shift_left(uint64_t a1, uint64_t a2) { return lean_int64_shift_left(a1, a2); }

uint64_t lrs_int64_complement(uint64_t a) { return lean_int64_complement(a); }

uint64_t lrs_int64_abs(uint64_t a) { return lean_int64_abs(a); }

uint8_t lrs_int64_dec_eq(uint64_t a1, uint64_t a2) { return lean_int64_dec_eq(a1, a2); }

uint8_t lrs_int64_dec_lt(uint64_t a1, uint64_t a2) { return lean_int64_dec_lt(a1, a2); }

uint8_t lrs_int64_dec_le(uint64_t a1, uint64_t a2) { return lean_int64_dec_le(a1, a2); }

/* Int64 -> other */
uint8_t lrs_int64_to_int8(uint64_t a) { return lean_int64_to_int8(a); }
uint16_t lrs_int64_to_int16(uint64_t a) { return lean_int64_to_int16(a); }
uint32_t lrs_int64_to_int32(uint64_t a) { return lean_int64_to_int32(a); }
size_t lrs_int64_to_isize(uint64_t a) { return lean_int64_to_isize(a); }

/* ISize */
size_t lrs_isize_of_int(b_lean_obj_arg a) { return lean_isize_of_int(a); }

size_t lrs_isize_of_nat(b_lean_obj_arg a) { return lean_isize_of_nat(a); }

lean_obj_res lrs_isize_to_int(size_t a) { return lean_isize_to_int(a); }

size_t lrs_isize_neg(size_t a) { return lean_isize_neg(a); }

size_t lrs_isize_add(size_t a1, size_t a2) { return lean_isize_add(a1, a2); }

size_t lrs_isize_sub(size_t a1, size_t a2) { return lean_isize_sub(a1, a2); }

size_t lrs_isize_mul(size_t a1, size_t a2) { return lean_isize_mul(a1, a2); }

size_t lrs_isize_div(size_t a1, size_t a2) { return lean_isize_div(a1, a2); }

size_t lrs_isize_mod(size_t a1, size_t a2) { return lean_isize_mod(a1, a2); }

size_t lrs_isize_land(size_t a1, size_t a2) { return lean_isize_land(a1, a2); }

size_t lrs_isize_lor(size_t a1, size_t a2) { return lean_isize_lor(a1, a2); }

size_t lrs_isize_xor(size_t a1, size_t a2) { return lean_isize_xor(a1, a2); }

size_t lrs_isize_shift_right(size_t a1, size_t a2) { return lean_isize_shift_right(a1, a2); }

size_t lrs_isize_shift_left(size_t a1, size_t a2) { return lean_isize_shift_left(a1, a2); }

size_t lrs_isize_complement(size_t a) { return lean_isize_complement(a); }

size_t lrs_isize_abs(size_t a) { return lean_isize_abs(a); }

uint8_t lrs_isize_dec_eq(size_t a1, size_t a2) { return lean_isize_dec_eq(a1, a2); }

uint8_t lrs_isize_dec_lt(size_t a1, size_t a2) { return lean_isize_dec_lt(a1, a2); }

uint8_t lrs_isize_dec_le(size_t a1, size_t a2) { return lean_isize_dec_le(a1, a2); }

/* ISize -> other */
uint8_t lrs_isize_to_int8(size_t a) { return lean_isize_to_int8(a); }
uint16_t lrs_isize_to_int16(size_t a) { return lean_isize_to_int16(a); }
uint32_t lrs_isize_to_int32(size_t a) { return lean_isize_to_int32(a); }
uint64_t lrs_isize_to_int64(size_t a) { return lean_isize_to_int64(a); }

/* Boxing primitives */

lean_obj_res lrs_box_uint32(uint32_t v) { return lean_box_uint32(v); }

unsigned lrs_unbox_uint32(b_lean_obj_arg o) { return lean_unbox_uint32(o); }

lean_obj_res lrs_box_uint64(uint64_t v) { return lean_box_uint64(v); }

uint64_t lrs_unbox_uint64(b_lean_obj_arg o) { return lean_unbox_uint64(o); }

lean_obj_res lrs_box_usize(size_t v) { return lean_box_usize(v); }

size_t lrs_unbox_usize(b_lean_obj_arg o) { return lean_unbox_usize(o); }

lean_obj_res lrs_box_float(double v) { return lean_box_float(v); }

double lrs_unbox_float(b_lean_obj_arg o) { return lean_unbox_float(o); }

lean_obj_res lrs_box_float32(float v) { return lean_box_float32(v); }

float lrs_unbox_float32(b_lean_obj_arg o) { return lean_unbox_float32(o); }

lean_obj_res lrs_io_mk_world() { return lean_io_mk_world(); }

/* Closure application. Used to invoke a constant obtained from the IR
 * interpreter (`lean_eval_const`): apply its arguments one at a time (partial
 * application when arity > 1), then the IO world token, then read the IO result.
 * `lean_apply_1` consumes the closure and the argument (owned), returning an
 * owned result. */
lean_obj_res lrs_apply_1(lean_obj_arg f, lean_obj_arg a1) {
  return lean_apply_1(f, a1);
}

lean_obj_res lrs_void_mk(lean_obj_arg a) { return lean_void_mk(a); }

bool lrs_io_result_is_ok(b_lean_obj_arg r) { return lean_io_result_is_ok(r); }
bool lrs_io_result_is_error(b_lean_obj_arg r) { return lean_io_result_is_error(r); }
b_lean_obj_res lrs_io_result_get_value(b_lean_obj_arg r) { return lean_io_result_get_value(r); }
b_lean_obj_res lrs_io_result_get_error(b_lean_obj_arg r) { return lean_io_result_get_error(r); }

lean_obj_res lrs_io_result_take_value(lean_obj_arg r) { return lean_io_result_take_value(r); }

lean_obj_res lrs_io_result_mk_ok(lean_obj_arg a) { return lean_io_result_mk_ok(a); }
lean_obj_res lrs_io_result_mk_error(lean_obj_arg e) { return lean_io_result_mk_error(e); }
/* IO.Error.userError of a message string (for Err returns / caught panics). */
lean_obj_res lrs_mk_io_user_error(lean_obj_arg str) { return lean_mk_io_user_error(str); }

/* pointer address unsafe primitive  */
size_t lrs_ptr_addr(b_lean_obj_arg a) { return lean_ptr_addr(a); }


uint64_t lrs_name_hash_ptr(b_lean_obj_arg n) { return lean_name_hash_ptr(n); }

uint64_t lrs_name_hash(b_lean_obj_arg n) { return lean_name_hash(n); }

/* float primitives */

// Here is how casting a float to an integral type works according to the standard:
// * Separate the float into integral parts and fractional parts. The fractional part
//   has the same sign as the float, so the integral part is the result of rounding the
//   float towards zero.
// * If the integral part fits into the target type, that is the result of the cast.
// * Otherwise, the result is undefined behavior.
uint8_t lrs_float_to_uint8(double a) { return lean_float_to_uint8(a); }
uint16_t lrs_float_to_uint16(double a) { return lean_float_to_uint16(a); }
uint32_t lrs_float_to_uint32(double a) { return lean_float_to_uint32(a); }
uint64_t lrs_float_to_uint64(double a) { return lean_float_to_uint64(a); }
size_t lrs_float_to_usize(double a) { return lean_float_to_usize(a); }
uint8_t lrs_float_to_int8(double a) { return lean_float_to_int8(a); }
uint16_t lrs_float_to_int16(double a) { return lean_float_to_int16(a); }
uint32_t lrs_float_to_int32(double a) { return lean_float_to_int32(a); }
uint64_t lrs_float_to_int64(double a) { return lean_float_to_int64(a); }
size_t lrs_float_to_isize(double a) { return lean_float_to_isize(a); }
double lrs_float_add(double a, double b) { return lean_float_add(a, b); }
double lrs_float_sub(double a, double b) { return lean_float_sub(a, b); }
double lrs_float_mul(double a, double b) { return lean_float_mul(a, b); }
double lrs_float_div(double a, double b) { return lean_float_div(a, b); }
double lrs_float_negate(double a) { return lean_float_negate(a); }
uint8_t lrs_float_beq(double a, double b) { return lean_float_beq(a, b); }
uint8_t lrs_float_decLe(double a, double b) { return lean_float_decLe(a, b); }
uint8_t lrs_float_decLt(double a, double b) { return lean_float_decLt(a, b); }
double lrs_uint8_to_float(uint8_t a) { return lean_uint8_to_float(a); }
double lrs_uint16_to_float(uint16_t a) { return lean_uint16_to_float(a); }
double lrs_uint32_to_float(uint32_t a) { return lean_uint32_to_float(a); }
double lrs_uint64_to_float(uint64_t a) { return lean_uint64_to_float(a); }
double lrs_usize_to_float(size_t a) { return lean_usize_to_float(a); }
double lrs_int8_to_float(uint8_t a) { return lean_int8_to_float(a); }
double lrs_int16_to_float(uint16_t a) { return lean_int16_to_float(a); }
double lrs_int32_to_float(uint32_t a) { return lean_int32_to_float(a); }
double lrs_int64_to_float(uint64_t a) { return lean_int64_to_float(a); }
double lrs_isize_to_float(size_t a) { return lean_isize_to_float(a); }

/* float32 primitives */
uint8_t lrs_float32_to_uint8(float a) { return lean_float32_to_uint8(a); }
uint16_t lrs_float32_to_uint16(float a) { return lean_float32_to_uint16(a); }
uint32_t lrs_float32_to_uint32(float a) { return lean_float32_to_uint32(a); }
uint64_t lrs_float32_to_uint64(float a) { return lean_float32_to_uint64(a); }
size_t lrs_float32_to_usize(float a) { return lean_float32_to_usize(a); }
uint8_t lrs_float32_to_int8(float a) { return lean_float32_to_int8(a); }
uint16_t lrs_float32_to_int16(float a) { return lean_float32_to_int16(a); }
uint32_t lrs_float32_to_int32(float a) { return lean_float32_to_int32(a); }
uint64_t lrs_float32_to_int64(float a) { return lean_float32_to_int64(a); }
size_t lrs_float32_to_isize(float a) { return lean_float32_to_isize(a); }
float lrs_float32_add(float a, float b) { return lean_float32_add(a, b); }
float lrs_float32_sub(float a, float b) { return lean_float32_sub(a, b); }
float lrs_float32_mul(float a, float b) { return lean_float32_mul(a, b); }
float lrs_float32_div(float a, float b) { return lean_float32_div(a, b); }
float lrs_float32_negate(float a) { return lean_float32_negate(a); }
uint8_t lrs_float32_beq(float a, float b) { return lean_float32_beq(a, b); }
uint8_t lrs_float32_decLe(float a, float b) { return lean_float32_decLe(a, b); }
uint8_t lrs_float32_decLt(float a, float b) { return lean_float32_decLt(a, b); }
float lrs_uint8_to_float32(uint8_t a) { return lean_uint8_to_float32(a); }
float lrs_uint16_to_float32(uint16_t a) { return lean_uint16_to_float32(a); }
float lrs_uint32_to_float32(uint32_t a) { return lean_uint32_to_float32(a); }
float lrs_uint64_to_float32(uint64_t a) { return lean_uint64_to_float32(a); }
float lrs_usize_to_float32(size_t a) { return lean_usize_to_float32(a); }
float lrs_int8_to_float32(uint8_t a) { return lean_int8_to_float32(a); }
float lrs_int16_to_float32(uint16_t a) { return lean_int16_to_float32(a); }
float lrs_int32_to_float32(uint32_t a) { return lean_int32_to_float32(a); }
float lrs_int64_to_float32(uint64_t a) { return lean_int64_to_float32(a); }
float lrs_isize_to_float32(size_t a) { return lean_isize_to_float32(a); }

float lrs_float_to_float32(double a) { return lean_float_to_float32(a); }
double lrs_float32_to_float(float a) { return lean_float32_to_float(a); }

/* Efficient C implementations of defns used by the compiler */
size_t lrs_hashmap_mk_idx(lean_obj_arg sz, uint64_t hash) { return lean_hashmap_mk_idx(sz, hash); }

size_t lrs_hashset_mk_idx(lean_obj_arg sz, uint64_t hash) { return lean_hashset_mk_idx(sz, hash); }

uint64_t lrs_expr_data(lean_obj_arg expr) { return lean_expr_data(expr); }

lean_obj_res lrs_get_max_ctor_fields(lean_obj_arg _unit) { return lean_get_max_ctor_fields(_unit); }

lean_obj_res lrs_get_max_ctor_scalars_size(lean_obj_arg _unit) { return lean_get_max_ctor_scalars_size(_unit); }

lean_obj_res lrs_get_usize_size(lean_obj_arg _unit) { return lean_get_usize_size(_unit); }

lean_obj_res lrs_get_max_ctor_tag(lean_obj_arg _unit) { return lean_get_max_ctor_tag(_unit); }

uint8_t lrs_strict_or(uint8_t b1, uint8_t b2) { return lean_strict_or(b1, b2); }

uint8_t lrs_strict_and(uint8_t b1, uint8_t b2) { return lean_strict_and(b1, b2); }

lean_obj_res lrs_version_get_major(lean_obj_arg _unit) { return lean_version_get_major(_unit); }

lean_obj_res lrs_version_get_minor(lean_obj_arg _unit) { return lean_version_get_minor(_unit); }

lean_obj_res lrs_version_get_patch(lean_obj_arg _unit) { return lean_version_get_patch(_unit); }

uint8_t lrs_version_get_is_release(lean_obj_arg _unit) { return lean_version_get_is_release(_unit); }

lean_obj_res lrs_version_get_special_desc(lean_obj_arg _unit) { return lean_version_get_special_desc(_unit); }

lean_obj_res lrs_system_platform_target(lean_obj_arg _unit) { return lean_system_platform_target(_unit); }

uint8_t lrs_internal_is_stage0(lean_obj_arg _unit) { return lean_internal_is_stage0(_unit); }

lean_obj_res lrs_nat_pred(b_lean_obj_arg n) { return lean_nat_pred(n); }

lean_obj_res lrs_manual_get_root(lean_obj_arg _unit) { return lean_manual_get_root(_unit); }


/* typedef struct { */
/*     _Atomic(int) state; */
/*     _Atomic(int) lock; */
/* } lean_once_cell_t; */

lean_once_cell_t lrs_once_cell_initializer() { return (lean_once_cell_t)LEAN_ONCE_CELL_INITIALIZER; }

lean_object* lrs_obj_once(lean_object** loc, lean_once_cell_t* tok, lean_object* (*init)(void)) { return lean_obj_once(loc, tok, init); }


uint8_t lrs_uint8_once(uint8_t* loc, lean_once_cell_t* tok, uint8_t (*init)(void)) { return lean_uint8_once(loc, tok, init); }


uint16_t lrs_uint16_once(uint16_t* loc, lean_once_cell_t* tok, uint16_t (*init)(void)) { return lean_uint16_once(loc, tok, init); }


uint32_t lrs_uint32_once(uint32_t* loc, lean_once_cell_t* tok, uint32_t (*init)(void)) { return lean_uint32_once(loc, tok, init); }


uint64_t lrs_uint64_once(uint64_t* loc, lean_once_cell_t* tok, uint64_t (*init)(void)) { return lean_uint64_once(loc, tok, init); }


size_t lrs_usize_once(size_t* loc, lean_once_cell_t* tok, size_t (*init)(void)) { return lean_usize_once(loc, tok, init); }

float lrs_float32_once(float* loc, lean_once_cell_t* tok, float (*init)(void)) { return lean_float32_once(loc, tok, init); }

double lrs_float_once(double* loc, lean_once_cell_t* tok, double (*init)(void)) { return lean_float_once(loc, tok, init); }
