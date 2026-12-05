/* Out-of-line definitions of the lean.h inline functions that the CompCert
   compilation of the program of a run file calls as external functions
   (the extracted driver, audit/compcert/binary.sh). Each one calls the static inline function of the
   Lean 4.35.0 toolchain's lean.h with its arguments and returns its result;
   the asm label gives the definition the name of that function, which the
   compiled program calls. They are compiled with the system C compiler, as
   lean.h is for every Lean program. */
#include <lean/lean.h>

void lean_codegen_dec_ref(lean_object * o) __asm__("lean_dec_ref");
void lean_codegen_dec_ref(lean_object * o) { lean_dec_ref(o); }

lean_object * lean_codegen_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz)
  __asm__("lean_alloc_ctor");
lean_object * lean_codegen_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz) {
  return lean_alloc_ctor(tag, num_objs, scalar_sz);
}

void lean_codegen_ctor_set(b_lean_obj_arg o, unsigned i, lean_obj_arg v) __asm__("lean_ctor_set");
void lean_codegen_ctor_set(b_lean_obj_arg o, unsigned i, lean_obj_arg v) { lean_ctor_set(o, i, v); }

lean_obj_res lean_codegen_box_uint32(uint32_t v) __asm__("lean_box_uint32");
lean_obj_res lean_codegen_box_uint32(uint32_t v) { return lean_box_uint32(v); }

/* The UInt32 functions (uint32_functions of LeanRuntimeContracts.v). */
uint32_t lean_codegen_uint32_add(uint32_t a, uint32_t b) __asm__("lean_uint32_add");
uint32_t lean_codegen_uint32_add(uint32_t a, uint32_t b) { return lean_uint32_add(a, b); }
uint32_t lean_codegen_uint32_sub(uint32_t a, uint32_t b) __asm__("lean_uint32_sub");
uint32_t lean_codegen_uint32_sub(uint32_t a, uint32_t b) { return lean_uint32_sub(a, b); }
uint32_t lean_codegen_uint32_mul(uint32_t a, uint32_t b) __asm__("lean_uint32_mul");
uint32_t lean_codegen_uint32_mul(uint32_t a, uint32_t b) { return lean_uint32_mul(a, b); }
uint32_t lean_codegen_uint32_div(uint32_t a, uint32_t b) __asm__("lean_uint32_div");
uint32_t lean_codegen_uint32_div(uint32_t a, uint32_t b) { return lean_uint32_div(a, b); }
uint32_t lean_codegen_uint32_mod(uint32_t a, uint32_t b) __asm__("lean_uint32_mod");
uint32_t lean_codegen_uint32_mod(uint32_t a, uint32_t b) { return lean_uint32_mod(a, b); }
uint32_t lean_codegen_uint32_land(uint32_t a, uint32_t b) __asm__("lean_uint32_land");
uint32_t lean_codegen_uint32_land(uint32_t a, uint32_t b) { return lean_uint32_land(a, b); }
uint32_t lean_codegen_uint32_lor(uint32_t a, uint32_t b) __asm__("lean_uint32_lor");
uint32_t lean_codegen_uint32_lor(uint32_t a, uint32_t b) { return lean_uint32_lor(a, b); }
uint32_t lean_codegen_uint32_xor(uint32_t a, uint32_t b) __asm__("lean_uint32_xor");
uint32_t lean_codegen_uint32_xor(uint32_t a, uint32_t b) { return lean_uint32_xor(a, b); }
uint32_t lean_codegen_uint32_shift_left(uint32_t a, uint32_t b) __asm__("lean_uint32_shift_left");
uint32_t lean_codegen_uint32_shift_left(uint32_t a, uint32_t b) { return lean_uint32_shift_left(a, b); }
uint32_t lean_codegen_uint32_shift_right(uint32_t a, uint32_t b) __asm__("lean_uint32_shift_right");
uint32_t lean_codegen_uint32_shift_right(uint32_t a, uint32_t b) { return lean_uint32_shift_right(a, b); }
uint32_t lean_codegen_uint32_complement(uint32_t a) __asm__("lean_uint32_complement");
uint32_t lean_codegen_uint32_complement(uint32_t a) { return lean_uint32_complement(a); }
uint32_t lean_codegen_uint32_neg(uint32_t a) __asm__("lean_uint32_neg");
uint32_t lean_codegen_uint32_neg(uint32_t a) { return lean_uint32_neg(a); }
uint8_t lean_codegen_uint32_dec_eq(uint32_t a, uint32_t b) __asm__("lean_uint32_dec_eq");
uint8_t lean_codegen_uint32_dec_eq(uint32_t a, uint32_t b) { return lean_uint32_dec_eq(a, b); }
uint8_t lean_codegen_uint32_dec_lt(uint32_t a, uint32_t b) __asm__("lean_uint32_dec_lt");
uint8_t lean_codegen_uint32_dec_lt(uint32_t a, uint32_t b) { return lean_uint32_dec_lt(a, b); }
uint8_t lean_codegen_uint32_dec_le(uint32_t a, uint32_t b) __asm__("lean_uint32_dec_le");
uint8_t lean_codegen_uint32_dec_le(uint32_t a, uint32_t b) { return lean_uint32_dec_le(a, b); }

/* The UInt64 functions (uint64_functions of LeanRuntimeContracts.v). */
uint64_t lean_codegen_uint64_add(uint64_t a, uint64_t b) __asm__("lean_uint64_add");
uint64_t lean_codegen_uint64_add(uint64_t a, uint64_t b) { return lean_uint64_add(a, b); }
uint64_t lean_codegen_uint64_sub(uint64_t a, uint64_t b) __asm__("lean_uint64_sub");
uint64_t lean_codegen_uint64_sub(uint64_t a, uint64_t b) { return lean_uint64_sub(a, b); }
uint64_t lean_codegen_uint64_mul(uint64_t a, uint64_t b) __asm__("lean_uint64_mul");
uint64_t lean_codegen_uint64_mul(uint64_t a, uint64_t b) { return lean_uint64_mul(a, b); }
uint64_t lean_codegen_uint64_div(uint64_t a, uint64_t b) __asm__("lean_uint64_div");
uint64_t lean_codegen_uint64_div(uint64_t a, uint64_t b) { return lean_uint64_div(a, b); }
uint64_t lean_codegen_uint64_mod(uint64_t a, uint64_t b) __asm__("lean_uint64_mod");
uint64_t lean_codegen_uint64_mod(uint64_t a, uint64_t b) { return lean_uint64_mod(a, b); }
uint64_t lean_codegen_uint64_land(uint64_t a, uint64_t b) __asm__("lean_uint64_land");
uint64_t lean_codegen_uint64_land(uint64_t a, uint64_t b) { return lean_uint64_land(a, b); }
uint64_t lean_codegen_uint64_lor(uint64_t a, uint64_t b) __asm__("lean_uint64_lor");
uint64_t lean_codegen_uint64_lor(uint64_t a, uint64_t b) { return lean_uint64_lor(a, b); }
uint64_t lean_codegen_uint64_xor(uint64_t a, uint64_t b) __asm__("lean_uint64_xor");
uint64_t lean_codegen_uint64_xor(uint64_t a, uint64_t b) { return lean_uint64_xor(a, b); }
uint64_t lean_codegen_uint64_shift_left(uint64_t a, uint64_t b) __asm__("lean_uint64_shift_left");
uint64_t lean_codegen_uint64_shift_left(uint64_t a, uint64_t b) { return lean_uint64_shift_left(a, b); }
uint64_t lean_codegen_uint64_shift_right(uint64_t a, uint64_t b) __asm__("lean_uint64_shift_right");
uint64_t lean_codegen_uint64_shift_right(uint64_t a, uint64_t b) { return lean_uint64_shift_right(a, b); }
uint64_t lean_codegen_uint64_complement(uint64_t a) __asm__("lean_uint64_complement");
uint64_t lean_codegen_uint64_complement(uint64_t a) { return lean_uint64_complement(a); }
uint64_t lean_codegen_uint64_neg(uint64_t a) __asm__("lean_uint64_neg");
uint64_t lean_codegen_uint64_neg(uint64_t a) { return lean_uint64_neg(a); }
uint8_t lean_codegen_uint64_dec_eq(uint64_t a, uint64_t b) __asm__("lean_uint64_dec_eq");
uint8_t lean_codegen_uint64_dec_eq(uint64_t a, uint64_t b) { return lean_uint64_dec_eq(a, b); }
uint8_t lean_codegen_uint64_dec_lt(uint64_t a, uint64_t b) __asm__("lean_uint64_dec_lt");
uint8_t lean_codegen_uint64_dec_lt(uint64_t a, uint64_t b) { return lean_uint64_dec_lt(a, b); }
uint8_t lean_codegen_uint64_dec_le(uint64_t a, uint64_t b) __asm__("lean_uint64_dec_le");
uint8_t lean_codegen_uint64_dec_le(uint64_t a, uint64_t b) { return lean_uint64_dec_le(a, b); }
uint32_t lean_codegen_uint64_to_uint32(uint64_t a) __asm__("lean_uint64_to_uint32");
uint32_t lean_codegen_uint64_to_uint32(uint64_t a) { return lean_uint64_to_uint32(a); }

/* The USize functions (usize_functions of LeanRuntimeContracts.v). */
size_t lean_codegen_usize_add(size_t a, size_t b) __asm__("lean_usize_add");
size_t lean_codegen_usize_add(size_t a, size_t b) { return lean_usize_add(a, b); }
size_t lean_codegen_usize_sub(size_t a, size_t b) __asm__("lean_usize_sub");
size_t lean_codegen_usize_sub(size_t a, size_t b) { return lean_usize_sub(a, b); }
size_t lean_codegen_usize_mul(size_t a, size_t b) __asm__("lean_usize_mul");
size_t lean_codegen_usize_mul(size_t a, size_t b) { return lean_usize_mul(a, b); }
size_t lean_codegen_usize_div(size_t a, size_t b) __asm__("lean_usize_div");
size_t lean_codegen_usize_div(size_t a, size_t b) { return lean_usize_div(a, b); }
size_t lean_codegen_usize_mod(size_t a, size_t b) __asm__("lean_usize_mod");
size_t lean_codegen_usize_mod(size_t a, size_t b) { return lean_usize_mod(a, b); }
size_t lean_codegen_usize_land(size_t a, size_t b) __asm__("lean_usize_land");
size_t lean_codegen_usize_land(size_t a, size_t b) { return lean_usize_land(a, b); }
size_t lean_codegen_usize_lor(size_t a, size_t b) __asm__("lean_usize_lor");
size_t lean_codegen_usize_lor(size_t a, size_t b) { return lean_usize_lor(a, b); }
size_t lean_codegen_usize_xor(size_t a, size_t b) __asm__("lean_usize_xor");
size_t lean_codegen_usize_xor(size_t a, size_t b) { return lean_usize_xor(a, b); }
size_t lean_codegen_usize_shift_left(size_t a, size_t b) __asm__("lean_usize_shift_left");
size_t lean_codegen_usize_shift_left(size_t a, size_t b) { return lean_usize_shift_left(a, b); }
size_t lean_codegen_usize_shift_right(size_t a, size_t b) __asm__("lean_usize_shift_right");
size_t lean_codegen_usize_shift_right(size_t a, size_t b) { return lean_usize_shift_right(a, b); }
size_t lean_codegen_usize_complement(size_t a) __asm__("lean_usize_complement");
size_t lean_codegen_usize_complement(size_t a) { return lean_usize_complement(a); }
size_t lean_codegen_usize_neg(size_t a) __asm__("lean_usize_neg");
size_t lean_codegen_usize_neg(size_t a) { return lean_usize_neg(a); }
uint8_t lean_codegen_usize_dec_eq(size_t a, size_t b) __asm__("lean_usize_dec_eq");
uint8_t lean_codegen_usize_dec_eq(size_t a, size_t b) { return lean_usize_dec_eq(a, b); }
uint8_t lean_codegen_usize_dec_lt(size_t a, size_t b) __asm__("lean_usize_dec_lt");
uint8_t lean_codegen_usize_dec_lt(size_t a, size_t b) { return lean_usize_dec_lt(a, b); }
uint8_t lean_codegen_usize_dec_le(size_t a, size_t b) __asm__("lean_usize_dec_le");
uint8_t lean_codegen_usize_dec_le(size_t a, size_t b) { return lean_usize_dec_le(a, b); }
uint32_t lean_codegen_usize_to_uint32(size_t a) __asm__("lean_usize_to_uint32");
uint32_t lean_codegen_usize_to_uint32(size_t a) { return lean_usize_to_uint32(a); }

/* The UInt8 functions (uint8_functions of LeanRuntimeContracts.v). */
uint8_t lean_codegen_uint8_add(uint8_t a, uint8_t b) __asm__("lean_uint8_add");
uint8_t lean_codegen_uint8_add(uint8_t a, uint8_t b) { return lean_uint8_add(a, b); }
uint8_t lean_codegen_uint8_sub(uint8_t a, uint8_t b) __asm__("lean_uint8_sub");
uint8_t lean_codegen_uint8_sub(uint8_t a, uint8_t b) { return lean_uint8_sub(a, b); }
uint8_t lean_codegen_uint8_mul(uint8_t a, uint8_t b) __asm__("lean_uint8_mul");
uint8_t lean_codegen_uint8_mul(uint8_t a, uint8_t b) { return lean_uint8_mul(a, b); }
uint8_t lean_codegen_uint8_div(uint8_t a, uint8_t b) __asm__("lean_uint8_div");
uint8_t lean_codegen_uint8_div(uint8_t a, uint8_t b) { return lean_uint8_div(a, b); }
uint8_t lean_codegen_uint8_mod(uint8_t a, uint8_t b) __asm__("lean_uint8_mod");
uint8_t lean_codegen_uint8_mod(uint8_t a, uint8_t b) { return lean_uint8_mod(a, b); }
uint8_t lean_codegen_uint8_land(uint8_t a, uint8_t b) __asm__("lean_uint8_land");
uint8_t lean_codegen_uint8_land(uint8_t a, uint8_t b) { return lean_uint8_land(a, b); }
uint8_t lean_codegen_uint8_lor(uint8_t a, uint8_t b) __asm__("lean_uint8_lor");
uint8_t lean_codegen_uint8_lor(uint8_t a, uint8_t b) { return lean_uint8_lor(a, b); }
uint8_t lean_codegen_uint8_xor(uint8_t a, uint8_t b) __asm__("lean_uint8_xor");
uint8_t lean_codegen_uint8_xor(uint8_t a, uint8_t b) { return lean_uint8_xor(a, b); }
uint8_t lean_codegen_uint8_shift_left(uint8_t a, uint8_t b) __asm__("lean_uint8_shift_left");
uint8_t lean_codegen_uint8_shift_left(uint8_t a, uint8_t b) { return lean_uint8_shift_left(a, b); }
uint8_t lean_codegen_uint8_shift_right(uint8_t a, uint8_t b) __asm__("lean_uint8_shift_right");
uint8_t lean_codegen_uint8_shift_right(uint8_t a, uint8_t b) { return lean_uint8_shift_right(a, b); }
uint8_t lean_codegen_uint8_complement(uint8_t a) __asm__("lean_uint8_complement");
uint8_t lean_codegen_uint8_complement(uint8_t a) { return lean_uint8_complement(a); }
uint8_t lean_codegen_uint8_neg(uint8_t a) __asm__("lean_uint8_neg");
uint8_t lean_codegen_uint8_neg(uint8_t a) { return lean_uint8_neg(a); }
uint8_t lean_codegen_uint8_dec_eq(uint8_t a, uint8_t b) __asm__("lean_uint8_dec_eq");
uint8_t lean_codegen_uint8_dec_eq(uint8_t a, uint8_t b) { return lean_uint8_dec_eq(a, b); }
uint8_t lean_codegen_uint8_dec_lt(uint8_t a, uint8_t b) __asm__("lean_uint8_dec_lt");
uint8_t lean_codegen_uint8_dec_lt(uint8_t a, uint8_t b) { return lean_uint8_dec_lt(a, b); }
uint8_t lean_codegen_uint8_dec_le(uint8_t a, uint8_t b) __asm__("lean_uint8_dec_le");
uint8_t lean_codegen_uint8_dec_le(uint8_t a, uint8_t b) { return lean_uint8_dec_le(a, b); }
uint32_t lean_codegen_uint8_to_uint32(uint8_t a) __asm__("lean_uint8_to_uint32");
uint32_t lean_codegen_uint8_to_uint32(uint8_t a) { return lean_uint8_to_uint32(a); }

/* The UInt16 functions (uint16_functions of LeanRuntimeContracts.v). */
uint16_t lean_codegen_uint16_add(uint16_t a, uint16_t b) __asm__("lean_uint16_add");
uint16_t lean_codegen_uint16_add(uint16_t a, uint16_t b) { return lean_uint16_add(a, b); }
uint16_t lean_codegen_uint16_sub(uint16_t a, uint16_t b) __asm__("lean_uint16_sub");
uint16_t lean_codegen_uint16_sub(uint16_t a, uint16_t b) { return lean_uint16_sub(a, b); }
uint16_t lean_codegen_uint16_mul(uint16_t a, uint16_t b) __asm__("lean_uint16_mul");
uint16_t lean_codegen_uint16_mul(uint16_t a, uint16_t b) { return lean_uint16_mul(a, b); }
uint16_t lean_codegen_uint16_div(uint16_t a, uint16_t b) __asm__("lean_uint16_div");
uint16_t lean_codegen_uint16_div(uint16_t a, uint16_t b) { return lean_uint16_div(a, b); }
uint16_t lean_codegen_uint16_mod(uint16_t a, uint16_t b) __asm__("lean_uint16_mod");
uint16_t lean_codegen_uint16_mod(uint16_t a, uint16_t b) { return lean_uint16_mod(a, b); }
uint16_t lean_codegen_uint16_land(uint16_t a, uint16_t b) __asm__("lean_uint16_land");
uint16_t lean_codegen_uint16_land(uint16_t a, uint16_t b) { return lean_uint16_land(a, b); }
uint16_t lean_codegen_uint16_lor(uint16_t a, uint16_t b) __asm__("lean_uint16_lor");
uint16_t lean_codegen_uint16_lor(uint16_t a, uint16_t b) { return lean_uint16_lor(a, b); }
uint16_t lean_codegen_uint16_xor(uint16_t a, uint16_t b) __asm__("lean_uint16_xor");
uint16_t lean_codegen_uint16_xor(uint16_t a, uint16_t b) { return lean_uint16_xor(a, b); }
uint16_t lean_codegen_uint16_shift_left(uint16_t a, uint16_t b) __asm__("lean_uint16_shift_left");
uint16_t lean_codegen_uint16_shift_left(uint16_t a, uint16_t b) { return lean_uint16_shift_left(a, b); }
uint16_t lean_codegen_uint16_shift_right(uint16_t a, uint16_t b) __asm__("lean_uint16_shift_right");
uint16_t lean_codegen_uint16_shift_right(uint16_t a, uint16_t b) { return lean_uint16_shift_right(a, b); }
uint16_t lean_codegen_uint16_complement(uint16_t a) __asm__("lean_uint16_complement");
uint16_t lean_codegen_uint16_complement(uint16_t a) { return lean_uint16_complement(a); }
uint16_t lean_codegen_uint16_neg(uint16_t a) __asm__("lean_uint16_neg");
uint16_t lean_codegen_uint16_neg(uint16_t a) { return lean_uint16_neg(a); }
uint8_t lean_codegen_uint16_dec_eq(uint16_t a, uint16_t b) __asm__("lean_uint16_dec_eq");
uint8_t lean_codegen_uint16_dec_eq(uint16_t a, uint16_t b) { return lean_uint16_dec_eq(a, b); }
uint8_t lean_codegen_uint16_dec_lt(uint16_t a, uint16_t b) __asm__("lean_uint16_dec_lt");
uint8_t lean_codegen_uint16_dec_lt(uint16_t a, uint16_t b) { return lean_uint16_dec_lt(a, b); }
uint8_t lean_codegen_uint16_dec_le(uint16_t a, uint16_t b) __asm__("lean_uint16_dec_le");
uint8_t lean_codegen_uint16_dec_le(uint16_t a, uint16_t b) { return lean_uint16_dec_le(a, b); }
uint32_t lean_codegen_uint16_to_uint32(uint16_t a) __asm__("lean_uint16_to_uint32");
uint32_t lean_codegen_uint16_to_uint32(uint16_t a) { return lean_uint16_to_uint32(a); }

/* lean.h declares this function with result type bool. Its Clight signature
   is [Xptr ---> Xbool], and CompCert 3.18 on x86-64 reads the whole of %eax
   after the call without normalizing it (x86/Conventions1.v,
   return_value_needs_normalization is false for Xbool), while a bool result
   compiled by gcc defines only %al. The definition therefore returns an
   unsigned int, which is 0 or 1 in all of %eax. */
unsigned lean_codegen_io_result_is_error(b_lean_obj_arg r) __asm__("lean_io_result_is_error");
unsigned lean_codegen_io_result_is_error(b_lean_obj_arg r) { return lean_io_result_is_error(r) ? 1u : 0u; }
