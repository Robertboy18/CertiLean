#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/*
Release-preprocessed slice of Lean 4.35.0's lean/lean.h for the three
generated-main helpers that are implemented in the header. Production
release modes define NDEBUG, so the assertion in
lean_io_result_get_value contributes no Clight statement. The derived files
are generated with -DLEAN_COMPCERT, the configuration of the generated-main
header model; none of these helpers calls lean_is_scalar, so
lean_is_scalar_adapted.patch leaves the slice unchanged.
*/

typedef struct {
    int      m_rc;
    unsigned m_cs_sz:16;
    unsigned m_other:8;
    unsigned m_tag:8;
} lean_object;

typedef lean_object * b_lean_obj_arg;
typedef lean_object * b_lean_obj_res;

typedef struct {
    lean_object   m_header;
    lean_object * m_objs[];
} lean_ctor_object;

static inline size_t lean_unbox(b_lean_obj_arg o) {
    return (size_t)(o) >> 1;
}

static inline uint8_t lean_ptr_tag(b_lean_obj_arg o) {
    return o->m_tag;
}

static inline lean_ctor_object * lean_to_ctor(b_lean_obj_arg o) {
    return (lean_ctor_object*)(o);
}

static inline lean_object ** lean_ctor_obj_cptr(b_lean_obj_arg o) {
    return lean_to_ctor(o)->m_objs;
}

static inline b_lean_obj_res lean_ctor_get(
    b_lean_obj_arg o,
    unsigned i) {
    return lean_ctor_obj_cptr(o)[i];
}

static inline uint32_t lean_ctor_get_uint32(
    b_lean_obj_arg o,
    unsigned offset) {
    return *((uint32_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

static inline uint32_t lean_unbox_uint32(b_lean_obj_arg o) {
    if (sizeof(void*) == 4) return lean_ctor_get_uint32(o, 0);
    else return lean_unbox(o);
}

static inline bool lean_io_result_is_ok(b_lean_obj_arg r) {
    return lean_ptr_tag(r) == 0;
}

static inline b_lean_obj_res lean_io_result_get_value(b_lean_obj_arg r) {
    return lean_ctor_get(r, 0);
}

uint32_t leancodegen_unbox_uint32_probe(b_lean_obj_arg object) {
    return lean_unbox_uint32(object);
}

bool leancodegen_io_result_is_ok_probe(b_lean_obj_arg result) {
    return lean_io_result_is_ok(result);
}

b_lean_obj_res leancodegen_io_result_get_value_probe(b_lean_obj_arg result) {
    return lean_io_result_get_value(result);
}
