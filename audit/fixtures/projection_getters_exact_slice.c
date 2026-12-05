#include <stddef.h>
#include <stdint.h>

/*
Release-preprocessed slice of Lean 4.35.0's lean/lean.h. The production
release modes define NDEBUG, so the source assertions have no Clight
statements.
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

static inline lean_ctor_object * lean_to_ctor(lean_object * o) {
    return (lean_ctor_object*)(o);
}

static inline lean_object ** lean_ctor_obj_cptr(lean_object * o) {
    return lean_to_ctor(o)->m_objs;
}

static inline b_lean_obj_res lean_ctor_get(
    b_lean_obj_arg o,
    unsigned i) {
    return lean_ctor_obj_cptr(o)[i];
}

static inline size_t lean_ctor_get_usize(
    b_lean_obj_arg o,
    unsigned i) {
    return *((size_t*)(lean_ctor_obj_cptr(o) + i));
}

static inline uint8_t lean_ctor_get_uint8(
    b_lean_obj_arg o,
    unsigned offset) {
    return *((uint8_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

static inline uint16_t lean_ctor_get_uint16(
    b_lean_obj_arg o,
    unsigned offset) {
    return *((uint16_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

static inline uint32_t lean_ctor_get_uint32(
    b_lean_obj_arg o,
    unsigned offset) {
    return *((uint32_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

static inline uint64_t lean_ctor_get_uint64(
    b_lean_obj_arg o,
    unsigned offset) {
    return *((uint64_t*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

static inline double lean_ctor_get_float(
    b_lean_obj_arg o,
    unsigned offset) {
    return *((double*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

static inline float lean_ctor_get_float32(
    b_lean_obj_arg o,
    unsigned offset) {
    return *((float*)((uint8_t*)(lean_ctor_obj_cptr(o)) + offset));
}

b_lean_obj_res leancodegen_object_projection_probe(
    b_lean_obj_arg object,
    unsigned index) {
    return lean_ctor_get(object, index);
}

size_t leancodegen_usize_projection_probe(
    b_lean_obj_arg object,
    unsigned index) {
    return lean_ctor_get_usize(object, index);
}

double leancodegen_float_projection_probe(
    b_lean_obj_arg object,
    unsigned offset) {
    return lean_ctor_get_float(object, offset);
}

float leancodegen_float32_projection_probe(
    b_lean_obj_arg object,
    unsigned offset) {
    return lean_ctor_get_float32(object, offset);
}

uint8_t leancodegen_uint8_projection_probe(
    b_lean_obj_arg object,
    unsigned offset) {
    return lean_ctor_get_uint8(object, offset);
}

uint16_t leancodegen_uint16_projection_probe(
    b_lean_obj_arg object,
    unsigned offset) {
    return lean_ctor_get_uint16(object, offset);
}

uint32_t leancodegen_uint32_projection_probe(
    b_lean_obj_arg object,
    unsigned offset) {
    return lean_ctor_get_uint32(object, offset);
}

uint64_t leancodegen_uint64_projection_probe(
    b_lean_obj_arg object,
    unsigned offset) {
    return lean_ctor_get_uint64(object, offset);
}
