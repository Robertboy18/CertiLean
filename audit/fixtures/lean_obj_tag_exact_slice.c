#include <stddef.h>
#include <stdint.h>

/*
Release-preprocessed slice of Lean 4.35.0's lean/lean.h used by
`lean_obj_tag`, with audit/compcert/lean_is_scalar_adapted.patch applied.
The derived files are generated with -DLEAN_COMPCERT: lean_is_scalar is then
only declared, and CompCert emits it as EF_external "lean_is_scalar".
*/

#define LEAN_ALWAYS_INLINE
#define LEAN_EXPORT

typedef struct {
    int      m_rc;
    unsigned m_cs_sz:16;
    unsigned m_other:8;
    unsigned m_tag:8;
} lean_object;

#ifdef LEAN_COMPCERT
LEAN_EXPORT uint8_t lean_is_scalar(lean_object * o);
#else
static inline LEAN_ALWAYS_INLINE uint8_t lean_is_scalar(lean_object * o) { return ((size_t)(o) & 1) == 1; }
#endif
static inline size_t lean_unbox(lean_object * o) { return (size_t)(o) >> 1; }

static inline uint8_t lean_ptr_tag(lean_object * o) {
    return o->m_tag;
}

static inline unsigned lean_obj_tag(lean_object * o) {
    if (lean_is_scalar(o)) return lean_unbox(o); else return lean_ptr_tag(o);
}

unsigned leancodegen_lean_obj_tag_probe(lean_object *object) {
    return lean_obj_tag(object);
}
