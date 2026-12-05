#include <stddef.h>
#include <stdint.h>

/*
Release-preprocessed slice of Lean 4.35.0's lean/lean.h used by generated
`reset` expressions, with audit/compcert/lean_is_scalar_adapted.patch
applied. CompCert's preprocessor configuration does not define `__GNUC__`,
release mode removes the source assertions, and `LEAN_TSAN` is undefined
outside ThreadSanitizer builds, so the reference-count helpers are plain field
accesses. The derived files are generated with -DLEAN_COMPCERT: lean_is_scalar
is then only declared, and CompCert emits it as EF_external "lean_is_scalar".
*/

#define LEAN_LIKELY(x) (x)
#define LEAN_ALWAYS_INLINE
#define LEAN_EXPORT

typedef struct {
    int      m_rc;
    unsigned m_cs_sz:16;
    unsigned m_other:8;
    unsigned m_tag:8;
} lean_object;

typedef lean_object * b_lean_obj_arg;

typedef struct {
    lean_object   m_header;
    lean_object * m_objs[];
} lean_ctor_object;

#ifdef LEAN_COMPCERT
LEAN_EXPORT uint8_t lean_is_scalar(lean_object * o);
#else
static inline LEAN_ALWAYS_INLINE uint8_t lean_is_scalar(lean_object * o) { return ((size_t)(o) & 1) == 1; }
#endif

static inline lean_object * lean_box(size_t n) {
    return (lean_object*)(((size_t)(n) << 1) | 1);
}

static inline int lean_internal_get_rc(lean_object* o) {
    return o->m_rc;
}

static inline void lean_internal_sub_rc(lean_object* o, int sub) {
    o->m_rc -= sub;
}

extern void lean_dec_ref_cold(lean_object * o);

static inline void lean_dec_ref(lean_object * o) {
    if (LEAN_LIKELY(lean_internal_get_rc(o) > 1)) {
        lean_internal_sub_rc(o, 1);
    } else if (lean_internal_get_rc(o) != 0) {
        lean_dec_ref_cold(o);
    }
}

static inline void lean_dec(lean_object * o) {
    if (!lean_is_scalar(o)) lean_dec_ref(o);
}

static inline lean_ctor_object * lean_to_ctor(lean_object * o) {
    return (lean_ctor_object*)(o);
}

static inline lean_object ** lean_ctor_obj_cptr(lean_object * o) {
    return lean_to_ctor(o)->m_objs;
}

static inline void lean_ctor_release(b_lean_obj_arg o, unsigned i) {
    lean_object ** objs = lean_ctor_obj_cptr(o);
    lean_dec(objs[i]);
    objs[i] = lean_box(0);
}

void leancodegen_ctor_release_probe(b_lean_obj_arg object, unsigned index) {
    lean_ctor_release(object, index);
}
