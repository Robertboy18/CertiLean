#include <stdbool.h>
#include <stdint.h>

/*
Release-preprocessed slice of Lean 4.35.0's lean/lean.h used by the
production `isShared` lowering. `LEAN_TSAN` is undefined outside
ThreadSanitizer builds, so `lean_internal_get_rc` is the plain field read.
*/

typedef struct {
    int      m_rc;
    unsigned m_cs_sz:16;
    unsigned m_other:8;
    unsigned m_tag:8;
} lean_object;

static inline int lean_internal_get_rc(lean_object* o) {
    return o->m_rc;
}

static inline bool lean_is_st(lean_object * o) {
    return lean_internal_get_rc(o) > 0;
}

static inline bool lean_is_exclusive(lean_object * o) {
    if (lean_is_st(o)) {
        return lean_internal_get_rc(o) == 1;
    } else {
        return false;
    }
}

uint8_t leancodegen_is_shared_probe(lean_object * object) {
    return !lean_is_exclusive(object);
}
