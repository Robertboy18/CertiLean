#define NDEBUG
#include <assert.h>
#include <stddef.h>
#include <stdint.h>

typedef struct lean_object lean_object;
typedef lean_object * b_lean_obj_arg;

extern uint8_t lean_is_scalar(lean_object * o);

extern size_t lean_unbox(lean_object * o);

static inline int64_t lean_scalar_to_int64(b_lean_obj_arg a) {
    assert(lean_is_scalar(a));
    if (sizeof(void*) == 8)
        return (int)((unsigned)lean_unbox(a)); /* NOLINT */
    else
        return ((int)((size_t)a)) >> 1; /* NOLINT */
}

extern int8_t lean_int8_of_big_int(b_lean_obj_arg a);
static inline uint8_t lean_int8_of_int(b_lean_obj_arg a) {
    int8_t res;

    if (lean_is_scalar(a)) {
        res = (int8_t)lean_scalar_to_int64(a);
    } else {
        res = lean_int8_of_big_int(a);
    }

    return (uint8_t)res;
}
extern int16_t lean_int16_of_big_int(b_lean_obj_arg a);
static inline uint16_t lean_int16_of_int(b_lean_obj_arg a) {
    int16_t res;

    if (lean_is_scalar(a)) {
        res = (int16_t)lean_scalar_to_int64(a);
    } else {
        res = lean_int16_of_big_int(a);
    }

    return (uint16_t)res;
}
extern int32_t lean_int32_of_big_int(b_lean_obj_arg a);
static inline uint32_t lean_int32_of_int(b_lean_obj_arg a) {
    int32_t res;

    if (lean_is_scalar(a)) {
        res = (int32_t)lean_scalar_to_int64(a);
    } else {
        res = lean_int32_of_big_int(a);
    }

    return (uint32_t)res;
}
extern int64_t lean_int64_of_big_int(b_lean_obj_arg a);
static inline uint64_t lean_int64_of_int(b_lean_obj_arg a) {
    int64_t res;

    if (lean_is_scalar(a)) {
        res = lean_scalar_to_int64(a);
    } else {
        res = lean_int64_of_big_int(a);
    }

    return (uint64_t)res;
}
extern ptrdiff_t lean_isize_of_big_int(b_lean_obj_arg a);
static inline size_t lean_isize_of_int(b_lean_obj_arg a) {
    ptrdiff_t res;

    if (lean_is_scalar(a)) {
        res = (ptrdiff_t)lean_scalar_to_int64(a);
    } else {
        res = lean_isize_of_big_int(a);
    }

    return (size_t)res;
}

uint64_t leancodegen_int_of_int_probe(lean_object * a) {
    return lean_int8_of_int(a) + lean_int16_of_int(a) + lean_int32_of_int(a)
        + lean_int64_of_int(a) + lean_isize_of_int(a);
}
