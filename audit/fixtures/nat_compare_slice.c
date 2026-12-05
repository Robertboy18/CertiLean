#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

typedef struct lean_object lean_object;
typedef lean_object * b_lean_obj_arg;

#define LEAN_LIKELY(x) (x)

extern uint8_t lean_is_scalar(lean_object * o);

extern bool lean_nat_big_eq(lean_object * a1, lean_object * a2);
extern bool lean_nat_big_le(lean_object * a1, lean_object * a2);
extern bool lean_nat_big_lt(lean_object * a1, lean_object * a2);

static inline bool lean_nat_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        return a1 == a2;
    } else {
        return lean_nat_big_eq(a1, a2);
    }
}

static inline uint8_t lean_nat_dec_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    return lean_nat_eq(a1, a2);
}

static inline bool lean_nat_le(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        return a1 <= a2;
    } else {
        return lean_nat_big_le(a1, a2);
    }
}

static inline uint8_t lean_nat_dec_le(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    return lean_nat_le(a1, a2);
}

static inline bool lean_nat_lt(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(lean_is_scalar(a1) && lean_is_scalar(a2))) {
        return a1 < a2;
    } else {
        return lean_nat_big_lt(a1, a2);
    }
}

static inline uint8_t lean_nat_dec_lt(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    return lean_nat_lt(a1, a2);
}

uint8_t leancodegen_nat_compare_probe(lean_object * a, lean_object * b) {
    return lean_nat_dec_eq(a, b) + lean_nat_dec_le(a, b) + lean_nat_dec_lt(a, b);
}
