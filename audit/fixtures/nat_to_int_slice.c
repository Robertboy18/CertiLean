#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
#include <limits.h>

typedef struct lean_object lean_object;
typedef lean_object * lean_obj_arg;
typedef lean_object * lean_obj_res;

#define LEAN_MAX_SMALL_INT (sizeof(void*) == 8 ? INT_MAX : (INT_MAX >> 1))

extern uint8_t lean_is_scalar(lean_object * o);

static inline size_t lean_unbox(lean_object * o) { return (size_t)(o) >> 1; }

extern lean_object * lean_big_size_t_to_int(size_t n);

static inline lean_obj_res lean_nat_to_int(lean_obj_arg a) {
    if (lean_is_scalar(a)) {
        size_t v = lean_unbox(a);
        if (v <= LEAN_MAX_SMALL_INT)
            return a;
        else
            return lean_big_size_t_to_int(v);
    } else {
        return a;
    }
}

lean_object * leancodegen_nat_to_int_probe(lean_object * a) {
    return lean_nat_to_int(a);
}
