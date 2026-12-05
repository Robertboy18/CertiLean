#include <stddef.h>
#include <stdint.h>

typedef struct lean_object lean_object;
typedef lean_object * lean_obj_res;

#define LEAN_LIKELY(x) (x)
#define LEAN_MAX_SMALL_NAT (SIZE_MAX >> 1)

extern lean_obj_res lean_big_usize_to_nat(size_t n);

static inline lean_object * lean_box(size_t n) {
    return (lean_object *)(((size_t)n << 1) | 1);
}

static inline lean_obj_res lean_usize_to_nat(size_t n) {
    if (LEAN_LIKELY(n <= LEAN_MAX_SMALL_NAT))
        return lean_box(n);
    else
        return lean_big_usize_to_nat(n);
}

static inline lean_obj_res lean_unsigned_to_nat(unsigned n) {
    return lean_usize_to_nat(n);
}

lean_obj_res leancodegen_literal_nat_probe(unsigned n) {
    return lean_unsigned_to_nat(n);
}
