#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct lean_object lean_object;
typedef lean_object * lean_obj_arg;
typedef lean_object * lean_obj_res;

extern lean_object * lean_alloc_ctor(unsigned tag, unsigned num_objs,
                                    unsigned scalar_sz);
extern void lean_ctor_set(lean_object * object, unsigned index,
                          lean_object * value);

static inline lean_object * lean_box(size_t n) {
    return (lean_object *)(((size_t)n << 1) | 1);
}

static inline lean_obj_res lean_io_result_mk_ok(lean_obj_arg value) {
    lean_object * result = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(result, 0, value);
    return result;
}

lean_obj_res leancodegen_initializer_success(unsigned char builtin) {
    static bool initialized = false;
    if (initialized) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    initialized = true;
    return lean_io_result_mk_ok(lean_box(0));
}
