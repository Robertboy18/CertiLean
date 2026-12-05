extern void __builtin_debug(int kind, ...);

typedef unsigned long size_t;

struct lean_object;

typedef struct lean_object lean_object__1;

typedef lean_object__1 * lean_obj_arg;

typedef lean_object__1 * lean_obj_res;

extern lean_object__1 * lean_alloc_ctor(unsigned int tag,
                                        unsigned int num_objs,
                                        unsigned int scalar_sz);

extern void lean_ctor_set(lean_object__1 * object, unsigned int index,
                          lean_object__1 * value);

inline static lean_object__1 * lean_box(size_t n)
{
  return (lean_object__1 *) ((size_t) n << 1 | 1);
}

inline static lean_obj_res lean_io_result_mk_ok(lean_obj_arg value)
{
  lean_object__1 * result;
  result = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(result, 0, value);
  return result;
}

static _Bool initialized = 0;

lean_obj_res leancodegen_initializer_success(unsigned char builtin)
{
  if (initialized) {
    return lean_io_result_mk_ok(lean_box(0));
  }
  initialized = 1;
  return lean_io_result_mk_ok(lean_box(0));
}


