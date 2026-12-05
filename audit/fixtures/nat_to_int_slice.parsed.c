extern void __builtin_debug(int kind, ...);

typedef unsigned long size_t;

typedef unsigned char __uint8_t;

typedef __uint8_t uint8_t;

struct lean_object;

typedef struct lean_object lean_object__1;

typedef lean_object__1 * lean_obj_arg;

typedef lean_object__1 * lean_obj_res;

extern uint8_t lean_is_scalar(lean_object__1 * o);

inline static size_t lean_unbox(lean_object__1 * o)
{
  return (size_t) o >> 1;
}

extern lean_object__1 * lean_big_size_t_to_int(size_t n);

inline static lean_obj_res lean_nat_to_int(lean_obj_arg a)
{
  size_t v;
  if (lean_is_scalar(a)) {
    v = lean_unbox(a);
    if (v <= (sizeof(void *) == 8 ? 0x7fffffff : 0x7fffffff >> 1)) {
      return a;
    } else {
      return lean_big_size_t_to_int(v);
    }
  } else {
    return a;
  }
}

lean_object__1 * leancodegen_nat_to_int_probe(lean_object__1 * a)
{
  return lean_nat_to_int(a);
}


