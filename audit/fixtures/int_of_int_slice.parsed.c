extern void __builtin_debug(int kind, ...);

typedef unsigned long size_t;

typedef long ptrdiff_t;

typedef signed char __int8_t;

typedef unsigned char __uint8_t;

typedef short __int16_t;

typedef unsigned short __uint16_t;

typedef int __int32_t;

typedef unsigned int __uint32_t;

typedef long __int64_t;

typedef unsigned long __uint64_t;

typedef __int8_t int8_t;

typedef __int16_t int16_t;

typedef __int32_t int32_t;

typedef __int64_t int64_t;

typedef __uint8_t uint8_t;

typedef __uint16_t uint16_t;

typedef __uint32_t uint32_t;

typedef __uint64_t uint64_t;

struct lean_object;

typedef struct lean_object lean_object__1;

typedef lean_object__1 * b_lean_obj_arg;

extern uint8_t lean_is_scalar(lean_object__1 * o);

extern size_t lean_unbox(lean_object__1 * o);

inline static int64_t lean_scalar_to_int64(b_lean_obj_arg a)
{
  (void) 0;
  if (sizeof(void *) == 8) {
    return (int) (unsigned int) lean_unbox(a);
  } else {
    return (int) (size_t) a >> 1;
  }
}

extern int8_t lean_int8_of_big_int(b_lean_obj_arg a);

inline static uint8_t lean_int8_of_int(b_lean_obj_arg a)
{
  int8_t res;
  if (lean_is_scalar(a)) {
    res = (int8_t) lean_scalar_to_int64(a);
  } else {
    res = lean_int8_of_big_int(a);
  }
  return (uint8_t) res;
}

extern int16_t lean_int16_of_big_int(b_lean_obj_arg a);

inline static uint16_t lean_int16_of_int(b_lean_obj_arg a)
{
  int16_t res;
  if (lean_is_scalar(a)) {
    res = (int16_t) lean_scalar_to_int64(a);
  } else {
    res = lean_int16_of_big_int(a);
  }
  return (uint16_t) res;
}

extern int32_t lean_int32_of_big_int(b_lean_obj_arg a);

inline static uint32_t lean_int32_of_int(b_lean_obj_arg a)
{
  int32_t res;
  if (lean_is_scalar(a)) {
    res = (int32_t) lean_scalar_to_int64(a);
  } else {
    res = lean_int32_of_big_int(a);
  }
  return (uint32_t) res;
}

extern int64_t lean_int64_of_big_int(b_lean_obj_arg a);

inline static uint64_t lean_int64_of_int(b_lean_obj_arg a)
{
  int64_t res;
  if (lean_is_scalar(a)) {
    res = lean_scalar_to_int64(a);
  } else {
    res = lean_int64_of_big_int(a);
  }
  return (uint64_t) res;
}

extern ptrdiff_t lean_isize_of_big_int(b_lean_obj_arg a);

inline static size_t lean_isize_of_int(b_lean_obj_arg a)
{
  ptrdiff_t res;
  if (lean_is_scalar(a)) {
    res = (ptrdiff_t) lean_scalar_to_int64(a);
  } else {
    res = lean_isize_of_big_int(a);
  }
  return (size_t) res;
}

uint64_t leancodegen_int_of_int_probe(lean_object__1 * a)
{
  return lean_int8_of_int(a) + lean_int16_of_int(a) + lean_int32_of_int(a)
           + lean_int64_of_int(a) + lean_isize_of_int(a);
}


