extern void __builtin_debug(int kind, ...);

typedef unsigned long size_t;

typedef unsigned char __uint8_t;

typedef short __int16_t;

typedef unsigned short __uint16_t;

typedef unsigned int __uint32_t;

typedef unsigned long __uint64_t;

typedef __int16_t int16_t;

typedef __uint8_t uint8_t;

typedef __uint16_t uint16_t;

typedef __uint32_t uint32_t;

typedef __uint64_t uint64_t;

struct lean_object;

typedef struct lean_object lean_object__1;

typedef lean_object__1 * b_lean_obj_arg;

extern uint8_t lean_is_scalar(lean_object__1 * o);

extern size_t lean_unbox(lean_object__1 * o);

extern uint8_t lean_uint8_of_big_nat(b_lean_obj_arg a);

inline static uint8_t lean_uint8_of_nat(b_lean_obj_arg a)
{
  return lean_is_scalar(a) ? (uint8_t) lean_unbox(a)
           : lean_uint8_of_big_nat(a);
}

extern uint16_t lean_uint16_of_big_nat(b_lean_obj_arg a);

inline static uint16_t lean_uint16_of_nat(b_lean_obj_arg a)
{
  return lean_is_scalar(a) ? (int16_t) lean_unbox(a)
           : lean_uint16_of_big_nat(a);
}

extern uint32_t lean_uint32_of_big_nat(b_lean_obj_arg a);

inline static uint32_t lean_uint32_of_nat(b_lean_obj_arg a)
{
  return lean_is_scalar(a) ? (uint32_t) lean_unbox(a)
           : lean_uint32_of_big_nat(a);
}

extern uint64_t lean_uint64_of_big_nat(b_lean_obj_arg a);

inline static uint64_t lean_uint64_of_nat(b_lean_obj_arg a)
{
  return lean_is_scalar(a) ? (uint64_t) lean_unbox(a)
           : lean_uint64_of_big_nat(a);
}

extern size_t lean_usize_of_big_nat(b_lean_obj_arg a);

inline static size_t lean_usize_of_nat(b_lean_obj_arg a)
{
  return lean_is_scalar(a) ? lean_unbox(a) : lean_usize_of_big_nat(a);
}

uint64_t leancodegen_uint_of_nat_probe(lean_object__1 * a)
{
  return lean_uint8_of_nat(a) + lean_uint16_of_nat(a) + lean_uint32_of_nat(a)
           + lean_uint64_of_nat(a) + lean_usize_of_nat(a);
}


