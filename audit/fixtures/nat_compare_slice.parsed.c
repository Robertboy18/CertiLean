extern void __builtin_debug(int kind, ...);

typedef unsigned char __uint8_t;

typedef __uint8_t uint8_t;

struct lean_object;

typedef struct lean_object lean_object__1;

typedef lean_object__1 * b_lean_obj_arg;

extern uint8_t lean_is_scalar(lean_object__1 * o);

extern _Bool lean_nat_big_eq(lean_object__1 * a1, lean_object__1 * a2);

extern _Bool lean_nat_big_le(lean_object__1 * a1, lean_object__1 * a2);

extern _Bool lean_nat_big_lt(lean_object__1 * a1, lean_object__1 * a2);

inline static _Bool lean_nat_eq(b_lean_obj_arg a1, b_lean_obj_arg a2)
{
  if (lean_is_scalar(a1) && lean_is_scalar(a2)) {
    return a1 == a2;
  } else {
    return lean_nat_big_eq(a1, a2);
  }
}

inline static uint8_t lean_nat_dec_eq(b_lean_obj_arg a1, b_lean_obj_arg a2)
{
  return lean_nat_eq(a1, a2);
}

inline static _Bool lean_nat_le(b_lean_obj_arg a1, b_lean_obj_arg a2)
{
  if (lean_is_scalar(a1) && lean_is_scalar(a2)) {
    return a1 <= a2;
  } else {
    return lean_nat_big_le(a1, a2);
  }
}

inline static uint8_t lean_nat_dec_le(b_lean_obj_arg a1, b_lean_obj_arg a2)
{
  return lean_nat_le(a1, a2);
}

inline static _Bool lean_nat_lt(b_lean_obj_arg a1, b_lean_obj_arg a2)
{
  if (lean_is_scalar(a1) && lean_is_scalar(a2)) {
    return a1 < a2;
  } else {
    return lean_nat_big_lt(a1, a2);
  }
}

inline static uint8_t lean_nat_dec_lt(b_lean_obj_arg a1, b_lean_obj_arg a2)
{
  return lean_nat_lt(a1, a2);
}

uint8_t leancodegen_nat_compare_probe(lean_object__1 * a, lean_object__1 * b)
{
  return lean_nat_dec_eq(a, b) + lean_nat_dec_le(a, b)
           + lean_nat_dec_lt(a, b);
}


