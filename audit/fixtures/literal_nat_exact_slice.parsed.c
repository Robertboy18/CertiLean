extern void __builtin_debug(int kind, ...);

typedef unsigned long size_t;

struct lean_object;

typedef struct lean_object lean_object__1;

typedef lean_object__1 * lean_obj_res;

extern lean_obj_res lean_big_usize_to_nat(size_t n);

inline static lean_object__1 * lean_box(size_t n)
{
  return (lean_object__1 *) ((size_t) n << 1 | 1);
}

inline static lean_obj_res lean_usize_to_nat(size_t n)
{
  if (n <= 18446744073709551615UL >> 1) {
    return lean_box(n);
  } else {
    return lean_big_usize_to_nat(n);
  }
}

inline static lean_obj_res lean_unsigned_to_nat(unsigned int n)
{
  return lean_usize_to_nat(n);
}

lean_obj_res leancodegen_literal_nat_probe(unsigned int n)
{
  return lean_unsigned_to_nat(n);
}


