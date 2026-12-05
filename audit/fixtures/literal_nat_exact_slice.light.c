extern unsigned int __compcert_va_int32(void *);
extern unsigned long long __compcert_va_int64(void *);
extern double __compcert_va_float64(void *);
extern void *__compcert_va_composite(void *, unsigned long long);
extern long long __compcert_i64_dtos(double);
extern unsigned long long __compcert_i64_dtou(double);
extern double __compcert_i64_stod(long long);
extern double __compcert_i64_utod(unsigned long long);
extern float __compcert_i64_stof(long long);
extern float __compcert_i64_utof(unsigned long long);
extern long long __compcert_i64_sdiv(long long, long long);
extern unsigned long long __compcert_i64_udiv(unsigned long long, unsigned long long);
extern long long __compcert_i64_smod(long long, long long);
extern unsigned long long __compcert_i64_umod(unsigned long long, unsigned long long);
extern long long __compcert_i64_shl(long long, int);
extern unsigned long long __compcert_i64_shr(unsigned long long, int);
extern long long __compcert_i64_sar(long long, int);
extern long long __compcert_i64_smulh(long long, long long);
extern unsigned long long __compcert_i64_umulh(unsigned long long, unsigned long long);
extern void __builtin_debug(int, ...);
extern struct lean_object *lean_big_usize_to_nat(unsigned long long);
struct lean_object *lean_box(unsigned long long);
struct lean_object *lean_usize_to_nat(unsigned long long);
struct lean_object *lean_unsigned_to_nat(unsigned int);
struct lean_object *leancodegen_literal_nat_probe(unsigned int);
struct lean_object *lean_box(unsigned long long n)
{
  return (struct lean_object *) ((unsigned long long) n << 1 | 1);
}

struct lean_object *lean_usize_to_nat(unsigned long long n)
{
  register struct lean_object *$66;
  register struct lean_object *$65;
  if (n <= 18446744073709551615LLU >> 1) {
    $65 = lean_box(n);
    return $65;
  } else {
    $66 = lean_big_usize_to_nat(n);
    return $66;
  }
}

struct lean_object *lean_unsigned_to_nat(unsigned int n)
{
  register struct lean_object *$65;
  $65 = lean_usize_to_nat(n);
  return $65;
}

struct lean_object *leancodegen_literal_nat_probe(unsigned int n)
{
  register struct lean_object *$65;
  $65 = lean_unsigned_to_nat(n);
  return $65;
}


