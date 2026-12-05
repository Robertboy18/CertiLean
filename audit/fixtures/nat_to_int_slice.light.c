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
extern unsigned char lean_is_scalar(struct lean_object *);
unsigned long long lean_unbox(struct lean_object *);
extern struct lean_object *lean_big_size_t_to_int(unsigned long long);
struct lean_object *lean_nat_to_int(struct lean_object *);
struct lean_object *leancodegen_nat_to_int_probe(struct lean_object *);
unsigned long long lean_unbox(struct lean_object *o)
{
  return (unsigned long long) o >> 1;
}

struct lean_object *lean_nat_to_int(struct lean_object *a)
{
  unsigned long long v;
  register unsigned char $70;
  register int $69;
  register struct lean_object *$68;
  register unsigned long long $67;
  $70 = lean_is_scalar(a);
  if ($70) {
    $67 = lean_unbox(a);
    v = $67;
    if (sizeof(void *) == 8) {
      $69 = (int) 2147483647;
    } else {
      $69 = (int) (2147483647 >> 1);
    }
    if (v <= $69) {
      return a;
    } else {
      $68 = lean_big_size_t_to_int(v);
      return $68;
    }
  } else {
    return a;
  }
}

struct lean_object *leancodegen_nat_to_int_probe(struct lean_object *a)
{
  register struct lean_object *$67;
  $67 = lean_nat_to_int(a);
  return $67;
}


