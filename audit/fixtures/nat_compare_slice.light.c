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
extern _Bool lean_nat_big_eq(struct lean_object *, struct lean_object *);
extern _Bool lean_nat_big_le(struct lean_object *, struct lean_object *);
extern _Bool lean_nat_big_lt(struct lean_object *, struct lean_object *);
_Bool lean_nat_eq(struct lean_object *, struct lean_object *);
unsigned char lean_nat_dec_eq(struct lean_object *, struct lean_object *);
_Bool lean_nat_le(struct lean_object *, struct lean_object *);
unsigned char lean_nat_dec_le(struct lean_object *, struct lean_object *);
_Bool lean_nat_lt(struct lean_object *, struct lean_object *);
unsigned char lean_nat_dec_lt(struct lean_object *, struct lean_object *);
unsigned char leancodegen_nat_compare_probe(struct lean_object *, struct lean_object *);
_Bool lean_nat_eq(struct lean_object *a1, struct lean_object *a2)
{
  register unsigned char $77;
  register int $76;
  register unsigned char $75;
  register _Bool $74;
  $75 = lean_is_scalar(a1);
  if ($75) {
    $77 = lean_is_scalar(a2);
    $76 = (_Bool) $77;
  } else {
    $76 = 0;
  }
  if ($76) {
    return a1 == a2;
  } else {
    $74 = lean_nat_big_eq(a1, a2);
    return $74;
  }
}

unsigned char lean_nat_dec_eq(struct lean_object *a1, struct lean_object *a2)
{
  register _Bool $74;
  $74 = lean_nat_eq(a1, a2);
  return $74;
}

_Bool lean_nat_le(struct lean_object *a1, struct lean_object *a2)
{
  register unsigned char $77;
  register int $76;
  register unsigned char $75;
  register _Bool $74;
  $75 = lean_is_scalar(a1);
  if ($75) {
    $77 = lean_is_scalar(a2);
    $76 = (_Bool) $77;
  } else {
    $76 = 0;
  }
  if ($76) {
    return a1 <= a2;
  } else {
    $74 = lean_nat_big_le(a1, a2);
    return $74;
  }
}

unsigned char lean_nat_dec_le(struct lean_object *a1, struct lean_object *a2)
{
  register _Bool $74;
  $74 = lean_nat_le(a1, a2);
  return $74;
}

_Bool lean_nat_lt(struct lean_object *a1, struct lean_object *a2)
{
  register unsigned char $77;
  register int $76;
  register unsigned char $75;
  register _Bool $74;
  $75 = lean_is_scalar(a1);
  if ($75) {
    $77 = lean_is_scalar(a2);
    $76 = (_Bool) $77;
  } else {
    $76 = 0;
  }
  if ($76) {
    return a1 < a2;
  } else {
    $74 = lean_nat_big_lt(a1, a2);
    return $74;
  }
}

unsigned char lean_nat_dec_lt(struct lean_object *a1, struct lean_object *a2)
{
  register _Bool $74;
  $74 = lean_nat_lt(a1, a2);
  return $74;
}

unsigned char leancodegen_nat_compare_probe(struct lean_object *a, struct lean_object *b)
{
  register unsigned char $76;
  register unsigned char $75;
  register unsigned char $74;
  $74 = lean_nat_dec_eq(a, b);
  $75 = lean_nat_dec_le(a, b);
  $76 = lean_nat_dec_lt(a, b);
  return $74 + $75 + $76;
}


