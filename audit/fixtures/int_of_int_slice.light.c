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
extern unsigned long long lean_unbox(struct lean_object *);
long long lean_scalar_to_int64(struct lean_object *);
extern signed char lean_int8_of_big_int(struct lean_object *);
unsigned char lean_int8_of_int(struct lean_object *);
extern short lean_int16_of_big_int(struct lean_object *);
unsigned short lean_int16_of_int(struct lean_object *);
extern int lean_int32_of_big_int(struct lean_object *);
unsigned int lean_int32_of_int(struct lean_object *);
extern long long lean_int64_of_big_int(struct lean_object *);
unsigned long long lean_int64_of_int(struct lean_object *);
extern long long lean_isize_of_big_int(struct lean_object *);
unsigned long long lean_isize_of_int(struct lean_object *);
unsigned long long leancodegen_int_of_int_probe(struct lean_object *);
long long lean_scalar_to_int64(struct lean_object *a)
{
  register unsigned long long $75;
  if (sizeof(void *) == 8) {
    $75 = lean_unbox(a);
    return (int) (unsigned int) $75;
  } else {
    return (int) (unsigned long long) a >> 1;
  }
}

unsigned char lean_int8_of_int(struct lean_object *a)
{
  signed char res;
  register unsigned char $77;
  register signed char $76;
  register long long $75;
  $77 = lean_is_scalar(a);
  if ($77) {
    $75 = lean_scalar_to_int64(a);
    res = (signed char) $75;
  } else {
    $76 = lean_int8_of_big_int(a);
    res = $76;
  }
  return (unsigned char) res;
}

unsigned short lean_int16_of_int(struct lean_object *a)
{
  short res;
  register unsigned char $77;
  register short $76;
  register long long $75;
  $77 = lean_is_scalar(a);
  if ($77) {
    $75 = lean_scalar_to_int64(a);
    res = (short) $75;
  } else {
    $76 = lean_int16_of_big_int(a);
    res = $76;
  }
  return (unsigned short) res;
}

unsigned int lean_int32_of_int(struct lean_object *a)
{
  int res;
  register unsigned char $77;
  register int $76;
  register long long $75;
  $77 = lean_is_scalar(a);
  if ($77) {
    $75 = lean_scalar_to_int64(a);
    res = (int) $75;
  } else {
    $76 = lean_int32_of_big_int(a);
    res = $76;
  }
  return (unsigned int) res;
}

unsigned long long lean_int64_of_int(struct lean_object *a)
{
  long long res;
  register unsigned char $77;
  register long long $76;
  register long long $75;
  $77 = lean_is_scalar(a);
  if ($77) {
    $75 = lean_scalar_to_int64(a);
    res = $75;
  } else {
    $76 = lean_int64_of_big_int(a);
    res = $76;
  }
  return (unsigned long long) res;
}

unsigned long long lean_isize_of_int(struct lean_object *a)
{
  long long res;
  register unsigned char $77;
  register long long $76;
  register long long $75;
  $77 = lean_is_scalar(a);
  if ($77) {
    $75 = lean_scalar_to_int64(a);
    res = (long long) $75;
  } else {
    $76 = lean_isize_of_big_int(a);
    res = $76;
  }
  return (unsigned long long) res;
}

unsigned long long leancodegen_int_of_int_probe(struct lean_object *a)
{
  register unsigned long long $79;
  register unsigned long long $78;
  register unsigned int $77;
  register unsigned short $76;
  register unsigned char $75;
  $75 = lean_int8_of_int(a);
  $76 = lean_int16_of_int(a);
  $77 = lean_int32_of_int(a);
  $78 = lean_int64_of_int(a);
  $79 = lean_isize_of_int(a);
  return $75 + $76 + $77 + $78 + $79;
}


