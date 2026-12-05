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
extern unsigned char lean_uint8_of_big_nat(struct lean_object *);
unsigned char lean_uint8_of_nat(struct lean_object *);
extern unsigned short lean_uint16_of_big_nat(struct lean_object *);
unsigned short lean_uint16_of_nat(struct lean_object *);
extern unsigned int lean_uint32_of_big_nat(struct lean_object *);
unsigned int lean_uint32_of_nat(struct lean_object *);
extern unsigned long long lean_uint64_of_big_nat(struct lean_object *);
unsigned long long lean_uint64_of_nat(struct lean_object *);
extern unsigned long long lean_usize_of_big_nat(struct lean_object *);
unsigned long long lean_usize_of_nat(struct lean_object *);
unsigned long long leancodegen_uint_of_nat_probe(struct lean_object *);
unsigned char lean_uint8_of_nat(struct lean_object *a)
{
  register unsigned char $76;
  register unsigned long long $75;
  register int $74;
  register unsigned char $73;
  $73 = lean_is_scalar(a);
  if ($73) {
    $75 = lean_unbox(a);
    $74 = (int) (unsigned char) $75;
  } else {
    $76 = lean_uint8_of_big_nat(a);
    $74 = (int) $76;
  }
  return $74;
}

unsigned short lean_uint16_of_nat(struct lean_object *a)
{
  register unsigned short $76;
  register unsigned long long $75;
  register int $74;
  register unsigned char $73;
  $73 = lean_is_scalar(a);
  if ($73) {
    $75 = lean_unbox(a);
    $74 = (int) (short) $75;
  } else {
    $76 = lean_uint16_of_big_nat(a);
    $74 = (int) $76;
  }
  return $74;
}

unsigned int lean_uint32_of_nat(struct lean_object *a)
{
  register unsigned int $76;
  register unsigned long long $75;
  register unsigned int $74;
  register unsigned char $73;
  $73 = lean_is_scalar(a);
  if ($73) {
    $75 = lean_unbox(a);
    $74 = (unsigned int) (unsigned int) $75;
  } else {
    $76 = lean_uint32_of_big_nat(a);
    $74 = (unsigned int) $76;
  }
  return $74;
}

unsigned long long lean_uint64_of_nat(struct lean_object *a)
{
  register unsigned long long $76;
  register unsigned long long $75;
  register unsigned long long $74;
  register unsigned char $73;
  $73 = lean_is_scalar(a);
  if ($73) {
    $75 = lean_unbox(a);
    $74 = (unsigned long long) (unsigned long long) $75;
  } else {
    $76 = lean_uint64_of_big_nat(a);
    $74 = (unsigned long long) $76;
  }
  return $74;
}

unsigned long long lean_usize_of_nat(struct lean_object *a)
{
  register unsigned long long $76;
  register unsigned long long $75;
  register unsigned long long $74;
  register unsigned char $73;
  $73 = lean_is_scalar(a);
  if ($73) {
    $75 = lean_unbox(a);
    $74 = (unsigned long long) $75;
  } else {
    $76 = lean_usize_of_big_nat(a);
    $74 = (unsigned long long) $76;
  }
  return $74;
}

unsigned long long leancodegen_uint_of_nat_probe(struct lean_object *a)
{
  register unsigned long long $77;
  register unsigned long long $76;
  register unsigned int $75;
  register unsigned short $74;
  register unsigned char $73;
  $73 = lean_uint8_of_nat(a);
  $74 = lean_uint16_of_nat(a);
  $75 = lean_uint32_of_nat(a);
  $76 = lean_uint64_of_nat(a);
  $77 = lean_usize_of_nat(a);
  return $73 + $74 + $75 + $76 + $77;
}


