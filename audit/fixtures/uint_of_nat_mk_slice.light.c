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
extern void lean_dec_ref(struct lean_object *);
void lean_dec(struct lean_object *);
extern unsigned char lean_uint8_of_big_nat(struct lean_object *);
unsigned char lean_uint8_of_nat(struct lean_object *);
unsigned char lean_uint8_of_nat_mk(struct lean_object *);
extern unsigned short lean_uint16_of_big_nat(struct lean_object *);
unsigned short lean_uint16_of_nat(struct lean_object *);
unsigned short lean_uint16_of_nat_mk(struct lean_object *);
extern unsigned int lean_uint32_of_big_nat(struct lean_object *);
unsigned int lean_uint32_of_nat(struct lean_object *);
unsigned int lean_uint32_of_nat_mk(struct lean_object *);
extern unsigned long long lean_uint64_of_big_nat(struct lean_object *);
unsigned long long lean_uint64_of_nat(struct lean_object *);
unsigned long long lean_uint64_of_nat_mk(struct lean_object *);
extern unsigned long long lean_usize_of_big_nat(struct lean_object *);
unsigned long long lean_usize_of_nat(struct lean_object *);
unsigned long long lean_usize_of_nat_mk(struct lean_object *);
unsigned long long leancodegen_uint_of_nat_mk_probe(struct lean_object *);
void lean_dec(struct lean_object *o)
{
  register unsigned char $82;
  $82 = lean_is_scalar(o);
  if (!$82) {
    lean_dec_ref(o);
  }
}

unsigned char lean_uint8_of_nat(struct lean_object *a)
{
  register unsigned char $85;
  register unsigned long long $84;
  register int $83;
  register unsigned char $82;
  $82 = lean_is_scalar(a);
  if ($82) {
    $84 = lean_unbox(a);
    $83 = (int) (unsigned char) $84;
  } else {
    $85 = lean_uint8_of_big_nat(a);
    $83 = (int) $85;
  }
  return $83;
}

unsigned char lean_uint8_of_nat_mk(struct lean_object *a)
{
  unsigned char r;
  register unsigned char $82;
  $82 = lean_uint8_of_nat(a);
  r = $82;
  lean_dec(a);
  return r;
}

unsigned short lean_uint16_of_nat(struct lean_object *a)
{
  register unsigned short $85;
  register unsigned long long $84;
  register int $83;
  register unsigned char $82;
  $82 = lean_is_scalar(a);
  if ($82) {
    $84 = lean_unbox(a);
    $83 = (int) (short) $84;
  } else {
    $85 = lean_uint16_of_big_nat(a);
    $83 = (int) $85;
  }
  return $83;
}

unsigned short lean_uint16_of_nat_mk(struct lean_object *a)
{
  unsigned short r;
  register unsigned short $82;
  $82 = lean_uint16_of_nat(a);
  r = $82;
  lean_dec(a);
  return r;
}

unsigned int lean_uint32_of_nat(struct lean_object *a)
{
  register unsigned int $85;
  register unsigned long long $84;
  register unsigned int $83;
  register unsigned char $82;
  $82 = lean_is_scalar(a);
  if ($82) {
    $84 = lean_unbox(a);
    $83 = (unsigned int) (unsigned int) $84;
  } else {
    $85 = lean_uint32_of_big_nat(a);
    $83 = (unsigned int) $85;
  }
  return $83;
}

unsigned int lean_uint32_of_nat_mk(struct lean_object *a)
{
  unsigned int r;
  register unsigned int $82;
  $82 = lean_uint32_of_nat(a);
  r = $82;
  lean_dec(a);
  return r;
}

unsigned long long lean_uint64_of_nat(struct lean_object *a)
{
  register unsigned long long $85;
  register unsigned long long $84;
  register unsigned long long $83;
  register unsigned char $82;
  $82 = lean_is_scalar(a);
  if ($82) {
    $84 = lean_unbox(a);
    $83 = (unsigned long long) (unsigned long long) $84;
  } else {
    $85 = lean_uint64_of_big_nat(a);
    $83 = (unsigned long long) $85;
  }
  return $83;
}

unsigned long long lean_uint64_of_nat_mk(struct lean_object *a)
{
  unsigned long long r;
  register unsigned long long $82;
  $82 = lean_uint64_of_nat(a);
  r = $82;
  lean_dec(a);
  return r;
}

unsigned long long lean_usize_of_nat(struct lean_object *a)
{
  register unsigned long long $85;
  register unsigned long long $84;
  register unsigned long long $83;
  register unsigned char $82;
  $82 = lean_is_scalar(a);
  if ($82) {
    $84 = lean_unbox(a);
    $83 = (unsigned long long) $84;
  } else {
    $85 = lean_usize_of_big_nat(a);
    $83 = (unsigned long long) $85;
  }
  return $83;
}

unsigned long long lean_usize_of_nat_mk(struct lean_object *a)
{
  unsigned long long r;
  register unsigned long long $82;
  $82 = lean_usize_of_nat(a);
  r = $82;
  lean_dec(a);
  return r;
}

unsigned long long leancodegen_uint_of_nat_mk_probe(struct lean_object *a)
{
  register unsigned long long $86;
  register unsigned long long $85;
  register unsigned int $84;
  register unsigned short $83;
  register unsigned char $82;
  $82 = lean_uint8_of_nat_mk(a);
  $83 = lean_uint16_of_nat_mk(a);
  $84 = lean_uint32_of_nat_mk(a);
  $85 = lean_uint64_of_nat_mk(a);
  $86 = lean_usize_of_nat_mk(a);
  return $82 + $83 + $84 + $85 + $86;
}


