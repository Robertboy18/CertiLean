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
unsigned long long lean_usize_add(unsigned long long, unsigned long long);
unsigned long long lean_usize_sub(unsigned long long, unsigned long long);
unsigned long long lean_usize_mul(unsigned long long, unsigned long long);
unsigned long long lean_usize_div(unsigned long long, unsigned long long);
unsigned long long lean_usize_mod(unsigned long long, unsigned long long);
unsigned long long lean_usize_land(unsigned long long, unsigned long long);
unsigned long long lean_usize_lor(unsigned long long, unsigned long long);
unsigned long long lean_usize_xor(unsigned long long, unsigned long long);
unsigned long long lean_usize_shift_left(unsigned long long, unsigned long long);
unsigned long long lean_usize_shift_right(unsigned long long, unsigned long long);
unsigned long long lean_usize_complement(unsigned long long);
unsigned long long lean_usize_neg(unsigned long long);
unsigned char lean_usize_dec_eq(unsigned long long, unsigned long long);
unsigned char lean_usize_dec_lt(unsigned long long, unsigned long long);
unsigned char lean_usize_dec_le(unsigned long long, unsigned long long);
unsigned char lean_usize_to_uint8(unsigned long long);
unsigned short lean_usize_to_uint16(unsigned long long);
unsigned int lean_usize_to_uint32(unsigned long long);
unsigned long long lean_usize_to_uint64(unsigned long long);
unsigned long long lean_uint64_add(unsigned long long, unsigned long long);
unsigned long long lean_uint64_sub(unsigned long long, unsigned long long);
unsigned long long lean_uint64_mul(unsigned long long, unsigned long long);
unsigned long long lean_uint64_div(unsigned long long, unsigned long long);
unsigned long long lean_uint64_mod(unsigned long long, unsigned long long);
unsigned long long lean_uint64_land(unsigned long long, unsigned long long);
unsigned long long lean_uint64_lor(unsigned long long, unsigned long long);
unsigned long long lean_uint64_xor(unsigned long long, unsigned long long);
unsigned long long lean_uint64_shift_left(unsigned long long, unsigned long long);
unsigned long long lean_uint64_shift_right(unsigned long long, unsigned long long);
unsigned long long lean_uint64_complement(unsigned long long);
unsigned long long lean_uint64_neg(unsigned long long);
unsigned char lean_uint64_dec_eq(unsigned long long, unsigned long long);
unsigned char lean_uint64_dec_lt(unsigned long long, unsigned long long);
unsigned char lean_uint64_dec_le(unsigned long long, unsigned long long);
unsigned char lean_uint64_to_uint8(unsigned long long);
unsigned short lean_uint64_to_uint16(unsigned long long);
unsigned int lean_uint64_to_uint32(unsigned long long);
unsigned long long lean_uint64_to_usize(unsigned long long);
unsigned long long lean_usize_add(unsigned long long a1, unsigned long long a2)
{
  return a1 + a2;
}

unsigned long long lean_usize_sub(unsigned long long a1, unsigned long long a2)
{
  return a1 - a2;
}

unsigned long long lean_usize_mul(unsigned long long a1, unsigned long long a2)
{
  return a1 * a2;
}

unsigned long long lean_usize_div(unsigned long long a1, unsigned long long a2)
{
  register unsigned long long $100;
  if (a2 == 0) {
    $100 = (unsigned long long) 0;
  } else {
    $100 = (unsigned long long) (a1 / a2);
  }
  return $100;
}

unsigned long long lean_usize_mod(unsigned long long a1, unsigned long long a2)
{
  register unsigned long long $100;
  if (a2 == 0) {
    $100 = (unsigned long long) a1;
  } else {
    $100 = (unsigned long long) (a1 % a2);
  }
  return $100;
}

unsigned long long lean_usize_land(unsigned long long a, unsigned long long b)
{
  return a & b;
}

unsigned long long lean_usize_lor(unsigned long long a, unsigned long long b)
{
  return a | b;
}

unsigned long long lean_usize_xor(unsigned long long a, unsigned long long b)
{
  return a ^ b;
}

unsigned long long lean_usize_shift_left(unsigned long long a, unsigned long long b)
{
  return a << b % (sizeof(unsigned long long) * 8);
}

unsigned long long lean_usize_shift_right(unsigned long long a, unsigned long long b)
{
  return a >> b % (sizeof(unsigned long long) * 8);
}

unsigned long long lean_usize_complement(unsigned long long a)
{
  return ~a;
}

unsigned long long lean_usize_neg(unsigned long long a)
{
  return -a;
}

unsigned char lean_usize_dec_eq(unsigned long long a1, unsigned long long a2)
{
  return a1 == a2;
}

unsigned char lean_usize_dec_lt(unsigned long long a1, unsigned long long a2)
{
  return a1 < a2;
}

unsigned char lean_usize_dec_le(unsigned long long a1, unsigned long long a2)
{
  return a1 <= a2;
}

unsigned char lean_usize_to_uint8(unsigned long long a)
{
  return (unsigned char) a;
}

unsigned short lean_usize_to_uint16(unsigned long long a)
{
  return (unsigned short) a;
}

unsigned int lean_usize_to_uint32(unsigned long long a)
{
  return (unsigned int) a;
}

unsigned long long lean_usize_to_uint64(unsigned long long a)
{
  return (unsigned long long) a;
}

unsigned long long lean_uint64_add(unsigned long long a1, unsigned long long a2)
{
  return a1 + a2;
}

unsigned long long lean_uint64_sub(unsigned long long a1, unsigned long long a2)
{
  return a1 - a2;
}

unsigned long long lean_uint64_mul(unsigned long long a1, unsigned long long a2)
{
  return 1U * a1 * a2;
}

unsigned long long lean_uint64_div(unsigned long long a1, unsigned long long a2)
{
  register unsigned long long $100;
  if (a2 == 0) {
    $100 = (unsigned long long) 0;
  } else {
    $100 = (unsigned long long) (a1 / a2);
  }
  return $100;
}

unsigned long long lean_uint64_mod(unsigned long long a1, unsigned long long a2)
{
  register unsigned long long $100;
  if (a2 == 0) {
    $100 = (unsigned long long) a1;
  } else {
    $100 = (unsigned long long) (a1 % a2);
  }
  return $100;
}

unsigned long long lean_uint64_land(unsigned long long a, unsigned long long b)
{
  return a & b;
}

unsigned long long lean_uint64_lor(unsigned long long a, unsigned long long b)
{
  return a | b;
}

unsigned long long lean_uint64_xor(unsigned long long a, unsigned long long b)
{
  return a ^ b;
}

unsigned long long lean_uint64_shift_left(unsigned long long a, unsigned long long b)
{
  return a << b % 64;
}

unsigned long long lean_uint64_shift_right(unsigned long long a, unsigned long long b)
{
  return a >> b % 64;
}

unsigned long long lean_uint64_complement(unsigned long long a)
{
  return ~a;
}

unsigned long long lean_uint64_neg(unsigned long long a)
{
  return -a;
}

unsigned char lean_uint64_dec_eq(unsigned long long a1, unsigned long long a2)
{
  return a1 == a2;
}

unsigned char lean_uint64_dec_lt(unsigned long long a1, unsigned long long a2)
{
  return a1 < a2;
}

unsigned char lean_uint64_dec_le(unsigned long long a1, unsigned long long a2)
{
  return a1 <= a2;
}

unsigned char lean_uint64_to_uint8(unsigned long long a)
{
  return (unsigned char) a;
}

unsigned short lean_uint64_to_uint16(unsigned long long a)
{
  return (unsigned short) a;
}

unsigned int lean_uint64_to_uint32(unsigned long long a)
{
  return (unsigned int) a;
}

unsigned long long lean_uint64_to_usize(unsigned long long a)
{
  return (unsigned long long) a;
}


