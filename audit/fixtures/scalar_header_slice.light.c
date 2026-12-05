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
unsigned char lean_uint8_add(unsigned char, unsigned char);
unsigned char lean_uint8_sub(unsigned char, unsigned char);
unsigned char lean_uint8_mul(unsigned char, unsigned char);
unsigned char lean_uint8_div(unsigned char, unsigned char);
unsigned char lean_uint8_mod(unsigned char, unsigned char);
unsigned char lean_uint8_land(unsigned char, unsigned char);
unsigned char lean_uint8_lor(unsigned char, unsigned char);
unsigned char lean_uint8_xor(unsigned char, unsigned char);
unsigned char lean_uint8_shift_left(unsigned char, unsigned char);
unsigned char lean_uint8_shift_right(unsigned char, unsigned char);
unsigned char lean_uint8_complement(unsigned char);
unsigned char lean_uint8_neg(unsigned char);
unsigned char lean_uint8_dec_eq(unsigned char, unsigned char);
unsigned char lean_uint8_dec_lt(unsigned char, unsigned char);
unsigned char lean_uint8_dec_le(unsigned char, unsigned char);
unsigned short lean_uint8_to_uint16(unsigned char);
unsigned int lean_uint8_to_uint32(unsigned char);
unsigned long long lean_uint8_to_uint64(unsigned char);
unsigned long long lean_uint8_to_usize(unsigned char);
unsigned short lean_uint16_add(unsigned short, unsigned short);
unsigned short lean_uint16_sub(unsigned short, unsigned short);
unsigned short lean_uint16_mul(unsigned short, unsigned short);
unsigned short lean_uint16_div(unsigned short, unsigned short);
unsigned short lean_uint16_mod(unsigned short, unsigned short);
unsigned short lean_uint16_land(unsigned short, unsigned short);
unsigned short lean_uint16_lor(unsigned short, unsigned short);
unsigned short lean_uint16_xor(unsigned short, unsigned short);
unsigned short lean_uint16_shift_left(unsigned short, unsigned short);
unsigned short lean_uint16_shift_right(unsigned short, unsigned short);
unsigned short lean_uint16_complement(unsigned short);
unsigned short lean_uint16_neg(unsigned short);
unsigned char lean_uint16_dec_eq(unsigned short, unsigned short);
unsigned char lean_uint16_dec_lt(unsigned short, unsigned short);
unsigned char lean_uint16_dec_le(unsigned short, unsigned short);
unsigned char lean_uint16_to_uint8(unsigned short);
unsigned int lean_uint16_to_uint32(unsigned short);
unsigned long long lean_uint16_to_uint64(unsigned short);
unsigned long long lean_uint16_to_usize(unsigned short);
unsigned int lean_uint32_add(unsigned int, unsigned int);
unsigned int lean_uint32_sub(unsigned int, unsigned int);
unsigned int lean_uint32_mul(unsigned int, unsigned int);
unsigned int lean_uint32_div(unsigned int, unsigned int);
unsigned int lean_uint32_mod(unsigned int, unsigned int);
unsigned int lean_uint32_land(unsigned int, unsigned int);
unsigned int lean_uint32_lor(unsigned int, unsigned int);
unsigned int lean_uint32_xor(unsigned int, unsigned int);
unsigned int lean_uint32_shift_left(unsigned int, unsigned int);
unsigned int lean_uint32_shift_right(unsigned int, unsigned int);
unsigned int lean_uint32_complement(unsigned int);
unsigned int lean_uint32_neg(unsigned int);
unsigned char lean_uint32_dec_eq(unsigned int, unsigned int);
unsigned char lean_uint32_dec_lt(unsigned int, unsigned int);
unsigned char lean_uint32_dec_le(unsigned int, unsigned int);
unsigned char lean_uint32_to_uint8(unsigned int);
unsigned short lean_uint32_to_uint16(unsigned int);
unsigned long long lean_uint32_to_uint64(unsigned int);
unsigned long long lean_uint32_to_usize(unsigned int);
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
double lean_float_add(double, double);
double lean_float_sub(double, double);
double lean_float_mul(double, double);
double lean_float_div(double, double);
double lean_float_negate(double);
unsigned char lean_float_beq(double, double);
unsigned char lean_float_decLe(double, double);
unsigned char lean_float_decLt(double, double);
double lean_uint8_to_float(unsigned char);
double lean_uint16_to_float(unsigned short);
double lean_uint32_to_float(unsigned int);
double lean_uint64_to_float(unsigned long long);
double lean_usize_to_float(unsigned long long);
float lean_float_to_float32(double);
double lean_float32_to_float(float);
unsigned char lean_uint8_add(unsigned char a1, unsigned char a2)
{
  return a1 + a2;
}

unsigned char lean_uint8_sub(unsigned char a1, unsigned char a2)
{
  return a1 - a2;
}

unsigned char lean_uint8_mul(unsigned char a1, unsigned char a2)
{
  return 1U * a1 * a2;
}

unsigned char lean_uint8_div(unsigned char a1, unsigned char a2)
{
  register int $153;
  if (a2 == 0) {
    $153 = (int) 0;
  } else {
    $153 = (int) (a1 / a2);
  }
  return $153;
}

unsigned char lean_uint8_mod(unsigned char a1, unsigned char a2)
{
  register int $153;
  if (a2 == 0) {
    $153 = (int) a1;
  } else {
    $153 = (int) (a1 % a2);
  }
  return $153;
}

unsigned char lean_uint8_land(unsigned char a, unsigned char b)
{
  return a & b;
}

unsigned char lean_uint8_lor(unsigned char a, unsigned char b)
{
  return a | b;
}

unsigned char lean_uint8_xor(unsigned char a, unsigned char b)
{
  return a ^ b;
}

unsigned char lean_uint8_shift_left(unsigned char a, unsigned char b)
{
  return a << b % 8;
}

unsigned char lean_uint8_shift_right(unsigned char a, unsigned char b)
{
  return a >> b % 8;
}

unsigned char lean_uint8_complement(unsigned char a)
{
  return ~a;
}

unsigned char lean_uint8_neg(unsigned char a)
{
  return -a;
}

unsigned char lean_uint8_dec_eq(unsigned char a1, unsigned char a2)
{
  return a1 == a2;
}

unsigned char lean_uint8_dec_lt(unsigned char a1, unsigned char a2)
{
  return a1 < a2;
}

unsigned char lean_uint8_dec_le(unsigned char a1, unsigned char a2)
{
  return a1 <= a2;
}

unsigned short lean_uint8_to_uint16(unsigned char a)
{
  return (unsigned short) a;
}

unsigned int lean_uint8_to_uint32(unsigned char a)
{
  return (unsigned int) a;
}

unsigned long long lean_uint8_to_uint64(unsigned char a)
{
  return (unsigned long long) a;
}

unsigned long long lean_uint8_to_usize(unsigned char a)
{
  return (unsigned long long) a;
}

unsigned short lean_uint16_add(unsigned short a1, unsigned short a2)
{
  return a1 + a2;
}

unsigned short lean_uint16_sub(unsigned short a1, unsigned short a2)
{
  return a1 - a2;
}

unsigned short lean_uint16_mul(unsigned short a1, unsigned short a2)
{
  return 1U * a1 * a2;
}

unsigned short lean_uint16_div(unsigned short a1, unsigned short a2)
{
  register int $153;
  if (a2 == 0) {
    $153 = (int) 0;
  } else {
    $153 = (int) (a1 / a2);
  }
  return $153;
}

unsigned short lean_uint16_mod(unsigned short a1, unsigned short a2)
{
  register int $153;
  if (a2 == 0) {
    $153 = (int) a1;
  } else {
    $153 = (int) (a1 % a2);
  }
  return $153;
}

unsigned short lean_uint16_land(unsigned short a, unsigned short b)
{
  return a & b;
}

unsigned short lean_uint16_lor(unsigned short a, unsigned short b)
{
  return a | b;
}

unsigned short lean_uint16_xor(unsigned short a, unsigned short b)
{
  return a ^ b;
}

unsigned short lean_uint16_shift_left(unsigned short a, unsigned short b)
{
  return a << b % 16;
}

unsigned short lean_uint16_shift_right(unsigned short a, unsigned short b)
{
  return a >> b % 16;
}

unsigned short lean_uint16_complement(unsigned short a)
{
  return ~a;
}

unsigned short lean_uint16_neg(unsigned short a)
{
  return -a;
}

unsigned char lean_uint16_dec_eq(unsigned short a1, unsigned short a2)
{
  return a1 == a2;
}

unsigned char lean_uint16_dec_lt(unsigned short a1, unsigned short a2)
{
  return a1 < a2;
}

unsigned char lean_uint16_dec_le(unsigned short a1, unsigned short a2)
{
  return a1 <= a2;
}

unsigned char lean_uint16_to_uint8(unsigned short a)
{
  return (unsigned char) a;
}

unsigned int lean_uint16_to_uint32(unsigned short a)
{
  return (unsigned int) a;
}

unsigned long long lean_uint16_to_uint64(unsigned short a)
{
  return (unsigned long long) a;
}

unsigned long long lean_uint16_to_usize(unsigned short a)
{
  return (unsigned long long) a;
}

unsigned int lean_uint32_add(unsigned int a1, unsigned int a2)
{
  return a1 + a2;
}

unsigned int lean_uint32_sub(unsigned int a1, unsigned int a2)
{
  return a1 - a2;
}

unsigned int lean_uint32_mul(unsigned int a1, unsigned int a2)
{
  return 1U * a1 * a2;
}

unsigned int lean_uint32_div(unsigned int a1, unsigned int a2)
{
  register unsigned int $153;
  if (a2 == 0) {
    $153 = (unsigned int) 0;
  } else {
    $153 = (unsigned int) (a1 / a2);
  }
  return $153;
}

unsigned int lean_uint32_mod(unsigned int a1, unsigned int a2)
{
  register unsigned int $153;
  if (a2 == 0) {
    $153 = (unsigned int) a1;
  } else {
    $153 = (unsigned int) (a1 % a2);
  }
  return $153;
}

unsigned int lean_uint32_land(unsigned int a, unsigned int b)
{
  return a & b;
}

unsigned int lean_uint32_lor(unsigned int a, unsigned int b)
{
  return a | b;
}

unsigned int lean_uint32_xor(unsigned int a, unsigned int b)
{
  return a ^ b;
}

unsigned int lean_uint32_shift_left(unsigned int a, unsigned int b)
{
  return a << b % 32;
}

unsigned int lean_uint32_shift_right(unsigned int a, unsigned int b)
{
  return a >> b % 32;
}

unsigned int lean_uint32_complement(unsigned int a)
{
  return ~a;
}

unsigned int lean_uint32_neg(unsigned int a)
{
  return -a;
}

unsigned char lean_uint32_dec_eq(unsigned int a1, unsigned int a2)
{
  return a1 == a2;
}

unsigned char lean_uint32_dec_lt(unsigned int a1, unsigned int a2)
{
  return a1 < a2;
}

unsigned char lean_uint32_dec_le(unsigned int a1, unsigned int a2)
{
  return a1 <= a2;
}

unsigned char lean_uint32_to_uint8(unsigned int a)
{
  return (unsigned char) a;
}

unsigned short lean_uint32_to_uint16(unsigned int a)
{
  return (unsigned short) a;
}

unsigned long long lean_uint32_to_uint64(unsigned int a)
{
  return (unsigned long long) a;
}

unsigned long long lean_uint32_to_usize(unsigned int a)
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
  register unsigned long long $153;
  if (a2 == 0) {
    $153 = (unsigned long long) 0;
  } else {
    $153 = (unsigned long long) (a1 / a2);
  }
  return $153;
}

unsigned long long lean_uint64_mod(unsigned long long a1, unsigned long long a2)
{
  register unsigned long long $153;
  if (a2 == 0) {
    $153 = (unsigned long long) a1;
  } else {
    $153 = (unsigned long long) (a1 % a2);
  }
  return $153;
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

double lean_float_add(double a, double b)
{
  return a + b;
}

double lean_float_sub(double a, double b)
{
  return a - b;
}

double lean_float_mul(double a, double b)
{
  return a * b;
}

double lean_float_div(double a, double b)
{
  return a / b;
}

double lean_float_negate(double a)
{
  return -a;
}

unsigned char lean_float_beq(double a, double b)
{
  return a == b;
}

unsigned char lean_float_decLe(double a, double b)
{
  return a <= b;
}

unsigned char lean_float_decLt(double a, double b)
{
  return a < b;
}

double lean_uint8_to_float(unsigned char a)
{
  return (double) a;
}

double lean_uint16_to_float(unsigned short a)
{
  return (double) a;
}

double lean_uint32_to_float(unsigned int a)
{
  return (double) a;
}

double lean_uint64_to_float(unsigned long long a)
{
  return (double) a;
}

double lean_usize_to_float(unsigned long long a)
{
  return (double) a;
}

float lean_float_to_float32(double a)
{
  return (float) a;
}

double lean_float32_to_float(float a)
{
  return (double) a;
}


