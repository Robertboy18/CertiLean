extern void __builtin_debug(int kind, ...);

typedef unsigned char __uint8_t;

typedef unsigned short __uint16_t;

typedef unsigned int __uint32_t;

typedef unsigned long __uint64_t;

typedef __uint8_t uint8_t;

typedef __uint16_t uint16_t;

typedef __uint32_t uint32_t;

typedef __uint64_t uint64_t;

typedef unsigned long size_t;

uint8_t lean_uint8_add(uint8_t a1, uint8_t a2)
{
  return a1 + a2;
}

uint8_t lean_uint8_sub(uint8_t a1, uint8_t a2)
{
  return a1 - a2;
}

uint8_t lean_uint8_mul(uint8_t a1, uint8_t a2)
{
  return 1U * a1 * a2;
}

uint8_t lean_uint8_div(uint8_t a1, uint8_t a2)
{
  return a2 == 0 ? 0 : a1 / a2;
}

uint8_t lean_uint8_mod(uint8_t a1, uint8_t a2)
{
  return a2 == 0 ? a1 : a1 % a2;
}

uint8_t lean_uint8_land(uint8_t a, uint8_t b)
{
  return a & b;
}

uint8_t lean_uint8_lor(uint8_t a, uint8_t b)
{
  return a | b;
}

uint8_t lean_uint8_xor(uint8_t a, uint8_t b)
{
  return a ^ b;
}

uint8_t lean_uint8_shift_left(uint8_t a, uint8_t b)
{
  return a << b % 8;
}

uint8_t lean_uint8_shift_right(uint8_t a, uint8_t b)
{
  return a >> b % 8;
}

uint8_t lean_uint8_complement(uint8_t a)
{
  return ~a;
}

uint8_t lean_uint8_neg(uint8_t a)
{
  return -a;
}

uint8_t lean_uint8_dec_eq(uint8_t a1, uint8_t a2)
{
  return a1 == a2;
}

uint8_t lean_uint8_dec_lt(uint8_t a1, uint8_t a2)
{
  return a1 < a2;
}

uint8_t lean_uint8_dec_le(uint8_t a1, uint8_t a2)
{
  return a1 <= a2;
}

uint16_t lean_uint8_to_uint16(uint8_t a)
{
  return (uint16_t) a;
}

uint32_t lean_uint8_to_uint32(uint8_t a)
{
  return (uint32_t) a;
}

uint64_t lean_uint8_to_uint64(uint8_t a)
{
  return (uint64_t) a;
}

size_t lean_uint8_to_usize(uint8_t a)
{
  return (size_t) a;
}

uint16_t lean_uint16_add(uint16_t a1, uint16_t a2)
{
  return a1 + a2;
}

uint16_t lean_uint16_sub(uint16_t a1, uint16_t a2)
{
  return a1 - a2;
}

uint16_t lean_uint16_mul(uint16_t a1, uint16_t a2)
{
  return 1U * a1 * a2;
}

uint16_t lean_uint16_div(uint16_t a1, uint16_t a2)
{
  return a2 == 0 ? 0 : a1 / a2;
}

uint16_t lean_uint16_mod(uint16_t a1, uint16_t a2)
{
  return a2 == 0 ? a1 : a1 % a2;
}

uint16_t lean_uint16_land(uint16_t a, uint16_t b)
{
  return a & b;
}

uint16_t lean_uint16_lor(uint16_t a, uint16_t b)
{
  return a | b;
}

uint16_t lean_uint16_xor(uint16_t a, uint16_t b)
{
  return a ^ b;
}

uint16_t lean_uint16_shift_left(uint16_t a, uint16_t b)
{
  return a << b % 16;
}

uint16_t lean_uint16_shift_right(uint16_t a, uint16_t b)
{
  return a >> b % 16;
}

uint16_t lean_uint16_complement(uint16_t a)
{
  return ~a;
}

uint16_t lean_uint16_neg(uint16_t a)
{
  return -a;
}

uint8_t lean_uint16_dec_eq(uint16_t a1, uint16_t a2)
{
  return a1 == a2;
}

uint8_t lean_uint16_dec_lt(uint16_t a1, uint16_t a2)
{
  return a1 < a2;
}

uint8_t lean_uint16_dec_le(uint16_t a1, uint16_t a2)
{
  return a1 <= a2;
}

uint8_t lean_uint16_to_uint8(uint16_t a)
{
  return (uint8_t) a;
}

uint32_t lean_uint16_to_uint32(uint16_t a)
{
  return (uint32_t) a;
}

uint64_t lean_uint16_to_uint64(uint16_t a)
{
  return (uint64_t) a;
}

size_t lean_uint16_to_usize(uint16_t a)
{
  return (size_t) a;
}

uint32_t lean_uint32_add(uint32_t a1, uint32_t a2)
{
  return a1 + a2;
}

uint32_t lean_uint32_sub(uint32_t a1, uint32_t a2)
{
  return a1 - a2;
}

uint32_t lean_uint32_mul(uint32_t a1, uint32_t a2)
{
  return 1U * a1 * a2;
}

uint32_t lean_uint32_div(uint32_t a1, uint32_t a2)
{
  return a2 == 0 ? 0 : a1 / a2;
}

uint32_t lean_uint32_mod(uint32_t a1, uint32_t a2)
{
  return a2 == 0 ? a1 : a1 % a2;
}

uint32_t lean_uint32_land(uint32_t a, uint32_t b)
{
  return a & b;
}

uint32_t lean_uint32_lor(uint32_t a, uint32_t b)
{
  return a | b;
}

uint32_t lean_uint32_xor(uint32_t a, uint32_t b)
{
  return a ^ b;
}

uint32_t lean_uint32_shift_left(uint32_t a, uint32_t b)
{
  return a << b % 32;
}

uint32_t lean_uint32_shift_right(uint32_t a, uint32_t b)
{
  return a >> b % 32;
}

uint32_t lean_uint32_complement(uint32_t a)
{
  return ~a;
}

uint32_t lean_uint32_neg(uint32_t a)
{
  return -a;
}

uint8_t lean_uint32_dec_eq(uint32_t a1, uint32_t a2)
{
  return a1 == a2;
}

uint8_t lean_uint32_dec_lt(uint32_t a1, uint32_t a2)
{
  return a1 < a2;
}

uint8_t lean_uint32_dec_le(uint32_t a1, uint32_t a2)
{
  return a1 <= a2;
}

uint8_t lean_uint32_to_uint8(uint32_t a)
{
  return (uint8_t) a;
}

uint16_t lean_uint32_to_uint16(uint32_t a)
{
  return (uint16_t) a;
}

uint64_t lean_uint32_to_uint64(uint32_t a)
{
  return (uint64_t) a;
}

size_t lean_uint32_to_usize(uint32_t a)
{
  return (size_t) a;
}

uint64_t lean_uint64_add(uint64_t a1, uint64_t a2)
{
  return a1 + a2;
}

uint64_t lean_uint64_sub(uint64_t a1, uint64_t a2)
{
  return a1 - a2;
}

uint64_t lean_uint64_mul(uint64_t a1, uint64_t a2)
{
  return 1U * a1 * a2;
}

uint64_t lean_uint64_div(uint64_t a1, uint64_t a2)
{
  return a2 == 0 ? 0 : a1 / a2;
}

uint64_t lean_uint64_mod(uint64_t a1, uint64_t a2)
{
  return a2 == 0 ? a1 : a1 % a2;
}

uint64_t lean_uint64_land(uint64_t a, uint64_t b)
{
  return a & b;
}

uint64_t lean_uint64_lor(uint64_t a, uint64_t b)
{
  return a | b;
}

uint64_t lean_uint64_xor(uint64_t a, uint64_t b)
{
  return a ^ b;
}

uint64_t lean_uint64_shift_left(uint64_t a, uint64_t b)
{
  return a << b % 64;
}

uint64_t lean_uint64_shift_right(uint64_t a, uint64_t b)
{
  return a >> b % 64;
}

uint64_t lean_uint64_complement(uint64_t a)
{
  return ~a;
}

uint64_t lean_uint64_neg(uint64_t a)
{
  return -a;
}

uint8_t lean_uint64_dec_eq(uint64_t a1, uint64_t a2)
{
  return a1 == a2;
}

uint8_t lean_uint64_dec_lt(uint64_t a1, uint64_t a2)
{
  return a1 < a2;
}

uint8_t lean_uint64_dec_le(uint64_t a1, uint64_t a2)
{
  return a1 <= a2;
}

uint8_t lean_uint64_to_uint8(uint64_t a)
{
  return (uint8_t) a;
}

uint16_t lean_uint64_to_uint16(uint64_t a)
{
  return (uint16_t) a;
}

uint32_t lean_uint64_to_uint32(uint64_t a)
{
  return (uint32_t) a;
}

size_t lean_uint64_to_usize(uint64_t a)
{
  return (size_t) a;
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

uint8_t lean_float_beq(double a, double b)
{
  return a == b;
}

uint8_t lean_float_decLe(double a, double b)
{
  return a <= b;
}

uint8_t lean_float_decLt(double a, double b)
{
  return a < b;
}

double lean_uint8_to_float(uint8_t a)
{
  return (double) a;
}

double lean_uint16_to_float(uint16_t a)
{
  return (double) a;
}

double lean_uint32_to_float(uint32_t a)
{
  return (double) a;
}

double lean_uint64_to_float(uint64_t a)
{
  return (double) a;
}

double lean_usize_to_float(size_t a)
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


