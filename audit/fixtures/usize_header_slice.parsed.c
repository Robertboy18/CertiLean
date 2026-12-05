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

size_t lean_usize_add(size_t a1, size_t a2)
{
  return a1 + a2;
}

size_t lean_usize_sub(size_t a1, size_t a2)
{
  return a1 - a2;
}

size_t lean_usize_mul(size_t a1, size_t a2)
{
  return a1 * a2;
}

size_t lean_usize_div(size_t a1, size_t a2)
{
  return a2 == 0 ? 0 : a1 / a2;
}

size_t lean_usize_mod(size_t a1, size_t a2)
{
  return a2 == 0 ? a1 : a1 % a2;
}

size_t lean_usize_land(size_t a, size_t b)
{
  return a & b;
}

size_t lean_usize_lor(size_t a, size_t b)
{
  return a | b;
}

size_t lean_usize_xor(size_t a, size_t b)
{
  return a ^ b;
}

size_t lean_usize_shift_left(size_t a, size_t b)
{
  return a << b % (sizeof(size_t) * 8);
}

size_t lean_usize_shift_right(size_t a, size_t b)
{
  return a >> b % (sizeof(size_t) * 8);
}

size_t lean_usize_complement(size_t a)
{
  return ~a;
}

size_t lean_usize_neg(size_t a)
{
  return -a;
}

uint8_t lean_usize_dec_eq(size_t a1, size_t a2)
{
  return a1 == a2;
}

uint8_t lean_usize_dec_lt(size_t a1, size_t a2)
{
  return a1 < a2;
}

uint8_t lean_usize_dec_le(size_t a1, size_t a2)
{
  return a1 <= a2;
}

uint8_t lean_usize_to_uint8(size_t a)
{
  return (uint8_t) a;
}

uint16_t lean_usize_to_uint16(size_t a)
{
  return (uint16_t) a;
}

uint32_t lean_usize_to_uint32(size_t a)
{
  return (uint32_t) a;
}

uint64_t lean_usize_to_uint64(size_t a)
{
  return (uint64_t) a;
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


