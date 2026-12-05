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

uint8_t lean_bool_to_uint8(uint8_t a)
{
  return a;
}

uint16_t lean_bool_to_uint16(uint8_t a)
{
  return (uint16_t) a;
}

uint32_t lean_bool_to_uint32(uint8_t a)
{
  return (uint32_t) a;
}

uint64_t lean_bool_to_uint64(uint8_t a)
{
  return (uint64_t) a;
}

size_t lean_bool_to_usize(uint8_t a)
{
  return (size_t) a;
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


