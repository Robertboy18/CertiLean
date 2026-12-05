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
unsigned char lean_bool_to_uint8(unsigned char);
unsigned short lean_bool_to_uint16(unsigned char);
unsigned int lean_bool_to_uint32(unsigned char);
unsigned long long lean_bool_to_uint64(unsigned char);
unsigned long long lean_bool_to_usize(unsigned char);
unsigned short lean_uint8_to_uint16(unsigned char);
unsigned int lean_uint8_to_uint32(unsigned char);
unsigned long long lean_uint8_to_uint64(unsigned char);
unsigned long long lean_uint8_to_usize(unsigned char);
unsigned char lean_bool_to_uint8(unsigned char a)
{
  return a;
}

unsigned short lean_bool_to_uint16(unsigned char a)
{
  return (unsigned short) a;
}

unsigned int lean_bool_to_uint32(unsigned char a)
{
  return (unsigned int) a;
}

unsigned long long lean_bool_to_uint64(unsigned char a)
{
  return (unsigned long long) a;
}

unsigned long long lean_bool_to_usize(unsigned char a)
{
  return (unsigned long long) a;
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


