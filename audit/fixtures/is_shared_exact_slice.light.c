struct _185;
struct _185 {
  int m_rc;
  unsigned int m_cs_sz : 16;
  unsigned int m_other : 8;
  unsigned int m_tag : 8;
};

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
int lean_internal_get_rc(struct _185 *);
_Bool lean_is_st(struct _185 *);
_Bool lean_is_exclusive(struct _185 *);
unsigned char leancodegen_is_shared_probe(struct _185 *);
int lean_internal_get_rc(struct _185 *o)
{
  return (*o).m_rc;
}

_Bool lean_is_st(struct _185 *o)
{
  register int $69;
  $69 = lean_internal_get_rc(o);
  return $69 > 0;
}

_Bool lean_is_exclusive(struct _185 *o)
{
  register _Bool $70;
  register int $69;
  $70 = lean_is_st(o);
  if ($70) {
    $69 = lean_internal_get_rc(o);
    return $69 == 1;
  } else {
    return 0;
  }
}

unsigned char leancodegen_is_shared_probe(struct _185 *object)
{
  register _Bool $69;
  $69 = lean_is_exclusive(object);
  return !$69;
}


