struct _189;
struct _189 {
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
extern unsigned char lean_is_scalar(struct _189 *);
unsigned long long lean_unbox(struct _189 *);
unsigned char lean_ptr_tag(struct _189 *);
unsigned int lean_obj_tag(struct _189 *);
unsigned int leancodegen_lean_obj_tag_probe(struct _189 *);
unsigned long long lean_unbox(struct _189 *o)
{
  return (unsigned long long) o >> 1;
}

unsigned char lean_ptr_tag(struct _189 *o)
{
  return (*o).m_tag;
}

unsigned int lean_obj_tag(struct _189 *o)
{
  register unsigned char $72;
  register unsigned char $71;
  register unsigned long long $70;
  $72 = lean_is_scalar(o);
  if ($72) {
    $70 = lean_unbox(o);
    return $70;
  } else {
    $71 = lean_ptr_tag(o);
    return $71;
  }
}

unsigned int leancodegen_lean_obj_tag_probe(struct _189 *object)
{
  register unsigned int $70;
  $70 = lean_obj_tag(object);
  return $70;
}


