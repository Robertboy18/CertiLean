struct _189;
struct _193;
struct _189 {
  int m_rc;
  unsigned int m_cs_sz : 16;
  unsigned int m_other : 8;
  unsigned int m_tag : 8;
};

struct _193 {
  struct _189 m_header;
  struct _189 *m_objs[0];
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
unsigned long long lean_unbox(struct _189 *);
unsigned char lean_ptr_tag(struct _189 *);
struct _193 *lean_to_ctor(struct _189 *);
struct _189 **lean_ctor_obj_cptr(struct _189 *);
struct _189 *lean_ctor_get(struct _189 *, unsigned int);
unsigned int lean_ctor_get_uint32(struct _189 *, unsigned int);
unsigned int lean_unbox_uint32(struct _189 *);
_Bool lean_io_result_is_ok(struct _189 *);
struct _189 *lean_io_result_get_value(struct _189 *);
unsigned int leancodegen_unbox_uint32_probe(struct _189 *);
_Bool leancodegen_io_result_is_ok_probe(struct _189 *);
struct _189 *leancodegen_io_result_get_value_probe(struct _189 *);
unsigned long long lean_unbox(struct _189 *o)
{
  return (unsigned long long) o >> 1;
}

unsigned char lean_ptr_tag(struct _189 *o)
{
  return (*o).m_tag;
}

struct _193 *lean_to_ctor(struct _189 *o)
{
  return (struct _193 *) o;
}

struct _189 **lean_ctor_obj_cptr(struct _189 *o)
{
  register struct _193 *$84;
  $84 = lean_to_ctor(o);
  return (*$84).m_objs;
}

struct _189 *lean_ctor_get(struct _189 *o, unsigned int i)
{
  register struct _189 **$84;
  $84 = lean_ctor_obj_cptr(o);
  return *($84 + i);
}

unsigned int lean_ctor_get_uint32(struct _189 *o, unsigned int offset)
{
  register struct _189 **$84;
  $84 = lean_ctor_obj_cptr(o);
  return *((unsigned int *) ((unsigned char *) $84 + offset));
}

unsigned int lean_unbox_uint32(struct _189 *o)
{
  register unsigned long long $85;
  register unsigned int $84;
  if (sizeof(void *) == 4) {
    $84 = lean_ctor_get_uint32(o, 0);
    return $84;
  } else {
    $85 = lean_unbox(o);
    return $85;
  }
}

_Bool lean_io_result_is_ok(struct _189 *r)
{
  register unsigned char $84;
  $84 = lean_ptr_tag(r);
  return $84 == 0;
}

struct _189 *lean_io_result_get_value(struct _189 *r)
{
  register struct _189 *$84;
  $84 = lean_ctor_get(r, 0);
  return $84;
}

unsigned int leancodegen_unbox_uint32_probe(struct _189 *object)
{
  register unsigned int $84;
  $84 = lean_unbox_uint32(object);
  return $84;
}

_Bool leancodegen_io_result_is_ok_probe(struct _189 *result)
{
  register _Bool $84;
  $84 = lean_io_result_is_ok(result);
  return $84;
}

struct _189 *leancodegen_io_result_get_value_probe(struct _189 *result)
{
  register struct _189 *$84;
  $84 = lean_io_result_get_value(result);
  return $84;
}


