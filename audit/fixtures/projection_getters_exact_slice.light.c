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
struct _193 *lean_to_ctor(struct _189 *);
struct _189 **lean_ctor_obj_cptr(struct _189 *);
struct _189 *lean_ctor_get(struct _189 *, unsigned int);
unsigned long long lean_ctor_get_usize(struct _189 *, unsigned int);
unsigned char lean_ctor_get_uint8(struct _189 *, unsigned int);
unsigned short lean_ctor_get_uint16(struct _189 *, unsigned int);
unsigned int lean_ctor_get_uint32(struct _189 *, unsigned int);
unsigned long long lean_ctor_get_uint64(struct _189 *, unsigned int);
double lean_ctor_get_float(struct _189 *, unsigned int);
float lean_ctor_get_float32(struct _189 *, unsigned int);
struct _189 *leancodegen_object_projection_probe(struct _189 *, unsigned int);
unsigned long long leancodegen_usize_projection_probe(struct _189 *, unsigned int);
double leancodegen_float_projection_probe(struct _189 *, unsigned int);
float leancodegen_float32_projection_probe(struct _189 *, unsigned int);
unsigned char leancodegen_uint8_projection_probe(struct _189 *, unsigned int);
unsigned short leancodegen_uint16_projection_probe(struct _189 *, unsigned int);
unsigned int leancodegen_uint32_projection_probe(struct _189 *, unsigned int);
unsigned long long leancodegen_uint64_projection_probe(struct _189 *, unsigned int);
struct _193 *lean_to_ctor(struct _189 *o)
{
  return (struct _193 *) o;
}

struct _189 **lean_ctor_obj_cptr(struct _189 *o)
{
  register struct _193 *$89;
  $89 = lean_to_ctor(o);
  return (*$89).m_objs;
}

struct _189 *lean_ctor_get(struct _189 *o, unsigned int i)
{
  register struct _189 **$89;
  $89 = lean_ctor_obj_cptr(o);
  return *($89 + i);
}

unsigned long long lean_ctor_get_usize(struct _189 *o, unsigned int i)
{
  register struct _189 **$89;
  $89 = lean_ctor_obj_cptr(o);
  return *((unsigned long long *) ($89 + i));
}

unsigned char lean_ctor_get_uint8(struct _189 *o, unsigned int offset)
{
  register struct _189 **$89;
  $89 = lean_ctor_obj_cptr(o);
  return *((unsigned char *) ((unsigned char *) $89 + offset));
}

unsigned short lean_ctor_get_uint16(struct _189 *o, unsigned int offset)
{
  register struct _189 **$89;
  $89 = lean_ctor_obj_cptr(o);
  return *((unsigned short *) ((unsigned char *) $89 + offset));
}

unsigned int lean_ctor_get_uint32(struct _189 *o, unsigned int offset)
{
  register struct _189 **$89;
  $89 = lean_ctor_obj_cptr(o);
  return *((unsigned int *) ((unsigned char *) $89 + offset));
}

unsigned long long lean_ctor_get_uint64(struct _189 *o, unsigned int offset)
{
  register struct _189 **$89;
  $89 = lean_ctor_obj_cptr(o);
  return *((unsigned long long *) ((unsigned char *) $89 + offset));
}

double lean_ctor_get_float(struct _189 *o, unsigned int offset)
{
  register struct _189 **$89;
  $89 = lean_ctor_obj_cptr(o);
  return *((double *) ((unsigned char *) $89 + offset));
}

float lean_ctor_get_float32(struct _189 *o, unsigned int offset)
{
  register struct _189 **$89;
  $89 = lean_ctor_obj_cptr(o);
  return *((float *) ((unsigned char *) $89 + offset));
}

struct _189 *leancodegen_object_projection_probe(struct _189 *object, unsigned int index)
{
  register struct _189 *$89;
  $89 = lean_ctor_get(object, index);
  return $89;
}

unsigned long long leancodegen_usize_projection_probe(struct _189 *object, unsigned int index)
{
  register unsigned long long $89;
  $89 = lean_ctor_get_usize(object, index);
  return $89;
}

double leancodegen_float_projection_probe(struct _189 *object, unsigned int offset)
{
  register double $89;
  $89 = lean_ctor_get_float(object, offset);
  return $89;
}

float leancodegen_float32_projection_probe(struct _189 *object, unsigned int offset)
{
  register float $89;
  $89 = lean_ctor_get_float32(object, offset);
  return $89;
}

unsigned char leancodegen_uint8_projection_probe(struct _189 *object, unsigned int offset)
{
  register unsigned char $89;
  $89 = lean_ctor_get_uint8(object, offset);
  return $89;
}

unsigned short leancodegen_uint16_projection_probe(struct _189 *object, unsigned int offset)
{
  register unsigned short $89;
  $89 = lean_ctor_get_uint16(object, offset);
  return $89;
}

unsigned int leancodegen_uint32_projection_probe(struct _189 *object, unsigned int offset)
{
  register unsigned int $89;
  $89 = lean_ctor_get_uint32(object, offset);
  return $89;
}

unsigned long long leancodegen_uint64_projection_probe(struct _189 *object, unsigned int offset)
{
  register unsigned long long $89;
  $89 = lean_ctor_get_uint64(object, offset);
  return $89;
}


