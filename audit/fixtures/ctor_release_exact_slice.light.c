struct _189;
struct _192;
struct _189 {
  int m_rc;
  unsigned int m_cs_sz : 16;
  unsigned int m_other : 8;
  unsigned int m_tag : 8;
};

struct _192 {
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
extern unsigned char lean_is_scalar(struct _189 *);
struct _189 *lean_box(unsigned long long);
int lean_internal_get_rc(struct _189 *);
void lean_internal_sub_rc(struct _189 *, int);
extern void lean_dec_ref_cold(struct _189 *);
void lean_dec_ref(struct _189 *);
void lean_dec(struct _189 *);
struct _192 *lean_to_ctor(struct _189 *);
struct _189 **lean_ctor_obj_cptr(struct _189 *);
void lean_ctor_release(struct _189 *, unsigned int);
void leancodegen_ctor_release_probe(struct _189 *, unsigned int);
struct _189 *lean_box(unsigned long long n)
{
  return (struct _189 *) ((unsigned long long) n << 1 | 1);
}

int lean_internal_get_rc(struct _189 *o)
{
  return (*o).m_rc;
}

void lean_internal_sub_rc(struct _189 *o, int sub)
{
  (*o).m_rc = (*o).m_rc - sub;
}

void lean_dec_ref(struct _189 *o)
{
  register int $85;
  register int $84;
  $85 = lean_internal_get_rc(o);
  if ($85 > 1) {
    lean_internal_sub_rc(o, 1);
  } else {
    $84 = lean_internal_get_rc(o);
    if ($84 != 0) {
      lean_dec_ref_cold(o);
    }
  }
}

void lean_dec(struct _189 *o)
{
  register unsigned char $84;
  $84 = lean_is_scalar(o);
  if (!$84) {
    lean_dec_ref(o);
  }
}

struct _192 *lean_to_ctor(struct _189 *o)
{
  return (struct _192 *) o;
}

struct _189 **lean_ctor_obj_cptr(struct _189 *o)
{
  register struct _192 *$84;
  $84 = lean_to_ctor(o);
  return (*$84).m_objs;
}

void lean_ctor_release(struct _189 *o, unsigned int i)
{
  struct _189 **objs;
  register struct _189 *$85;
  register struct _189 **$84;
  $84 = lean_ctor_obj_cptr(o);
  objs = $84;
  lean_dec(*(objs + i));
  $85 = lean_box(0);
  *(objs + i) = $85;
}

void leancodegen_ctor_release_probe(struct _189 *object, unsigned int index)
{
  lean_ctor_release(object, index);
}


