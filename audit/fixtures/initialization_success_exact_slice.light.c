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
extern struct lean_object *lean_alloc_ctor(unsigned int, unsigned int, unsigned int);
extern void lean_ctor_set(struct lean_object *, unsigned int, struct lean_object *);
struct lean_object *lean_box(unsigned long long);
struct lean_object *lean_io_result_mk_ok(struct lean_object *);
struct lean_object *leancodegen_initializer_success(unsigned char);
struct lean_object *lean_box(unsigned long long n)
{
  return (struct lean_object *) ((unsigned long long) n << 1 | 1);
}

struct lean_object *lean_io_result_mk_ok(struct lean_object *value)
{
  struct lean_object *result;
  register struct lean_object *$69;
  $69 = lean_alloc_ctor(0, 1, 0);
  result = $69;
  lean_ctor_set(result, 0, value);
  return result;
}

_Bool initialized = 0;

struct lean_object *leancodegen_initializer_success(unsigned char builtin)
{
  register struct lean_object *$72;
  register struct lean_object *$71;
  register struct lean_object *$70;
  register struct lean_object *$69;
  if (initialized) {
    $69 = lean_box(0);
    $70 = lean_io_result_mk_ok($69);
    return $70;
  }
  initialized = 1;
  $71 = lean_box(0);
  $72 = lean_io_result_mk_ok($71);
  return $72;
}


