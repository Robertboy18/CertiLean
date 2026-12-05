extern void __builtin_debug(int kind, ...);

typedef unsigned char __uint8_t;

typedef __uint8_t uint8_t;

struct _185;

struct _185 {
  int m_rc;
  unsigned int m_cs_sz : 16;
  unsigned int m_other : 8;
  unsigned int m_tag : 8;
};

typedef struct _185 lean_object;

inline static int lean_internal_get_rc(lean_object * o)
{
  return o->m_rc;
}

inline static _Bool lean_is_st(lean_object * o)
{
  return lean_internal_get_rc(o) > 0;
}

inline static _Bool lean_is_exclusive(lean_object * o)
{
  if (lean_is_st(o)) {
    return lean_internal_get_rc(o) == 1;
  } else {
    return 0;
  }
}

uint8_t leancodegen_is_shared_probe(lean_object * object)
{
  return !lean_is_exclusive(object);
}


