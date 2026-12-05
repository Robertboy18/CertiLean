extern void __builtin_debug(int kind, ...);

typedef unsigned long size_t;

typedef unsigned char __uint8_t;

typedef __uint8_t uint8_t;

struct _189;

struct _189 {
  int m_rc;
  unsigned int m_cs_sz : 16;
  unsigned int m_other : 8;
  unsigned int m_tag : 8;
};

typedef struct _189 lean_object;

uint8_t lean_is_scalar(lean_object * o);

inline static size_t lean_unbox(lean_object * o)
{
  return (size_t) o >> 1;
}

inline static uint8_t lean_ptr_tag(lean_object * o)
{
  return o->m_tag;
}

inline static unsigned int lean_obj_tag(lean_object * o)
{
  if (lean_is_scalar(o)) {
    return lean_unbox(o);
  } else {
    return lean_ptr_tag(o);
  }
}

unsigned int leancodegen_lean_obj_tag_probe(lean_object * object)
{
  return lean_obj_tag(object);
}


