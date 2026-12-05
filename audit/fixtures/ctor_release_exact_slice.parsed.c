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

typedef lean_object * b_lean_obj_arg;

struct _192;

struct _192 {
  lean_object m_header;
  lean_object * m_objs[];
};

typedef struct _192 lean_ctor_object;

uint8_t lean_is_scalar(lean_object * o);

inline static lean_object * lean_box(size_t n)
{
  return (lean_object *) ((size_t) n << 1 | 1);
}

inline static int lean_internal_get_rc(lean_object * o)
{
  return o->m_rc;
}

inline static void lean_internal_sub_rc(lean_object * o, int sub)
{
  o->m_rc -= sub;
}

extern void lean_dec_ref_cold(lean_object * o);

inline static void lean_dec_ref(lean_object * o)
{
  if (lean_internal_get_rc(o) > 1) {
    lean_internal_sub_rc(o, 1);
  } else {
    if (lean_internal_get_rc(o) != 0) {
      lean_dec_ref_cold(o);
    }
  }
}

inline static void lean_dec(lean_object * o)
{
  if (!lean_is_scalar(o)) {
    lean_dec_ref(o);
  }
}

inline static lean_ctor_object * lean_to_ctor(lean_object * o)
{
  return (lean_ctor_object *) o;
}

inline static lean_object * * lean_ctor_obj_cptr(lean_object * o)
{
  return lean_to_ctor(o)->m_objs;
}

inline static void lean_ctor_release(b_lean_obj_arg o, unsigned int i)
{
  lean_object * * objs;
  objs = lean_ctor_obj_cptr(o);
  lean_dec(objs[i]);
  objs[i] = lean_box(0);
}

void leancodegen_ctor_release_probe(b_lean_obj_arg object, unsigned int index)
{
  lean_ctor_release(object, index);
}


