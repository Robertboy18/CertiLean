extern void __builtin_debug(int kind, ...);

typedef unsigned long size_t;

typedef unsigned char __uint8_t;

typedef unsigned int __uint32_t;

typedef __uint8_t uint8_t;

typedef __uint32_t uint32_t;

struct _189;

struct _189 {
  int m_rc;
  unsigned int m_cs_sz : 16;
  unsigned int m_other : 8;
  unsigned int m_tag : 8;
};

typedef struct _189 lean_object;

typedef lean_object * b_lean_obj_arg;

typedef lean_object * b_lean_obj_res;

struct _193;

struct _193 {
  lean_object m_header;
  lean_object * m_objs[];
};

typedef struct _193 lean_ctor_object;

inline static size_t lean_unbox(b_lean_obj_arg o)
{
  return (size_t) o >> 1;
}

inline static uint8_t lean_ptr_tag(b_lean_obj_arg o)
{
  return o->m_tag;
}

inline static lean_ctor_object * lean_to_ctor(b_lean_obj_arg o)
{
  return (lean_ctor_object *) o;
}

inline static lean_object * * lean_ctor_obj_cptr(b_lean_obj_arg o)
{
  return lean_to_ctor(o)->m_objs;
}

inline static b_lean_obj_res lean_ctor_get(b_lean_obj_arg o, unsigned int i)
{
  return lean_ctor_obj_cptr(o)[i];
}

inline static uint32_t lean_ctor_get_uint32(b_lean_obj_arg o,
                                            unsigned int offset)
{
  return *((uint32_t *) ((uint8_t *) lean_ctor_obj_cptr(o) + offset));
}

inline static uint32_t lean_unbox_uint32(b_lean_obj_arg o)
{
  if (sizeof(void *) == 4) {
    return lean_ctor_get_uint32(o, 0);
  } else {
    return lean_unbox(o);
  }
}

inline static _Bool lean_io_result_is_ok(b_lean_obj_arg r)
{
  return lean_ptr_tag(r) == 0;
}

inline static b_lean_obj_res lean_io_result_get_value(b_lean_obj_arg r)
{
  return lean_ctor_get(r, 0);
}

uint32_t leancodegen_unbox_uint32_probe(b_lean_obj_arg object)
{
  return lean_unbox_uint32(object);
}

_Bool leancodegen_io_result_is_ok_probe(b_lean_obj_arg result)
{
  return lean_io_result_is_ok(result);
}

b_lean_obj_res leancodegen_io_result_get_value_probe(b_lean_obj_arg result)
{
  return lean_io_result_get_value(result);
}


