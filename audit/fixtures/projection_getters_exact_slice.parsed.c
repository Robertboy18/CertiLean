extern void __builtin_debug(int kind, ...);

typedef unsigned long size_t;

typedef unsigned char __uint8_t;

typedef unsigned short __uint16_t;

typedef unsigned int __uint32_t;

typedef unsigned long __uint64_t;

typedef __uint8_t uint8_t;

typedef __uint16_t uint16_t;

typedef __uint32_t uint32_t;

typedef __uint64_t uint64_t;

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

inline static lean_ctor_object * lean_to_ctor(lean_object * o)
{
  return (lean_ctor_object *) o;
}

inline static lean_object * * lean_ctor_obj_cptr(lean_object * o)
{
  return lean_to_ctor(o)->m_objs;
}

inline static b_lean_obj_res lean_ctor_get(b_lean_obj_arg o, unsigned int i)
{
  return lean_ctor_obj_cptr(o)[i];
}

inline static size_t lean_ctor_get_usize(b_lean_obj_arg o, unsigned int i)
{
  return *((size_t *) (lean_ctor_obj_cptr(o) + i));
}

inline static uint8_t lean_ctor_get_uint8(b_lean_obj_arg o,
                                          unsigned int offset)
{
  return *((uint8_t *) ((uint8_t *) lean_ctor_obj_cptr(o) + offset));
}

inline static uint16_t lean_ctor_get_uint16(b_lean_obj_arg o,
                                            unsigned int offset)
{
  return *((uint16_t *) ((uint8_t *) lean_ctor_obj_cptr(o) + offset));
}

inline static uint32_t lean_ctor_get_uint32(b_lean_obj_arg o,
                                            unsigned int offset)
{
  return *((uint32_t *) ((uint8_t *) lean_ctor_obj_cptr(o) + offset));
}

inline static uint64_t lean_ctor_get_uint64(b_lean_obj_arg o,
                                            unsigned int offset)
{
  return *((uint64_t *) ((uint8_t *) lean_ctor_obj_cptr(o) + offset));
}

inline static double lean_ctor_get_float(b_lean_obj_arg o,
                                         unsigned int offset)
{
  return *((double *) ((uint8_t *) lean_ctor_obj_cptr(o) + offset));
}

inline static float lean_ctor_get_float32(b_lean_obj_arg o,
                                          unsigned int offset)
{
  return *((float *) ((uint8_t *) lean_ctor_obj_cptr(o) + offset));
}

b_lean_obj_res leancodegen_object_projection_probe(b_lean_obj_arg object,
                                                   unsigned int index)
{
  return lean_ctor_get(object, index);
}

size_t leancodegen_usize_projection_probe(b_lean_obj_arg object,
                                          unsigned int index)
{
  return lean_ctor_get_usize(object, index);
}

double leancodegen_float_projection_probe(b_lean_obj_arg object,
                                          unsigned int offset)
{
  return lean_ctor_get_float(object, offset);
}

float leancodegen_float32_projection_probe(b_lean_obj_arg object,
                                           unsigned int offset)
{
  return lean_ctor_get_float32(object, offset);
}

uint8_t leancodegen_uint8_projection_probe(b_lean_obj_arg object,
                                           unsigned int offset)
{
  return lean_ctor_get_uint8(object, offset);
}

uint16_t leancodegen_uint16_projection_probe(b_lean_obj_arg object,
                                             unsigned int offset)
{
  return lean_ctor_get_uint16(object, offset);
}

uint32_t leancodegen_uint32_projection_probe(b_lean_obj_arg object,
                                             unsigned int offset)
{
  return lean_ctor_get_uint32(object, offset);
}

uint64_t leancodegen_uint64_projection_probe(b_lean_obj_arg object,
                                             unsigned int offset)
{
  return lean_ctor_get_uint64(object, offset);
}


