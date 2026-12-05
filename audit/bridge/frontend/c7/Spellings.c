/* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Robert Joseph George */
/* The fixture of c7.sh for the literal objects of Lean 4.35's emitGroundDecl
   (Lean/Compiler/LCNF/EmitC.lean), in its spellings: lines 12-15 an unused constructor, closure
   (the zero-capture closure, `.m_objs = {} }`), array and byte array with an empty last member;
   lines 16-17 other spacings and a comment between the braces; line 18 an unused string whose
   text has braces; line 19 an unused closure with one fixed argument; line 20 a used string; line
   22 a string named only inside a string literal and a comment. ccomp 3.18 rejects lines 12-17
   and 20. */
#include <lean/lean.h>
static const lean_ctor_object l_f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 0, .m_other = 0, .m_tag = 0}, .m_objs = {}};
static const lean_closure_object l_f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lean_nat_succ, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_array_object l_f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_sarray_object l_f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_sarray_object) + 0, .m_other = 1, .m_tag = 248}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_closure_object l_f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lean_nat_succ, .m_arity = 1, .m_num_fixed = 0, .m_objs = {	 }  } ;
static const lean_array_object l_f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = { /* no elements */ }};
static const lean_string_object l_f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "= {}} {}"};
static const lean_closure_object l_f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lean_nat_add, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))} };
static const lean_string_object l_f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "hi"};
static const lean_object* l_f___closed__8 = (const lean_object*)&l_f___closed__8_value;
static const lean_string_object l_f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ho"};
LEAN_EXPORT lean_object* l_f(lean_object* x_1) {
lean_object* x_2; x_2 = ((lean_object*)(l_f___closed__8));
lean_object* x_3 = lean_mk_string_unchecked("l_f___closed__9_value", 21, 21); // l_f___closed__7_value
lean_dec(x_3);
return x_2;
}
