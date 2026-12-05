/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenCertify.Literals

/-!
# Tests of the literal detector of `lake exe certify --compcert`

`LeanCodegenCertify.Literals.rejected` on C text in the spellings of Lean 4.35's `emitGroundDecl`
(`Lean/Compiler/LCNF/EmitC.lean`): a constructor, closure, array and byte array with an empty
last member (`.m_objs = {}}`, the zero-capture closure's `.m_objs = {} }`, `.m_data = {}}`), none
of them used, are rejected; so are other spacings of the braces and of the `;` and a comment
between the braces; a used string is rejected; an unused string whose text is `= {}} {}`, an
unused closure with one fixed argument and an object named only inside a string literal are not.
`LeanCodegenCertify.Literals.reachable` is tested on a repeated reference (`a` names `b` once
and `c` four times, the case where a bound by scheduled names stopped before `b`) and on
branching (`b` and `c` both name `d`). The checks are `#guard`s, evaluated when this module is
elaborated; ccomp's side of the description is `audit/bridge/frontend/c7.sh`.
-/

open LeanCodegenCertify.Literals in
#guard (rejected (String.intercalate "\n" [
  "#include <lean/lean.h>",
  "static const lean_closure_object l_f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_g___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };",
  "static const lean_ctor_object l_f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 0, .m_other = 0, .m_tag = 0}, .m_objs = {}};",
  "static const lean_array_object l_f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};",
  "static const lean_sarray_object l_f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_sarray_object) + 0, .m_other = 1, .m_tag = 248}, .m_size = 0, .m_capacity = 0, .m_data = {}};",
  "static const lean_closure_object l_f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_g___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {	 }  } ;",
  "static const lean_array_object l_f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = { /* no elements */ }};",
  "static const lean_string_object l_f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = \"= {}} {}\"};",
  "static const lean_closure_object l_f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_g___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))} };",
  "static const lean_string_object l_f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = \"hi\"};",
  "static const lean_object* l_f___closed__8 = (const lean_object*)&l_f___closed__8_value;",
  "static const lean_string_object l_f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = \"ho\"};",
  "LEAN_EXPORT lean_object* l_f(lean_object* x_1) {",
  "lean_object* x_2; x_2 = ((lean_object*)(l_f___closed__8));",
  "lean_object* x_3 = lean_mk_string_unchecked(\"l_f___closed__9_value\", 21, 21); // l_f___closed__7_value",
  "return x_2;",
  "}"])).map (·.line) == #[2, 3, 4, 5, 6, 7, 10]

open LeanCodegenCertify.Literals in
#guard (rejected (String.intercalate "\n" [
  "static const lean_closure_object l_f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_g___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };"])).map
    (fun r => (r.kind, r.name, r.empty)) ==
  #[("lean_closure_object", "l_f___closed__0_value", true)]

open LeanCodegenCertify.Literals in
#guard
  let used := reachable #[
    "LEAN_EXPORT lean_object* l_f(void) { return (lean_object*)&a; }",
    "static const lean_ctor_object a = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&b),((lean_object*)&c),((lean_object*)&c),((lean_object*)&c),((lean_object*)&c)}};",
    "static const lean_ctor_object b = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&d)}};",
    "static const lean_ctor_object c = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&e),((lean_object*)&d)}};",
    "static const lean_string_object d = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = \"d\"};",
    "static const lean_string_object e = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = \"e\"};",
    "static const lean_string_object z = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = \"a\"};"]
  ["a", "b", "c", "d", "e"].all used.contains && !used.contains "z" && used.size == 5
