/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.FrontEnd.Read

/-!
# Tests of the reader on emitted C text

The texts below are whole C files that Lean 4.35 emitted for modules of this repository (each
docstring names the module). `readFile` reads each of them and `File.render` prints it back byte for
byte; `parse` reads the function section of one of them. A file with a `main` entry point, a line
of that entry point, and the initialization functions on their own are outside the image of
`Surface.TranslationUnit.render` and stay rejected, with the messages below. The kernel evaluates
`parseChars` on a real function section and on a line of a `main` entry point, and `parse` on the
empty text (`decide +kernel`); `parse` reads the empty unit back from its text by
`parse_render`. The theorems of the reader use only the axioms `propext`,
`Classical.choice` and `Quot.sound`.
-/

namespace CertiLean.FrontEnd.ReadTest

open LeanCodegen.EmitC.Surface

/-- Whether `readFile` reads `text` and `File.render` prints the file back as `text`. -/
def roundTrips (text : String) : Bool :=
  (readFile text).toOption.map File.render == some text

/-- The message of `readFile` on `text`, or `read` if it reads `text`. -/
def fileMessage (text : String) : String :=
  match readFile text with
  | .ok _ => "read"
  | .error message => message

/-- The message of `parse` on `text`, or `read` if it reads `text`. -/
def parseMessage (text : String) : String :=
  match parse text with
  | .ok _ => "read"
  | .error message => message

/-- The C file of `LeanCodegenTest.Codegen.Promised`: a module without functions (the header, one
initialization function and the footer). -/
def promised : String :=
  "// Lean compiler output\n\
  // Module: LeanCodegenTest.Codegen.Promised\n\
  // Imports: public import Init public meta import Init\n\
  #include <lean/lean.h>\n\
  #if defined(__clang__)\n\
  #pragma clang diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma clang diagnostic ignored \"-Wunused-label\"\n\
  #elif defined(__GNUC__) && !defined(__CLANG__)\n\
  #pragma GCC diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-label\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n\
  #endif\n\
  #ifdef __cplusplus\n\
  extern \"C\" {\n\
  #endif\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  void lean_initialize_runtime_module();\n\
  static bool _G_initialized = false;\n\
  LEAN_EXPORT lean_object* initialize_leanCodegen_LeanCodegenTest_Codegen_Promised(uint8_t builtin) {\n\
  lean_object * res;\n\
  if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));\n\
  _G_initialized = true;\n\
  lean_initialize_runtime_module();\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  return lean_io_result_mk_ok(lean_box(0));\n\
  }\n\
  #ifdef __cplusplus\n\
  }\n\
  #endif\n"

#guard roundTrips promised

/-- The C file of `LeanCodegen.EndToEnd.GetOr0`: declarations and one function definition. -/
def getOr0 : String :=
  "// Lean compiler output\n\
  // Module: LeanCodegen.EndToEnd.GetOr0\n\
  // Imports: public import Init public meta import Init public import LeanCodegen.EndToEnd.GetOr0.Source public import LeanCodegen.Tactic.Codegen.Certificate\n\
  #include <lean/lean.h>\n\
  #if defined(__clang__)\n\
  #pragma clang diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma clang diagnostic ignored \"-Wunused-label\"\n\
  #elif defined(__GNUC__) && !defined(__CLANG__)\n\
  #pragma GCC diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-label\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n\
  #endif\n\
  #ifdef __cplusplus\n\
  extern \"C\" {\n\
  #endif\n\
  lean_object* lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_objectSource(lean_object*);\n\
  extern lean_object* lp_leanCodegen_LeanCodegen_EndToEnd_GetOr0_parameter;\n\
  lean_object* lp_leanCodegen_LeanCodegen_Runtime_State_write(lean_object*, lean_object*, lean_object*);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_EndToEnd_GetOr0_entryState(lean_object*);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_EndToEnd_GetOr0_entryState(lean_object* v_o_1_){\n\
  _start:\n\
  {\n\
  lean_object* v___x_2_; lean_object* v_fst_3_; lean_object* v_snd_4_; lean_object* v___x_5_; lean_object* v_fvarId_6_; lean_object* v___x_7_; \n\
  v___x_2_ = lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_objectSource(v_o_1_);\n\
  v_fst_3_ = lean_ctor_get(v___x_2_, 0);\n\
  lean_inc(v_fst_3_);\n\
  v_snd_4_ = lean_ctor_get(v___x_2_, 1);\n\
  lean_inc(v_snd_4_);\n\
  lean_dec_ref(v___x_2_);\n\
  v___x_5_ = lp_leanCodegen_LeanCodegen_EndToEnd_GetOr0_parameter;\n\
  v_fvarId_6_ = lean_ctor_get(v___x_5_, 0);\n\
  lean_inc(v_fvarId_6_);\n\
  v___x_7_ = lp_leanCodegen_LeanCodegen_Runtime_State_write(v_fst_3_, v_fvarId_6_, v_snd_4_);\n\
  return v___x_7_;\n\
  }\n\
  }\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_EndToEnd_GetOr0_Source(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Certificate(uint8_t builtin);\n\
  void lean_initialize();\n\
  static bool _G_initialized = false;\n\
  LEAN_EXPORT lean_object* initialize_leanCodegen_LeanCodegen_EndToEnd_GetOr0(uint8_t builtin) {\n\
  lean_object * res;\n\
  if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));\n\
  _G_initialized = true;\n\
  lean_initialize();\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_EndToEnd_GetOr0_Source(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Certificate(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  return lean_io_result_mk_ok(lean_box(0));\n\
  }\n\
  #ifdef __cplusplus\n\
  }\n\
  #endif\n"

#guard roundTrips getOr0

/-- The C file of `LeanCodegen.Runtime.Contract.Body`: a `switch` statement. -/
def body : String :=
  "// Lean compiler output\n\
  // Module: LeanCodegen.Runtime.Contract.Body\n\
  // Imports: public import Init public meta import Init public import LeanCodegen.Runtime.Contract.Call public import LeanCodegen.Simulation.Concrete.Call.Callee public import LeanCodegen.Simulation.Concrete.Jump.Framed\n\
  #include <lean/lean.h>\n\
  #if defined(__clang__)\n\
  #pragma clang diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma clang diagnostic ignored \"-Wunused-label\"\n\
  #elif defined(__GNUC__) && !defined(__CLANG__)\n\
  #pragma GCC diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-label\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n\
  #endif\n\
  #ifdef __cplusplus\n\
  extern \"C\" {\n\
  #endif\n\
  LEAN_EXPORT uint8_t lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_LetValue_isModelEvaluated(lean_object*);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_LetValue_isModelEvaluated___boxed(lean_object*);\n\
  LEAN_EXPORT uint8_t lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_LetValue_isModelEvaluated(lean_object* v_x_1_){\n\
  _start:\n\
  {\n\
  switch(lean_obj_tag(v_x_1_))\n\
  {\n\
  case 1:\n\
  {\n\
  uint8_t v___x_2_; \n\
  v___x_2_ = 1;\n\
  return v___x_2_;\n\
  }\n\
  case 6:\n\
  {\n\
  uint8_t v___x_3_; \n\
  v___x_3_ = 1;\n\
  return v___x_3_;\n\
  }\n\
  case 7:\n\
  {\n\
  uint8_t v___x_4_; \n\
  v___x_4_ = 1;\n\
  return v___x_4_;\n\
  }\n\
  case 8:\n\
  {\n\
  uint8_t v___x_5_; \n\
  v___x_5_ = 1;\n\
  return v___x_5_;\n\
  }\n\
  case 15:\n\
  {\n\
  uint8_t v___x_6_; \n\
  v___x_6_ = 1;\n\
  return v___x_6_;\n\
  }\n\
  case 5:\n\
  {\n\
  uint8_t v___x_7_; \n\
  v___x_7_ = 1;\n\
  return v___x_7_;\n\
  }\n\
  default: \n\
  {\n\
  uint8_t v___x_8_; \n\
  v___x_8_ = 0;\n\
  return v___x_8_;\n\
  }\n\
  }\n\
  }\n\
  }\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_LetValue_isModelEvaluated___boxed(lean_object* v_x_9_){\n\
  _start:\n\
  {\n\
  uint8_t v_res_10_; lean_object* v_r_11_; \n\
  v_res_10_ = lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_LetValue_isModelEvaluated(v_x_9_);\n\
  lean_dec(v_x_9_);\n\
  v_r_11_ = lean_box(v_res_10_);\n\
  return v_r_11_;\n\
  }\n\
  }\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_Runtime_Contract_Call(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_Simulation_Concrete_Call_Callee(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_Simulation_Concrete_Jump_Framed(uint8_t builtin);\n\
  void lean_initialize();\n\
  static bool _G_initialized = false;\n\
  LEAN_EXPORT lean_object* initialize_leanCodegen_LeanCodegen_Runtime_Contract_Body(uint8_t builtin) {\n\
  lean_object * res;\n\
  if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));\n\
  _G_initialized = true;\n\
  lean_initialize();\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_Runtime_Contract_Call(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_Simulation_Concrete_Call_Callee(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_Simulation_Concrete_Jump_Framed(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  return lean_io_result_mk_ok(lean_box(0));\n\
  }\n\
  #ifdef __cplusplus\n\
  }\n\
  #endif\n"

#guard roundTrips body

/-- The C file that Lean 4.35 emitted for a test module of this repository, kept here as text: an
`if` statement with an `else` branch. -/
def reservedNumbers : String :=
  "// Lean compiler output\n\
  // Module: LeanCodegenTest.EndToEnd.ReservedNumbersBefore62\n\
  // Imports: public import Init public meta import Init public import LeanCodegen.EndToEnd.EntryCheck\n\
  #include <lean/lean.h>\n\
  #if defined(__clang__)\n\
  #pragma clang diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma clang diagnostic ignored \"-Wunused-label\"\n\
  #elif defined(__GNUC__) && !defined(__CLANG__)\n\
  #pragma GCC diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-label\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n\
  #endif\n\
  #ifdef __cplusplus\n\
  extern \"C\" {\n\
  #endif\n\
  extern lean_object* lp_leanCodegen_LeanCodegen_EndToEnd_lp64ReservedNumbers;\n\
  extern lean_object* lp_leanCodegen_LeanCodegen_EndToEnd_lp64InlineClosureReservedNumbers;\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegenTest_Before62_LeanCodegen_EndToEnd_EntryCheck_reservedNumbers(uint8_t);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegenTest_Before62_LeanCodegen_EndToEnd_EntryCheck_reservedNumbers___boxed(lean_object*);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegenTest_Before62_LeanCodegen_EndToEnd_EntryCheck_reservedNumbers(uint8_t v_x_1_){\n\
  _start:\n\
  {\n\
  if (v_x_1_ == 0)\n\
  {\n\
  lean_object* v___x_2_; \n\
  v___x_2_ = lp_leanCodegen_LeanCodegen_EndToEnd_lp64ReservedNumbers;\n\
  return v___x_2_;\n\
  }\n\
  else\n\
  {\n\
  lean_object* v___x_3_; \n\
  v___x_3_ = lp_leanCodegen_LeanCodegen_EndToEnd_lp64InlineClosureReservedNumbers;\n\
  return v___x_3_;\n\
  }\n\
  }\n\
  }\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegenTest_Before62_LeanCodegen_EndToEnd_EntryCheck_reservedNumbers___boxed(lean_object* v_x_4_){\n\
  _start:\n\
  {\n\
  uint8_t v_x_18__boxed_5_; lean_object* v_res_6_; \n\
  v_x_18__boxed_5_ = lean_unbox(v_x_4_);\n\
  v_res_6_ = lp_leanCodegen_LeanCodegenTest_Before62_LeanCodegen_EndToEnd_EntryCheck_reservedNumbers(v_x_18__boxed_5_);\n\
  return v_res_6_;\n\
  }\n\
  }\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_EndToEnd_EntryCheck(uint8_t builtin);\n\
  void lean_initialize();\n\
  static bool _G_initialized = false;\n\
  LEAN_EXPORT lean_object* initialize_leanCodegen_LeanCodegenTest_EndToEnd_ReservedNumbersBefore62(uint8_t builtin) {\n\
  lean_object * res;\n\
  if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));\n\
  _G_initialized = true;\n\
  lean_initialize();\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_EndToEnd_EntryCheck(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  return lean_io_result_mk_ok(lean_box(0));\n\
  }\n\
  #ifdef __cplusplus\n\
  }\n\
  #endif\n"

#guard roundTrips reservedNumbers

/-- The C file of `LeanCodegenTest.Program.GroundHook`: a `static const` object with a designated
initializer. -/
def groundHook : String :=
  "// Lean compiler output\n\
  // Module: LeanCodegenTest.Program.GroundHook\n\
  // Imports: public import Init public meta import Init public import LeanCodegen.Tactic.Codegen.Certify\n\
  #include <lean/lean.h>\n\
  #if defined(__clang__)\n\
  #pragma clang diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma clang diagnostic ignored \"-Wunused-label\"\n\
  #elif defined(__GNUC__) && !defined(__CLANG__)\n\
  #pragma GCC diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-label\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n\
  #endif\n\
  #ifdef __cplusplus\n\
  extern \"C\" {\n\
  #endif\n\
  static const lean_ctor_object lp_leanCodegen_LeanCodegenTest_Program_GroundHook_pair___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};\n\
  static const lean_object* lp_leanCodegen_LeanCodegenTest_Program_GroundHook_pair___closed__0 = (const lean_object*)&lp_leanCodegen_LeanCodegenTest_Program_GroundHook_pair___closed__0_value;\n\
  LEAN_EXPORT const lean_object* lp_leanCodegen_LeanCodegenTest_Program_GroundHook_pair = (const lean_object*)&lp_leanCodegen_LeanCodegenTest_Program_GroundHook_pair___closed__0_value;\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Certify(uint8_t builtin);\n\
  void lean_initialize();\n\
  static bool _G_initialized = false;\n\
  LEAN_EXPORT lean_object* initialize_leanCodegen_LeanCodegenTest_Program_GroundHook(uint8_t builtin) {\n\
  lean_object * res;\n\
  if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));\n\
  _G_initialized = true;\n\
  lean_initialize();\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Certify(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  return lean_io_result_mk_ok(lean_box(0));\n\
  }\n\
  #ifdef __cplusplus\n\
  }\n\
  #endif\n"

#guard roundTrips groundHook

/-- The C file of `LeanCodegenTest.Codegen.ClosureParameter`: an array initializer. -/
def closureParameter : String :=
  "// Lean compiler output\n\
  // Module: LeanCodegenTest.Codegen.ClosureParameter\n\
  // Imports: public import Init public meta import Init public import LeanCodegen.Tactic.Codegen.Certify public import LeanCodegen.Passes.Boxing.Calls\n\
  #include <lean/lean.h>\n\
  #if defined(__clang__)\n\
  #pragma clang diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma clang diagnostic ignored \"-Wunused-label\"\n\
  #elif defined(__GNUC__) && !defined(__CLANG__)\n\
  #pragma GCC diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-label\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n\
  #endif\n\
  #ifdef __cplusplus\n\
  extern \"C\" {\n\
  #endif\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_Tactic_ClosureParameterTests_applyParam(lean_object*, lean_object*);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_Tactic_ClosureParameterTests_applyTwo(lean_object*, lean_object*, lean_object*);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_Tactic_ClosureParameterTests_applyMany(lean_object*, lean_object*);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_Tactic_ClosureParameterTests_applyParam(lean_object* v_f_1_, lean_object* v_a_2_){\n\
  _start:\n\
  {\n\
  lean_object* v___x_3_; \n\
  v___x_3_ = lean_apply_1(v_f_1_, v_a_2_);\n\
  return v___x_3_;\n\
  }\n\
  }\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_Tactic_ClosureParameterTests_applyTwo(lean_object* v_f_4_, lean_object* v_a_5_, lean_object* v_b_6_){\n\
  _start:\n\
  {\n\
  lean_object* v___x_7_; \n\
  v___x_7_ = lean_apply_2(v_f_4_, v_a_5_, v_b_6_);\n\
  return v___x_7_;\n\
  }\n\
  }\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_Tactic_ClosureParameterTests_applyMany(lean_object* v_f_8_, lean_object* v_a_9_){\n\
  _start:\n\
  {\n\
  lean_object* v___x_10_; \n\
  lean_inc_n(v_a_9_, 16);\n\
  {\n\
  lean_object* _aargs[] = {v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_, v_a_9_};\n\
  v___x_10_ = lean_apply_m(v_f_8_, 17, _aargs);\n\
  }\n\
  return v___x_10_;\n\
  }\n\
  }\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Certify(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_Passes_Boxing_Calls(uint8_t builtin);\n\
  void lean_initialize();\n\
  static bool _G_initialized = false;\n\
  LEAN_EXPORT lean_object* initialize_leanCodegen_LeanCodegenTest_Codegen_ClosureParameter(uint8_t builtin) {\n\
  lean_object * res;\n\
  if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));\n\
  _G_initialized = true;\n\
  lean_initialize();\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Certify(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_Passes_Boxing_Calls(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  return lean_io_result_mk_ok(lean_box(0));\n\
  }\n\
  #ifdef __cplusplus\n\
  }\n\
  #endif\n"

#guard roundTrips closureParameter

/-- The C file of `LeanCodegen.Source.Clight`: labels and `goto`. -/
def clight : String :=
  "// Lean compiler output\n\
  // Module: LeanCodegen.Source.Clight\n\
  // Imports: public import Init public meta import Init public import LeanCodegen.EndToEnd.ScalarRow public import LeanCodegen.Simulation.Concrete.RootEntry public import LeanCodegen.Source.Model\n\
  #include <lean/lean.h>\n\
  #if defined(__clang__)\n\
  #pragma clang diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma clang diagnostic ignored \"-Wunused-label\"\n\
  #elif defined(__GNUC__) && !defined(__CLANG__)\n\
  #pragma GCC diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-label\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n\
  #endif\n\
  #ifdef __cplusplus\n\
  extern \"C\" {\n\
  #endif\n\
  lean_object* lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_objectSource(lean_object*);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_Source_optionArgs(lean_object*);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_Source_optionArgs(lean_object* v_o_1_){\n\
  _start:\n\
  {\n\
  lean_object* v___x_2_; lean_object* v_snd_3_; lean_object* v___x_5_; uint8_t v_isShared_6_; uint8_t v_isSharedCheck_11_; \n\
  v___x_2_ = lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_objectSource(v_o_1_);\n\
  v_snd_3_ = lean_ctor_get(v___x_2_, 1);\n\
  v_isSharedCheck_11_ = !lean_is_exclusive(v___x_2_);\n\
  if (v_isSharedCheck_11_ == 0)\n\
  {\n\
  lean_object* v_unused_12_; \n\
  v_unused_12_ = lean_ctor_get(v___x_2_, 0);\n\
  lean_dec(v_unused_12_);\n\
  v___x_5_ = v___x_2_;\n\
  v_isShared_6_ = v_isSharedCheck_11_;\n\
  goto v_resetjp_4_;\n\
  }\n\
  else\n\
  {\n\
  lean_inc(v_snd_3_);\n\
  lean_dec(v___x_2_);\n\
  v___x_5_ = lean_box(0);\n\
  v_isShared_6_ = v_isSharedCheck_11_;\n\
  goto v_resetjp_4_;\n\
  }\n\
  v_resetjp_4_:\n\
  {\n\
  lean_object* v___x_7_; lean_object* v___x_9_; \n\
  v___x_7_ = lean_box(0);\n\
  if (v_isShared_6_ == 0)\n\
  {\n\
  lean_ctor_set_tag(v___x_5_, 1);\n\
  lean_ctor_set(v___x_5_, 1, v___x_7_);\n\
  lean_ctor_set(v___x_5_, 0, v_snd_3_);\n\
  v___x_9_ = v___x_5_;\n\
  goto v_reusejp_8_;\n\
  }\n\
  else\n\
  {\n\
  lean_object* v_reuseFailAlloc_10_; \n\
  v_reuseFailAlloc_10_ = lean_alloc_ctor(1, 2, 0);\n\
  lean_ctor_set(v_reuseFailAlloc_10_, 0, v_snd_3_);\n\
  lean_ctor_set(v_reuseFailAlloc_10_, 1, v___x_7_);\n\
  v___x_9_ = v_reuseFailAlloc_10_;\n\
  goto v_reusejp_8_;\n\
  }\n\
  v_reusejp_8_:\n\
  {\n\
  return v___x_9_;\n\
  }\n\
  }\n\
  }\n\
  }\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_EndToEnd_ScalarRow(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_Simulation_Concrete_RootEntry(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_Source_Model(uint8_t builtin);\n\
  void lean_initialize();\n\
  static bool _G_initialized = false;\n\
  LEAN_EXPORT lean_object* initialize_leanCodegen_LeanCodegen_Source_Clight(uint8_t builtin) {\n\
  lean_object * res;\n\
  if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));\n\
  _G_initialized = true;\n\
  lean_initialize();\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_EndToEnd_ScalarRow(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_Simulation_Concrete_RootEntry(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_Source_Model(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  return lean_io_result_mk_ok(lean_box(0));\n\
  }\n\
  #ifdef __cplusplus\n\
  }\n\
  #endif\n"

#guard roundTrips clight

/-- The C file of `LeanCodegenTest.Source.Sx`: a string literal in a static string object. -/
def sx : String :=
  "// Lean compiler output\n\
  // Module: LeanCodegenTest.Source.Sx\n\
  // Imports: public import Init public meta import Init public import LeanCodegen.Source.Corpus.IsEven public import LeanCodegen.Source.Sx\n\
  #include <lean/lean.h>\n\
  #if defined(__clang__)\n\
  #pragma clang diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma clang diagnostic ignored \"-Wunused-label\"\n\
  #elif defined(__GNUC__) && !defined(__CLANG__)\n\
  #pragma GCC diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-label\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n\
  #endif\n\
  #ifdef __cplusplus\n\
  extern \"C\" {\n\
  #endif\n\
  lean_object* l_Lean_Name_mkStr1(lean_object*);\n\
  lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);\n\
  static const lean_string_object lp_leanCodegen_LeanCodegenTest_Source_Sx_u___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = \"_uniq\"};\n\
  static const lean_object* lp_leanCodegen_LeanCodegenTest_Source_Sx_u___closed__0 = (const lean_object*)&lp_leanCodegen_LeanCodegenTest_Source_Sx_u___closed__0_value;\n\
  static const lean_ctor_object lp_leanCodegen_LeanCodegenTest_Source_Sx_u___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_leanCodegen_LeanCodegenTest_Source_Sx_u___closed__0_value),LEAN_SCALAR_PTR_LITERAL(237, 141, 162, 170, 202, 74, 55, 55)}};\n\
  static const lean_object* lp_leanCodegen_LeanCodegenTest_Source_Sx_u___closed__1 = (const lean_object*)&lp_leanCodegen_LeanCodegenTest_Source_Sx_u___closed__1_value;\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegenTest_Source_Sx_u(lean_object*);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegenTest_Source_Sx_u(lean_object* v_i_4_){\n\
  _start:\n\
  {\n\
  lean_object* v___x_5_; lean_object* v___x_6_; \n\
  v___x_5_ = ((lean_object*)(lp_leanCodegen_LeanCodegenTest_Source_Sx_u___closed__1));\n\
  v___x_6_ = l_Lean_Name_num___override(v___x_5_, v_i_4_);\n\
  return v___x_6_;\n\
  }\n\
  }\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_Source_Corpus_IsEven(uint8_t builtin);\n\
  lean_object* initialize_leanCodegen_LeanCodegen_Source_Sx(uint8_t builtin);\n\
  void lean_initialize();\n\
  static bool _G_initialized = false;\n\
  LEAN_EXPORT lean_object* initialize_leanCodegen_LeanCodegenTest_Source_Sx(uint8_t builtin) {\n\
  lean_object * res;\n\
  if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));\n\
  _G_initialized = true;\n\
  lean_initialize();\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_Source_Corpus_IsEven(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_leanCodegen_LeanCodegen_Source_Sx(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  return lean_io_result_mk_ok(lean_box(0));\n\
  }\n\
  #ifdef __cplusplus\n\
  }\n\
  #endif\n"

#guard roundTrips sx

/-- The function section of `LeanCodegen.EndToEnd.GetOr0` (its declarations and its definition). -/
def getOr0Section : String :=
  "lean_object* lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_objectSource(lean_object*);\n\
  extern lean_object* lp_leanCodegen_LeanCodegen_EndToEnd_GetOr0_parameter;\n\
  lean_object* lp_leanCodegen_LeanCodegen_Runtime_State_write(lean_object*, lean_object*, lean_object*);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_EndToEnd_GetOr0_entryState(lean_object*);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_EndToEnd_GetOr0_entryState(lean_object* v_o_1_){\n\
  _start:\n\
  {\n\
  lean_object* v___x_2_; lean_object* v_fst_3_; lean_object* v_snd_4_; lean_object* v___x_5_; lean_object* v_fvarId_6_; lean_object* v___x_7_; \n\
  v___x_2_ = lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_objectSource(v_o_1_);\n\
  v_fst_3_ = lean_ctor_get(v___x_2_, 0);\n\
  lean_inc(v_fst_3_);\n\
  v_snd_4_ = lean_ctor_get(v___x_2_, 1);\n\
  lean_inc(v_snd_4_);\n\
  lean_dec_ref(v___x_2_);\n\
  v___x_5_ = lp_leanCodegen_LeanCodegen_EndToEnd_GetOr0_parameter;\n\
  v_fvarId_6_ = lean_ctor_get(v___x_5_, 0);\n\
  lean_inc(v_fvarId_6_);\n\
  v___x_7_ = lp_leanCodegen_LeanCodegen_Runtime_State_write(v_fst_3_, v_fvarId_6_, v_snd_4_);\n\
  return v___x_7_;\n\
  }\n\
  }\n"

#guard (parse getOr0Section).toOption.map TranslationUnit.render == some getOr0Section

/-- The kernel reads the function section of `LeanCodegen.EndToEnd.GetOr0` from its characters. -/
example :
    (parseChars (chars%
      "lean_object* lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_objectSource(lean_object*);\n\
      extern lean_object* lp_leanCodegen_LeanCodegen_EndToEnd_GetOr0_parameter;\n\
      lean_object* lp_leanCodegen_LeanCodegen_Runtime_State_write(lean_object*, lean_object*, lean_object*);\n\
      LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_EndToEnd_GetOr0_entryState(lean_object*);\n\
      LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_EndToEnd_GetOr0_entryState(lean_object* v_o_1_){\n\
      _start:\n\
      {\n\
      lean_object* v___x_2_; lean_object* v_fst_3_; lean_object* v_snd_4_; lean_object* v___x_5_; lean_object* v_fvarId_6_; lean_object* v___x_7_; \n\
      v___x_2_ = lp_leanCodegen_LeanCodegen_CompCert_V318_Concrete_Runtime_objectSource(v_o_1_);\n\
      v_fst_3_ = lean_ctor_get(v___x_2_, 0);\n\
      lean_inc(v_fst_3_);\n\
      v_snd_4_ = lean_ctor_get(v___x_2_, 1);\n\
      lean_inc(v_snd_4_);\n\
      lean_dec_ref(v___x_2_);\n\
      v___x_5_ = lp_leanCodegen_LeanCodegen_EndToEnd_GetOr0_parameter;\n\
      v_fvarId_6_ = lean_ctor_get(v___x_5_, 0);\n\
      lean_inc(v_fvarId_6_);\n\
      v___x_7_ = lp_leanCodegen_LeanCodegen_Runtime_State_write(v_fst_3_, v_fvarId_6_, v_snd_4_);\n\
      return v___x_7_;\n\
      }\n\
      }\n")).isOk = true := by
  decide +kernel

/-- The kernel reads the empty text. The kernel evaluates `parse` only on very short texts: it
decodes the UTF-8 bytes of a `String` by unfolding the well-founded recursion of
`ByteArray.utf8Decode?`. -/
example : (parse "").isOk = true := by
  decide +kernel

/-- `parse` reads the empty translation unit back from its text, by `parse_render`. -/
example : parse (TranslationUnit.render ⟨[]⟩) = .ok ⟨[]⟩ :=
  parse_render rfl rfl rfl

/-- The C file of `LeanCodegenTest.CompCert.Twice`, which has a `main` entry point. -/
def twice : String :=
  "// Lean compiler output\n\
  // Module: LeanCodegenTest.CompCert.Twice\n\
  // Imports: public import Init public meta import Init\n\
  #include <lean/lean.h>\n\
  #if defined(__clang__)\n\
  #pragma clang diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma clang diagnostic ignored \"-Wunused-label\"\n\
  #elif defined(__GNUC__) && !defined(__CLANG__)\n\
  #pragma GCC diagnostic ignored \"-Wunused-parameter\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-label\"\n\
  #pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n\
  #endif\n\
  #ifdef __cplusplus\n\
  extern \"C\" {\n\
  #endif\n\
  uint32_t lean_uint32_add(uint32_t, uint32_t);\n\
  LEAN_EXPORT uint32_t lp_leanCodegen_twice(uint32_t);\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_twice___boxed(lean_object*);\n\
  LEAN_EXPORT lean_object* _lean_main();\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_main___boxed(lean_object*);\n\
  LEAN_EXPORT uint32_t lp_leanCodegen_twice(uint32_t v_n_1_){\n\
  _start:\n\
  {\n\
  uint32_t v___x_2_; \n\
  v___x_2_ = lean_uint32_add(v_n_1_, v_n_1_);\n\
  return v___x_2_;\n\
  }\n\
  }\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_twice___boxed(lean_object* v_n_3_){\n\
  _start:\n\
  {\n\
  uint32_t v_n_boxed_4_; uint32_t v_res_5_; lean_object* v_r_6_; \n\
  v_n_boxed_4_ = lean_unbox_uint32(v_n_3_);\n\
  lean_dec(v_n_3_);\n\
  v_res_5_ = lp_leanCodegen_twice(v_n_boxed_4_);\n\
  v_r_6_ = lean_box_uint32(v_res_5_);\n\
  return v_r_6_;\n\
  }\n\
  }\n\
  LEAN_EXPORT lean_object* _lean_main(){\n\
  _start:\n\
  {\n\
  uint32_t v___x_8_; uint32_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; \n\
  v___x_8_ = 21;\n\
  v___x_9_ = lp_leanCodegen_twice(v___x_8_);\n\
  v___x_10_ = lean_box_uint32(v___x_9_);\n\
  v___x_11_ = lean_alloc_ctor(0, 1, 0);\n\
  lean_ctor_set(v___x_11_, 0, v___x_10_);\n\
  return v___x_11_;\n\
  }\n\
  }\n\
  LEAN_EXPORT lean_object* lp_leanCodegen_main___boxed(lean_object* v_a_12_){\n\
  _start:\n\
  {\n\
  lean_object* v_res_13_; \n\
  v_res_13_ = _lean_main();\n\
  return v_res_13_;\n\
  }\n\
  }\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  lean_object* initialize_Init(uint8_t builtin);\n\
  void lean_initialize_runtime_module();\n\
  static bool _G_initialized = false;\n\
  LEAN_EXPORT lean_object* initialize_leanCodegen_LeanCodegenTest_CompCert_Twice(uint8_t builtin) {\n\
  lean_object * res;\n\
  if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));\n\
  _G_initialized = true;\n\
  lean_initialize_runtime_module();\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  res = initialize_Init(builtin);\n\
  if (lean_io_result_is_error(res)) return res;\n\
  lean_dec_ref(res);\n\
  return lean_io_result_mk_ok(lean_box(0));\n\
  }\n\
  char ** lean_setup_args(int argc, char ** argv);\n\
  #if defined(WIN32) || defined(_WIN32)\n\
  #include <windows.h>\n\
  #endif\n\
  lean_object* run_main(int argc, char ** argv) {\n\
  \x20   return _lean_main();\n\
  }\n\
  int main(int argc, char ** argv) {\n\
  #if defined(WIN32) || defined(_WIN32)\n\
  \x20 SetErrorMode(SEM_FAILCRITICALERRORS);\n\
  \x20 SetConsoleOutputCP(CP_UTF8);\n\
  #endif\n\
  \x20 lean_object* res;\n\
  \x20 argv = lean_setup_args(argc, argv);\n\
  \x20 res = initialize_leanCodegen_LeanCodegenTest_CompCert_Twice(1 /* builtin */);\n\
  \x20 lean_io_mark_end_initialization();\n\
  \x20 if (lean_io_result_is_ok(res)) {\n\
  \x20   lean_dec_ref(res);\n\
  \x20   lean_init_task_manager();\n\
  \x20   res = lean_run_main(&run_main, argc, argv);\n\
  \x20 }\n\
  \x20 lean_finalize_task_manager();\n\
  \x20 if (lean_io_result_is_ok(res)) {\n\
  \x20   int ret = lean_unbox_uint32(lean_io_result_get_value(res));\n\
  \x20   lean_dec_ref(res);\n\
  \x20   return ret;\n\
  \x20 } else {\n\
  \x20   lean_io_result_show_error(res);\n\
  \x20   lean_dec_ref(res);\n\
  \x20   return 1;\n\
  \x20 }\n\
  }\n\
  #ifdef __cplusplus\n\
  }\n\
  #endif\n"

/-- info: "line 76: a comment" -/
#guard_msgs in
#eval fileMessage twice

/-- The kernel rejects the line of the `main` entry point of `LeanCodegenTest.CompCert.Twice` that
calls its initialization function. -/
example :
    (parseChars (chars%
      "\x20 res = initialize_leanCodegen_LeanCodegenTest_CompCert_Twice(1 /* builtin */);\n")).isOk = false := by
  decide +kernel

/-- info: "line 5: expected `;` or `{` after a parameter clause before \" {\\nlean_object * res;\\nif \"" -/
#guard_msgs in
#eval parseMessage "lean_object* initialize_Init(uint8_t builtin);\n\
    lean_object* initialize_Init(uint8_t builtin);\n\
    void lean_initialize_runtime_module();\n\
    static bool _G_initialized = false;\n\
    LEAN_EXPORT lean_object* initialize_leanCodegen_LeanCodegenTest_Codegen_Promised(uint8_t builtin) {\n\
    lean_object * res;\n\
    if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));\n\
    _G_initialized = true;\n\
    lean_initialize_runtime_module();\n\
    res = initialize_Init(builtin);\n\
    if (lean_io_result_is_error(res)) return res;\n\
    lean_dec_ref(res);\n\
    res = initialize_Init(builtin);\n\
    if (lean_io_result_is_error(res)) return res;\n\
    lean_dec_ref(res);\n\
    return lean_io_result_mk_ok(lean_box(0));\n\
    }\n"

/-- info: 'CertiLean.FrontEnd.header_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms header_eq

/-- info: 'CertiLean.FrontEnd.Read.print_of_checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Read.print_of_checked

/-- info: 'CertiLean.FrontEnd.render_of_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms render_of_parse

/-- info: 'CertiLean.FrontEnd.render_of_readFile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms render_of_readFile

/-- info: 'CertiLean.FrontEnd.Read.checked_of_print' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Read.checked_of_print

/-- info: 'CertiLean.FrontEnd.parse_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parse_render

end CertiLean.FrontEnd.ReadTest
