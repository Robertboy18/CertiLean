// Lean compiler output
// Module: GroundEmpty
// Imports: public import Init public meta import Init
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Nat_add___boxed(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_addBoth(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_addBoth___boxed(lean_object*, lean_object*);
static const lean_closure_object l_bareFunctions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_add___boxed, .m_arity = 2, .m_num_fixed = 0 };
static const lean_object* l_bareFunctions___closed__0 = (const lean_object*)&l_bareFunctions___closed__0_value;
typedef struct { lean_object m_header; size_t m_size; size_t m_capacity; lean_object * m_data[1]; } lean_array_object_1;
_Static_assert(offsetof(lean_array_object_1, m_data) == offsetof(lean_array_object, m_data), "m_data of lean_array_object_1 is at the offset of the flexible array member");
static const lean_array_object_1 l_bareFunctions___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_bareFunctions___closed__0_value)}};
static const lean_object* l_bareFunctions___closed__1 = (const lean_object*)&l_bareFunctions___closed__1_value;
LEAN_EXPORT const lean_object* l_bareFunctions = (const lean_object*)&l_bareFunctions___closed__1_value;
static const lean_array_object l_noStrings___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0};
static const lean_object* l_noStrings___closed__0 = (const lean_object*)&l_noStrings___closed__0_value;
LEAN_EXPORT const lean_object* l_noStrings = (const lean_object*)&l_noStrings___closed__0_value;
LEAN_EXPORT lean_object* l_addBoth(lean_object* v_a_1_, lean_object* v_b_2_){
_start:
{
lean_object* v___x_3_; 
v___x_3_ = lean_nat_add(v_a_1_, v_b_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_addBoth___boxed(lean_object* v_a_4_, lean_object* v_b_5_){
_start:
{
lean_object* v_res_6_; 
v_res_6_ = l_addBoth(v_a_4_, v_b_5_);
lean_dec(v_b_5_);
lean_dec(v_a_4_);
return v_res_6_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_GroundEmpty(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
