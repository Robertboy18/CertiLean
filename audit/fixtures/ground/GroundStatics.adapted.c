// Lean compiler output
// Module: GroundStatics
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
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
typedef struct { lean_object m_header; size_t m_size; size_t m_capacity; size_t m_length; char m_data[6]; } lean_string_object_6;
_Static_assert(offsetof(lean_string_object_6, m_data) == offsetof(lean_string_object, m_data), "m_data of lean_string_object_6 is at the offset of the flexible array member");
static const lean_string_object_6 l_greeting___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hello"};
static const lean_object* l_greeting___closed__0 = (const lean_object*)&l_greeting___closed__0_value;
LEAN_EXPORT const lean_object* l_greeting = (const lean_object*)&l_greeting___closed__0_value;
LEAN_EXPORT lean_object* l_addBoth(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_addBoth___boxed(lean_object*, lean_object*);
typedef struct { lean_object m_header; size_t m_size; size_t m_capacity; size_t m_length; char m_data[2]; } lean_string_object_2;
_Static_assert(offsetof(lean_string_object_2, m_data) == offsetof(lean_string_object, m_data), "m_data of lean_string_object_2 is at the offset of the flexible array member");
static const lean_string_object_2 l_mixedConstant___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "m"};
static const lean_object* l_mixedConstant___closed__0 = (const lean_object*)&l_mixedConstant___closed__0_value;
typedef struct { lean_object m_header; lean_object * m_objs[3]; } lean_ctor_object_3;
_Static_assert(offsetof(lean_ctor_object_3, m_objs) == offsetof(lean_ctor_object, m_objs), "m_objs of lean_ctor_object_3 is at the offset of the flexible array member");
static const lean_ctor_object_3 l_mixedConstant___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + sizeof(size_t)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_mixedConstant___closed__0_value),(lean_object*)(size_t)(7ULL),LEAN_SCALAR_PTR_LITERAL(112, 17, 1, 0, 3, 0, 0, 0)}};
static const lean_object* l_mixedConstant___closed__1 = (const lean_object*)&l_mixedConstant___closed__1_value;
LEAN_EXPORT const lean_object* l_mixedConstant = (const lean_object*)&l_mixedConstant___closed__1_value;
LEAN_EXPORT lean_object* l_functions___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_functions___lam__0___boxed(lean_object*, lean_object*);
typedef struct { lean_object m_header; void * m_fun; uint16_t m_arity; uint16_t m_num_fixed; lean_object * m_objs[1]; } lean_closure_object_1;
_Static_assert(offsetof(lean_closure_object_1, m_objs) == offsetof(lean_closure_object, m_objs), "m_objs of lean_closure_object_1 is at the offset of the flexible array member");
static const lean_closure_object_1 l_functions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_functions___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_functions___closed__0 = (const lean_object*)&l_functions___closed__0_value;
static const lean_closure_object_1 l_functions___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_functions___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))} };
static const lean_object* l_functions___closed__1 = (const lean_object*)&l_functions___closed__1_value;
typedef struct { lean_object m_header; size_t m_size; size_t m_capacity; lean_object * m_data[2]; } lean_array_object_2;
_Static_assert(offsetof(lean_array_object_2, m_data) == offsetof(lean_array_object, m_data), "m_data of lean_array_object_2 is at the offset of the flexible array member");
static const lean_array_object_2 l_functions___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l_functions___closed__0_value),((lean_object*)&l_functions___closed__1_value)}};
static const lean_object* l_functions___closed__2 = (const lean_object*)&l_functions___closed__2_value;
LEAN_EXPORT const lean_object* l_functions = (const lean_object*)&l_functions___closed__2_value;
typedef struct { lean_object m_header; size_t m_size; size_t m_capacity; size_t m_length; char m_data[3]; } lean_string_object_3;
_Static_assert(offsetof(lean_string_object_3, m_data) == offsetof(lean_string_object, m_data), "m_data of lean_string_object_3 is at the offset of the flexible array member");
static const lean_string_object_3 l_answer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "no"};
static const lean_object* l_answer___closed__0 = (const lean_object*)&l_answer___closed__0_value;
typedef struct { lean_object m_header; size_t m_size; size_t m_capacity; size_t m_length; char m_data[4]; } lean_string_object_4;
_Static_assert(offsetof(lean_string_object_4, m_data) == offsetof(lean_string_object, m_data), "m_data of lean_string_object_4 is at the offset of the flexible array member");
static const lean_string_object_4 l_answer___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "yes"};
static const lean_object* l_answer___closed__1 = (const lean_object*)&l_answer___closed__1_value;
LEAN_EXPORT lean_object* l_answer(uint8_t);
LEAN_EXPORT lean_object* l_answer___boxed(lean_object*);
LEAN_EXPORT lean_object* l_addBoth(lean_object* v_a_3_, lean_object* v_b_4_){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = lean_nat_add(v_a_3_, v_b_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_addBoth___boxed(lean_object* v_a_6_, lean_object* v_b_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = l_addBoth(v_a_6_, v_b_7_);
lean_dec(v_b_7_);
lean_dec(v_a_6_);
return v_res_8_;
}
}
LEAN_EXPORT lean_object* l_functions___lam__0(lean_object* v___x_16_, lean_object* v___y_17_){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = lean_nat_add(v___x_16_, v___y_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_functions___lam__0___boxed(lean_object* v___x_19_, lean_object* v___y_20_){
_start:
{
lean_object* v_res_21_; 
v_res_21_ = l_functions___lam__0(v___x_19_, v___y_20_);
lean_dec(v___y_20_);
lean_dec(v___x_19_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_answer(uint8_t v_b_35_){
_start:
{
if (v_b_35_ == 0)
{
lean_object* v___x_36_; 
v___x_36_ = ((lean_object*)(l_answer___closed__0));
return v___x_36_;
}
else
{
lean_object* v___x_37_; 
v___x_37_ = ((lean_object*)(l_answer___closed__1));
return v___x_37_;
}
}
}
LEAN_EXPORT lean_object* l_answer___boxed(lean_object* v_b_38_){
_start:
{
uint8_t v_b_boxed_39_; lean_object* v_res_40_; 
v_b_boxed_39_ = lean_unbox(v_b_38_);
v_res_40_ = l_answer(v_b_boxed_39_);
return v_res_40_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_GroundStatics(uint8_t builtin) {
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
