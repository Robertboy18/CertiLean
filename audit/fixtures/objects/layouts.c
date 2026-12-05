/*
 * Copyright (c) 2026 Robert Joseph George. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Robert Joseph George
 *
 * The layouts of the lean.h object structures (audit/fixtures/README.md, "Object structures").
 * For each type T, witness_T is a pointer to T, so that clightgen's type of witness_T names the
 * composite of T, and layout_T holds sizeof(T), _Alignof(T) and the offsets of the members of T
 * that are not bit fields, in declaration order.
 */
#include <stddef.h>
#include <lean/lean.h>

lean_object *witness_lean_object;
lean_ctor_object *witness_lean_ctor_object;
lean_array_object *witness_lean_array_object;
lean_sarray_object *witness_lean_sarray_object;
lean_string_object *witness_lean_string_object;
lean_closure_object *witness_lean_closure_object;
lean_ref_object *witness_lean_ref_object;
lean_thunk_object *witness_lean_thunk_object;
lean_task_imp *witness_lean_task_imp;
lean_task_object *witness_lean_task_object;

size_t layout_lean_object[] = {sizeof(lean_object), _Alignof(lean_object),
  offsetof(lean_object, m_rc)};
size_t layout_lean_ctor_object[] = {sizeof(lean_ctor_object), _Alignof(lean_ctor_object),
  offsetof(lean_ctor_object, m_header), offsetof(lean_ctor_object, m_objs)};
size_t layout_lean_array_object[] = {sizeof(lean_array_object), _Alignof(lean_array_object),
  offsetof(lean_array_object, m_header), offsetof(lean_array_object, m_size),
  offsetof(lean_array_object, m_capacity), offsetof(lean_array_object, m_data)};
size_t layout_lean_sarray_object[] = {sizeof(lean_sarray_object), _Alignof(lean_sarray_object),
  offsetof(lean_sarray_object, m_header), offsetof(lean_sarray_object, m_size),
  offsetof(lean_sarray_object, m_capacity), offsetof(lean_sarray_object, m_data)};
size_t layout_lean_string_object[] = {sizeof(lean_string_object), _Alignof(lean_string_object),
  offsetof(lean_string_object, m_header), offsetof(lean_string_object, m_size),
  offsetof(lean_string_object, m_capacity), offsetof(lean_string_object, m_length),
  offsetof(lean_string_object, m_data)};
size_t layout_lean_closure_object[] = {sizeof(lean_closure_object), _Alignof(lean_closure_object),
  offsetof(lean_closure_object, m_header), offsetof(lean_closure_object, m_fun),
  offsetof(lean_closure_object, m_arity), offsetof(lean_closure_object, m_num_fixed),
  offsetof(lean_closure_object, m_objs)};
size_t layout_lean_ref_object[] = {sizeof(lean_ref_object), _Alignof(lean_ref_object),
  offsetof(lean_ref_object, m_header), offsetof(lean_ref_object, m_value)};
size_t layout_lean_thunk_object[] = {sizeof(lean_thunk_object), _Alignof(lean_thunk_object),
  offsetof(lean_thunk_object, m_header), offsetof(lean_thunk_object, m_value),
  offsetof(lean_thunk_object, m_closure)};
size_t layout_lean_task_imp[] = {sizeof(lean_task_imp), _Alignof(lean_task_imp),
  offsetof(lean_task_imp, m_closure), offsetof(lean_task_imp, m_head_dep), offsetof(lean_task_imp,
  m_next_dep), offsetof(lean_task_imp, m_prio), offsetof(lean_task_imp, m_canceled),
  offsetof(lean_task_imp, m_keep_alive), offsetof(lean_task_imp, m_deleted)};
size_t layout_lean_task_object[] = {sizeof(lean_task_object), _Alignof(lean_task_object),
  offsetof(lean_task_object, m_header), offsetof(lean_task_object, m_value),
  offsetof(lean_task_object, m_imp)};
