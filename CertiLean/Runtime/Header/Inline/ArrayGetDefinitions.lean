/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Nat.CompareDefinitions
public import CertiLean.Runtime.Header.Inline.StringSizeDefinitions

/-!
# The Clight bodies of `lean_array_get_core`, `lean_array_uget_borrowed` and `lean_array_fget_borrowed`

The CompCert 3.18 Clight of the Lean 4.37.0 runtime-header functions behind the externs
`Array.ugetBorrowed` and (through `lean_unbox`) `Array.getInternalBorrowed`, before `SimplLocals`
(the parameters live in memory, `.variable`):

    static inline lean_array_object * lean_to_array(lean_object * o) {
        assert(lean_is_array(o)); return (lean_array_object*)(o); }
    static inline b_lean_obj_res lean_array_get_core(b_lean_obj_arg o, size_t i) {
        assert(i < lean_array_size(o)); return lean_to_array(o)->m_data[i]; }
    static inline b_lean_obj_res lean_array_uget_borrowed(b_lean_obj_arg a, size_t i) {
        return lean_array_get_core(a, i); }
    static inline lean_obj_res lean_array_fget_borrowed(b_lean_obj_arg a, b_lean_obj_arg i) {
        return lean_array_get_core(a, lean_unbox(i)); }

(lean.h:774, 1055-1057, 1104-1106 and 1112-1114). Release builds define `NDEBUG`, so the assertions give no
statement.

`lean_to_array` is `StringSizeClight.toStringFunction` at the identifiers of the array functions
(as for `lean_array_size`). In `lean_array_get_core` the call `lean_to_array(o)` gets `_t'1`
(`firstTemporary`); `m_data` is the flexible array member `lean_object * m_data[]`, which
CompCert types as an array of length 0, and `m_data[i]` is `*(m_data + i)` at the type
`lean_object *`. In `lean_array_uget_borrowed` the call of `lean_array_get_core` gets `_t'1`; in
`lean_array_fget_borrowed` the call `lean_unbox(i)` gets `_t'1` (`firstTemporary`) and the call of
`lean_array_get_core` gets `_t'2` (`secondTemporary`).
This module holds definitions only; `CertiLean.Contract.Rows.ArrayGet` states their executions.

* `Identifiers`: the string-size identifiers at the array functions, the member `m_data`, the
  `size_t` parameter `i` and the function `lean_array_get_core`.
* `slotRead`, `getCoreFunction`: the read `_t'1->m_data[i]` and the function
  `lean_array_get_core`, at the `lean_object *` type `pointer`.
* `ugetBorrowedFunction`: the function `lean_array_uget_borrowed`.
* `fgetBorrowedFunction`: the function `lean_array_fget_borrowed`.
-/

@[expose] public section

namespace CertiLean.EmitC.ArrayGetClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.StringSizeClight (stringType stringPointerType toStringFunctionType)
open CertiLean.EmitC.ScalarClight (uint64Type)

/-- The identifiers of `lean_array_get_core` and `lean_array_uget_borrowed`: those of
`StringSizeClight.Identifiers` at the array functions (`toString` is `lean_to_array`,
`stringObject` is `lean_array_object`, `object` is the parameter `o` of `lean_array_get_core`,
`string` the parameter `a` of `lean_array_uget_borrowed`), and the following. -/
structure Identifiers extends StringSizeClight.Identifiers where
  /-- The member `m_data` of `lean_array_object`. -/
  dataMember : Clight.Ident
  /-- The `size_t` parameter `i` of both functions. -/
  index : Clight.Ident
  /-- `lean_array_get_core`. -/
  getCore : Clight.Ident
  /-- `lean_unbox`, which `lean_array_fget_borrowed` calls. -/
  unbox : Clight.Ident

/-- `lean_object * m_data[]`, the flexible array member, at the element type `pointer`. -/
def dataType (pointer : Clight.CType) : Clight.CType :=
  .array pointer 0 Clight.noAttr

/-- `lean_object * (lean_object *, size_t)`, the type of `lean_array_get_core`. -/
def getCoreFunctionType (pointer : Clight.CType) : Clight.CType :=
  .function [pointer, uint64Type] pointer Clight.defaultCallingConvention

/-- The read `_t'1->m_data[i]` of `lean_array_get_core`: the dereference of `m_data + i` at the
type `pointer`. -/
def slotRead (pointer : Clight.CType) (ids : Identifiers) : Clight.Expr :=
  .dereference
    (.binary .add
      (.field
        (.dereference (.tempVariable ids.firstTemporary (stringPointerType ids.toIdentifiers))
          (stringType ids.toIdentifiers))
        ids.dataMember (dataType pointer))
      (.variable ids.index uint64Type) (.pointer pointer Clight.noAttr))
    pointer

/-- `b_lean_obj_res lean_array_get_core(b_lean_obj_arg o, size_t i)` before `SimplLocals`: the
body calls `lean_to_array(o)` into `_t'1` and returns `_t'1->m_data[i]`. -/
def getCoreFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.object, pointer), (ids.index, uint64Type)]
  variables := []
  temporaries := [(ids.firstTemporary, stringPointerType ids.toIdentifiers)]
  body :=
    .sequence
      (Clight.Statement.makeSeq [
        .call (some ids.firstTemporary)
          (.variable ids.toString (toStringFunctionType pointer ids.toIdentifiers))
          [.variable ids.object pointer]])
      (.return (some (slotRead pointer ids)))

/-- `b_lean_obj_res lean_array_uget_borrowed(b_lean_obj_arg a, size_t i)` before `SimplLocals`:
the body calls `lean_array_get_core(a, i)` into `_t'1` and returns `_t'1`. -/
def ugetBorrowedFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.string, pointer), (ids.index, uint64Type)]
  variables := []
  temporaries := [(ids.firstTemporary, pointer)]
  body :=
    .sequence
      (Clight.Statement.makeSeq [
        .call (some ids.firstTemporary) (.variable ids.getCore (getCoreFunctionType pointer))
          [.variable ids.string pointer, .variable ids.index uint64Type]])
      (.return (some (.tempVariable ids.firstTemporary pointer)))

/-- `lean_obj_res lean_array_fget_borrowed(b_lean_obj_arg a, b_lean_obj_arg i)` before
`SimplLocals`: the body calls `lean_unbox(i)` into `_t'1`, then `lean_array_get_core(a, _t'1)` into
`_t'2`, and returns `_t'2`; its temporaries are listed newest first, as in `fn_temps`. -/
def fgetBorrowedFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.string, pointer), (ids.index, pointer)]
  variables := []
  temporaries := [(ids.secondTemporary, pointer), (ids.firstTemporary, uint64Type)]
  body :=
    .sequence
      (Clight.Statement.makeSeq [
        .call (some ids.firstTemporary) (.variable ids.unbox (NatCompareClight.unboxType pointer))
          [.variable ids.index pointer],
        .call (some ids.secondTemporary) (.variable ids.getCore (getCoreFunctionType pointer))
          [.variable ids.string pointer, .tempVariable ids.firstTemporary uint64Type]])
      (.return (some (.tempVariable ids.secondTemporary pointer)))

/-- The C symbol of `lean_array_uget_borrowed`. -/
def symbol : String := "lean_array_uget_borrowed"

end CertiLean.EmitC.ArrayGetClight
