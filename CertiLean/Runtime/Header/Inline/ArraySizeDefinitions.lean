/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.StringSizeDefinitions

/-!
# The Clight body of `lean_array_get_size`

The CompCert 3.18 Clight of the Lean 4.37.0 runtime-header functions behind the extern
`Array.size`, before `SimplLocals` (the parameters live in memory, `.variable`):

    static inline lean_array_object * lean_to_array(lean_object * o) {
        assert(lean_is_array(o)); return (lean_array_object*)(o); }
    static inline size_t lean_array_size(b_lean_obj_arg o) { return lean_to_array(o)->m_size; }
    static inline lean_object * lean_array_get_size(b_lean_obj_arg a) {
        return lean_box(lean_array_size(a)); }

(lean.h:774, 1040 and 1086-1088).

`lean_to_array` and `lean_array_size` have the shape of `lean_to_string` and `lean_string_size`
(a pointer cast, then the read of `m_size`), so their bodies are
`StringSizeClight.toStringFunction` and `StringSizeClight.sizeFunction` at the identifiers of the
array functions, `lean_array_object` and its `m_size`. In `lean_array_get_size` the inner call
gets `_t'1` (`firstTemporary`) and `lean_box` gets `_t'2` (`secondTemporary`); the argument of
`lean_box` is `_t'1` itself. This module holds definitions only; `CertiLean.Contract.Rows.ArraySize` states
their executions.

* `getSizeCalls`, `getSizeFunction`: the calls and the function `lean_array_get_size`, at the
  `lean_object *` type `pointer` and the identifiers `StringSizeClight.Identifiers`.
-/

@[expose] public section

namespace CertiLean.EmitC.ArraySizeClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.StringSizeClight (Identifiers sizeFunctionType)

/-- The calls of `lean_array_get_size`: `_t'1 = lean_array_size(a)` and `_t'2 = lean_box(_t'1)`,
with `a` the parameter `ids.string`. -/
def getSizeCalls (pointer : Clight.CType) (ids : Identifiers) : Clight.Statement :=
  Clight.Statement.makeSeq [
    .call (some ids.firstTemporary) (.variable ids.size (sizeFunctionType pointer))
      [.variable ids.string pointer],
    .call (some ids.secondTemporary) (.variable ids.box (NatToIntClight.bigType pointer))
      [.tempVariable ids.firstTemporary ScalarClight.uint64Type]]

/-- `lean_object * lean_array_get_size(b_lean_obj_arg a)` before `SimplLocals`: the body calls
`lean_array_size(a)` into `_t'1`, then `lean_box(_t'1)` into `_t'2`, and returns `_t'2`. The
temporaries are newest first, as in `fn_temps`. -/
def getSizeFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.string, pointer)]
  variables := []
  temporaries := [(ids.secondTemporary, pointer), (ids.firstTemporary, ScalarClight.uint64Type)]
  body :=
    .sequence (getSizeCalls pointer ids)
      (.return (some (.tempVariable ids.secondTemporary pointer)))

/-- The C symbol of `lean_array_get_size`. -/
def symbol : String := "lean_array_get_size"

end CertiLean.EmitC.ArraySizeClight
