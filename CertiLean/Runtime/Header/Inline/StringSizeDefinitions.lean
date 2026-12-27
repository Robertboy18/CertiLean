/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Nat.ToIntDefinitions

/-!
# The Clight bodies of `lean_to_string`, `lean_string_size` and `lean_string_utf8_byte_size`

The CompCert 3.18 Clight of the Lean 4.37.0 runtime-header functions behind the extern
`String.utf8ByteSize`, before `SimplLocals` (the parameters live in memory, `.variable`):

    static inline lean_string_object * lean_to_string(lean_object * o) {
        assert(lean_is_string(o)); return (lean_string_object*)(o); }
    static inline size_t lean_string_size(b_lean_obj_arg o) {
        return lean_to_string(o)->m_size; }
    static inline lean_obj_res lean_string_utf8_byte_size(b_lean_obj_arg s) {
        return lean_box(lean_string_size(s) - 1); }

(lean.h:776, 1454 and 1559).

The `assert` is empty, as `lean.h` defines it under `NDEBUG` (lean.h:88-95), and contributes no
statement, as for `lean_scalar_to_int` (`NatCompareClight.clight1ScalarToIntFunction`).
`SimplExpr` translates `return e;` into the `makeseq` of the statements of `e` followed by
`return` of its value; the `skip`s of `makeseq`, which the exporters do not print, are kept
(`Clight.Statement.makeSeq`). In `lean_string_utf8_byte_size` the inner call gets `_t'1`
(`firstTemporary`) and `lean_box` gets `_t'2` (`secondTemporary`); `lean_string_size` stores the
result of `lean_to_string` in its own `_t'1`. The subtraction `lean_string_size(s) - 1` is a
`size_t` minus the `int` constant `1`, at the type `size_t`. This module holds definitions only;
`Tactic.Header.StringSize` states their executions.

* `toStringFunction`, `sizeFunction`, `byteSizeFunction`: the three functions, at the
  `lean_object *` type `pointer` and the identifiers `Identifiers`;
* `sizeFunctionType`, `toStringFunctionType`: the function types of the two inner calls.
-/

@[expose] public section

namespace CertiLean.EmitC.StringSizeClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (signedIntType uint64Type)

/-- The identifiers of `lean_string_utf8_byte_size` and of the functions it calls. -/
structure Identifiers where
  /-- `lean_to_string`. -/
  toString : Clight.Ident
  /-- `lean_string_size`. -/
  size : Clight.Ident
  /-- `lean_box`. -/
  box : Clight.Ident
  /-- The structure `lean_string_object`. -/
  stringObject : Clight.Ident
  /-- Its member `m_size`. -/
  sizeMember : Clight.Ident
  /-- The parameter `o` of `lean_to_string` and of `lean_string_size`. -/
  object : Clight.Ident
  /-- The parameter `s` of `lean_string_utf8_byte_size`. -/
  string : Clight.Ident
  /-- `_t'1`: the result of `lean_to_string(o)`, or of `lean_string_size(s)`. -/
  firstTemporary : Clight.Ident
  /-- `_t'2`: the result of `lean_box`. -/
  secondTemporary : Clight.Ident

/-- `struct lean_string_object`. -/
def stringType (ids : Identifiers) : Clight.CType :=
  .struct ids.stringObject Clight.noAttr

/-- `lean_string_object *`. -/
def stringPointerType (ids : Identifiers) : Clight.CType :=
  .pointer (stringType ids) Clight.noAttr

/-- `lean_string_object * (lean_object *)`, the type of `lean_to_string`. -/
def toStringFunctionType (pointer : Clight.CType) (ids : Identifiers) : Clight.CType :=
  .function [pointer] (stringPointerType ids) Clight.defaultCallingConvention

/-- `size_t (lean_object *)`, the type of `lean_string_size`. -/
def sizeFunctionType (pointer : Clight.CType) : Clight.CType :=
  .function [pointer] uint64Type Clight.defaultCallingConvention

/-- `lean_string_object * lean_to_string(lean_object * o)` before `SimplLocals`: the body
returns `o`, read from memory, cast to `lean_string_object *`. -/
def toStringFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := stringPointerType ids
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.object, pointer)]
  variables := []
  temporaries := []
  body :=
    NatToIntClight.returnArgument (.cast (.variable ids.object pointer) (stringPointerType ids))

/-- The member read `_t'1->m_size` of `lean_string_size`. -/
def sizeRead (ids : Identifiers) : Clight.Expr :=
  .field (.dereference (.tempVariable ids.firstTemporary (stringPointerType ids)) (stringType ids))
    ids.sizeMember uint64Type

/-- `size_t lean_string_size(b_lean_obj_arg o)` before `SimplLocals`: the body calls
`lean_to_string(o)` into `_t'1` and returns `_t'1->m_size`. -/
def sizeFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := uint64Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.object, pointer)]
  variables := []
  temporaries := [(ids.firstTemporary, stringPointerType ids)]
  body :=
    .sequence
      (Clight.Statement.makeSeq [
        .call (some ids.firstTemporary) (.variable ids.toString (toStringFunctionType pointer ids))
          [.variable ids.object pointer]])
      (.return (some (sizeRead ids)))

/-- The argument `_t'1 - 1` of `lean_box` in `lean_string_utf8_byte_size`. -/
def boxArgument (ids : Identifiers) : Clight.Expr :=
  .binary .sub (.tempVariable ids.firstTemporary uint64Type)
    (.constInt (UInt32.ofNat 1) signedIntType) uint64Type

/-- The calls of `lean_string_utf8_byte_size`: `_t'1 = lean_string_size(s)` and
`_t'2 = lean_box(_t'1 - 1)`. -/
def byteSizeCalls (pointer : Clight.CType) (ids : Identifiers) : Clight.Statement :=
  Clight.Statement.makeSeq [
    .call (some ids.firstTemporary) (.variable ids.size (sizeFunctionType pointer))
      [.variable ids.string pointer],
    .call (some ids.secondTemporary) (.variable ids.box (NatToIntClight.bigType pointer))
      [boxArgument ids]]

/-- `lean_obj_res lean_string_utf8_byte_size(b_lean_obj_arg s)` before `SimplLocals`: the body
calls `lean_string_size(s)` into `_t'1`, then `lean_box(_t'1 - 1)` into `_t'2`, and returns
`_t'2`. The temporaries are newest first, as in `fn_temps`. -/
def byteSizeFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.string, pointer)]
  variables := []
  temporaries := [(ids.secondTemporary, pointer), (ids.firstTemporary, uint64Type)]
  body :=
    .sequence (byteSizeCalls pointer ids)
      (.return (some (.tempVariable ids.secondTemporary pointer)))

/-- The C symbol of `lean_string_utf8_byte_size`. -/
def symbol : String := "lean_string_utf8_byte_size"

end CertiLean.EmitC.StringSizeClight
