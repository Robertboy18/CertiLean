/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Eval
public import CertiLean.Runtime.Header.Inline.DecDefinitions

/-!
# The Clight body of `lean_box`

Lean 4.37's `lean.h` defines

```c
static inline lean_object * lean_box(size_t n) { return (lean_object*)(((size_t)(n) << 1) | 1); }
```

This module gives its CompCert 3.18 Clight over a lowering context, in two forms:

* `InitializationHeaderClight.boxFunction`: the form after `SimplLocals`, as clightgen exports it,
  where the parameter `n` is a temporary; `boxExpression` is its returned expression,
  `sizeType` the Clight type of `size_t` (`unsigned int` on a 32-bit target, `unsigned long`
  otherwise), `objectPointerType` the type `lean_object *` and `boxFunctionType` the function type.
* `Clight1.InitializationHeader.boxFunction`: the Clight1 form, before `SimplLocals`, which reads
  `n` from memory (`RestoreLiftedBindings.function []`), with its returned expression
  `boxExpression` and the equations `boxFunction_parameters`, `boxFunction_variables`,
  `boxFunction_body` and `boxFunction_type`.

The module holds definitions and these equations only; `Clight1.InitializationHeader.box_word_steps`
(`Runtime.Header.Inline.Original.Box`) runs the Clight1 form on LP64.
-/

@[expose] public section

namespace CertiLean.EmitC.InitializationHeaderClight

open CertiLean.CompCert.V318

export CertiLean.EmitC.ScalarClight (signedIntType uint32Type)

/-- The Clight type of `size_t` in `context`: `unsigned int` on a 32-bit target, `unsigned long`
otherwise. -/
def sizeType (context : ToClight.Context) : Clight.CType :=
  if context.target.pointerBits = 32 then
    uint32Type
  else
    .long .unsigned Clight.noAttr

/-- The Clight type `lean_object *` of `context`. -/
def objectPointerType (context : ToClight.Context) : Clight.CType :=
  ToClight.pointerType context.leanObjectType

/-- The C function type `lean_object *(size_t)` of `lean_box`, which `lean_usize_to_nat` and
`lean_big_usize_to_nat` share. -/
def boxFunctionType (context : ToClight.Context) : Clight.CType :=
  .function [sizeType context] (objectPointerType context)
    Clight.defaultCallingConvention

export CertiLean.EmitC.ScalarClight (one zero)

/-- The expression `(lean_object*)(((size_t)(n) << 1) | 1)` that `lean_box` returns, with the
parameter `n` (`ids.boxParameter`) read as a temporary. -/
def boxExpression
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Expr :=
  .cast
    (.binary .or
      (.binary .shiftLeft
        (.cast
          (.tempVariable ids.boxParameter (sizeType context))
          (sizeType context))
        one
        (sizeType context))
      one
      (sizeType context))
    (objectPointerType context)

/-- `lean_box` after `SimplLocals`: one `size_t` parameter, no locals or temporaries, and the body
`return boxExpression`. -/
def boxFunction
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Function where
  returnType := objectPointerType context
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.boxParameter, sizeType context)]
  variables := []
  temporaries := []
  body := .return (some (boxExpression context ids))

end CertiLean.EmitC.InitializationHeaderClight

namespace CertiLean.EmitC.Clight1.InitializationHeader

open CertiLean.CompCert.V318

/-- Clight1 form of the source inline `lean_box`. -/
def boxFunction
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) : Clight.Function :=
  RestoreLiftedBindings.function []
    (InitializationHeaderClight.boxFunction context ids)

/-- Source-stage expression returned by `lean_box`. -/
def boxExpression
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) : Clight.Expr :=
  RestoreLiftedBindings.expression
    (InitializationHeaderClight.boxFunction context ids).parameters
    (InitializationHeaderClight.boxExpression context ids)

/-- The Clight1 `lean_box` has the single parameter `ids.boxParameter` of type `size_t`. -/
@[simp]
theorem boxFunction_parameters
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    (boxFunction context ids).parameters =
      [(ids.boxParameter, InitializationHeaderClight.sizeType context)] := by
  rfl

/-- The Clight1 `lean_box` has no local variables. -/
@[simp]
theorem boxFunction_variables
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    (boxFunction context ids).variables = [] := by
  rfl

/-- The body of the Clight1 `lean_box` returns the Clight1 `boxExpression`. -/
@[simp]
theorem boxFunction_body
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    (boxFunction context ids).body =
      .return (some (boxExpression context ids)) := by
  rfl

/-- The Clight1 `lean_box` has the function type `lean_object *(size_t)`
(`InitializationHeaderClight.boxFunctionType`). -/
theorem boxFunction_type
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    ClightSemantics.functionType (boxFunction context ids) =
      InitializationHeaderClight.boxFunctionType context := by
  rfl

end CertiLean.EmitC.Clight1.InitializationHeader
