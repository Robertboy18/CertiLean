/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.DecDefinitions
import CertiLean.CompCert.V318.Semantics.Eval

namespace CertiLean.EmitC.InitializationHeaderClight

open CertiLean.CompCert.V318

export CertiLean.EmitC.ScalarClight (signedIntType uint32Type)

def sizeType (context : ToClight.Context) : Clight.CType :=
  if context.target.pointerBits = 32 then
    uint32Type
  else
    .long .unsigned Clight.noAttr

def objectPointerType (context : ToClight.Context) : Clight.CType :=
  ToClight.pointerType context.leanObjectType

/-- The C function type `lean_object *(size_t)` of `lean_box`, which `lean_usize_to_nat` and
`lean_big_usize_to_nat` share. -/
def boxFunctionType (context : ToClight.Context) : Clight.CType :=
  .function [sizeType context] (objectPointerType context)
    Clight.defaultCallingConvention

export CertiLean.EmitC.ScalarClight (one zero)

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

@[simp]
theorem boxFunction_parameters
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    (boxFunction context ids).parameters =
      [(ids.boxParameter, InitializationHeaderClight.sizeType context)] := by
  rfl

@[simp]
theorem boxFunction_variables
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    (boxFunction context ids).variables = [] := by
  rfl

@[simp]
theorem boxFunction_body
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    (boxFunction context ids).body =
      .return (some (boxExpression context ids)) := by
  rfl

theorem boxFunction_type
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    ClightSemantics.functionType (boxFunction context ids) =
      InitializationHeaderClight.boxFunctionType context := by
  rfl

end CertiLean.EmitC.Clight1.InitializationHeader
