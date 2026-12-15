/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Program.Main.Statements
import CertiLean.Runtime.Header.ObjTag

/-!
# Pinned Clight shape of initializer result helpers

This module records the CompCert 3.18 Clight generated from the Lean 4.35.0
runtime-header definitions used by a successful module initializer:

* `lean_box`
* `lean_io_result_mk_ok`

The definitions below follow CompCert 3.18's `clightgen` output: they retain the redundant cast in
`lean_box`, the left/right sequence association in `lean_io_result_mk_ok`, and every generated
temporary.
-/

namespace CertiLean.EmitC.InitializationHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (signedIntType uint32Type)

def sizeType (context : ToClight.Context) : Clight.CType :=
  if context.target.pointerBits = 32 then
    uint32Type
  else
    .long .unsigned Clight.noAttr

/-- `ToClight.ofType` lowers `size_t` to `sizeType context`. -/
theorem ofType_size
    (context : ToClight.Context) :
    ToClight.ofType context .size = .ok (sizeType context) := by
  rcases context.targetValid.2 with pointerBits | pointerBits
  · simp [ToClight.ofType, ToClight.sizeType, sizeType, uint32Type,
      ToClight.intType, pointerBits,
      Pure.pure, Except.pure]
  · simp [ToClight.ofType, ToClight.sizeType, sizeType,
      pointerBits, Pure.pure, Except.pure]

def objectPointerType (context : ToClight.Context) : Clight.CType :=
  GeneratedMain.objectPointerType context

/-- The Clight parameter types `(lean_object *, unsigned, lean_object *)` of the setters
`lean_ctor_set` and `lean_closure_set`. -/
def objectSetParameters (context : ToClight.Context) : List Clight.CType :=
  [objectPointerType context, uint32Type, objectPointerType context]

/-- The C function type `lean_object *(size_t)` of `lean_box`, which `lean_usize_to_nat` and
`lean_big_usize_to_nat` share. -/
def boxFunctionType (context : ToClight.Context) : Clight.CType :=
  .function [sizeType context] (objectPointerType context)
    Clight.defaultCallingConvention

def allocCtorFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function [uint32Type, uint32Type, uint32Type]
    (objectPointerType context) Clight.defaultCallingConvention

def ctorSetFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function [objectPointerType context, uint32Type,
      objectPointerType context]
    .void Clight.defaultCallingConvention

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

def allocCtorFunction
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.allocCtor (allocCtorFunctionType context)

def ctorSetFunction
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.ctorSet (ctorSetFunctionType context)

def mkOkAllocateCall
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Statement :=
  .call (some ids.mkOkAllocTemporary)
    (allocCtorFunction context ids)
    [zero, one, zero]

def mkOkSaveResult
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Statement :=
  .setTemp ids.mkOkResult
    (.tempVariable ids.mkOkAllocTemporary
      (objectPointerType context))

def mkOkSetValueCall
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Statement :=
  .call none
    (ctorSetFunction context ids)
    [
      .tempVariable ids.mkOkResult (objectPointerType context),
      zero,
      .tempVariable ids.mkOkParameter (objectPointerType context)
    ]

def mkOkReturn
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Statement :=
  .return
    (some
      (.tempVariable ids.mkOkResult (objectPointerType context)))

def mkOkBody
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Statement :=
  .sequence
    (.sequence
      (mkOkAllocateCall context ids)
      (mkOkSaveResult context ids))
    (.sequence
      (mkOkSetValueCall context ids)
      (mkOkReturn context ids))

def mkOkFunction
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Function where
  returnType := objectPointerType context
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.mkOkParameter, objectPointerType context)]
  variables := []
  temporaries := [
    (ids.mkOkResult, objectPointerType context),
    (ids.mkOkAllocTemporary, objectPointerType context)
  ]
  body := mkOkBody context ids

def allocCtorFundef
    (context : ToClight.Context) : Clight.Fundef :=
  .external
    (ToClight.externalFunction context "lean_alloc_ctor"
      (ToClight.externalSignature
        [uint32Type, uint32Type, uint32Type]
        (objectPointerType context)
        Clight.defaultCallingConvention))
    [uint32Type, uint32Type, uint32Type]
    (objectPointerType context)
    Clight.defaultCallingConvention

def ctorSetFundef
    (context : ToClight.Context) : Clight.Fundef :=
  .external
    (ToClight.externalFunction context "lean_ctor_set"
      (ToClight.externalSignature
        [
          objectPointerType context,
          uint32Type,
          objectPointerType context
        ]
        .void Clight.defaultCallingConvention))
    [objectPointerType context, uint32Type, objectPointerType context]
    .void
    Clight.defaultCallingConvention

/--
The independently reconstructed header contains the exact identifiers,
internal helper bodies, and runtime declarations emitted by the pinned
CompCert frontend.
-/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (ids : Identifiers) : Prop where
  boxIdentifier_eq :
    context.identifier "lean_box" = some ids.box
  boxParameterIdentifier_eq :
    context.identifier "n" = some ids.boxParameter
  mkOkIdentifier_eq :
    context.identifier "lean_io_result_mk_ok" = some ids.mkOk
  mkOkParameterIdentifier_eq :
    context.identifier "a" = some ids.mkOkParameter
  mkOkResultIdentifier_eq :
    context.identifier "r" = some ids.mkOkResult
  allocCtorIdentifier_eq :
    context.identifier "lean_alloc_ctor" = some ids.allocCtor
  ctorSetIdentifier_eq :
    context.identifier "lean_ctor_set" = some ids.ctorSet
  boxMember :
    (ids.box, .function (.internal (boxFunction context ids))) ∈
      header.definitions
  mkOkMember :
    (ids.mkOk, .function (.internal (mkOkFunction context ids))) ∈
      header.definitions
  allocCtorMember :
    (ids.allocCtor, .function (allocCtorFundef context)) ∈
      header.definitions
  ctorSetMember :
    (ids.ctorSet, .function (ctorSetFundef context)) ∈
      header.definitions

structure ProgramInputCertificate
    (context : ToClight.Context)
    (program : Clight.ProgramInput)
    (ids : Identifiers) : Prop where
  boxMember :
    (ids.box, .function (.internal (boxFunction context ids))) ∈
      program.definitions
  mkOkMember :
    (ids.mkOk, .function (.internal (mkOkFunction context ids))) ∈
      program.definitions
  allocCtorMember :
    (ids.allocCtor, .function (allocCtorFundef context)) ∈
      program.definitions
  ctorSetMember :
    (ids.ctorSet, .function (ctorSetFundef context)) ∈
      program.definitions

theorem allocCtorFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (allocCtorFundef context) =
      allocCtorFunctionType context := by
  rfl

theorem ctorSetFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (ctorSetFundef context) =
      ctorSetFunctionType context := by
  rfl

def mkOkBodyTraces
    {model : ClightSemantics.Model}
    (allocationTraces setterTraces : List model.Trace) :
    List model.Trace :=
  let allocationCallTraces :=
    model.emptyTrace :: allocationTraces
  let saveResultTraces := [model.emptyTrace]
  let leftTraces :=
    model.emptyTrace ::
      allocationCallTraces ++
      model.emptyTrace :: saveResultTraces
  let setterCallTraces :=
    model.emptyTrace :: setterTraces
  let returnTraces :=
    [model.emptyTrace, model.emptyTrace]
  let rightTraces :=
    model.emptyTrace ::
      setterCallTraces ++
      model.emptyTrace :: returnTraces
  model.emptyTrace :: leftTraces ++
    model.emptyTrace :: rightTraces

def mkOkExecutionTraces
    {model : ClightSemantics.Model}
    (allocationTraces setterTraces : List model.Trace) :
    List model.Trace :=
  model.emptyTrace ::
    mkOkBodyTraces allocationTraces setterTraces

end CertiLean.EmitC.InitializationHeaderClight
