/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Main.Statements
public import CertiLean.Runtime.Header.Inline.BoxDefinitions
public import CertiLean.Runtime.Header.ObjTag

/-!
# Pinned Clight shape of initializer result helpers

This module records the CompCert 3.18 Clight of the Lean 4.37.0
runtime-header definitions used by a successful module initializer:

* `lean_box` (its body `boxFunction` is in `Runtime.Header.Inline.BoxDefinitions`)
* `lean_io_result_mk_ok`

These bodies follow CompCert 3.18's `clightgen` output: they retain the redundant cast in
`lean_box`, the left/right sequence association in `lean_io_result_mk_ok`, and every generated
temporary. The two functions that `lean_io_result_mk_ok` calls, `lean_alloc_ctor` and
`lean_ctor_set`, are declared as Clight external functions.
-/

@[expose] public section

namespace CertiLean.EmitC.InitializationHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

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

/-- The Clight parameter types `(lean_object *, unsigned, lean_object *)` of the setters
`lean_ctor_set` and `lean_closure_set`. -/
def objectSetParameters (context : ToClight.Context) : List Clight.CType :=
  [objectPointerType context, uint32Type, objectPointerType context]

/-- The Clight function type `lean_object *(unsigned, unsigned, unsigned)` of `lean_alloc_ctor`
(tag, number of object fields, scalar size). -/
def allocCtorFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function [uint32Type, uint32Type, uint32Type]
    (objectPointerType context) Clight.defaultCallingConvention

/-- The Clight function type `void (lean_object *, unsigned, lean_object *)` of `lean_ctor_set`. -/
def ctorSetFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function [objectPointerType context, uint32Type,
      objectPointerType context]
    .void Clight.defaultCallingConvention

/-- The Clight expression naming `lean_alloc_ctor` (`ids.allocCtor`) at `allocCtorFunctionType`,
the callee of the allocation call in `lean_io_result_mk_ok`. -/
def allocCtorFunction
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.allocCtor (allocCtorFunctionType context)

/-- The Clight expression naming `lean_ctor_set` (`ids.ctorSet`) at `ctorSetFunctionType`, the
callee of the field store in `lean_io_result_mk_ok`. -/
def ctorSetFunction
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.ctorSet (ctorSetFunctionType context)

/-- The call `lean_alloc_ctor(0, 1, 0)` of `lean_io_result_mk_ok`, with `int` constant arguments,
into the call temporary `ids.mkOkAllocTemporary`. -/
def mkOkAllocateCall
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Statement :=
  .call (some ids.mkOkAllocTemporary)
    (allocCtorFunction context ids)
    [zero, one, zero]

/-- The assignment of the call temporary `ids.mkOkAllocTemporary` to the temporary `r`
(`ids.mkOkResult`). -/
def mkOkSaveResult
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Statement :=
  .setTemp ids.mkOkResult
    (.tempVariable ids.mkOkAllocTemporary
      (objectPointerType context))

/-- The call `lean_ctor_set(r, 0, a)` of `lean_io_result_mk_ok`, whose result is not stored. -/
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

/-- The statement `return r;` of `lean_io_result_mk_ok`. -/
def mkOkReturn
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Statement :=
  .return
    (some
      (.tempVariable ids.mkOkResult (objectPointerType context)))

/-- The body of `lean_io_result_mk_ok`: the sequence of the allocation call and the save of its
result, followed by the sequence of the `lean_ctor_set` call and the return. -/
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

/-- The internal Clight function `lean_io_result_mk_ok` (`static inline` in `lean.h`): parameter
`a` of type `lean_object *`, the temporaries `r` and `ids.mkOkAllocTemporary`, and body
`mkOkBody`. -/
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

/-- The Clight external fundef of `lean_alloc_ctor` (`static inline` in `lean.h`), of type
`lean_object *(unsigned, unsigned, unsigned)` under the default calling convention. -/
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

/-- The Clight external fundef of `lean_ctor_set` (`static inline` in `lean.h`), of type
`void (lean_object *, unsigned, lean_object *)` under the default calling convention. -/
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

/-- The definitions of the Clight program `program` contain the internal bodies of `lean_box` and
`lean_io_result_mk_ok` and the external fundefs of `lean_alloc_ctor` and `lean_ctor_set`, at the
identifiers of `ids`. -/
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

/-- The function type of `allocCtorFundef` is `allocCtorFunctionType`. -/
theorem allocCtorFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (allocCtorFundef context) =
      allocCtorFunctionType context := by
  rfl

/-- The function type of `ctorSetFundef` is `ctorSetFunctionType`. -/
theorem ctorSetFundef_type
    (context : ToClight.Context) :
    ClightSemantics.fundefType (ctorSetFundef context) =
      ctorSetFunctionType context := by
  rfl

/-- The per-step traces of the `lean_io_result_mk_ok` body: `allocationTraces` for the
`lean_alloc_ctor` call, `setterTraces` for the `lean_ctor_set` call, and an empty trace for each
other step. -/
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

/-- `mkOkBodyTraces allocationTraces setterTraces` with one more empty trace in front: the traces
of a `lean_io_result_mk_ok` call up to the return into its caller, as used by
`Clight1.MkOkExecution.BodyExecution.traces`. -/
def mkOkExecutionTraces
    {model : ClightSemantics.Model}
    (allocationTraces setterTraces : List model.Trace) :
    List model.Trace :=
  model.emptyTrace ::
    mkOkBodyTraces allocationTraces setterTraces

end CertiLean.EmitC.InitializationHeaderClight
