/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.DecDefinitions

namespace CertiLean.EmitC.LeanObjectTagClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (signedIntType uint8Type uint32Type uint64Type)

structure Identifiers extends ObjectHeaderIdentifiers where
  isScalar : Clight.Ident
  unbox : Clight.Ident
  pointerTag : Clight.Ident
  objectTag : Clight.Ident
  unboxTemporary : Clight.Ident
  pointerTagTemporary : Clight.Ident
  isScalarTemporary : Clight.Ident

def functionExpression
    (identifier : Clight.Ident)
    (ids : Identifiers)
    (result : Clight.CType) :
    Clight.Expr :=
  .variable identifier (ids.unaryFunctionType result)

export CertiLean.EmitC.ScalarClight (one)

def unboxExpression (ids : Identifiers) : Clight.Expr :=
  .binary .shiftRight
    (.cast ids.objectArgument uint64Type)
    one
    uint64Type

def pointerTagExpression (ids : Identifiers) : Clight.Expr :=
  .field
    (.dereference ids.objectArgument ids.objectType)
    ids.tagField
    signedIntType

def unboxFunction (ids : Identifiers) : Clight.Function where
  returnType := uint64Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, ids.objectPointerType)]
  variables := []
  temporaries := []
  body := .return (some (unboxExpression ids))

def pointerTagFunction (ids : Identifiers) : Clight.Function where
  returnType := uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, ids.objectPointerType)]
  variables := []
  temporaries := []
  body := .return (some (pointerTagExpression ids))

def isScalarCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.isScalarTemporary)
    (functionExpression ids.isScalar ids uint8Type)
    [ids.objectArgument]

def unboxCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.unboxTemporary)
    (functionExpression ids.unbox ids uint64Type)
    [ids.objectArgument]

def pointerTagCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.pointerTagTemporary)
    (functionExpression ids.pointerTag ids uint8Type)
    [ids.objectArgument]

def scalarBranch (ids : Identifiers) : Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [unboxCall ids])
    (.return
      (some
        (.tempVariable ids.unboxTemporary uint64Type)))

def heapBranch (ids : Identifiers) : Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [pointerTagCall ids])
    (.return
      (some
        (.tempVariable ids.pointerTagTemporary uint8Type)))

def objectTagCondition (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.isScalarTemporary uint8Type

def objectTagBody (ids : Identifiers) : Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [isScalarCall ids])
    (.ifThenElse
      (objectTagCondition ids)
      (scalarBranch ids)
      (heapBranch ids))

/--
`lean_obj_tag` as CompCert 3.18 emits it. `SimplExpr` translates both branches
before the condition, so `_t'1` (`unboxTemporary`) and `_t'2`
(`pointerTagTemporary`) belong to the branches and `_t'3`
(`isScalarTemporary`) to the `lean_is_scalar` call; the temporaries are listed
newest first, as in `fn_temps`.
-/
def objectTagFunction (ids : Identifiers) : Clight.Function where
  returnType := uint32Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.objectParameter, ids.objectPointerType)]
  variables := []
  temporaries := [
    (ids.isScalarTemporary, uint8Type),
    (ids.pointerTagTemporary, uint8Type),
    (ids.unboxTemporary, uint64Type)
  ]
  body := objectTagBody ids

end CertiLean.EmitC.LeanObjectTagClight

namespace CertiLean.EmitC.GeneratedMain.InlineHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Object-tag identifiers projected from the shared layout package. -/
def objectTagIdentifiers
    (ids : Identifiers) : LeanObjectTagClight.Identifiers where
  toObjectHeaderIdentifiers := ids.projection.toObjectHeaderIdentifiers
  isScalar := ids.isScalar
  unbox := ids.unbox
  pointerTag := ids.pointerTag
  objectTag := ids.objectTag
  unboxTemporary := ids.unboxTemporary
  pointerTagTemporary := ids.pointerTagTemporary
  isScalarTemporary := ids.isScalarTemporary

end CertiLean.EmitC.GeneratedMain.InlineHeaderClight

namespace CertiLean.EmitC.GeneratedMain.Clight1Header

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Clight1 form of `lean_unbox`. -/
def unboxFunction
    (ids : InlineHeaderClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (LeanObjectTagClight.unboxFunction
      (InlineHeaderClight.objectTagIdentifiers ids))

/-- Clight1 form of `lean_ptr_tag`. -/
def pointerTagFunction
    (ids : InlineHeaderClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (LeanObjectTagClight.pointerTagFunction
      (InlineHeaderClight.objectTagIdentifiers ids))

/-- Clight1 form of `lean_obj_tag`. -/
def objectTagFunction
    (ids : InlineHeaderClight.Identifiers) : Clight.Function :=
  withoutLiftedLocals
    (LeanObjectTagClight.objectTagFunction
      (InlineHeaderClight.objectTagIdentifiers ids))

end CertiLean.EmitC.GeneratedMain.Clight1Header

namespace CertiLean.EmitC.GeneratedMain.Clight1Execution.ObjectTag

open CertiLean.CompCert.V318
open CertiLean.EmitC
open InlineHeaderClight

def objectArgument (ids : Identifiers) : Clight.Expr :=
  .variable ids.projection.objectParameter
    ((objectTagIdentifiers ids).objectPointerType)

def unboxExpression (ids : Identifiers) : Clight.Expr :=
  .binary .shiftRight
    (.cast (objectArgument ids) LeanObjectTagClight.uint64Type)
    LeanObjectTagClight.one
    LeanObjectTagClight.uint64Type

def pointerTagExpression (ids : Identifiers) : Clight.Expr :=
  .field
    (.dereference (objectArgument ids)
      ((objectTagIdentifiers ids).objectType))
    ids.projection.tagField
    LeanObjectTagClight.signedIntType

@[simp]
theorem unboxFunction_body (ids : Identifiers) :
    (Clight1Header.unboxFunction ids).body =
      .return (some (unboxExpression ids)) := by
  simp [Clight1Header.unboxFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    LeanObjectTagClight.unboxFunction,
    LeanObjectTagClight.unboxExpression,
    ObjectHeaderIdentifiers.objectArgument,
    LeanObjectTagClight.one,
    InlineHeaderClight.objectTagIdentifiers,
    unboxExpression, objectArgument]

@[simp]
theorem pointerTagFunction_body (ids : Identifiers) :
    (Clight1Header.pointerTagFunction ids).body =
      .return (some (pointerTagExpression ids)) := by
  simp [Clight1Header.pointerTagFunction,
    Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    LeanObjectTagClight.pointerTagFunction,
    LeanObjectTagClight.pointerTagExpression,
    ObjectHeaderIdentifiers.objectArgument,
    InlineHeaderClight.objectTagIdentifiers,
    pointerTagExpression, objectArgument]

end CertiLean.EmitC.GeneratedMain.Clight1Execution.ObjectTag

namespace CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.LeanObjectTagClight

/-- The Clight1 body of `lean_obj_tag`: the parameter is read from memory. -/
def clight1ObjectTagBody (ids : InlineHeaderClight.Identifiers) :
    Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      .call (some ids.isScalarTemporary)
        (functionExpression ids.isScalar (InlineHeaderClight.objectTagIdentifiers ids) uint8Type)
        [Clight1Execution.ObjectTag.objectArgument ids]])
    (.ifThenElse (.tempVariable ids.isScalarTemporary uint8Type)
      (.sequence
        (Clight.Statement.makeSeq [
          .call (some ids.unboxTemporary)
            (functionExpression ids.unbox (InlineHeaderClight.objectTagIdentifiers ids) uint64Type)
            [Clight1Execution.ObjectTag.objectArgument ids]])
        (.return (some (.tempVariable ids.unboxTemporary uint64Type))))
      (.sequence
        (Clight.Statement.makeSeq [
          .call (some ids.pointerTagTemporary)
            (functionExpression ids.pointerTag
                (InlineHeaderClight.objectTagIdentifiers ids) uint8Type)
            [Clight1Execution.ObjectTag.objectArgument ids]])
        (.return
          (some (.tempVariable ids.pointerTagTemporary uint8Type)))))

/-- The Clight1 body of `lean_obj_tag` once its parameter reads are restored. -/
theorem clight1ObjectTagFunction_body
    (ids : InlineHeaderClight.Identifiers)
    (parameter_ne_isScalarTemporary :
      ids.projection.objectParameter ≠ ids.isScalarTemporary)
    (parameter_ne_pointerTagTemporary :
      ids.projection.objectParameter ≠ ids.pointerTagTemporary)
    (parameter_ne_unboxTemporary :
      ids.projection.objectParameter ≠ ids.unboxTemporary) :
    (Clight1Header.objectTagFunction ids).body = clight1ObjectTagBody ids := by
  simp [Clight1Header.objectTagFunction, Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    LeanObjectTagClight.objectTagFunction, objectTagBody, isScalarCall,
    unboxCall, pointerTagCall, scalarBranch, heapBranch,
    objectTagCondition, ObjectHeaderIdentifiers.objectArgument,
    functionExpression, Clight.Statement.makeSeq,
    Clight.Statement.makeSeqFrom, InlineHeaderClight.objectTagIdentifiers,
    clight1ObjectTagBody, Clight1Execution.ObjectTag.objectArgument,
    parameter_ne_isScalarTemporary, parameter_ne_pointerTagTemporary,
    parameter_ne_unboxTemporary]

end CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer
