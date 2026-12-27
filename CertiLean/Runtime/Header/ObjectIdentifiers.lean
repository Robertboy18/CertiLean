/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Lowering.Scalar

/-!
# The identifiers of the `lean_object` header

`ObjectHeaderIdentifiers` names the `lean_object` composite, its four members (`m_rc`, `m_cs_sz`,
`m_other`, `m_tag`) and the helper parameter `o`. The identifier packages of the exclusivity,
object-tag and projection slices (`IsSharedHeaderClight.Identifiers`,
`LeanObjectTagClight.Identifiers`, `ProjectionHeaderClight.Identifiers`) extend it, so the Clight
types `lean_object` and `lean_object *`, the argument `o`, the type of a unary helper over
`lean_object *` and the `lean_object` composite definition are defined once here, for every
identifier choice, and each slice names them by field notation (`ids.objectPointerType`).
-/

@[expose] public section

namespace CertiLean.EmitC

open CertiLean.CompCert.V318

/-- The identifiers of the `lean_object` composite, its members and the helper parameter `o`. -/
structure ObjectHeaderIdentifiers where
  objectComposite : Clight.Ident
  referenceCountField : Clight.Ident
  scalarSizeField : Clight.Ident
  otherField : Clight.Ident
  tagField : Clight.Ident
  objectParameter : Clight.Ident

namespace ObjectHeaderIdentifiers

open ScalarClight (signedIntType)

/-- `lean_object`. -/
def objectType (ids : ObjectHeaderIdentifiers) : Clight.CType :=
  .struct ids.objectComposite Clight.noAttr

/-- `lean_object *`. -/
def objectPointerType (ids : ObjectHeaderIdentifiers) : Clight.CType :=
  .pointer ids.objectType Clight.noAttr

/-- The helper parameter `o` as a `lean_object *` temporary. -/
def objectArgument (ids : ObjectHeaderIdentifiers) : Clight.Expr :=
  .tempVariable ids.objectParameter ids.objectPointerType

/-- The type of a helper with one `lean_object *` parameter and result type `result`. -/
def unaryFunctionType (ids : ObjectHeaderIdentifiers) (result : Clight.CType) : Clight.CType :=
  .function [ids.objectPointerType] result Clight.defaultCallingConvention

/-- The designator of the count read `lean_internal_get_rc` at the identifier `getRc`: a unary helper over
`lean_object *` returning `int`. -/
def getRcFunctionExpression (ids : ObjectHeaderIdentifiers) (getRc : Clight.Ident) : Clight.Expr :=
  .variable getRc (ids.unaryFunctionType signedIntType)

/-- The `lean_object` composite of Lean 4.37's header: `int m_rc` and the bit fields
`m_cs_sz : 16`, `m_other : 8` and `m_tag : 8`. -/
def composite (ids : ObjectHeaderIdentifiers) : Clight.CompositeDefinition where
  name := ids.objectComposite
  kind := .struct
  members := [
    .plain ids.referenceCountField signedIntType,
    .bitfield ids.scalarSizeField .i32 .unsigned
      Clight.noAttr 16 false,
    .bitfield ids.otherField .i32 .unsigned
      Clight.noAttr 8 false,
    .bitfield ids.tagField .i32 .unsigned
      Clight.noAttr 8 false
  ]
  attr := Clight.noAttr

end ObjectHeaderIdentifiers

end CertiLean.EmitC
