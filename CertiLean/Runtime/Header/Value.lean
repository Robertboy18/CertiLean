/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Model
public import CertiLean.ToClight.Literal

/-!
# Concrete case-tag values

How LCNF values used as case discriminants are represented in generated Clight.
`ConcreteScalarCaseValueRelation` gives the exact Clight value and type of each scalar
case value, recording on 32-bit targets that a `usize` value fits in `size_t`.
`taggedObjectWord` is the odd word of the pinned `lean_box` encoding, and
`ConcreteCaseTagRelation` carries the integer value and Clight type from an LCNF case tag
to the generated dispatch.

The theorems connect these relations: a scalar case value yields the case-tag relation of
its tag (`ConcreteScalarCaseValueRelation.tagRelation`), and an object tag in the `UInt32`
range yields the case-tag relation at `lean_obj_tag`'s result type
(`ConcreteCaseTagRelation.ofObjectTagValue`).
-/

@[expose] public section

namespace CertiLean.EmitC.RuntimeRefinement

open CertiLean.CompCert.V318

open CertiLean.EmitC

/--
The exact Clight representation of scalar locals whose values may be used as
LCNF case tags.

The source runtime stores `usize` values in `UInt64` so the same semantics can
describe 32-bit and 64-bit targets. On a 32-bit target, the relation records
the invariant that the logical value fits in the emitted `size_t`.
-/
inductive ConcreteScalarCaseValueRelation
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) :
    Runtime.Value → model.Value → Clight.CType → Prop where
  | uint8 (value : UInt8) :
      ConcreteScalarCaseValueRelation model clightContext
        (.scalar (.uint8 value))
        (model.intValue value.toUInt32)
        (.int .i8 .unsigned Clight.noAttr)
  | uint16 (value : UInt16) :
      ConcreteScalarCaseValueRelation model clightContext
        (.scalar (.uint16 value))
        (model.intValue value.toUInt32)
        (.int .i16 .unsigned Clight.noAttr)
  | uint32 (value : UInt32) :
      ConcreteScalarCaseValueRelation model clightContext
        (.scalar (.uint32 value))
        (model.intValue value)
        (ToClight.intType .unsigned)
  | uint64 (value : UInt64) :
      ConcreteScalarCaseValueRelation model clightContext
        (.scalar (.uint64 value))
        (model.longValue value)
        (.long .unsigned Clight.noAttr)
  | usize32
      (value : UInt64)
      (hwidth : clightContext.target.pointerBits = 32)
      (hfit : value.toNat < UInt32.size) :
      ConcreteScalarCaseValueRelation model clightContext
        (.scalar (.usize value))
        (model.intValue value.toUInt32)
        (ToClight.intType .unsigned)
  | usize64
      (value : UInt64)
      (hwidth : clightContext.target.pointerBits = 64) :
      ConcreteScalarCaseValueRelation model clightContext
        (.scalar (.usize value))
        (model.longValue value)
        (.long .unsigned Clight.noAttr)

/--
The odd pointer-sized word used by the pinned `lean_box` definition.

Writing the encoding over naturals keeps the source invariant independent of
the target word size. `LeanObjectTagClight.taggedScalarObjectValue` takes this
word modulo 2^64 as the 64-bit model value of a boxed scalar.
-/
def taggedObjectWord (payload : Nat) : Nat :=
  2 * payload + 1

/--
The exact integer value and Clight type carried from an LCNF case tag to
generated case dispatch.
-/
inductive ConcreteCaseTagRelation
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) :
    Nat → model.Value → Clight.CType → Prop where
  | uint8 (value : UInt8) :
      ConcreteCaseTagRelation model clightContext
        value.toNat
        (model.intValue value.toUInt32)
        (.int .i8 .unsigned Clight.noAttr)
  | uint16 (value : UInt16) :
      ConcreteCaseTagRelation model clightContext
        value.toNat
        (model.intValue value.toUInt32)
        (.int .i16 .unsigned Clight.noAttr)
  | uint32 (value : UInt32) :
      ConcreteCaseTagRelation model clightContext
        value.toNat
        (model.intValue value)
        (ToClight.intType .unsigned)
  | uint64 (value : UInt64) :
      ConcreteCaseTagRelation model clightContext
        value.toNat
        (model.longValue value)
        (.long .unsigned Clight.noAttr)
  | usize32
      (value : UInt64)
      (hwidth : clightContext.target.pointerBits = 32)
      (hfit : value.toNat < UInt32.size) :
      ConcreteCaseTagRelation model clightContext
        value.toNat
        (model.intValue value.toUInt32)
        (ToClight.intType .unsigned)
  | usize64
      (value : UInt64)
      (hwidth : clightContext.target.pointerBits = 64) :
      ConcreteCaseTagRelation model clightContext
        value.toNat
        (model.longValue value)
        (.long .unsigned Clight.noAttr)

/--
A related scalar case value whose source case tag (`Runtime.Value.caseTag?`) is `sourceTag` gives
the case-tag relation of `sourceTag` at the same Clight value and type.
-/
theorem ConcreteScalarCaseValueRelation.tagRelation
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {sourceValue : Runtime.Value}
    {targetValue : model.Value}
    {targetType : Clight.CType}
    {sourceState : Runtime.State}
    {sourceTag : Nat}
    (relation :
      ConcreteScalarCaseValueRelation model clightContext
        sourceValue targetValue targetType)
    (htag :
      Runtime.Value.caseTag? sourceValue sourceState =
        some sourceTag) :
    ConcreteCaseTagRelation model clightContext
      sourceTag targetValue targetType := by
  cases relation with
  | uint8 value =>
      change some value.toNat = some sourceTag at htag
      cases Option.some.inj htag
      exact .uint8 value
  | uint16 value =>
      change some value.toNat = some sourceTag at htag
      cases Option.some.inj htag
      exact .uint16 value
  | uint32 value =>
      change some value.toNat = some sourceTag at htag
      cases Option.some.inj htag
      exact .uint32 value
  | uint64 value =>
      change some value.toNat = some sourceTag at htag
      cases Option.some.inj htag
      exact .uint64 value
  | usize32 value hwidth hfit =>
      change some value.toNat = some sourceTag at htag
      cases Option.some.inj htag
      exact .usize32 value hwidth hfit
  | usize64 value hwidth =>
      change some value.toNat = some sourceTag at htag
      cases Option.some.inj htag
      exact .usize64 value hwidth

/--
A tag `sourceTag < 2 ^ 32` is related to the 32-bit integer `UInt32.ofNat sourceTag` at
`leanObjTagResultType`, the `unsigned` result type of `lean_obj_tag`.
-/
theorem ConcreteCaseTagRelation.ofObjectTagValue
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {sourceTag : Nat}
    (hfit : sourceTag < UInt32.size) :
    ConcreteCaseTagRelation model clightContext
      sourceTag
      (model.intValue (UInt32.ofNat sourceTag))
      leanObjTagResultType := by
  have hnat :
      (UInt32.ofNat sourceTag).toNat = sourceTag :=
    UInt32.toNat_ofNat_of_lt hfit
  simpa only [hnat, leanObjTagResultType] using
    (ConcreteCaseTagRelation.uint32
      (model := model)
      (clightContext := clightContext)
      (UInt32.ofNat sourceTag))

universe u

end CertiLean.EmitC.RuntimeRefinement
