/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Concrete.Closure
import LeanCodegen.Simulation.Concrete.Inline
import LeanCodegen.Simulation.Concrete.Laws

/-!
# The runtime constants of the repository agree with `lean.h`

`LeanCodegen.Runtime.Header.Constants` is generated from the pinned `lean.h`. Each theorem below proves that a definition of the
repository that restates a `lean.h` constant (a tag, a limit, a reference-count threshold, a
header bit-field position, a structure size or member offset) equals the generated value, so a
toolchain whose `lean.h` changes one of them makes the generator report drift
first and this module fail after regeneration.

The proofs are `rfl`, except that the reference-count thresholds go through the existing
`RcModel` evaluations and the structure layouts through the `decide +kernel` theorems of
`LeanCodegen.ToClight.LP64`.
-/

namespace LeanCodegen.LeanHeader

open LeanCodegen.CompCert.V318.Concrete

/--
The constructor limits of `RuntimeLimits.lean64` are `LeanMaxCtorTag`,
`LEAN_MAX_CTOR_FIELDS` and `LEAN_MAX_CTOR_SCALARS_SIZE`.
-/
theorem runtimeLimits_lean64 :
    RuntimeLimits.lean64.maxCtorTag = constants.maxCtorTag ∧
      RuntimeLimits.lean64.maxCtorFields = constants.maxCtorFields ∧
      RuntimeLimits.lean64.maxCtorScalarBytes = constants.maxCtorScalarsSize :=
  ⟨rfl, rfl, rfl⟩

/-- `Runtime.SpecialTag.encode` gives each special tag its value in `lean.h`. -/
theorem specialTag_encode :
    Runtime.SpecialTag.promise.encode = constants.promiseTag ∧
      Runtime.SpecialTag.closure.encode = constants.closureTag ∧
      Runtime.SpecialTag.array.encode = constants.arrayTag ∧
      Runtime.SpecialTag.structArray.encode = constants.structArrayTag ∧
      Runtime.SpecialTag.scalarArray.encode = constants.scalarArrayTag ∧
      Runtime.SpecialTag.string.encode = constants.stringTag ∧
      Runtime.SpecialTag.mpz.encode = constants.mpzTag ∧
      Runtime.SpecialTag.thunk.encode = constants.thunkTag ∧
      Runtime.SpecialTag.task.encode = constants.taskTag ∧
      Runtime.SpecialTag.ref.encode = constants.refTag ∧
      Runtime.SpecialTag.external.encode = constants.externalTag ∧
      Runtime.SpecialTag.reserved.encode = constants.reservedTag :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Runtime.linearMarkMask` is `LEAN_LINEAR_MARK_MASK`. -/
theorem runtime_linearMarkMask : Runtime.linearMarkMask = constants.linearMarkMask :=
  rfl

/-- The closure tag of the concrete runtime model is `LeanClosure`. -/
theorem concrete_closureTag : Runtime.closureTag = constants.closureTag :=
  rfl

/--
The closure arity bound of the header table, and the one of the emission context of
`Laws.SeventeenArguments`, are `LEAN_CLOSURE_MAX_ARGS`.
-/
theorem closureMaxArgs_eq :
    EmitC.RuntimeHeaderClight.closureMaxArgs = constants.closureMaxArgs ∧
      Laws.SeventeenArguments.context.closureMaxArgs = constants.closureMaxArgs :=
  ⟨rfl, rfl⟩

/--
The reference-count thresholds of `RcModel` are those of `lean.h`: `LEAN_RC_STICKY`,
`LEAN_RC_STICKY_DROP` and `LEAN_RC_STUCK_ST` as signed counts, `LEAN_RC_INC_MAX` as a size.
-/
theorem rcModel_thresholds :
    Runtime.RcModel.LEAN_RC_STICKY.toInt = constants.rcSticky ∧
      Runtime.RcModel.LEAN_RC_STICKY_DROP.toInt = constants.rcStickyDrop ∧
      Runtime.RcModel.LEAN_RC_INC_MAX.toNat = constants.rcIncMax ∧
      Runtime.RcModel.LEAN_RC_STUCK_ST.toInt = constants.rcStuckSt :=
  ⟨Runtime.RcModel.toInt_LEAN_RC_STICKY, Runtime.RcModel.toInt_LEAN_RC_STICKY_DROP,
    Runtime.RcModel.toNat_LEAN_RC_INC_MAX, Runtime.RcModel.toInt_LEAN_RC_STUCK_ST⟩

/-- The small-natural bound of the Clight literals is `LEAN_MAX_SMALL_NAT`. -/
theorem smallNatLimitWord_toNat :
    Runtime.Clight1Literal.smallNatLimitWord.toNat = constants.maxSmallNat := by
  decide

/--
The offsets of the concrete layout: the header word, the first constructor field, and the
payload of a boxed scalar (right after `lean_object`).
-/
theorem layout_offsets :
    Runtime.Layout.packedHeaderOffset = Offset.ofInt constants.headerWordOffset ∧
      Runtime.Layout.constructorObjectsOffset = Offset.ofInt constants.ctorObjectsOffset ∧
      Runtime.AllocatingBoxedScalar.payloadOffset = constants.objectSize :=
  ⟨rfl, rfl, rfl⟩

/-- `sizeFieldCarrier` writes `blockBytes` into the bits of `m_cs_sz`. -/
theorem sizeFieldCarrier_eq (blockBytes : Int) :
    Runtime.sizeFieldCarrier blockBytes =
      Memory.insertBitfield constants.csSzBit constants.csSzWidth (UInt32.ofNat 0)
        (UInt32.ofNat blockBytes.toNat) :=
  rfl

/--
`setHeaderTagOther` writes `other` into the bits of `m_other` and `tag` into those of
`m_tag`.
-/
theorem setHeaderTagOther_eq (carrier : UInt32) (tag other : Nat) :
    Runtime.setHeaderTagOther carrier tag other =
      Memory.insertBitfield constants.tagBit constants.tagWidth
        (Memory.insertBitfield constants.otherBit constants.otherWidth carrier (UInt32.ofNat other))
        (UInt32.ofNat tag) :=
  rfl

/--
The object composites of `ToClight.Objects` are the structures of `constants.objectSizes`, in
order.
-/
theorem objects_typeNames : EmitC.ToClight.Objects.typeNames = constants.objectSizes.map (·.1) :=
  rfl

/--
With the LP64 identifiers, CompCert's layout of each object composite has the `sizeof` of
`lean.h`.
-/
theorem objectCompositeSizes_eq :
    EmitC.ToClight.Objects.typeNames.map
        (fun name => EmitC.ToClight.Objects.compositeSize? EmitC.LP64ClightContext.sourceIdentifier
          (EmitC.LP64ClightContext.sourceIdentifier name)) =
      constants.objectSizes.map (fun entry => some (entry.2 : Int)) :=
  EmitC.LP64ClightContext.objectCompositeSizes

/--
With the LP64 identifiers, CompCert's `field_offset` of each member in
`constants.objectMemberOffsets` is its `offsetof` in `lean.h`.
-/
theorem objectMemberOffsets_eq :
    constants.objectMemberOffsets.map
        (fun entry => EmitC.ToClight.Objects.memberOffset? EmitC.LP64ClightContext.sourceIdentifier
          entry.1 entry.2.1) =
      constants.objectMemberOffsets.map (fun entry => some (entry.2.2 : Int)) :=
  EmitC.LP64ClightContext.objectMemberOffsets

end LeanCodegen.LeanHeader
