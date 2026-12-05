/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Concrete.Ctor

/-!
# Header word and data area of a constructor object

`EmbeddedConstructorDataRelation` states what a target constructor block holds
beyond the tag and the object fields that `EmbeddedConstructorRelation`
relates: the reference count at byte 0, the `m_other` byte of the packed
header, the `size_t` fields after the object fields and the scalar bytes
after those, each read with the CompCert 3.18 chunk the C getters use.

`lean_alloc_ctor` leaves the `size_t` and scalar area undefined, so a fresh
object satisfies `usizeRead` and `scalarRead` only once every such field has
been written, which is why the source runtime's zero-initialised fields do not
establish these fields.

`ConstructorHeaderRelation.otherRead` reads `m_other` (bits 16 to 23) off the header word of
`ConstructorHeaderRelation`, `constructorBlockBytes_toNat_lt` bounds the block size of a
constructor with fewer than 256 object fields and 1024 bytes of `size_t` fields and scalars by
`2 ^ 16`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
The target block `block` holds the header word and data area of a source
constructor object with header `header`, object fields `objectFields`,
`size_t` fields `usizeFields` and scalar bytes `scalarBytes`:

* `rcRead`: the `int` at byte 0 is a count that encodes `header.references`;
* `otherRead`: bits 16 to 23 of the packed header at byte 4 are
  `header.other`;
* `usizeRead`: `size_t` field `i` is the 8-byte word at
  `8 + 8 * (objectFields.length + i)`;
* `scalarRead`: scalar byte `i` is the unsigned byte at
  `8 + 8 * (objectFields.length + usizeFields.length) + i`.
-/
structure EmbeddedConstructorDataRelation
    (header : LeanCodegen.Runtime.Header)
    (objectFields : List SourceValue)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (memory : Memory.State)
    (block : Block) : Prop where
  rcRead :
    ∃ rc : Int32,
      memory.load .int32 block 0 = some (.int rc.toUInt32) ∧
        header.references.Encodes rc
  otherRead :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8)
      (.int (UInt32.ofNat header.other))
  usizeRead :
    ∀ (index : Nat) (word : UInt64),
      usizeFields[index]? = some word →
        memory.load .int64 block
            (Int.ofNat (8 + 8 * (objectFields.length + index))) =
          some (.long word)
  scalarRead :
    ∀ (index : Nat) (byte : UInt8),
      scalarBytes[index]? = some byte →
        memory.load .int8Unsigned block
            (Int.ofNat
              (8 + 8 * (objectFields.length + usizeFields.length) + index)) =
          some (.int byte.toUInt32)

/--
The `m_other` byte (bits 16 to 23) of the carrier after `lean_set_st_header`
is the assigned `other`.
-/
theorem extractBitfield_otherByte_setHeaderTagOther
    (carrier : UInt32) (tag other : Nat)
    (otherFits : other < 256) :
    Memory.extractBitfield .i32 .unsigned 16 8
        (setHeaderTagOther carrier tag other) =
      UInt32.ofNat other := by
  apply UInt32.toBitVec_inj.mp
  simp only [setHeaderTagOther, Memory.extractBitfield, Memory.insertBitfield,
    UInt32.toBitVec_ofBitVec, FixedWidth.zeroExtend,
    FixedWidth.unsignedShiftRight, FixedWidth.bitOr,
    FixedWidth.shiftLeft, FixedWidth.bitAnd, FixedWidth.bitNot,
    UInt32.toBitVec_ofNat']
  ext index indexFits
  by_cases low : index < 8
  · have shiftedFits : 16 + index < 32 := by omega
    have belowTag : 16 + index < 24 := by omega
    have notBelowOther : ¬ 16 + index < 16 := by omega
    have lowMask : (16777215#32)[16 + index] = true := by
      rw [← BitVec.getLsbD_eq_getElem shiftedFits, BitVec.getLsbD_ofNat]
      have bit :=
        (show ∀ i < 8, Nat.testBit 16777215 (16 + i) = true by decide)
          index low
      simp [shiftedFits, bit]
    have otherMask : (4278255615#32)[16 + index] = false := by
      rw [← BitVec.getLsbD_eq_getElem shiftedFits, BitVec.getLsbD_ofNat]
      have bit :=
        (show ∀ i < 8, Nat.testBit 4278255615 (16 + i) = false by decide)
          index low
      simp [bit]
    have sameBit :
        (BitVec.ofNat 8 other)[index] = (BitVec.ofNat 32 other)[index] := by
      rw [← BitVec.getLsbD_eq_getElem low,
        ← BitVec.getLsbD_eq_getElem indexFits, BitVec.getLsbD_ofNat,
        BitVec.getLsbD_ofNat]
      simp [low, indexFits]
    simp [low, indexFits, shiftedFits, notBelowOther, belowTag, lowMask,
      otherMask, sameBit]
  · have bit : Nat.testBit other index = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le otherFits
          (Nat.pow_le_pow_right (by decide) (by omega) :
            2 ^ 8 ≤ 2 ^ index))
    have highBit : (BitVec.ofNat 32 other)[index] = false := by
      rw [← BitVec.getLsbD_eq_getElem indexFits, BitVec.getLsbD_ofNat]
      simp [bit]
    simp [low, highBit]

/-- The `m_other` byte of the packed constructor header is its `other`. -/
theorem extractBitfield_otherByte_packedConstructorHeader
    (tag other : Nat) (blockBytes : Int)
    (otherFits : other < 256) :
    Memory.extractBitfield .i32 .unsigned 16 8
        (packedConstructorHeader tag other blockBytes) =
      UInt32.ofNat other :=
  extractBitfield_otherByte_setHeaderTagOther _ tag other otherFits

/--
The unsigned 8-bit field at bit 16 of the packed header (`m_other`) of a block
with a related header word reads `header.other`.
-/
theorem ConstructorHeaderRelation.otherRead
    {header : LeanCodegen.Runtime.Header}
    {objectFields usizeFields scalarBytes : Nat}
    {memory : Memory.State}
    {block : Block}
    (relation :
      ConstructorHeaderRelation header objectFields usizeFields scalarBytes
        memory block)
    (otherFits : header.other < 256) :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8)
      (.int (UInt32.ofNat header.other)) := by
  have loaded := relation.headerWordRead
  unfold Memory.dereference
  simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
    ProjectionHeaderClight.signedIntType]
  have rangeValid :
      Memory.bitfieldRangeValid .i32 16 8 = true := by
    decide
  have valueSignedness :
      Memory.bitfieldValueSignedness .i32 .unsigned 8 = .signed := by
    decide
  have packedOffset :
      Int.ofNat (Offset.ofInt 4).toNat = 4 := by
    apply Offset.intOfNat_toNat_ofInt <;> decide
  simp [rangeValid, valueSignedness, Memory.bitfieldCarrierChunk,
    Layout.packedHeaderOffset]
  change
    (match
        memory.load .int32 block
          (Int.ofNat (Offset.ofInt 4).toNat) with
      | some (Value.int carrier) =>
          some
            (Value.int
              (Memory.extractBitfield .i32 .unsigned 16 8 carrier))
      | _ => none) =
      some (Value.int (UInt32.ofNat header.other))
  rw [packedOffset, loaded]
  simp [extractBitfield_otherByte_packedConstructorHeader header.tag
    header.other _ otherFits]

/--
The block size of a constructor with fewer than 256 object fields and fewer than 1024 bytes of
`size_t` fields and scalars fits in the 16-bit `m_cs_sz` field.
-/
theorem constructorBlockBytes_toNat_lt
    {objectFields usizeFields scalarBytes : Nat}
    (fieldsFit : objectFields < 256)
    (scalarsFit : 8 * usizeFields + scalarBytes < 1024) :
    (constructorBlockBytes objectFields usizeFields scalarBytes).toNat < 2 ^ 16 := by
  unfold constructorBlockBytes alignObjectSize constructorAllocationBytes
    constructorScalarBytes
  simp only [Int.ofNat_eq_natCast]
  split <;> omega

end LeanCodegen.CompCert.V318.Concrete.Runtime
