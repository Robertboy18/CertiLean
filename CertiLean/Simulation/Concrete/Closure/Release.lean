/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Concrete.ClosureBlock
import CertiLean.Simulation.Concrete.Main.DecRef

/-!
# The release of a closure block

`lean_del_core` on a closure (`RefCountRuntimeLayer.ClosureRelease`) reads the tag byte of the
header, the 16-bit `m_num_fixed` at byte 18 and the fixed arguments `m_objs[i]` at byte
`24 + 8 * i`. A block that represents a source closure (`ClosureBlockRelation`, the layout that
`lean_alloc_closure` leaves) holds them where the rule reads them:

* `ClosureBlockRelation.tagLoad`: the tag byte is the tag of the source header, when it is below
  256;
* `ClosureBlockRelation.tagRead`: the tag byte is `LeanClosure`, 245, when the source header has
  the closure tag, as every valid source closure has;
* `ClosureBlockRelation.fixedRead`: `m_num_fixed` is the number of fixed arguments, when it is
  below `2 ^ 16`;
* `ClosureBlockRelation.fixedArgumentLoad`: fixed argument `i` is the 8-byte word at byte
  `8 + 8 * (2 + i)`, the word that `FieldDrops block 2` reads at index `2 + i`;
* `ClosureBlockRelation.closureRelease`: the `dec` pass over the fixed arguments and the free of
  the block are a `ClosureRelease` of the block.

All results hold for every closure block of every memory.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The tag byte of a closure block whose source header has a tag below 256 is this tag, whatever
`m_cs_sz` holds. -/
theorem ClosureBlockRelation.tagLoad
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {memory : Memory.State} {block : Block}
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    (small : header.tag < 256) :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat header.tag)) := by
  obtain ⟨carrier, loaded⟩ := relation.headerWordRead
  have read := dereference_headerField (position := 24) (width := 8) loaded
    (by decide) (by decide)
  rwa [extractBitfield_setHeaderTagOther _ _ _ small] at read

/-- The tag byte of a closure block whose source header has the closure tag is `LeanClosure`,
245, the tag that `lean_del_core` sends to the closure case. -/
theorem ClosureBlockRelation.tagRead
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {memory : Memory.State} {block : Block}
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    (tag : header.tag = CertiLean.Runtime.SpecialTag.encode .closure) :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat (CertiLean.Runtime.SpecialTag.encode .closure))) := by
  rw [← tag]
  exact relation.tagLoad (by rw [tag]; decide)

/-- `m_num_fixed` of a closure block with fewer than `2 ^ 16` fixed arguments is their number. -/
theorem ClosureBlockRelation.fixedRead
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {memory : Memory.State} {block : Block}
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    (fit : fixedArgs.length < 2 ^ 16) :
    memory.load .int16Unsigned block 18 = some (.int (UInt32.ofNat fixedArgs.length)) := by
  rw [relation.fixedCountRead]
  have same : (UInt16.ofNat fixedArgs.length).toUInt32 = UInt32.ofNat fixedArgs.length := by
    apply UInt32.toNat_inj.mp
    simp only [UInt16.toNat_toUInt32, UInt16.toNat_ofNat', UInt32.toNat_ofNat', Nat.reducePow]
    omega
  unfold halfwordValue
  rw [same]

/-- The fixed argument `index` of a closure block is the 8-byte word at byte
`8 + 8 * (2 + index)` of the block, related to the source argument. -/
theorem ClosureBlockRelation.fixedArgumentLoad
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {memory : Memory.State} {block : Block}
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    {index : Nat} {sourceValue : SourceValue}
    (argument : fixedArgs[index]? = some sourceValue) :
    ∃ targetValue, EmbeddedValueRelation embedding sourceValue targetValue ∧
      memory.load .int64 block (Int.ofNat (8 + 8 * (2 + index))) = some targetValue := by
  obtain ⟨targetValue, related, load⟩ := relation.fixedArgumentRead index sourceValue argument
  have offset : closureArgumentOffset index = Int.ofNat (8 + 8 * (2 + index)) := by
    unfold closureArgumentOffset
    congr 1
    omega
  exact ⟨targetValue, related, offset ▸ load⟩

/--
On a closure block whose source header has the closure tag and that has fewer than `2 ^ 16`
fixed arguments, the `dec` pass of `lean_del_core` over the fixed arguments (`FieldDrops` from
index 2, one drop for each argument) followed by the free of the block is a `ClosureRelease` of
the block.
-/
theorem ClosureBlockRelation.closureRelease
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
    {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {memory dropped finalMemory : Memory.State} {block : Block}
    {todo laterTodo : List Block}
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    (tag : header.tag = CertiLean.Runtime.SpecialTag.encode .closure)
    (fit : fixedArgs.length < 2 ^ 16)
    (drops : RefCountRuntimeLayer.FieldDrops block 2 fixedArgs.length memory todo dropped
      laterTodo)
    (freed : dropped.mallocFree block = some finalMemory) :
    RefCountRuntimeLayer.ClosureRelease memory block todo finalMemory laterTodo :=
  .intro (relation.tagRead tag) (relation.fixedRead fit)
    (Nat.lt_of_lt_of_le fit (by decide)) drops freed

end CertiLean.CompCert.V318.Concrete.Runtime
