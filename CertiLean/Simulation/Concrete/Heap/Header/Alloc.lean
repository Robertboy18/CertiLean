/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Header.Heap
import CertiLean.Simulation.Concrete.Data.ReleaseMpz
import CertiLean.Simulation.Contract.BigSizeToInt
import CertiLean.Runtime.Concrete.String

/-!
# The header tag of fresh objects of every kind

`EmbeddedHeaderHeapRelation` (Heap/HeaderHeap.lean) states the `m_tag` byte of the block of every
heap object. This module gives its allocation case for an object of any kind, its instances at the
fresh blocks of the string and the big number runtime models, and its case at a heap that holds
big numbers besides constructors and closures:

* `HeaderTagRelation.ofHeaderWord`: a valid block whose 32-bit word at byte 4 has the `m_tag`
  field `tag` holds `tag`;
* `HeaderTagRelation.stringAllocation`: the fresh block of `stringAllocationMemory`, the model of
  `lean_mk_string_unchecked`, holds the string tag (249);
* `HeaderTagRelation.ofMpzHeader`: a valid block with the header of a big number (`MpzHeader`)
  holds the big number tag (250);
* `EmbeddedHeaderHeapRelation.allocate`: the source allocation of an object of any kind at the
  source frontier (`State.allocate`), represented by the fresh block of a memory that preserves
  every existing block and holds the object's tag at that block, keeps the relation in the
  extended world (`BlockAllocation.extend`);
* `.allocateString`, `.allocateMpz`: its instances at the fresh block of `stringAllocationMemory`
  and at the fresh block of `Contract.Allocates` at a headed ghost (`MpzGhost.headed`, the big
  numbers that the `Nat` and `Int` runtime functions of the contract route return), for every
  source object with the string or the big number tag;
* `.ofTies`: the relation of a heap of constructors, closures with a tag below 256 and big
  numbers, from the constructor and the closure heap relations and a headed ghost that ties the
  heap (`MpzGhost.Ties`, the reading of the big numbers on the contract route).

Every result holds for every program, every world, every memory and every heap object. Whether
the machine code of `lean_mk_string_unchecked` refines `stringAllocationMemory` is not proved
here (see Runtime/Concrete/String.lean).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

namespace HeaderTagRelation

variable {memory finalMemory : Memory.State} {block : Block} {tag : Nat}

/-- A valid block whose 32-bit word at byte 4 has the `m_tag` field (bits 24 to 31) `tag`, a tag
below `2 ^ 32`, holds `tag`. -/
theorem ofHeaderWord {word : UInt32} (validBlock : memory.validBlock block)
    (tagFits : tag < UInt32.size) (loaded : memory.load .int32 block 4 = some (.int word))
    (field : Memory.extractBitfield .i32 .unsigned 24 8 word = UInt32.ofNat tag) :
    HeaderTagRelation memory block tag where
  validBlock := validBlock
  tagFits := tagFits
  tagRead := by
    unfold Memory.dereference
    simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
      ProjectionHeaderClight.signedIntType]
    have rangeValid : Memory.bitfieldRangeValid .i32 24 8 = true := by decide
    have valueSignedness : Memory.bitfieldValueSignedness .i32 .unsigned 8 = .signed := by decide
    have packedOffset : Int.ofNat (Offset.ofInt 4).toNat = 4 := by
      apply Offset.intOfNat_toNat_ofInt <;> decide
    simp [rangeValid, valueSignedness, Memory.bitfieldCarrierChunk, Layout.packedHeaderOffset]
    change
      (match memory.load .int32 block (Int.ofNat (Offset.ofInt 4).toNat) with
        | some (Value.int carrier) =>
            some (Value.int (Memory.extractBitfield .i32 .unsigned 24 8 carrier))
        | _ => none) =
        some (Value.int (UInt32.ofNat tag))
    rw [packedOffset, loaded]
    exact congrArg (fun carrier => some (Value.int carrier)) field

/-- The fresh block of `stringAllocationMemory` holds the string tag: its header word
`stringHeaderWord` has the `m_tag` field `LeanString`. -/
theorem stringAllocation {source : Block} {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory) :
    HeaderTagRelation finalMemory memory.nextBlock CertiLean.Runtime.SpecialTag.string.encode :=
  ofHeaderWord (stringAllocationMemory_objectAllocationMemory allocated).freshBlockValid
    (by decide) (stringAllocationMemory_headerReads allocated).2.1
    (extractBitfield_setHeaderTagOther (sizeFieldCarrier 0) LeanHeader.constants.stringTag 0
      (by decide))

/-- A valid block with the header of a big number holds the big number tag. -/
theorem ofMpzHeader (header : MpzHeader memory block) (validBlock : memory.validBlock block) :
    HeaderTagRelation memory block (CertiLean.Runtime.SpecialTag.encode .mpz) :=
  ⟨validBlock, by decide, header.tagRead⟩

end HeaderTagRelation

namespace EmbeddedHeaderHeapRelation

variable {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
  {memory finalMemory : Memory.State} {object : CertiLean.Runtime.HeapObject}

/-- Allocating the object `object`, of any kind, at the source frontier, represented by the fresh
block `memory.nextBlock` of a memory transition that preserves every existing block and that
holds the object's tag at the fresh block, extends the header relation to the extended world
`allocation.extend`. -/
theorem allocate
    (relation : EmbeddedHeaderHeapRelation allocation.embedding state.heap memory)
    (heapBelow :
      ∀ address object, state.heap address = some object → address < allocation.sourceNext)
    (sourceFrontier : allocation.sourceNext = state.next)
    (targetFrontier : allocation.targetNext = memory.nextBlock)
    (preservation : memory.PreservesExistingBlocks finalMemory)
    (fresh : HeaderTagRelation finalMemory memory.nextBlock object.header.tag) :
    EmbeddedHeaderHeapRelation allocation.extend.embedding (state.allocate object).1.heap
      finalMemory := by
  intro address found lookup
  by_cases newAddress : address = state.next
  · subst newAddress
    rw [CertiLean.Runtime.State.allocate_lookup] at lookup
    have found_eq := Option.some.inj lookup
    subst found_eq
    have block_eq : allocation.extend.embedding state.next = memory.nextBlock := by
      rw [← sourceFrontier, BlockAllocation.extend_new, targetFrontier]
    rw [block_eq]
    exact fresh
  · have oldLookup : state.heap address = some found :=
      (state.allocate_preserves_lookup object address newAddress).symm.trans lookup
    rw [allocation.extend_extends.toBlock_eq (heapBelow address found oldLookup)]
    exact (relation address found oldLookup).transport preservation

/-- `allocate` at the fresh block of `stringAllocationMemory`, for every source object with the
string tag (`HeapObject.initialString text` for every `text`). -/
theorem allocateString {source : Block} {sourceOffset : Int} {byteCount length : Nat}
    (relation : EmbeddedHeaderHeapRelation allocation.embedding state.heap memory)
    (heapBelow :
      ∀ address object, state.heap address = some object → address < allocation.sourceNext)
    (sourceFrontier : allocation.sourceNext = state.next)
    (targetFrontier : allocation.targetNext = memory.nextBlock)
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory)
    (tag : object.header.tag = CertiLean.Runtime.SpecialTag.string.encode) :
    EmbeddedHeaderHeapRelation allocation.extend.embedding (state.allocate object).1.heap
      finalMemory :=
  relation.allocate heapBelow sourceFrontier targetFrontier
    (stringAllocationMemory_preservesExistingBlocks allocated)
    (tag ▸ HeaderTagRelation.stringAllocation allocated)

/-- `allocate` at the fresh block of `Contract.Allocates` at a headed ghost, for every source
object with the big number tag (`HeapObject.initialMPZ n` for every `n`). -/
theorem allocateMpz {ghost : MpzGhost} {i : Int} {result : Value}
    (relation : EmbeddedHeaderHeapRelation allocation.embedding state.heap memory)
    (heapBelow :
      ∀ address object, state.heap address = some object → address < allocation.sourceNext)
    (sourceFrontier : allocation.sourceNext = state.next)
    (targetFrontier : allocation.targetNext = memory.nextBlock)
    (allocates : Contract.Allocates ghost.headed memory i result finalMemory)
    (tag : object.header.tag = CertiLean.Runtime.SpecialTag.encode .mpz) :
    EmbeddedHeaderHeapRelation allocation.extend.embedding (state.allocate object).1.heap
      finalMemory := by
  obtain ⟨_, transition, read, _⟩ := allocates
  exact relation.allocate heapBelow sourceFrontier targetFrontier
    transition.preservesExistingBlocks
    (tag ▸ HeaderTagRelation.ofMpzHeader (MpzGhost.headed_mpzHeader read)
      transition.freshBlockValid)

/-- The header relation of a heap whose objects are constructors, closures with a tag below 256
and big numbers, from the constructor and the closure heap relations and a headed ghost that ties
the heap: the block of a big number has the header of a big number (`MpzGhost.Ties.mpzHeader`),
and a valid big number object has the big number tag (`HeapObject.Valid`). -/
theorem ofTies {ids : ProjectionHeaderClight.Identifiers} {code : Lean.Name → Value}
    {ghost : MpzGhost} {heap : CertiLean.Runtime.Heap} {limits : RuntimeLimits}
    (constructors : EmbeddedConstructorHeapRelation ids allocation.embedding heap memory)
    (closures : EmbeddedClosureHeapRelation allocation.embedding code heap memory)
    (ties : ghost.headed.Ties allocation heap memory)
    (heapBelow : ∀ address object, heap address = some object → address < allocation.sourceNext)
    (validBlocks :
      ∀ ⦃address : SourceAddress⦄, address < allocation.sourceNext →
        memory.validBlock (allocation.embedding address))
    (objectsValid : ∀ address object, heap address = some object → object.Valid limits)
    (kinds :
      ∀ address object, heap address = some object →
        (∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes) ∨
        (∃ function arity fixedArgs,
          object.payload = .closure function arity fixedArgs ∧ object.header.tag < 256) ∨
        ∃ value, object.payload = .mpz value) :
    EmbeddedHeaderHeapRelation allocation.embedding heap memory :=
  ofKinds constructors closures fun address object lookup =>
    (kinds address object lookup).imp_right <| Or.imp_right fun ⟨_, payload⟩ => by
      have below := heapBelow address object lookup
      have valid := objectsValid address object lookup
      simp only [CertiLean.Runtime.HeapObject.Valid, payload] at valid
      rw [valid.2.1]
      exact HeaderTagRelation.ofMpzHeader (ties.mpzHeader below lookup payload) (validBlocks below)

end EmbeddedHeaderHeapRelation

end CertiLean.CompCert.V318.Concrete.Runtime
