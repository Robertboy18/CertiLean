/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.Release
import CertiLean.Simulation.Concrete.Data.Release
import CertiLean.Simulation.Concrete.Heap.Tracked

/-!
# The header tag of every heap object

`lean_obj_tag` reads the `m_tag` byte (bits 24 to 31 of the 32-bit word at
`Layout.packedHeaderOffset`) of a heap object of every kind, and the source case split reads the
tag of the object's header (`Value.caseTag?`) for every kind as well. The constructor heap
relation states this byte for constructor objects and the closure heap relation for closures;
`EmbeddedHeaderHeapRelation` states it for every heap object, of any kind, so that a case split
with a `default` arm, which reaches objects of every kind, has the tag read in every arm.

* `HeaderTagRelation memory block tag`: `block` is valid, `tag` is below `2 ^ 32` and the
  `m_tag` byte of `block` reads `tag`;
* `HeaderTagRelation.agrees`, `.ofAgreesAt`, `.transport`, `.store_int32_zero`: the relation
  along memories that agree at the block and in which the block is valid (with the same frontier,
  `ofAgreesAt`), along a memory that preserves every existing block, and after a 32-bit store at
  byte 0 of any block (the header word lies at byte 4);
* `EmbeddedHeaderHeapRelation embedding heap memory`: every heap object's block holds the
  object's tag;
* `EmbeddedHeaderHeapRelation.empty`: the relation for the empty heap, in every memory;
* `EmbeddedHeaderHeapRelation.ofConstructors`, `.ofKinds`: the relation of a heap of
  constructors and objects whose block holds their tag already, from the constructor heap
  relation, and of a heap that also holds closures, from the closure heap relation as well;
  `ofConstructorsClosures` is the case of a heap of constructors and closures;
* `.insert_withReferences`, `.store_int32_zero`, `.increment`, `.decrement`, `.erase`,
  `.release`, `.transport`: the relation after a count change of an object, a count write, the
  pair of a source increment or a non-final source decrement and its count write, the erasure of
  an object alone or paired with a free of a range of its block, and a world extension with a
  memory that preserves every existing block;
* `.keepsIncrementZero`, `.keepsDecrement`, `.keepsRelease`, `.keepsErase`, `.keepsFree`,
  `.keepsPreserveTarget`: the relation is an entry premise kept by each of these pairs
  (`KeepsIncrementZero`, `KeepsDecrement`, `KeepsRelease`, `KeepsErase`, `KeepsFree`,
  `KeepsPreserveTarget`).
* `ConstructorClosureHeap heap`: every object of `heap` is a constructor or a closure with a
  tag below 256, the premise of `ofConstructorsClosures`; `ConstructorClosureHeap.empty`,
  `.insert`, `.insert_withReferences`, `.erase`, `.allocateClosure`: it holds for the empty heap
  and is kept by the insertion of such an object, a count change, an erasure and the source
  allocation of a closure.

Every result holds for every program, every world and every heap object.

Scope: here the relation is constructed for the empty heap (`empty`) and for heaps whose objects
are constructors, closures with a tag below 256 and objects whose block holds their tag already
(`ofKinds`). Heap/HeaderAlloc.lean gives its allocation case for an object of every kind, its
instances at a fresh string and a fresh big number, and its case at a heap that also holds big
numbers tied by a headed ghost (the memory reading of the big numbers on the contract route).
Its consumer is the run of the `lean_obj_tag` callee at a heap object of any kind
(`objectTagCallee_of_headers`, `Cases/ObjTagHeader.lean`). Heap/HeaderKeeps.lean shows that the
contract line keeps the relation of the objects other than constructors (`OtherHeaders`, with every
law of the line's predicate of the world, the source state and the memory) and that it gives the
run of that callee when it is part of an entry premise (`ObjectTagCalleeRuns.of_others`); the
routes of the checker still pass the constructor premise of the callee run.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- `block` is valid in `memory`, `tag` is below `2 ^ 32` and the `m_tag` byte of `block` (bits 24
to 31 of the 32-bit word at `Layout.packedHeaderOffset`) reads `tag`. -/
structure HeaderTagRelation (memory : Memory.State) (block : Block) (tag : Nat) : Prop where
  validBlock : memory.validBlock block
  tagFits : tag < UInt32.size
  tagRead :
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag))

namespace HeaderTagRelation

variable {memory laterMemory : Memory.State} {block : Block} {tag : Nat}

/-- The header tag of a block is read in every memory that agrees at the block and in which the
block is valid. -/
theorem agrees (relation : HeaderTagRelation memory block tag)
    (validBlock : laterMemory.validBlock block)
    (agreement : memory.AgreesAt laterMemory block) :
    HeaderTagRelation laterMemory block tag where
  validBlock := validBlock
  tagFits := relation.tagFits
  tagRead := by
    have tagRead := relation.tagRead
    unfold Memory.dereference at tagRead ⊢
    rw [← agreement.dereferenceLocation]
    exact tagRead

/-- The header tag of a block is read in every memory that agrees at the block and has the same
frontier. -/
theorem ofAgreesAt (relation : HeaderTagRelation memory block tag)
    (frontier : laterMemory.nextBlock = memory.nextBlock)
    (agreement : memory.AgreesAt laterMemory block) :
    HeaderTagRelation laterMemory block tag :=
  relation.agrees
    (by
      change block.toNat < laterMemory.nextBlock.toNat
      rw [frontier]
      exact relation.validBlock)
    agreement

/-- The header tag of a block is read in every memory that preserves every existing block. -/
theorem transport (relation : HeaderTagRelation memory block tag)
    (preservation : memory.PreservesExistingBlocks laterMemory) :
    HeaderTagRelation laterMemory block tag where
  validBlock := preservation.validBlock relation.validBlock
  tagFits := relation.tagFits
  tagRead := by
    have tagRead := relation.tagRead
    unfold Memory.dereference at tagRead ⊢
    rw [← preservation.dereferenceLocation relation.validBlock
      ProjectionHeaderClight.signedIntType Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)]
    exact tagRead

/-- A 32-bit store at byte 0 of any block keeps the header tag of every block: the header word
lies at byte 4. -/
theorem store_int32_zero (relation : HeaderTagRelation memory block tag)
    {storedBlock : Block} {value : Value}
    (storedEquation : memory.store .int32 storedBlock 0 value = some laterMemory) :
    HeaderTagRelation laterMemory block tag where
  validBlock := by
    rw [Memory.State.validBlock, Memory.State.nextBlock_store storedEquation]
    exact relation.validBlock
  tagFits := relation.tagFits
  tagRead := by
    have far : 4 ≤ (Layout.packedHeaderOffset).toNat := by decide
    unfold Memory.dereference
    rw [dereferenceLocation_store_int32_zero storedEquation (Or.inr far)]
    exact relation.tagRead

end HeaderTagRelation

/-- Every heap object of `sourceHeap`, of any kind, has its tag in the header of the block its
address maps to (`HeaderTagRelation`). -/
def EmbeddedHeaderHeapRelation {sourceNext : SourceAddress} {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext)
    (sourceHeap : CertiLean.Runtime.Heap) (memory : Memory.State) : Prop :=
  ∀ address object, sourceHeap address = some object →
    HeaderTagRelation memory (embedding address) object.header.tag

namespace EmbeddedHeaderHeapRelation

variable {sourceNext : SourceAddress} {targetNext : Block}
  {embedding : BlockEmbedding sourceNext targetNext}
  {heap : CertiLean.Runtime.Heap} {memory laterMemory : Memory.State}
  {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}

/-- The empty heap has the header relation in every memory and every world. -/
theorem empty :
    EmbeddedHeaderHeapRelation embedding CertiLean.Runtime.Heap.empty memory := by
  intro _ _ lookup
  cases lookup

/-- The header relation of a heap whose objects are constructors or objects whose block holds
their tag already (`HeaderTagRelation`), from the constructor heap relation (the `constructors`
field of `AllocationStateRelation`): a constructor block holds its tag in its layout
(`ConstructorRelation.tagRead`). -/
theorem ofConstructors {ids : ProjectionHeaderClight.Identifiers}
    (constructors : EmbeddedConstructorHeapRelation ids embedding heap memory)
    (kinds :
      ∀ address object, heap address = some object →
        (∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes) ∨
        HeaderTagRelation memory (embedding address) object.header.tag) :
    EmbeddedHeaderHeapRelation embedding heap memory := by
  intro address object lookup
  rcases kinds address object lookup with ⟨objectFields, usizeFields, scalarBytes, payload⟩ | held
  · have layout :=
      (constructors address object objectFields usizeFields scalarBytes lookup payload).layout
    exact ⟨layout.validBlock, layout.tagFits, layout.tagRead⟩
  · exact held

/-- The header relation of a heap whose objects are constructors, closures with a tag below 256,
or objects whose block holds their tag already (`HeaderTagRelation`, for instance a string or a
big number, `Heap/HeaderAlloc.lean`), from the constructor heap relation and the closure heap
relation (`ofConstructors`): a closure block holds its tag in its header word
(`ClosureBlockRelation.headerWordRead`). -/
theorem ofKinds {ids : ProjectionHeaderClight.Identifiers} {code : Lean.Name → Value}
    (constructors : EmbeddedConstructorHeapRelation ids embedding heap memory)
    (closures : EmbeddedClosureHeapRelation embedding code heap memory)
    (kinds :
      ∀ address object, heap address = some object →
        (∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes) ∨
        (∃ function arity fixedArgs,
          object.payload = .closure function arity fixedArgs ∧ object.header.tag < 256) ∨
        HeaderTagRelation memory (embedding address) object.header.tag) :
    EmbeddedHeaderHeapRelation embedding heap memory := by
  refine ofConstructors constructors fun address object lookup => ?_
  rcases kinds address object lookup with
    constructor | ⟨function, arity, fixedArgs, payload, small⟩ | held
  · exact Or.inl constructor
  · have block := closures address object function arity fixedArgs lookup payload
    refine Or.inr ⟨block.validBlock, ?_, ?_⟩
    · have wide : (256 : Nat) ≤ UInt32.size := by decide
      omega
    · exact DecRefRuntimeLayer.tagRead_of_headerLoad (objectFields := object.header.other)
        (blockBytes := 0) block.headerWordRead small
  · exact Or.inr held

/-- The header relation of a heap whose objects are constructors, and closures with a tag below
256, from the constructor heap relation (the `constructors` field of `AllocationStateRelation`) and
the closure heap relation (`ofKinds` without its third kind). -/
theorem ofConstructorsClosures {ids : ProjectionHeaderClight.Identifiers} {code : Lean.Name → Value}
    (constructors : EmbeddedConstructorHeapRelation ids embedding heap memory)
    (closures : EmbeddedClosureHeapRelation embedding code heap memory)
    (kinds :
      ∀ address object, heap address = some object →
        (∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes) ∨
        (∃ function arity fixedArgs,
          object.payload = .closure function arity fixedArgs ∧ object.header.tag < 256)) :
    EmbeddedHeaderHeapRelation embedding heap memory :=
  ofKinds constructors closures fun address object lookup =>
    (kinds address object lookup).imp_right Or.inl

/-- Changing the count of a heap object keeps the header relation: the tag is unchanged. -/
theorem insert_withReferences {references : CertiLean.Runtime.RefCount}
    (relation : EmbeddedHeaderHeapRelation embedding heap memory)
    (lookup : heap address = some object) :
    EmbeddedHeaderHeapRelation embedding
      (heap.insert address (object.withReferences references)) memory := by
  intro candidate candidateObject candidateLookup
  by_cases same : candidate = address
  · subst candidate
    simp only [CertiLean.Runtime.Heap.insert, ↓reduceIte, Option.some.injEq] at candidateLookup
    subst candidateLookup
    exact relation address object lookup
  · simp only [CertiLean.Runtime.Heap.insert, same, ↓reduceIte] at candidateLookup
    exact relation candidate candidateObject candidateLookup

/-- A 32-bit store at byte 0 of any block keeps the header relation. -/
theorem store_int32_zero {storedBlock : Block} {value : Value}
    (relation : EmbeddedHeaderHeapRelation embedding heap memory)
    (storedEquation : memory.store .int32 storedBlock 0 value = some laterMemory) :
    EmbeddedHeaderHeapRelation embedding heap laterMemory :=
  fun candidate candidateObject candidateLookup =>
    (relation candidate candidateObject candidateLookup).store_int32_zero storedEquation

/-- The header relation survives the pair of a source count change of the heap object at
`address`, of any kind, and the count write `RefCountRuntimeLayer.IncrementMemory` of an
increment at the object's block, which stores at byte 0 or leaves memory unchanged. -/
theorem increment {n : USize} {references : CertiLean.Runtime.RefCount}
    (relation : EmbeddedHeaderHeapRelation embedding heap memory)
    (lookup : heap address = some object)
    (effect : RefCountRuntimeLayer.IncrementMemory memory (embedding address) n laterMemory) :
    EmbeddedHeaderHeapRelation embedding
      (heap.insert address (object.withReferences references)) laterMemory := by
  obtain ⟨_, _, write⟩ := effect
  rcases write with stored | ⟨_, memory_eq⟩
  · exact (relation.insert_withReferences lookup).store_int32_zero stored
  · subst memory_eq
    exact relation.insert_withReferences lookup

/-- The header relation survives the pair of a source count change of the heap object at
`address`, of any kind, and the count write `DecrementMemory` of a non-final decrement at the
object's block, a store at byte 0. -/
theorem decrement {references : CertiLean.Runtime.RefCount}
    (relation : EmbeddedHeaderHeapRelation embedding heap memory)
    (lookup : heap address = some object)
    (effect : DecrementMemory memory (embedding address) laterMemory) :
    EmbeddedHeaderHeapRelation embedding
      (heap.insert address (object.withReferences references)) laterMemory := by
  obtain ⟨_, _, _, _, stored⟩ := effect
  exact (relation.insert_withReferences lookup).store_int32_zero stored

/-- The source erasure of a heap object keeps the header relation in the same memory. -/
theorem erase (relation : EmbeddedHeaderHeapRelation embedding heap memory)
    (address : SourceAddress) :
    EmbeddedHeaderHeapRelation embedding (heap.erase address) memory := by
  intro candidate candidateObject candidateLookup
  by_cases same : candidate = address
  · subst same
    simp [CertiLean.Runtime.Heap.erase] at candidateLookup
  · exact relation candidate candidateObject
      (by simpa [CertiLean.Runtime.Heap.erase, same] using candidateLookup)

/-- The header relation survives the pair of the source erasure of the heap object at `address`,
of any kind, and the free of any range of its block: every remaining object's block differs from
the freed one, since the embedding is injective below the source frontier. -/
theorem release {freed : Memory.State} {low high : Int}
    (relation : EmbeddedHeaderHeapRelation embedding heap memory)
    (heapBelow : ∀ address object, heap address = some object → address < sourceNext)
    (lookup : heap address = some object)
    (freedEquation : memory.free (embedding address) low high = some freed) :
    EmbeddedHeaderHeapRelation embedding (heap.erase address) freed := by
  intro candidate candidateObject candidateLookup
  have same : candidate ≠ address := by
    intro equal
    subst equal
    simp [CertiLean.Runtime.Heap.erase] at candidateLookup
  have sourceLookup : heap candidate = some candidateObject := by
    simpa [CertiLean.Runtime.Heap.erase, same] using candidateLookup
  have different : embedding candidate ≠ embedding address := fun equal =>
    same (embedding.injective_below (heapBelow candidate candidateObject sourceLookup)
      (heapBelow address object lookup) equal)
  exact (relation candidate candidateObject sourceLookup).ofAgreesAt
    (Memory.State.nextBlock_free freedEquation)
    (Memory.State.free_agreesAt_of_ne different freedEquation)

/-- The header relation survives a world extension and a memory transition that preserves every
existing block, for a heap whose objects lie below the earlier source frontier. -/
theorem transport {earlierTargetNext laterTargetNext : Block} {laterSourceNext : SourceAddress}
    {earlier : BlockEmbedding sourceNext earlierTargetNext}
    {later : BlockEmbedding laterSourceNext laterTargetNext}
    (relation : EmbeddedHeaderHeapRelation earlier heap memory)
    (heapBelow : ∀ address object, heap address = some object → address < sourceNext)
    (extension : earlier.Extends later)
    (preservation : memory.PreservesExistingBlocks laterMemory) :
    EmbeddedHeaderHeapRelation later heap laterMemory := by
  intro candidate candidateObject candidateLookup
  have represented := (relation candidate candidateObject candidateLookup).transport preservation
  rw [extension.toBlock_eq (heapBelow candidate candidateObject candidateLookup)]
  exact represented

/-- The header relation is an entry premise kept by the pair of a source increment by
`n ≤ LEAN_RC_INC_MAX` and its target effect `IncrementTarget`. -/
theorem keepsIncrementZero :
    KeepsIncrementZero fun allocation source memory =>
      EmbeddedHeaderHeapRelation allocation.embedding source.heap memory := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ step effect headers
  cases step with
  | taggedChecked payload =>
      have memory_eq : _ = _ := effect
      subst memory_eq
      exact headers
  | @heap object address _ _ _ lookup =>
      simp only [IncrementTarget] at effect
      exact EmbeddedHeaderHeapRelation.increment headers lookup effect

/-- The header relation is an entry premise kept by the pair of a non-final source decrement of a
heap object and its target count write `DecrementMemory`. -/
theorem keepsDecrement :
    KeepsDecrement fun allocation source memory =>
      EmbeddedHeaderHeapRelation allocation.embedding source.heap memory := by
  intro _ _ _ _ _ _ _ _ _ _ _ step effect headers
  cases step with
  | heap lookup _ =>
      exact EmbeddedHeaderHeapRelation.decrement headers lookup effect

/-- The header relation is an entry premise kept by the pair of the source erasure of a heap
object and the free of a range of its block. -/
theorem keepsRelease :
    KeepsRelease fun allocation source memory =>
      EmbeddedHeaderHeapRelation allocation.embedding source.heap memory := by
  intro _ _ _ _ _ _ _ _ _ _ relation lookup freedEquation headers
  exact EmbeddedHeaderHeapRelation.release headers
    (fun _ _ found => relation.heapAddressBelow found) lookup freedEquation

/-- The header relation is an entry premise kept by the source erasure of a heap object with no
target write. -/
theorem keepsErase :
    KeepsErase fun allocation source memory =>
      EmbeddedHeaderHeapRelation allocation.embedding source.heap memory := by
  intro _ _ _ _ _ address _ _ _ headers
  exact headers.erase address

/-- The header relation is an entry premise kept by the free of a range of a block that holds no
live object: every object's block differs from the freed one. -/
theorem keepsFree :
    KeepsFree fun allocation source memory =>
      EmbeddedHeaderHeapRelation allocation.embedding source.heap memory := by
  intro _ _ _ _ _ _ _ _ _ _ avoids freedEquation headers candidate candidateObject
    candidateLookup
  exact (headers candidate candidateObject candidateLookup).ofAgreesAt
    (Memory.State.nextBlock_free freedEquation)
    (Memory.State.free_agreesAt_of_ne (avoids candidateLookup) freedEquation)

/-- The header relation is an entry premise kept by target-only activity that preserves every
existing block, for a world that extends the earlier one. -/
theorem keepsPreserveTarget :
    KeepsPreserveTarget fun allocation source memory =>
      EmbeddedHeaderHeapRelation allocation.embedding source.heap memory := by
  intro _ _ _ _ _ _ _ relation extension preservation headers
  exact EmbeddedHeaderHeapRelation.transport headers
    (fun _ _ found => relation.heapAddressBelow found) extension preservation

end EmbeddedHeaderHeapRelation

/-- Every object of `heap` is a constructor, or a closure whose tag is below 256: the heaps of
`EmbeddedHeaderHeapRelation.ofConstructorsClosures`. -/
def ConstructorClosureHeap (heap : CertiLean.Runtime.Heap) : Prop :=
  ∀ address object, heap address = some object →
    (∃ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes) ∨
    (∃ function arity fixedArgs,
      object.payload = .closure function arity fixedArgs ∧ object.header.tag < 256)

namespace ConstructorClosureHeap

variable {heap : CertiLean.Runtime.Heap} {address : SourceAddress}
  {object : CertiLean.Runtime.HeapObject}

/-- The empty heap has no object. -/
theorem empty : ConstructorClosureHeap CertiLean.Runtime.Heap.empty := by
  intro _ _ lookup
  cases lookup

/-- Inserting a constructor, or a closure with a tag below 256, at any address keeps the
property. -/
theorem insert (kinds : ConstructorClosureHeap heap)
    (kind :
      (∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes) ∨
      (∃ function arity fixedArgs,
        object.payload = .closure function arity fixedArgs ∧ object.header.tag < 256)) :
    ConstructorClosureHeap (heap.insert address object) := by
  intro candidate candidateObject candidateLookup
  by_cases same : candidate = address
  · subst candidate
    simp only [CertiLean.Runtime.Heap.insert, ↓reduceIte, Option.some.injEq] at candidateLookup
    subst candidateLookup
    exact kind
  · simp only [CertiLean.Runtime.Heap.insert, same, ↓reduceIte] at candidateLookup
    exact kinds candidate candidateObject candidateLookup

/-- Changing the count of a heap object keeps the property: the payload and the tag are
unchanged. -/
theorem insert_withReferences {references : CertiLean.Runtime.RefCount}
    (kinds : ConstructorClosureHeap heap) (lookup : heap address = some object) :
    ConstructorClosureHeap (heap.insert address (object.withReferences references)) :=
  kinds.insert (kinds address object lookup)

/-- Erasing a heap object keeps the property. -/
theorem erase (kinds : ConstructorClosureHeap heap) (address : SourceAddress) :
    ConstructorClosureHeap (heap.erase address) := by
  intro candidate candidateObject candidateLookup
  by_cases same : candidate = address
  · subst same
    simp [CertiLean.Runtime.Heap.erase] at candidateLookup
  · exact kinds candidate candidateObject
      (by simpa [CertiLean.Runtime.Heap.erase, same] using candidateLookup)

/-- The source allocation of a closure (`State.allocateClosure`, tag 245) keeps the property. -/
theorem allocateClosure {state : CertiLean.Runtime.State} {function : Lean.Name} {arity : Nat}
    {fixedArgs : List CertiLean.Runtime.Value} (kinds : ConstructorClosureHeap state.heap) :
    ConstructorClosureHeap (state.allocateClosure function arity fixedArgs).1.heap :=
  kinds.insert (Or.inr ⟨function, arity, fixedArgs, rfl,
    (by decide : CertiLean.Runtime.SpecialTag.closure.encode < 256)⟩)

end ConstructorClosureHeap

end CertiLean.CompCert.V318.Concrete.Runtime
