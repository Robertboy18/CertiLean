/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.Sticky
import CertiLean.Simulation.Concrete.Data.Root
import CertiLean.Simulation.Concrete.Layers.RefCount

/-!
# The count words of heap objects

The `m_rc` field at byte 0 of the block of a heap object holds its reference count.  This module
collects the facts about these words that the counted steps of `Data/RefCount.lean`,
`Data/Decrement.lean`, `Heap/Counted.lean` and `Heap/Boundary.lean` use.

`CountsReady headroom world source memory` is the per-object count premise: for every heap
object, of any kind, the `m_rc` word of its block encodes its count (`RefCount.Encodes`), the
count has room for increments by `headroom` in total (`RefCount.IncrementFits`), and the word is
writable.  `CountsReady.of_constructors` builds it from the constructor heap relation when every
object is a constructor, and `CountsReady.mono` lowers the headroom.  It survives the pair of a
source increment by `n` and its target effect `IncrementTarget` at `headroom - n`
(`CountsReady.increment`), the pair of a non-final source decrement and its count write
`DecrementMemory` (`CountsReady.decrement`), target-only activity that preserves every existing
block (`CountsReady.preserveTarget`), and the allocation of one object in a fresh block
(`CountsReady.allocate`).  `KeepsDecrement`, `KeepsReplaceStore` and `KeepsPreserveTarget` say
that a further entry premise survives the decrement pair, a store past the count word of an
object's block (`CountsReady.replaceObject_store`) and target-only activity, from the premises of
the matching `CountsReady` lemma other than `CountsReady` itself.

The constructor heap relation pins the count: every constructor block holds, at byte 0, the
encoding of the source object's count (`ConstructorHeaderRelation.rcRead`).  The same pairs keep
the relation (`EmbeddedConstructorHeapRelation.increment`,
`EmbeddedConstructorHeapRelation.decrement`, `AllocationStateRelation.increment`,
`AllocationStateRelation.decrement`, `GeneratedFunctionStateRelation.increment`,
`GeneratedFunctionStateRelation.decrement`): the stored word is the encoding of the incremented
count for every count (`RefCount.Encodes.incRefN`), since a count without room for the increment
becomes `RefCount.stuck` and the word enters the drop band. A 32-bit store at byte 0
of a block leaves every dereference of another block, and of that block at an offset of at least
4, unchanged (`dereferenceLocation_store_int32_zero`, `ConstructorRelation.store_int32_zero`).

A count write outside the local frame (`CountWrite`) leaves every local block as it was
(`CountWrite.agreesAt`), and a store outside the local frame keeps the local-allocation invariant
(`localAllocationInvariant_of_store`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.OwnershipIncrement
open CertiLean.EmitC.OwnershipIncrementExecution
open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
A 32-bit store at byte 0 of `storedBlock` leaves every dereference of another
block, and of `storedBlock` at a byte offset of at least 4, unchanged.
-/
theorem dereferenceLocation_store_int32_zero
    {memory stored : Memory.State}
    {storedBlock block : Block}
    {value : Value}
    (storedEquation :
      memory.store .int32 storedBlock 0 value = some stored)
    {offset : Offset}
    (separate : block ≠ storedBlock ∨ 4 ≤ offset.toNat)
    (type : Clight.CType)
    (bitfield : Bitfield) :
    Memory.dereferenceLocation type stored block offset bitfield =
      Memory.dereferenceLocation type memory block offset bitfield := by
  by_cases same : block = storedBlock
  · subst block
    have far : 4 ≤ offset.toNat := by
      rcases separate with different | far
      · exact absurd rfl different
      · exact far
    have loads :
        ∀ chunk,
          stored.load chunk storedBlock (Int.ofNat offset.toNat) =
            memory.load chunk storedBlock (Int.ofNat offset.toNat) := by
      intro chunk
      apply Memory.State.load_store_other_same_block storedEquation
      left
      have size : Memory.chunkSize .int32 = 4 := rfl
      rw [size]
      simp only [Int.ofNat_eq_natCast]
      omega
    cases bitfield with
    | full =>
        cases accessEquation : accessMode type with
        | byValue chunk =>
            simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq, accessEquation, loads]
        | byReference =>
            simp only [Memory.dereferenceLocation, accessEquation]
        | byCopy =>
            simp only [Memory.dereferenceLocation, accessEquation]
        | byNothing =>
            simp only [Memory.dereferenceLocation, accessEquation]
    | bits size signedness position width =>
        cases type with
        | int valueSize valueSignedness attributes =>
            simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq]
            rw [loads]
        | _ =>
            rfl
  · exact
      ((Memory.State.store_agreesAt_of_ne same storedEquation).dereferenceLocation
        type offset bitfield).symm

/--
A 32-bit store at byte 0 of any block preserves the constructor layout of a
block whose constructor has fewer than 256 object fields: the tag and the
object fields lie at byte 4 and above.
-/
theorem ConstructorRelation.store_int32_zero
    {ids : ProjectionHeaderClight.Identifiers}
    {blocks : SourceAddress → Block}
    {tag : Nat}
    {objectFields : List SourceValue}
    {memory stored : Memory.State}
    {block storedBlock : Block}
    {value : Value}
    (relation :
      ConstructorRelation ids blocks tag objectFields memory block)
    (fieldsBound : objectFields.length < 256)
    (storedEquation :
      memory.store .int32 storedBlock 0 value = some stored) :
    ConstructorRelation ids blocks tag objectFields stored block where
  validBlock := by
    rw [Memory.State.validBlock, Memory.State.nextBlock_store storedEquation]
    exact relation.validBlock
  tagFits := relation.tagFits
  tagRead := by
    have far : 4 ≤ (Layout.packedHeaderOffset).toNat := by decide
    unfold Memory.dereference
    rw [dereferenceLocation_store_int32_zero storedEquation (Or.inr far)]
    exact relation.tagRead
  objectFieldRead := by
    intro index sourceValue field
    rcases relation.objectFieldRead index sourceValue field with
      ⟨targetValue, represented, read⟩
    have indexFit : index < 256 := by
      have inside := (List.getElem?_eq_some_iff.mp field).1
      omega
    have offsetEq :=
      Int.ofNat.inj (constructorObjectFieldOffset_intOfNat index indexFit)
    have far : 4 ≤ (Layout.constructorObjectFieldOffset index).toNat := by
      omega
    refine ⟨targetValue, represented, ?_⟩
    unfold Memory.dereference at read ⊢
    rw [dereferenceLocation_store_int32_zero storedEquation (Or.inr far)]
    exact read

namespace EmbeddedConstructorBlockRelation

/--
A 32-bit store at byte 0 of another block preserves a constructor block whose
constructor has fewer than 256 object fields.
-/
theorem store_int32_zero_of_ne
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : CertiLean.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {memory stored : Memory.State}
    {block storedBlock : Block}
    {value : Value}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes memory block)
    (fieldsBound : objectFields.length < 256)
    (different : storedBlock ≠ block)
    (storedEquation :
      memory.store .int32 storedBlock 0 value = some stored) :
    EmbeddedConstructorBlockRelation ids embedding header objectFields
      usizeFields scalarBytes stored block where
  layout := relation.layout.store_int32_zero fieldsBound storedEquation
  objectFieldsAllocated := relation.objectFieldsAllocated
  headerRead :=
    relation.headerRead.ofAgreesAt
      (Memory.State.store_agreesAt_of_ne (Ne.symm different) storedEquation)

/--
A constructor block whose `m_rc` field holds `rc` represents the same object
with its count replaced by any `references` that `rc` encodes.
-/
theorem withReferences
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : CertiLean.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {memory : Memory.State}
    {block : Block}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes memory block)
    {references : CertiLean.Runtime.RefCount}
    {rc : Int32}
    (read : memory.load .int32 block 0 = some (.int rc.toUInt32))
    (encodes : references.Encodes rc) :
    EmbeddedConstructorBlockRelation ids embedding { header with references }
      objectFields usizeFields scalarBytes memory block where
  toEmbeddedConstructorRelation := relation.toEmbeddedConstructorRelation
  headerRead :=
    ⟨⟨rc, read, encodes⟩, relation.headerRead.headerWordRead, by
      obtain ⟨oldRc, oldRead, oldEncodes⟩ := relation.headerRead.rcRead
      have same : oldRc = rc := DecRef.CountAt.unique (offset := Offset.zero) oldRead read
      rw [same] at oldEncodes
      exact relation.headerRead.storage.withReferences oldEncodes encodes⟩

/--
Storing the encoding `rc` of a count `references` at byte 0 of a constructor
block whose constructor has fewer than 256 object fields gives a block that
represents the same object with count `references`.
-/
theorem storeCount
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : CertiLean.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {memory stored : Memory.State}
    {block : Block}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields
        usizeFields scalarBytes memory block)
    (fieldsBound : objectFields.length < 256)
    {references : CertiLean.Runtime.RefCount}
    {rc : Int32}
    (storedEquation :
      memory.store .int32 block 0 (.int rc.toUInt32) = some stored)
    (encodes : references.Encodes rc) :
    EmbeddedConstructorBlockRelation ids embedding { header with references }
      objectFields usizeFields scalarBytes stored block where
  layout := relation.layout.store_int32_zero fieldsBound storedEquation
  objectFieldsAllocated := relation.objectFieldsAllocated
  headerRead := {
    rcRead :=
      ⟨rc, DecRef.CountAt.of_store (offset := Offset.zero) storedEquation,
        encodes⟩
    headerWordRead :=
      (Memory.State.load_store_other_same_block storedEquation
          (by left; simp [Memory.chunkSize])).trans
        relation.headerRead.headerWordRead
    storage := relation.headerRead.storage.storeCount storedEquation
  }

end EmbeddedConstructorBlockRelation

/--
`DecrementMemory memory block later`: the count write of `lean_dec_ref(o)` on the object at
`block` when the object stays alive.  A drop leaves the count `rc` at byte 0 at `rc'`
(`RcModel.decRef rc = some rc'`) and `rc'` is stored there: `rc - 1` by
`lean_internal_sub_rc(o, 1)` for `rc > 1`, `rc + 1` by `lean_dec_ref_cold` for a thread-shared
count.
-/
def DecrementMemory (memory : Memory.State) (block : Block)
    (laterMemory : Memory.State) : Prop :=
  ∃ rc rc' : Int32,
    DecRef.CountAt memory block Offset.zero rc ∧ CertiLean.Runtime.RcModel.decRef rc = some rc' ∧
      memory.store .int32 block 0 (.int rc'.toUInt32) = some laterMemory

namespace EmbeddedConstructorHeapRelation

/--
The constructor heap relation survives the pair of a source increment of the
object at `address` by `n ≤ LEAN_RC_INC_MAX`, for every count, and its target
count write `RefCountRuntimeLayer.IncrementMemory` at the object's block.  The
write stores the encoding of the incremented count (`RefCount.Encodes.incRefN`;
a count without room becomes `RefCount.stuck`), or leaves memory unchanged
when `RcModel.incRefN` does not move the count, which then already encodes
the incremented count.  Every other object's block differs from the written
one, because the embedding is injective below `sourceNext`.
-/
theorem increment
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {heap : CertiLean.Runtime.Heap}
    {memory laterMemory : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {n : USize}
    (relation : EmbeddedConstructorHeapRelation ids embedding heap memory)
    (fieldsBound :
      ∀ address object objectFields usizeFields scalarBytes,
        heap address = some object →
        object.payload =
          .constructor objectFields usizeFields scalarBytes →
        objectFields.length < 256)
    (heapBelow :
      ∀ address object, heap address = some object → address < sourceNext)
    (lookup : heap address = some object)
    (small : n ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX)
    (effect :
      RefCountRuntimeLayer.IncrementMemory memory (embedding address) n
        laterMemory) :
    EmbeddedConstructorHeapRelation ids embedding
      (heap.insert address
        (object.withReferences (object.header.references.increment n.toNat)))
      laterMemory := by
  obtain ⟨rc, countAt, write⟩ := effect
  intro candidate candidateObject objectFields usizeFields scalarBytes
    candidateLookup payload
  by_cases same : candidate = address
  · subst candidate
    simp only [CertiLean.Runtime.Heap.insert, ↓reduceIte,
      Option.some.injEq] at candidateLookup
    subst candidateLookup
    have old :=
      relation address object objectFields usizeFields scalarBytes lookup
        payload
    obtain ⟨oldRc, read, encodes⟩ := old.headerRead.rcRead
    have rc_eq : rc = oldRc := DecRef.CountAt.unique countAt read
    subst rc_eq
    have incremented := encodes.incRefN small
    rcases write with stored | ⟨unchanged, memory_eq⟩
    · exact
        old.storeCount
          (fieldsBound address object objectFields usizeFields scalarBytes
            lookup payload)
          stored incremented
    · subst memory_eq
      rw [unchanged] at incremented
      exact old.withReferences read incremented
  · simp only [CertiLean.Runtime.Heap.insert, same, ↓reduceIte]
      at candidateLookup
    have old :=
      relation candidate candidateObject objectFields usizeFields scalarBytes
        candidateLookup payload
    rcases write with stored | ⟨_, memory_eq⟩
    · have different : embedding address ≠ embedding candidate := by
        intro equal
        exact same
          (embedding.injective_below
            (heapBelow candidate candidateObject candidateLookup)
            (heapBelow address object lookup) equal.symm)
      exact
        old.store_int32_zero_of_ne
          (fieldsBound candidate candidateObject objectFields usizeFields
            scalarBytes candidateLookup payload)
          different stored
    · subst memory_eq
      exact old

/--
The constructor heap relation survives the pair of a non-final source
decrement of the object at `address` to `references` and its target count
write `DecrementMemory` at the object's block.  The count `rc` there
encodes the source count, so the stored `rc'` encodes `references`
(`RefCount.Encodes.decrementNonfinal_of_decRef`).  Every other object's block
differs from the written one, because the embedding is injective below
`sourceNext`.
-/
theorem decrement
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {heap : CertiLean.Runtime.Heap}
    {memory laterMemory : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {references : CertiLean.Runtime.RefCount}
    (relation : EmbeddedConstructorHeapRelation ids embedding heap memory)
    (fieldsBound :
      ∀ address object objectFields usizeFields scalarBytes,
        heap address = some object →
        object.payload =
          .constructor objectFields usizeFields scalarBytes →
        objectFields.length < 256)
    (heapBelow :
      ∀ address object, heap address = some object → address < sourceNext)
    (lookup : heap address = some object)
    (decremented :
      object.header.references.decrementNonfinal = some references)
    (effect : DecrementMemory memory (embedding address) laterMemory) :
    EmbeddedConstructorHeapRelation ids embedding
      (heap.insert address (object.withReferences references))
      laterMemory := by
  obtain ⟨rc, rc', countAt, dropped, stored⟩ := effect
  intro candidate candidateObject objectFields usizeFields scalarBytes
    candidateLookup payload
  by_cases same : candidate = address
  · subst candidate
    simp only [CertiLean.Runtime.Heap.insert, ↓reduceIte,
      Option.some.injEq] at candidateLookup
    subst candidateLookup
    have old :=
      relation address object objectFields usizeFields scalarBytes lookup
        payload
    obtain ⟨oldRc, read, encodes⟩ := old.headerRead.rcRead
    have rc_eq : rc = oldRc := DecRef.CountAt.unique countAt read
    subst rc_eq
    obtain ⟨next, nextDecrement, nextEncodes⟩ :=
      encodes.decrementNonfinal_of_decRef dropped
    rw [decremented, Option.some.injEq] at nextDecrement
    subst nextDecrement
    exact
      old.storeCount
        (fieldsBound address object objectFields usizeFields scalarBytes
          lookup payload)
        stored nextEncodes
  · simp only [CertiLean.Runtime.Heap.insert, same, ↓reduceIte]
      at candidateLookup
    have old :=
      relation candidate candidateObject objectFields usizeFields scalarBytes
        candidateLookup payload
    have different : embedding address ≠ embedding candidate := by
      intro equal
      exact same
        (embedding.injective_below
          (heapBelow candidate candidateObject candidateLookup)
          (heapBelow address object lookup) equal.symm)
    exact
      old.store_int32_zero_of_ne
        (fieldsBound candidate candidateObject objectFields usizeFields
          scalarBytes candidateLookup payload)
        different stored

end EmbeddedConstructorHeapRelation

/-- Every object of a well-formed source heap has fewer than 256 object fields. -/
theorem objectFields_length_lt_of_wellFormed
    {source : CertiLean.Runtime.State}
    (wellFormed : source.WellFormed RuntimeLimits.lean64) :
    ∀ address object objectFields usizeFields scalarBytes,
      source.heap address = some object →
      object.payload =
        .constructor objectFields usizeFields scalarBytes →
      objectFields.length < 256 := by
  intro address object objectFields usizeFields scalarBytes lookup payload
  have valid := wellFormed.validObjects address object lookup
  unfold CertiLean.Runtime.HeapObject.Valid at valid
  rw [payload] at valid
  exact valid.2.2.2.1

/-- A store preserves the local-allocation invariant of every local frame. -/
theorem localAllocationInvariant_of_store
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory stored : Memory.State}
    {chunk : Clight.MemoryChunk}
    {storedBlock : Block}
    {storedOffset : Int}
    {value : Value}
    (invariant : Memory.LocalAllocationInvariant composites locals memory)
    (storedEquation :
      memory.store chunk storedBlock storedOffset value = some stored) :
    Memory.LocalAllocationInvariant composites locals stored where
  blockValid := by
    intro identifier block type lookup
    rw [Memory.State.validBlock, Memory.State.nextBlock_store storedEquation]
    exact invariant.blockValid lookup
  rangeFreeable := by
    intro identifier block type lookup
    rw [Memory.State.rangePermission_store storedEquation]
    exact invariant.rangeFreeable lookup
  scalarWritable := by
    intro identifier block type chunk lookup accessEquation
    rw [Memory.State.validAccess_store storedEquation]
    exact invariant.scalarWritable lookup accessEquation
  arrayElementWritable := by
    intro identifier block elementType length attributes chunk index
      lookup accessEquation inside indexFit
    rw [Memory.State.validAccess_store storedEquation]
    exact invariant.arrayElementWritable lookup accessEquation inside indexFit

/--
`CountWrite locals memory later` holds when `later` is `memory`, or `memory`
after a 32-bit store at byte 0 of a block outside the local frame `locals`.
These are the two memory effects of an increment rule of
`RefCountRuntimeLayer` on an object whose block is not a local.
-/
def CountWrite
    (locals : ClightSemantics.LocalEnvironmentData Block)
    (memory later : Memory.State) : Prop :=
  later = memory ∨
    ∃ block value,
      ¬ LocalBlock locals block ∧
        memory.store .int32 block 0 value = some later

/-- A count write outside the local frame leaves every local block as it was. -/
theorem CountWrite.agreesAt
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory later : Memory.State}
    (write : CountWrite locals memory later) :
    ∀ block, LocalBlock locals block → memory.AgreesAt later block := by
  intro block localBlock
  rcases write with rfl | ⟨storedBlock, value, notLocal, stored⟩
  · exact Memory.State.AgreesAt.refl _ _
  · exact
      Memory.State.store_agreesAt_of_ne
        (fun equal => notLocal (by subst equal; exact localBlock)) stored

/--
`CountsReady headroom world source memory`: for every object of the source
heap, of any kind (constructor, closure, array, scalar array, string, MPZ,
thunk, task, reference, external object), the `m_rc` field at byte 0 of its
block `allocation.embedding address` holds a 32-bit word that encodes the object's
count (`RefCount.Encodes`), the count has room for increments by `headroom` in
total (`RefCount.IncrementFits`), and the field is a writable 32-bit location.

For a constructor the constructor heap relation fixes the same word
(`ConstructorHeaderRelation.rcRead`), and `CountsReady.of_constructors` builds
the premise from that relation on a heap of constructors.  For the other kinds
the word is carried by this premise only.
-/
def CountsReady
    (headroom : Nat)
    (allocation : BlockAllocation)
    (source : Runtime.State)
    (memory : Memory.State) : Prop :=
  ∀ address object,
    source.heap address = some object →
      (∃ rc : Int32,
          DecRef.CountAt memory (allocation.embedding address) Offset.zero rc ∧
            object.header.references.Encodes rc) ∧
        object.header.references.IncrementFits headroom ∧
        memory.validAccess .int32 (allocation.embedding address) 0
            .writable = true

/-- Room for increments by `headroom` in total is room for every smaller total. -/
theorem CountsReady.mono
    {headroom smaller : Nat}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {memory : Memory.State}
    (counts : CountsReady headroom allocation source memory)
    (le : smaller ≤ headroom) :
    CountsReady smaller allocation source memory := fun address object lookup =>
  let ⟨count, fits, writable⟩ := counts address object lookup
  ⟨count, fits.mono le, writable⟩

/--
On a heap of constructors, the world-indexed state relation and, for every
object, room for increments by `headroom` and a writable `m_rc` field give
`CountsReady headroom`: the relation pins the count word of every constructor
block (`ConstructorHeaderRelation.rcRead`).
-/
theorem CountsReady.of_constructors
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {headroom : Nat}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (ready :
      ∀ address object,
        source.heap address = some object →
          (∃ objectFields usizeFields scalarBytes,
              object.payload =
                .constructor objectFields usizeFields scalarBytes) ∧
            object.header.references.IncrementFits headroom ∧
            memory.validAccess .int32 (allocation.embedding address) 0
                .writable = true) :
    CountsReady headroom allocation source memory := by
  intro address object lookup
  obtain ⟨⟨objectFields, usizeFields, scalarBytes, payload⟩, fits, writable⟩ :=
    ready address object lookup
  exact
    ⟨(relation.constructors address object objectFields usizeFields scalarBytes
        lookup payload).headerRead.rcRead, fits, writable⟩

/--
A count word survives a store to another block.
-/
theorem DecRef.CountAt.of_store_ne
    {memory stored : Memory.State}
    {block storedBlock : Block}
    {chunk : Clight.MemoryChunk}
    {offset : Offset}
    {storedOffset : Int}
    {value : Value}
    {rc : Int32}
    (count : DecRef.CountAt memory block offset rc)
    (different : block ≠ storedBlock)
    (storedEquation :
      memory.store chunk storedBlock storedOffset value = some stored) :
    DecRef.CountAt stored block offset rc := by
  unfold DecRef.CountAt at count ⊢
  rw [← (Memory.State.store_agreesAt_of_ne different storedEquation).load]
  exact count

/--
`IncrementTarget world v n memory later`: the target memory effect paired
with the source increment of `v` by `n`.  For a heap object it is
`RefCountRuntimeLayer.IncrementMemory` at the object's block; for every other
value memory is unchanged.
-/
def IncrementTarget
    (allocation : BlockAllocation)
    (sourceValue : CertiLean.Runtime.Value)
    (n : USize)
    (memory laterMemory : Memory.State) : Prop :=
  match sourceValue with
  | .heap address =>
      RefCountRuntimeLayer.IncrementMemory memory (allocation.embedding address) n
        laterMemory
  | _ => laterMemory = memory

/-- The count write of an increment allocates no block. -/
theorem RefCountRuntimeLayer.IncrementMemory.nextBlock_eq
    {memory laterMemory : Memory.State}
    {block : Block}
    {n : USize}
    (effect :
      RefCountRuntimeLayer.IncrementMemory memory block n laterMemory) :
    laterMemory.nextBlock = memory.nextBlock := by
  obtain ⟨_, _, stored | ⟨_, memory_eq⟩⟩ := effect
  · exact Memory.State.nextBlock_store stored
  · rw [memory_eq]

/-- The count write of an increment keeps every 32-bit writable location. -/
theorem RefCountRuntimeLayer.IncrementMemory.validAccess_eq
    {memory laterMemory : Memory.State}
    {block : Block}
    {n : USize}
    (effect :
      RefCountRuntimeLayer.IncrementMemory memory block n laterMemory)
    (trackedBlock : Block) :
    laterMemory.validAccess .int32 trackedBlock 0 .writable =
      memory.validAccess .int32 trackedBlock 0 .writable := by
  obtain ⟨_, _, stored | ⟨_, memory_eq⟩⟩ := effect
  · exact Memory.State.validAccess_store stored _ _ _ _
  · rw [memory_eq]

namespace AllocationStateRelation

/--
The world-indexed state relation survives the pair of a nonpersistent source
increment by `n ≤ LEAN_RC_INC_MAX` and its target effect `IncrementTarget`,
for every count.  A tagged value keeps source and memory unchanged.  A heap
object gets the incremented count, `RefCount.stuck` when it has no room, and
its block the word the layer stores, which encodes that count
(`EmbeddedConstructorHeapRelation.increment`).
-/
theorem increment
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    {sourceValue : CertiLean.Runtime.Value}
    {n : USize}
    {check : Bool}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (small : n ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX)
    (step :
      CertiLean.Runtime.Increment sourceValue n.toNat check false source
        later)
    (effect : IncrementTarget allocation sourceValue n memory laterMemory) :
    AllocationStateRelation ids reserved allocation later laterMemory := by
  cases step with
  | taggedChecked payload =>
      have memory_eq : laterMemory = memory := effect
      subst memory_eq
      exact relation
  | @heap object address _ _ _ lookup =>
      simp only [IncrementTarget] at effect
      exact {
        sourceNext_eq := relation.sourceNext_eq
        targetNext_eq := effect.nextBlock_eq.trans relation.targetNext_eq
        sourceWellFormed :=
          CertiLean.Runtime.Increment.preserves_wellFormed _ _ check _ _ _
            (.heap lookup) relation.sourceWellFormed
        avoidsReserved := relation.avoidsReserved
        constructors :=
          relation.constructors.increment
            (objectFields_length_lt_of_wellFormed relation.sourceWellFormed)
            (fun _ _ found => relation.heapAddressBelow found)
            lookup small effect
      }

/--
The world-indexed state relation survives the pair of a nonpersistent
non-final source decrement of a heap object and its target count write
`DecrementMemory` at the object's block
(`EmbeddedConstructorHeapRelation.decrement`).
-/
theorem decrement
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    {address : SourceAddress}
    {check : Bool}
    {knownObjects : Option Nat}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (step :
      CertiLean.Runtime.DecrementNonfinal (.heap address) check false
        knownObjects source later)
    (effect : DecrementMemory memory (allocation.embedding address) laterMemory) :
    AllocationStateRelation ids reserved allocation later laterMemory := by
  cases step with
  | heap lookup decremented =>
      obtain ⟨_, _, _, _, stored⟩ := id effect
      exact {
        sourceNext_eq := relation.sourceNext_eq
        targetNext_eq :=
          (Memory.State.nextBlock_store stored).trans relation.targetNext_eq
        sourceWellFormed :=
          CertiLean.Runtime.DecrementNonfinal.preserves_wellFormed _ check
            false knownObjects _ _ (.heap lookup decremented)
            relation.sourceWellFormed
        avoidsReserved := relation.avoidsReserved
        constructors :=
          relation.constructors.decrement
            (objectFields_length_lt_of_wellFormed relation.sourceWellFormed)
            (fun _ _ found => relation.heapAddressBelow found)
            lookup decremented effect
      }

end AllocationStateRelation

/--
`CountsReady` after the pair of a non-final source decrement of a heap object
and its target count write: the stored `rc'` encodes the decremented count
(`RefCount.Encodes.decrementNonfinal_of_decRef`), which keeps its room
(`RefCount.IncrementFits.decrementNonfinal`); every other object's block
differs from the written one (the embedding is injective below the source
frontier), and the store keeps every writable location.
-/
theorem CountsReady.decrement
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {headroom : Nat}
    {allocation : BlockAllocation}
    {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    {address : SourceAddress}
    {check : Bool}
    {knownObjects : Option Nat}
    (counts : CountsReady headroom allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (step :
      CertiLean.Runtime.DecrementNonfinal (.heap address) check false
        knownObjects source later)
    (effect : DecrementMemory memory (allocation.embedding address) laterMemory) :
    CountsReady headroom allocation later laterMemory := by
  cases step with
  | @heap object references _ _ _ _ lookup decremented =>
      obtain ⟨rc, rc', countAt, dropped, stored⟩ := effect
      intro candidate candidateObject candidateLookup
      rw [Memory.State.validAccess_store stored]
      by_cases same : candidate = address
      · subst candidate
        simp only [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert, ↓reduceIte,
          Option.some.injEq] at candidateLookup
        subst candidateLookup
        obtain ⟨⟨oldRc, read, encodes⟩, fits, writable⟩ := counts address object lookup
        have rc_eq : rc = oldRc := DecRef.CountAt.unique countAt read
        subst rc_eq
        obtain ⟨next, nextDecrement, nextEncodes⟩ :=
          encodes.decrementNonfinal_of_decRef dropped
        rw [decremented, Option.some.injEq] at nextDecrement
        subst nextDecrement
        exact
          ⟨⟨rc', DecRef.CountAt.of_store (offset := Offset.zero) stored, nextEncodes⟩,
            fits.decrementNonfinal decremented, writable⟩
      · simp only [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert, same, ↓reduceIte]
          at candidateLookup
        obtain ⟨⟨oldRc, read, encodes⟩, fits, writable⟩ :=
          counts candidate candidateObject candidateLookup
        have different : allocation.embedding candidate ≠ allocation.embedding address :=
          fun equal =>
            same
              (allocation.embedding.injective_below
                (relation.heapAddressBelow candidateLookup)
                (relation.heapAddressBelow lookup) equal)
        exact ⟨⟨oldRc, read.of_store_ne different stored, encodes⟩, fits, writable⟩

/--
`KeepsDecrement premise`: the entry premise `premise` (on a world, a source state and a target
memory) survives the pair of a non-final source decrement of a heap object and its target count
write `DecrementMemory`, from a state with the allocation state relation (the premises of
`CountsReady.decrement` other than `CountsReady` itself).
-/
def KeepsDecrement
    (premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {address : SourceAddress} {check : Bool}
    {knownObjects : Option Nat},
    AllocationStateRelation ids reserved allocation source memory →
    CertiLean.Runtime.DecrementNonfinal (.heap address) check false knownObjects source later →
    DecrementMemory memory (allocation.embedding address) laterMemory →
    premise allocation source memory → premise allocation later laterMemory

/--
`CountsReady` after replacing a heap object by one with the same count, paired with a store into
that object's block at byte 4 or above: the store leaves the count word at byte 0 of the block
(`Memory.State.load_store_other_same_block`), every other object's block differs from the written
one (the embedding is injective below the source frontier), and the store keeps every writable
location.
-/
theorem CountsReady.replaceObject_store
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {headroom : Nat}
    {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State}
    {memory stored : Memory.State}
    {address : SourceAddress}
    {object replacement : CertiLean.Runtime.HeapObject}
    {chunk : Clight.MemoryChunk}
    {offset : Int}
    {value : Value}
    (counts : CountsReady headroom allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (lookup : source.heap address = some object)
    (references : replacement.header.references = object.header.references)
    (above : 4 ≤ offset)
    (storedEquation :
      memory.store chunk (allocation.embedding address) offset value = some stored) :
    CountsReady headroom allocation (source.replaceObject address replacement) stored := by
  intro candidate candidateObject candidateLookup
  rw [Memory.State.validAccess_store storedEquation]
  by_cases same : candidate = address
  · subst candidate
    simp only [CertiLean.Runtime.State.replaceObject,
      CertiLean.Runtime.Heap.insert, ↓reduceIte,
      Option.some.injEq] at candidateLookup
    subst candidateLookup
    obtain ⟨⟨rc, read, encodes⟩, fits, writable⟩ := counts address object lookup
    have disjoint :
        Int.ofNat Offset.zero.toNat + Int.ofNat (Memory.chunkSize .int32) ≤ offset :=
      Int.le_trans (by decide) above
    refine ⟨⟨rc, ?_, by rw [references]; exact encodes⟩, by rw [references]; exact fits,
      writable⟩
    unfold DecRef.CountAt at read ⊢
    rw [Memory.State.load_store_other_same_block storedEquation (Or.inr disjoint)]
    exact read
  · simp only [CertiLean.Runtime.State.replaceObject,
      CertiLean.Runtime.Heap.insert, same, ↓reduceIte]
      at candidateLookup
    obtain ⟨⟨oldRc, read, encodes⟩, fits, writable⟩ :=
      counts candidate candidateObject candidateLookup
    have different : allocation.embedding candidate ≠ allocation.embedding address :=
      fun equal =>
        same
          (allocation.embedding.injective_below
            (relation.heapAddressBelow candidateLookup)
            (relation.heapAddressBelow lookup) equal)
    exact ⟨⟨oldRc, read.of_store_ne different storedEquation, encodes⟩, fits, writable⟩

/--
`KeepsReplaceStore premise`: the entry premise `premise` (on a world, a source state and a target
memory) survives replacing a heap object by a constructor object with the same count, paired with
a store into that object's block at byte 4 or above, from a state with the allocation state
relation (the premises of `CountsReady.replaceObject_store` other than `CountsReady` itself). The
scalar and `size_t` setters make such replacements (`HeapObject.withScalarBytes`,
`HeapObject.withUSizeField` of a constructor object).
-/
def KeepsReplaceStore
    (premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory stored : Memory.State} {address : SourceAddress}
    {object replacement : CertiLean.Runtime.HeapObject} {chunk : Clight.MemoryChunk}
    {offset : Int} {value : Value},
    AllocationStateRelation ids reserved allocation source memory →
    source.heap address = some object →
    replacement.header.references = object.header.references →
    (∃ objectFields usizeFields scalarBytes,
      replacement.payload = .constructor objectFields usizeFields scalarBytes) →
    4 ≤ offset →
    memory.store chunk (allocation.embedding address) offset value = some stored →
    premise allocation source memory →
      premise allocation (source.replaceObject address replacement) stored

/--
`CountsReady` after the pair of a source increment by `n ≤ LEAN_RC_INC_MAX`
with `n ≤ headroom` and its target effect: the incremented object's word
encodes the incremented count (`RefCount.Encodes.incRefN_of_incrementFits`),
which has room for `headroom - n` more; every other object keeps its word,
since its block differs from the written one (the embedding is injective below
the source frontier), and its room; and the count write keeps every writable
location.  Consecutive increments can therefore run one after another.
-/
theorem CountsReady.increment
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {headroom : Nat}
    {allocation : BlockAllocation}
    {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    {sourceValue : CertiLean.Runtime.Value}
    {n : USize}
    {check : Bool}
    (counts : CountsReady headroom allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (small : n ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX)
    (room : n.toNat ≤ headroom)
    (step :
      CertiLean.Runtime.Increment sourceValue n.toNat check false source
        later)
    (effect : IncrementTarget allocation sourceValue n memory laterMemory) :
    CountsReady (headroom - n.toNat) allocation later laterMemory := by
  cases step with
  | taggedChecked payload =>
      have memory_eq : laterMemory = memory := effect
      subst memory_eq
      intro address object lookup
      obtain ⟨constructor, fits, writable⟩ := counts address object lookup
      exact ⟨constructor, fits.mono (Nat.sub_le _ _), writable⟩
  | @heap object address _ _ _ lookup =>
      simp only [IncrementTarget] at effect
      intro candidate candidateObject candidateLookup
      rw [effect.validAccess_eq]
      obtain ⟨rc, countAt, write⟩ := effect
      by_cases same : candidate = address
      · subst candidate
        simp only [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert, ↓reduceIte,
          Option.some.injEq] at candidateLookup
        subst candidateLookup
        obtain ⟨⟨oldRc, read, encodes⟩, fits, writable⟩ := counts address object lookup
        have rc_eq : rc = oldRc := DecRef.CountAt.unique countAt read
        subst rc_eq
        have incremented := encodes.incRefN_of_incrementFits small (fits.mono room)
        refine ⟨?_, ?_, writable⟩
        · rcases write with stored | ⟨unchanged, memory_eq⟩
          · exact
              ⟨_, DecRef.CountAt.of_store (offset := Offset.zero) stored, incremented⟩
          · subst memory_eq
            rw [unchanged] at incremented
            exact ⟨rc, read, incremented⟩
        · show
            (object.header.references.increment n.toNat).IncrementFits
              (headroom - n.toNat)
          apply CertiLean.Runtime.RefCount.IncrementFits.increment
          rw [Nat.add_sub_cancel' room]
          exact fits
      · simp only [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert, same, ↓reduceIte]
          at candidateLookup
        obtain ⟨⟨oldRc, read, encodes⟩, fits, writable⟩ :=
          counts candidate candidateObject candidateLookup
        refine ⟨⟨oldRc, ?_, encodes⟩, fits.mono (Nat.sub_le _ _), writable⟩
        rcases write with stored | ⟨_, memory_eq⟩
        · exact
            read.of_store_ne
              (fun equal =>
                same
                  (allocation.embedding.injective_below
                    (relation.heapAddressBelow candidateLookup)
                    (relation.heapAddressBelow lookup) equal))
              stored
        · subst memory_eq
          exact read

namespace GeneratedFunctionStateRelation

/--
The generated-function state relation survives the pair of a nonpersistent
source increment by `n ≤ LEAN_RC_INC_MAX` and its target effect
`IncrementTarget`, for every count.  The target effect is a count write outside
the local frame (`CountWrite`): a heap object's block is never a local block.
-/
theorem increment
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    {sourceValue : CertiLean.Runtime.Value}
    {n : USize}
    {check : Bool}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation source
        memory)
    (small : n ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX)
    (step :
      CertiLean.Runtime.Increment sourceValue n.toNat check false source
        later)
    (effect : IncrementTarget allocation sourceValue n memory laterMemory) :
    GeneratedFunctionStateRelation ids composites locals allocation later
        laterMemory ∧
      CountWrite locals memory laterMemory := by
  have runtime := relation.runtime.increment small step effect
  cases step with
  | taggedChecked payload =>
      have memory_eq : laterMemory = memory := effect
      subst memory_eq
      exact ⟨⟨runtime, relation.callerLocals⟩, Or.inl rfl⟩
  | @heap object address _ _ _ lookup =>
      simp only [IncrementTarget] at effect
      obtain ⟨_, _, stored | ⟨_, memory_eq⟩⟩ := effect
      · exact
          ⟨⟨runtime,
              localAllocationInvariant_of_store relation.callerLocals stored⟩,
            Or.inr
              ⟨_, _, relation.runtime.heapBlock_not_reserved lookup, stored⟩⟩
      · subst memory_eq
        exact ⟨⟨runtime, relation.callerLocals⟩, Or.inl rfl⟩

/--
The generated-function state relation survives the pair of a nonpersistent
non-final source decrement of a heap object and its target count write
`DecrementMemory`, which is a count write outside the local frame
(`CountWrite`): a heap object's block is never a local block.
-/
theorem decrement
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    {address : SourceAddress}
    {check : Bool}
    {knownObjects : Option Nat}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation source
        memory)
    (step :
      CertiLean.Runtime.DecrementNonfinal (.heap address) check false
        knownObjects source later)
    (effect : DecrementMemory memory (allocation.embedding address) laterMemory) :
    GeneratedFunctionStateRelation ids composites locals allocation later
        laterMemory ∧
      CountWrite locals memory laterMemory := by
  have runtime := relation.runtime.decrement step effect
  cases step with
  | heap lookup _ =>
      obtain ⟨_, _, _, _, stored⟩ := effect
      exact
        ⟨⟨runtime,
            localAllocationInvariant_of_store relation.callerLocals stored⟩,
          Or.inr
            ⟨_, _, relation.runtime.heapBlock_not_reserved lookup, stored⟩⟩

end GeneratedFunctionStateRelation

/-- A count on an existing block survives every memory that preserves the block. -/
theorem DecRef.CountAt.of_preservesExistingBlocks {memory later : Memory.State} {block : Block}
    {offset : Offset} {rc : Int32}
    (count : DecRef.CountAt memory block offset rc)
    (valid : memory.validBlock block)
    (preservation : memory.PreservesExistingBlocks later) :
    DecRef.CountAt later block offset rc := by
  unfold DecRef.CountAt at count ⊢
  rw [← preservation.load valid]
  exact count

/--
`CountsReady` survives target-only activity that preserves every existing block, for a
world that extends the earlier one: every heap object lies below the earlier source
frontier, so its block is unchanged, still valid, and keeps its count word.
-/
theorem CountsReady.preserveTarget
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {headroom : Nat}
    {allocation laterAllocation : BlockAllocation}
    {source : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    (counts : CountsReady headroom allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (extension : allocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks laterMemory) :
    CountsReady headroom laterAllocation source laterMemory := by
  intro address object lookup
  obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := counts address object lookup
  have blockEq : laterAllocation.embedding address = allocation.embedding address :=
    extension.toBlock_eq (relation.heapAddressBelow lookup)
  have access :=
    (preservation.agrees _ (relation.heapBlockValid lookup)).validAccess .int32 0 .writable
  refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
  · rw [blockEq]
    exact count.of_preservesExistingBlocks (relation.heapBlockValid lookup) preservation
  · rw [blockEq, ← access]
    exact writable

/--
`KeepsPreserveTarget premise`: the entry premise `premise` (on a world, a source state and a
target memory) survives target-only activity that preserves every existing block, for a world that
extends the earlier one, from a state with the allocation state relation (the premises of
`CountsReady.preserveTarget` other than `CountsReady` itself).
-/
def KeepsPreserveTarget
    (premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State},
    AllocationStateRelation ids reserved allocation source memory →
    allocation.Extends laterAllocation →
    memory.PreservesExistingBlocks laterMemory →
    premise allocation source memory → premise laterAllocation source laterMemory

/--
`CountsReady` survives target activity that keeps the contents and permissions of the block of
every heap object (`agrees`), for a world that extends the earlier one: every heap object lies
below the earlier source frontier, so its block is unchanged and keeps its count word and its
writable `m_rc` field.
-/
theorem CountsReady.of_agreesAt
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {headroom : Nat}
    {allocation laterAllocation : BlockAllocation}
    {source : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    (counts : CountsReady headroom allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (extension : allocation.Extends laterAllocation)
    (agrees :
      ∀ address object, source.heap address = some object →
        memory.AgreesAt laterMemory (allocation.embedding address)) :
    CountsReady headroom laterAllocation source laterMemory := by
  intro address object lookup
  obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := counts address object lookup
  have blockEq : laterAllocation.embedding address = allocation.embedding address :=
    extension.toBlock_eq (relation.heapAddressBelow lookup)
  have agreement := agrees address object lookup
  refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
  · rw [blockEq]
    unfold DecRef.CountAt at count ⊢
    rw [← agreement.load]
    exact count
  · rw [blockEq, ← agreement.validAccess .int32 0 .writable]
    exact writable

/--
`CountsReady` after the allocation of one object, at every world `laterAllocation` that extends
the world: every earlier object keeps its count word, its room and its writable `m_rc` field (the
memory change preserves every existing block), and the new object, at the source address
`allocation.sourceNext`, has at its block `laterAllocation.embedding allocation.sourceNext` the
count word, room and writable field the premises give.
-/
theorem CountsReady.allocateAt {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {headroom : Nat} {allocation laterAllocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {object : CertiLean.Runtime.HeapObject}
    (counts : CountsReady headroom allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (extension : allocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks laterMemory)
    (freshCount :
      ∃ rc : Int32,
        DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext) Offset.zero
          rc ∧ object.header.references.Encodes rc)
    (freshFits : object.header.references.IncrementFits headroom)
    (freshWritable :
      laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
        .writable = true) :
    CountsReady headroom laterAllocation (source.allocate object).1 laterMemory := by
  intro address candidate lookup
  by_cases fresh : address = source.next
  · subst fresh
    rw [CertiLean.Runtime.State.allocate_lookup] at lookup
    obtain rfl := Option.some.inj lookup
    rw [relation.sourceNext_eq]
    exact ⟨freshCount, freshFits, freshWritable⟩
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ fresh] at lookup
    exact counts.preserveTarget relation extension preservation address candidate lookup

/--
`CountsReady.allocateAt` at the world `allocation.extend`, which maps the new address to the fresh
block `memory.nextBlock`.
-/
theorem CountsReady.allocate {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {headroom : Nat} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory finalMemory : Memory.State}
    {object : CertiLean.Runtime.HeapObject}
    (counts : CountsReady headroom allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (preservation : memory.PreservesExistingBlocks finalMemory)
    (freshCount :
      ∃ rc : Int32,
        DecRef.CountAt finalMemory memory.nextBlock Offset.zero rc ∧
          object.header.references.Encodes rc)
    (freshFits : object.header.references.IncrementFits headroom)
    (freshWritable : finalMemory.validAccess .int32 memory.nextBlock 0 .writable = true) :
    CountsReady headroom allocation.extend (source.allocate object).1 finalMemory := by
  have block_eq : allocation.extend.embedding allocation.sourceNext = memory.nextBlock := by
    rw [BlockAllocation.extend_new, relation.targetNext_eq]
  exact counts.allocateAt relation allocation.extend_extends preservation (block_eq ▸ freshCount)
    freshFits (block_eq ▸ freshWritable)

end CertiLean.CompCert.V318.Concrete.Runtime
