/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ScalarProjLet
public import CertiLean.Simulation.Concrete.Heap.Header.Heap

/-!
# The scalar areas of the heap along count steps

`ScalarHeapReady allocation state memory` relates the `size_t` and scalar area of every
constructor object of the source heap to the block its address maps to. That area lies at byte 8
and above, and a count step writes only the count word at byte 0 of an object's block, or frees
the block of an erased object. So the relation is an entry premise kept by every count step:

* `ConstructorScalarRelation.store_int32_zero`: a 32-bit store at byte 0 of any block keeps the
  area of every block;
* `EmbeddedConstructorScalarHeapRelation.insert_withReferences`, `.store_int32_zero`,
  `.increment`, `.decrement`, `.erase`, `.release`: the relation after a count change of an
  object, a count write, the pair of a source increment or a non-final source decrement and its
  count write, and the erasure of an object alone or paired with a free of a range of its block;
* `ScalarHeapReady.keepsIncrementZero`, `.keepsDecrement`, `.keepsRelease`, `.keepsErase`,
  `.keepsFree`: the laws `KeepsIncrementZero`, `KeepsDecrement`, `KeepsRelease`, `KeepsErase` and
  `KeepsFree`.

With `ScalarHeapReady.keepsJump`, `.keepsLetAssign` and `.keepsPreserveTarget` these are the laws
that the counted steps of a reset block ask of an entry premise beside the count premise. Every
result holds for every program, every world and every heap object.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- A 32-bit store at byte 0 of any block keeps the `size_t` and scalar area of every block: the
area lies at byte 8 and above (`Memory.State.load_store_other_same_block`), and a store into
another block keeps every load of this one. -/
theorem ConstructorScalarRelation.store_int32_zero
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {memory stored : Memory.State}
    {block storedBlock : Block}
    {value : Value}
    (relation :
      ConstructorScalarRelation objectFields usizeFields scalarBytes memory block)
    (storedEquation : memory.store .int32 storedBlock 0 value = some stored) :
    ConstructorScalarRelation objectFields usizeFields scalarBytes stored block := by
  by_cases same : block = storedBlock
  · subst same
    have loads :
        ∀ (chunk : Clight.MemoryChunk) (offset : Nat), 8 ≤ offset →
          stored.load chunk block (Int.ofNat offset) =
            memory.load chunk block (Int.ofNat offset) := by
      intro chunk offset far
      apply Memory.State.load_store_other_same_block storedEquation
      left
      have size : Memory.chunkSize .int32 = 4 := rfl
      rw [size]
      simp only [Int.ofNat_eq_natCast]
      omega
    exact
      { usizeRead := fun index word field => by
          rw [loads .int64 (8 + 8 * (objectFields.length + index)) (by omega)]
          exact relation.usizeRead index word field
        scalarRead := fun index byte field => by
          rw [loads .int8Unsigned
            (8 + 8 * (objectFields.length + usizeFields.length) + index) (by omega)]
          exact relation.scalarRead index byte field }
  · exact relation.ofAgreesAt (Memory.State.store_agreesAt_of_ne same storedEquation)

namespace EmbeddedConstructorScalarHeapRelation

variable {sourceNext : SourceAddress} {targetNext : Block}
  {embedding : BlockEmbedding sourceNext targetNext}
  {heap : CertiLean.Runtime.Heap} {memory laterMemory : Memory.State}
  {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}

/-- Changing the count of a heap object keeps the scalar heap relation: the payload is
unchanged. -/
theorem insert_withReferences {references : CertiLean.Runtime.RefCount}
    (relation : EmbeddedConstructorScalarHeapRelation embedding heap memory)
    (lookup : heap address = some object) :
    EmbeddedConstructorScalarHeapRelation embedding
      (heap.insert address (object.withReferences references)) memory := by
  intro candidate candidateObject objectFields usizeFields scalarBytes candidateLookup payload
  by_cases same : candidate = address
  · subst candidate
    simp only [CertiLean.Runtime.Heap.insert, ↓reduceIte, Option.some.injEq] at candidateLookup
    subst candidateLookup
    exact relation address object objectFields usizeFields scalarBytes lookup payload
  · simp only [CertiLean.Runtime.Heap.insert, same, ↓reduceIte] at candidateLookup
    exact relation candidate candidateObject objectFields usizeFields scalarBytes candidateLookup
      payload

/-- A 32-bit store at byte 0 of any block keeps the scalar heap relation. -/
theorem store_int32_zero {storedBlock : Block} {value : Value}
    (relation : EmbeddedConstructorScalarHeapRelation embedding heap memory)
    (storedEquation : memory.store .int32 storedBlock 0 value = some laterMemory) :
    EmbeddedConstructorScalarHeapRelation embedding heap laterMemory :=
  fun candidate candidateObject objectFields usizeFields scalarBytes candidateLookup payload =>
    (relation candidate candidateObject objectFields usizeFields scalarBytes candidateLookup
      payload).store_int32_zero storedEquation

/-- The scalar heap relation survives the pair of a source count change of the heap object at
`address` and the count write `RefCountRuntimeLayer.IncrementMemory` of an increment at the
object's block, which stores at byte 0 or leaves memory unchanged. -/
theorem increment {n : USize} {references : CertiLean.Runtime.RefCount}
    (relation : EmbeddedConstructorScalarHeapRelation embedding heap memory)
    (lookup : heap address = some object)
    (effect : RefCountRuntimeLayer.IncrementMemory memory (embedding address) n laterMemory) :
    EmbeddedConstructorScalarHeapRelation embedding
      (heap.insert address (object.withReferences references)) laterMemory := by
  obtain ⟨_, _, write⟩ := effect
  rcases write with stored | ⟨_, memory_eq⟩
  · exact (relation.insert_withReferences lookup).store_int32_zero stored
  · subst memory_eq
    exact relation.insert_withReferences lookup

/-- The scalar heap relation survives the pair of a source count change of the heap object at
`address` and the count write `DecrementMemory` of a non-final decrement at the object's block,
a store at byte 0. -/
theorem decrement {references : CertiLean.Runtime.RefCount}
    (relation : EmbeddedConstructorScalarHeapRelation embedding heap memory)
    (lookup : heap address = some object)
    (effect : DecrementMemory memory (embedding address) laterMemory) :
    EmbeddedConstructorScalarHeapRelation embedding
      (heap.insert address (object.withReferences references)) laterMemory := by
  obtain ⟨_, _, _, _, stored⟩ := effect
  exact (relation.insert_withReferences lookup).store_int32_zero stored

/-- The source erasure of a heap object keeps the scalar heap relation in the same memory. -/
theorem erase (relation : EmbeddedConstructorScalarHeapRelation embedding heap memory)
    (address : SourceAddress) :
    EmbeddedConstructorScalarHeapRelation embedding (heap.erase address) memory := by
  intro candidate candidateObject objectFields usizeFields scalarBytes candidateLookup payload
  by_cases same : candidate = address
  · subst same
    simp [CertiLean.Runtime.Heap.erase] at candidateLookup
  · exact relation candidate candidateObject objectFields usizeFields scalarBytes
      (by simpa [CertiLean.Runtime.Heap.erase, same] using candidateLookup) payload

/-- The scalar heap relation survives the pair of the source erasure of the heap object at
`address` and the free of any range of its block: every remaining object's block differs from
the freed one, since the embedding is injective below the source frontier. -/
theorem release {freed : Memory.State} {low high : Int}
    (relation : EmbeddedConstructorScalarHeapRelation embedding heap memory)
    (heapBelow : ∀ address object, heap address = some object → address < sourceNext)
    (lookup : heap address = some object)
    (freedEquation : memory.free (embedding address) low high = some freed) :
    EmbeddedConstructorScalarHeapRelation embedding (heap.erase address) freed := by
  intro candidate candidateObject objectFields usizeFields scalarBytes candidateLookup payload
  have same : candidate ≠ address := by
    intro equal
    subst equal
    simp [CertiLean.Runtime.Heap.erase] at candidateLookup
  have sourceLookup : heap candidate = some candidateObject := by
    simpa [CertiLean.Runtime.Heap.erase, same] using candidateLookup
  have different : embedding candidate ≠ embedding address := fun equal =>
    same (embedding.injective_below (heapBelow candidate candidateObject sourceLookup)
      (heapBelow address object lookup) equal)
  exact (relation candidate candidateObject objectFields usizeFields scalarBytes sourceLookup
    payload).ofAgreesAt (Memory.State.free_agreesAt_of_ne different freedEquation)

end EmbeddedConstructorScalarHeapRelation

namespace ScalarHeapReady

/-- `ScalarHeapReady` is kept by the pair of a source increment by `n ≤ LEAN_RC_INC_MAX` and its
target effect `IncrementTarget`. -/
theorem keepsIncrementZero : KeepsIncrementZero ScalarHeapReady := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ step effect ready
  unfold ScalarHeapReady at ready ⊢
  cases step with
  | taggedChecked payload =>
      have memory_eq : _ = _ := effect
      subst memory_eq
      exact ready
  | @heap object address _ _ _ lookup =>
      simp only [IncrementTarget] at effect
      exact EmbeddedConstructorScalarHeapRelation.increment ready lookup effect

/-- `ScalarHeapReady` is kept by the pair of a non-final source decrement of a heap object and
its target count write `DecrementMemory`. -/
theorem keepsDecrement : KeepsDecrement ScalarHeapReady := by
  intro _ _ _ _ _ _ _ _ _ _ _ step effect ready
  unfold ScalarHeapReady at ready ⊢
  cases step with
  | heap lookup _ =>
      exact EmbeddedConstructorScalarHeapRelation.decrement ready lookup effect

/-- `ScalarHeapReady` is kept by the pair of the source erasure of a heap object and the free of
a range of its block. -/
theorem keepsRelease : KeepsRelease ScalarHeapReady := by
  intro _ _ _ _ _ _ _ _ _ _ relation lookup freedEquation ready
  unfold ScalarHeapReady at ready ⊢
  exact EmbeddedConstructorScalarHeapRelation.release ready
    (fun _ _ found => relation.heapAddressBelow found) lookup freedEquation

/-- `ScalarHeapReady` is kept by the source erasure of a heap object with no target write. -/
theorem keepsErase : KeepsErase ScalarHeapReady := by
  intro _ _ _ _ _ address _ _ _ ready
  unfold ScalarHeapReady at ready ⊢
  exact ready.erase address

/-- `ScalarHeapReady` is kept by the free of a range of a block that holds no live object: every
object's block differs from the freed one. -/
theorem keepsFree : KeepsFree ScalarHeapReady := by
  intro _ _ _ _ _ _ _ _ _ _ avoids freedEquation ready
  unfold ScalarHeapReady at ready ⊢
  intro candidate candidateObject objectFields usizeFields scalarBytes candidateLookup payload
  exact (ready candidate candidateObject objectFields usizeFields scalarBytes candidateLookup
    payload).ofAgreesAt (Memory.State.free_agreesAt_of_ne (avoids candidateLookup) freedEquation)

end ScalarHeapReady

end CertiLean.CompCert.V318.Concrete.Runtime
