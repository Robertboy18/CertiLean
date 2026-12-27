/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.Release
public import CertiLean.Simulation.Concrete.Heap.Tracked
public import CertiLean.Simulation.Concrete.Layers.ClosureApplication
public import CertiLean.Simulation.Concrete.Layers.CountedIncrement
public import CertiLean.Source.ClosureApplication.Shared

/-!
# Closure blocks under count writes, frees, and the increments and release of a shared application

The closure heap relation `EmbeddedClosureHeapRelation` (every source closure object is related
to its block, `Runtime/Concrete/ClosureBlock.lean`) next to the count steps of the counted
simulation, and the count effects of the two saturating cases of `lean_apply_n`. Every result
holds for every program, every world and every closure, of every arity.

* `ClosureBlockRelation.withReferences`, `ClosureBlockRelation.storeCount`: a closure block with
  another count encoded at byte 0, already there or stored there;
* `EmbeddedClosureHeapRelation.increment`, `.decrement`, `.release`: the closure heap relation
  after a source increment, a non-final source decrement or an erasure of a heap object of any
  kind, paired with its count write or the free of a range of its block;
* `EmbeddedClosureHeapRelation.keepsIncrementZero`, `.keepsDecrement`, `.keepsRelease`,
  `.keepsErase`, `.keepsFree`, `.keepsPreserveTarget`, `.keepsReplaceStore`: the closure heap
  relation is an entry premise kept by each of these pairs, by the erasure of a heap object alone,
  by the free of a block of no live object, by target-only activity that preserves every existing
  block and by the replacement of a heap object by a constructor object paired with a store into
  its block (`KeepsIncrementZero`, `KeepsDecrement`, `KeepsRelease`, `KeepsErase`, `KeepsFree`,
  `KeepsPreserveTarget`, `KeepsReplaceStore`);
* `ApplyOneExclusiveRelease.release`: the free of the closure block in the exclusive case,
  against the source erasure of the closure object;
* `exists_fixedIncrements`: the `lean_inc` of each fixed argument in the shared case
  (`FixedIncrements`), against the source increments `Increments` of the fixed arguments.
* `exists_nonfinalRelease`: the `lean_dec_ref` of a heap object of any kind whose count is not
  final, against the source release `ReferenceDecrement`; the shared case of `lean_apply_n`
  makes it on the closure before the call.

Compiler IR → C refinement.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

namespace ClosureBlockRelation

variable {sourceNext : SourceAddress} {targetNext : Block}
  {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
  {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
  {fixedArgs : List SourceValue} {memory : Memory.State} {block : Block}

/-- A related closure block whose word at byte 0 is `rc` represents the same closure with every
count `references` that `rc` encodes. -/
theorem withReferences
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    {references : CertiLean.Runtime.RefCount} {rc : Int32}
    (read : memory.load .int32 block 0 = some (.int rc.toUInt32))
    (encodes : references.Encodes rc) :
    ClosureBlockRelation embedding code { header with references } function arity fixedArgs
      memory block where
  validBlock := relation.validBlock
  rcRead := ⟨rc, read, encodes⟩
  headerWordRead := relation.headerWordRead
  heapHeaderRead := relation.heapHeaderRead
  functionRead := relation.functionRead
  arityRead := relation.arityRead
  fixedCountRead := relation.fixedCountRead
  fixedArgumentRead := relation.fixedArgumentRead
  storage := by
    obtain ⟨held, heldRead, heldEncodes⟩ := relation.rcRead
    have same : held = rc := Int32.toBitVec_inj.mp
      (congrArg UInt32.toBitVec (Value.int.inj (Option.some.inj (heldRead.symm.trans read))))
    exact relation.storage.withReferences heldEncodes (same ▸ encodes)

/-- Storing the encoding `rc` of a count `references` at byte 0 of a related closure block gives
a block that represents the same closure with count `references`: every other field lies at byte
4 or above, or at byte `-8`, the store keeps every permission, and it needs a heap block. -/
theorem storeCount
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    {references : CertiLean.Runtime.RefCount} {rc : Int32} {stored : Memory.State}
    (storedEquation : memory.store .int32 block 0 (.int rc.toUInt32) = some stored)
    (encodes : references.Encodes rc) :
    ClosureBlockRelation embedding code { header with references } function arity fixedArgs
      stored block where
  validBlock := by
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store storedEquation]
    exact relation.validBlock
  rcRead := ⟨rc, DecRef.CountAt.of_store (offset := Offset.zero) storedEquation, encodes⟩
  headerWordRead := relation.headerWordRead.imp fun _ read =>
    (Memory.State.load_store_other_same_block storedEquation
      (by left; simp [Memory.chunkSize])).trans read
  heapHeaderRead := fun _ =>
    (Memory.State.load_store_other_same_block storedEquation
      (by left; simp [Memory.chunkSize])).trans
      (relation.heapHeaderRead (Memory.State.validAccess_of_store storedEquation))
  functionRead :=
    (Memory.State.load_store_other_same_block storedEquation
      (by left; simp [Memory.chunkSize])).trans relation.functionRead
  arityRead :=
    (Memory.State.load_store_other_same_block storedEquation
      (by left; simp [Memory.chunkSize])).trans relation.arityRead
  fixedCountRead :=
    (Memory.State.load_store_other_same_block storedEquation
      (by left; simp [Memory.chunkSize])).trans relation.fixedCountRead
  fixedArgumentRead := by
    intro index sourceValue field
    obtain ⟨targetValue, represented, read⟩ := relation.fixedArgumentRead index sourceValue field
    refine ⟨targetValue, represented, ?_⟩
    rw [Memory.State.load_store_other_same_block storedEquation
      (by left; simp only [Memory.chunkSize, closureArgumentOffset, Int.ofNat_eq_natCast]; omega)]
    exact read
  storage := relation.storage.storeCount storedEquation

/-- The count word of the block of a counted closure is a writable 32-bit location: bytes 0 to 3 lie
in the freeable range of the block, and a freeable byte is writable. -/
theorem countWritable
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    (counted : header.references ≠ .uncounted) :
    memory.validAccess .int32 block 0 .writable = true := by
  have bytes : (24 : Int) ≤ closureAllocationBytes fixedArgs.length := by
    simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]
    omega
  have freeable :=
    (memory.rangePermission_eq_true_iff .current block (-8) _ .freeable (by omega)).mp
      (relation.freeable counted)
  simp only [Memory.State.validAccess, Bool.and_eq_true]
  refine ⟨(memory.rangePermission_eq_true_iff .current block 0 _ .writable
    (by simp [Memory.chunkSize])).mpr ?_, by simp [Memory.aligned, Memory.chunkAlignment]⟩
  intro current lower upper
  simp [Memory.chunkSize] at upper
  have held := freeable current (by omega) (by omega)
  unfold Memory.State.hasPermission at held ⊢
  cases permissionEquation : memory.permissionAt .current block current with
  | none => simp [permissionEquation] at held
  | some permission =>
      rw [permissionEquation] at held
      cases permission <;> simp_all [Memory.Permission.implies, Memory.Permission.rank]

end ClosureBlockRelation

namespace EmbeddedClosureHeapRelation

variable {sourceNext : SourceAddress} {targetNext : Block}
  {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
  {heap : CertiLean.Runtime.Heap} {memory laterMemory : Memory.State}
  {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}

/-- Distinct heap objects below the source frontier have distinct blocks. -/
private theorem block_ne
    (heapBelow : ∀ address object, heap address = some object → address < sourceNext)
    (lookup : heap address = some object)
    {candidate : SourceAddress} {candidateObject : CertiLean.Runtime.HeapObject}
    (candidateLookup : heap candidate = some candidateObject) (same : candidate ≠ address) :
    embedding candidate ≠ embedding address := fun equal =>
  same (embedding.injective_below (heapBelow candidate candidateObject candidateLookup)
    (heapBelow address object lookup) equal)

/--
The closure heap relation survives the pair of a source increment by `n ≤ LEAN_RC_INC_MAX` of the
heap object at `address`, of any kind, and its target count write
`RefCountRuntimeLayer.IncrementMemory` at the object's block: the write stores the encoding of the
incremented count (`RefCount.Encodes.incRefN`) or leaves memory unchanged when the count does not
move, and every other object's block differs from the written one.
-/
theorem increment {n : USize}
    (relation : EmbeddedClosureHeapRelation embedding code heap memory)
    (heapBelow : ∀ address object, heap address = some object → address < sourceNext)
    (lookup : heap address = some object)
    (small : n ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX)
    (effect : RefCountRuntimeLayer.IncrementMemory memory (embedding address) n laterMemory) :
    EmbeddedClosureHeapRelation embedding code
      (heap.insert address (object.withReferences (object.header.references.increment n.toNat)))
      laterMemory := by
  obtain ⟨rc, countAt, write⟩ := effect
  intro candidate candidateObject function arity fixedArgs candidateLookup payload
  by_cases same : candidate = address
  · subst candidate
    simp only [CertiLean.Runtime.Heap.insert, ↓reduceIte, Option.some.injEq] at candidateLookup
    subst candidateLookup
    have old := relation address object function arity fixedArgs lookup payload
    obtain ⟨oldRc, read, encodes⟩ := old.rcRead
    have rc_eq : rc = oldRc := DecRef.CountAt.unique countAt read
    subst rc_eq
    have incremented := encodes.incRefN small
    rcases write with stored | ⟨unchanged, memory_eq⟩
    · exact old.storeCount stored incremented
    · subst memory_eq
      rw [unchanged] at incremented
      exact old.withReferences read incremented
  · simp only [CertiLean.Runtime.Heap.insert, same, ↓reduceIte] at candidateLookup
    have old := relation candidate candidateObject function arity fixedArgs candidateLookup payload
    rcases write with stored | ⟨_, memory_eq⟩
    · exact old.ofAgreesAt (Memory.State.nextBlock_store stored)
        (Memory.State.store_agreesAt_of_ne (block_ne heapBelow lookup candidateLookup same)
          stored)
    · subst memory_eq
      exact old

/--
The closure heap relation survives the pair of a non-final source decrement of the heap object at
`address`, of any kind, to `references` and its target count write `DecrementMemory` at the
object's block: the stored word encodes `references`
(`RefCount.Encodes.decrementNonfinal_of_decRef`), and every other object's block differs from the
written one.
-/
theorem decrement {references : CertiLean.Runtime.RefCount}
    (relation : EmbeddedClosureHeapRelation embedding code heap memory)
    (heapBelow : ∀ address object, heap address = some object → address < sourceNext)
    (lookup : heap address = some object)
    (decremented : object.header.references.decrementNonfinal = some references)
    (effect : DecrementMemory memory (embedding address) laterMemory) :
    EmbeddedClosureHeapRelation embedding code
      (heap.insert address (object.withReferences references)) laterMemory := by
  obtain ⟨rc, rc', countAt, dropped, stored⟩ := effect
  intro candidate candidateObject function arity fixedArgs candidateLookup payload
  by_cases same : candidate = address
  · subst candidate
    simp only [CertiLean.Runtime.Heap.insert, ↓reduceIte, Option.some.injEq] at candidateLookup
    subst candidateLookup
    have old := relation address object function arity fixedArgs lookup payload
    obtain ⟨oldRc, read, encodes⟩ := old.rcRead
    have rc_eq : rc = oldRc := DecRef.CountAt.unique countAt read
    subst rc_eq
    obtain ⟨next, nextDecrement, nextEncodes⟩ := encodes.decrementNonfinal_of_decRef dropped
    rw [decremented, Option.some.injEq] at nextDecrement
    subst nextDecrement
    exact old.storeCount stored nextEncodes
  · simp only [CertiLean.Runtime.Heap.insert, same, ↓reduceIte] at candidateLookup
    exact (relation candidate candidateObject function arity fixedArgs candidateLookup
      payload).ofAgreesAt (Memory.State.nextBlock_store stored)
        (Memory.State.store_agreesAt_of_ne (block_ne heapBelow lookup candidateLookup same)
          stored)

/--
The closure heap relation survives the pair of the source erasure of the heap object at
`address`, of any kind, and the free of any range of its block: every remaining object's block
differs from the freed one.
-/
theorem release {freed : Memory.State} {low high : Int}
    (relation : EmbeddedClosureHeapRelation embedding code heap memory)
    (heapBelow : ∀ address object, heap address = some object → address < sourceNext)
    (lookup : heap address = some object)
    (freedEquation : memory.free (embedding address) low high = some freed) :
    EmbeddedClosureHeapRelation embedding code (heap.erase address) freed := by
  intro candidate candidateObject function arity fixedArgs candidateLookup payload
  have same : candidate ≠ address := by
    intro equal
    subst equal
    simp [CertiLean.Runtime.Heap.erase] at candidateLookup
  have sourceLookup : heap candidate = some candidateObject := by
    simpa [CertiLean.Runtime.Heap.erase, same] using candidateLookup
  exact (relation candidate candidateObject function arity fixedArgs sourceLookup
    payload).ofAgreesAt (Memory.State.nextBlock_free freedEquation)
      (Memory.State.free_agreesAt_of_ne (block_ne heapBelow lookup sourceLookup same)
        freedEquation)

/-- `CountsReady 0` of a source state whose heap holds closures only, from the closure heap
relation, for every such state: every closure block holds the encoding of its count at byte 0
(`ClosureBlockRelation.rcRead`), an encoded count has room for no increment
(`RefCount.Encodes.incrementFits_zero`), and the count word of a counted closure is writable
(`ClosureBlockRelation.countWritable`). -/
theorem countsReady {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    (relation : EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (closuresOnly :
      ∀ address object, source.heap address = some object →
        ∃ function arity fixedArgs, object.payload = .closure function arity fixedArgs) :
    CountsReady 0 allocation source memory := by
  intro address object lookup
  obtain ⟨function, arity, fixedArgs, payload⟩ := closuresOnly address object lookup
  have block := relation address object function arity fixedArgs lookup payload
  obtain ⟨rc, read, encodes⟩ := block.rcRead
  exact ⟨⟨rc, read, encodes⟩, encodes.incrementFits_zero, block.countWritable⟩

/-- The closure heap relation is an entry premise kept by the pair of a source increment by
`n ≤ LEAN_RC_INC_MAX` and its target effect `IncrementTarget`, for every code map. -/
theorem keepsIncrementZero (code : Name → Value) :
    KeepsIncrementZero fun allocation source memory =>
      EmbeddedClosureHeapRelation allocation.embedding code source.heap memory := by
  intro _ _ _ _ _ _ _ _ _ _ relation small step effect closures
  cases step with
  | taggedChecked payload =>
      have memory_eq : _ = _ := effect
      subst memory_eq
      exact closures
  | @heap object address _ _ _ lookup =>
      simp only [IncrementTarget] at effect
      exact EmbeddedClosureHeapRelation.increment closures
        (fun _ _ found => relation.heapAddressBelow found) lookup small effect

/-- The closure heap relation is an entry premise kept by the pair of a non-final source decrement
of a heap object and its target count write `DecrementMemory`, for every code map. -/
theorem keepsDecrement (code : Name → Value) :
    KeepsDecrement fun allocation source memory =>
      EmbeddedClosureHeapRelation allocation.embedding code source.heap memory := by
  intro _ _ _ _ _ _ _ _ _ _ relation step effect closures
  cases step with
  | heap lookup decremented =>
      exact EmbeddedClosureHeapRelation.decrement closures
        (fun _ _ found => relation.heapAddressBelow found) lookup decremented effect

/-- The closure heap relation is an entry premise kept by the pair of the source erasure of a heap
object and the free of a range of its block, for every code map. -/
theorem keepsRelease (code : Name → Value) :
    KeepsRelease fun allocation source memory =>
      EmbeddedClosureHeapRelation allocation.embedding code source.heap memory := by
  intro _ _ _ _ _ _ _ _ _ _ relation lookup freedEquation closures
  exact EmbeddedClosureHeapRelation.release closures
    (fun _ _ found => relation.heapAddressBelow found) lookup freedEquation

/-- The closure heap relation is an entry premise kept by the source erasure of a heap object with
no target write, for every code map: every closure of the erased heap is one of the source heap,
related in the same memory. -/
theorem keepsErase (code : Name → Value) :
    KeepsErase fun allocation source memory =>
      EmbeddedClosureHeapRelation allocation.embedding code source.heap memory := by
  intro _ _ _ _ _ address _ _ _ closures candidate candidateObject function arity fixedArgs
    candidateLookup payload
  by_cases same : candidate = address
  · subst same
    simp [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase] at candidateLookup
  · exact closures candidate candidateObject function arity fixedArgs
      (by simpa [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase, same]
        using candidateLookup) payload

/-- The closure heap relation is an entry premise kept by the free of a range of a block that
holds no live object, for every code map: every closure's block differs from the freed one. -/
theorem keepsFree (code : Name → Value) :
    KeepsFree fun allocation source memory =>
      EmbeddedClosureHeapRelation allocation.embedding code source.heap memory := by
  intro _ _ _ _ _ _ _ _ _ _ avoids freedEquation closures candidate candidateObject function
    arity fixedArgs candidateLookup payload
  exact (closures candidate candidateObject function arity fixedArgs candidateLookup
    payload).ofAgreesAt (Memory.State.nextBlock_free freedEquation)
      (Memory.State.free_agreesAt_of_ne (avoids candidateLookup) freedEquation)

/-- The closure heap relation is an entry premise kept by target-only activity that preserves
every existing block, for a world that extends the earlier one, for every code map. -/
theorem keepsPreserveTarget (code : Name → Value) :
    KeepsPreserveTarget fun allocation source memory =>
      EmbeddedClosureHeapRelation allocation.embedding code source.heap memory := by
  intro _ _ _ _ _ _ _ relation extension preservation closures
  exact EmbeddedClosureHeapRelation.transport closures
    (fun _ _ found => relation.heapAddressBelow found) extension preservation

/-- The closure heap relation is an entry premise kept by the replacement of a heap object by a
constructor object paired with a store into that object's block, for every code map: the
replacement is no closure, and every closure's block differs from the stored one. -/
theorem keepsReplaceStore (code : Name → Value) :
    KeepsReplaceStore fun allocation source memory =>
      EmbeddedClosureHeapRelation allocation.embedding code source.heap memory := by
  intro _ _ _ _ _ _ address object replacement _ _ _ relation lookup _ constructor _ stored
    closures
  obtain ⟨_, _, _, replacementPayload⟩ := constructor
  intro candidate candidateObject function arity fixedArgs candidateLookup payload
  by_cases same : candidate = address
  · subst candidate
    simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
      ↓reduceIte, Option.some.injEq] at candidateLookup
    subst candidateLookup
    rw [replacementPayload] at payload
    cases payload
  · simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same,
      ↓reduceIte] at candidateLookup
    exact (closures candidate candidateObject function arity fixedArgs candidateLookup
      payload).ofAgreesAt (Memory.State.nextBlock_store stored)
        (Memory.State.store_agreesAt_of_ne
          (block_ne (fun _ _ found => relation.heapAddressBelow found) lookup candidateLookup
            same)
          stored)

end EmbeddedClosureHeapRelation

/--
**The free of the exclusive case of `lean_apply_n` against the source erasure of the closure
(compiler IR → C refinement).** When the world-indexed state relation holds in `memory`, the closure
value is the pointer to the block of the heap object at `address`, and `lean_free_object` frees
that block (`ApplyOneExclusiveRelease`), the relation holds of the source state with the object
erased in `callMemory`, and so does every entry premise kept by `KeepsRelease`. This holds for
every `n` and every closure.
-/
theorem ApplyOneExclusiveRelease.release {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory callMemory : Memory.State}
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (lookup : source.heap address = some object)
    (freeing :
      ApplyOneExclusiveRelease (.pointer (allocation.embedding address) Offset.zero) memory
        callMemory) :
    AllocationStateRelation ids reserved allocation (source.eraseObject address) callMemory ∧
      ∀ premise, KeepsRelease premise → premise allocation source memory →
        premise allocation (source.eraseObject address) callMemory := by
  obtain ⟨block, closure_eq, freed⟩ := freeing
  cases closure_eq
  obtain ⟨_, _, freedEquation⟩ := Memory.State.mallocFree_eq_some freed
  exact ⟨relation.release lookup freedEquation,
    fun _ keeps holds => keeps relation lookup freedEquation holds⟩

/-- A non-final decrement of a count encoded by `rc` whose result encodes `rc` as well leaves the
count as it is: a count of at least two goes down by one and changes its word, so the count is
`RefCount.uncounted` or `RefCount.stuck`. -/
private theorem decrementNonfinal_self {references next : CertiLean.Runtime.RefCount}
    {rc : Int32} (encodes : references.Encodes rc)
    (decremented : references.decrementNonfinal = some next) (nextEncodes : next.Encodes rc) :
    references.decrementNonfinal = some references := by
  cases references with
  | uncounted => rfl
  | stuck => rfl
  | singleThreaded count =>
      rcases count with _ | _ | count
      · change (none : Option CertiLean.Runtime.RefCount) = some next at decremented
        cases decremented
      · change (none : Option CertiLean.Runtime.RefCount) = some next at decremented
        cases decremented
      · change some (.singleThreaded (count + 1)) = some next at decremented
        cases decremented
        obtain ⟨_, value⟩ := encodes
        obtain ⟨_, nextValue⟩ := nextEncodes
        omega
  | multiThreaded count =>
      rcases count with _ | _ | count
      · change (none : Option CertiLean.Runtime.RefCount) = some next at decremented
        cases decremented
      · change (none : Option CertiLean.Runtime.RefCount) = some next at decremented
        cases decremented
      · change some (.multiThreaded (count + 1)) = some next at decremented
        cases decremented
        obtain ⟨_, _, value⟩ := encodes
        obtain ⟨_, _, nextValue⟩ := nextEncodes
        omega

/--
**The non-final `lean_dec_ref` of a heap object against the source release (compiler IR → C refinement).**
Let the object at `address`, of any kind, have a count that is not final, and let the
world-indexed state relation and `CountsReady headroom` hold in `memory`. Then the source release
`ReferenceDecrement (.heap address) 1 check false none source later`, which the shared case of
`lean_apply_n` makes on the closure before the call, is matched by `lean_dec_ref` on the
object's block (`DecRefRuntimeLayer.Release`). The C side reaches `laterMemory` by one of:

* the store of the decremented count word (`DecrementMemory`);
* no write, for an uncounted or a stuck count, whose release keeps the source state
  (`SynchronousRelease.eq_of_decrementNonfinal_self`).

In `laterMemory`:

* the relation and `CountsReady headroom` hold of `later`;
* every block set the world avoids is preserved;
* every entry premise kept by `KeepsDecrement` holds.

This holds for every program, every state and every count other than a final one.
-/
theorem exists_nonfinalRelease {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {headroom : Nat} {allocation : BlockAllocation}
    {source later : CertiLean.Runtime.State} {memory : Memory.State}
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject} {check : Bool}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (notFinal : ¬ object.header.references.Final)
    (release :
      CertiLean.Runtime.ReferenceDecrement (.heap address) 1 check false none source later) :
    ∃ laterMemory,
      DecRefRuntimeLayer.Release memory (allocation.embedding address) laterMemory ∧
        AllocationStateRelation ids reserved allocation later laterMemory ∧
        CountsReady headroom allocation later laterMemory ∧
        memory.PreservesReservedBlocks reserved laterMemory ∧
        ∀ premise, KeepsDecrement premise → premise allocation source memory →
          premise allocation later laterMemory := by
  cases release with
  | genericHeap _ synchronous =>
    obtain ⟨⟨rc, countAt, encodes⟩, _, writable⟩ := counts address object lookup
    rcases encodes.decRef with ⟨_, final⟩ | ⟨next, rc', dropped, decremented, nextEncodes⟩
    · exact absurd final notFinal
    by_cases same : rc' = rc
    · subst same
      have kept := synchronous.eq_of_decrementNonfinal_self lookup
        (decrementNonfinal_self encodes decremented nextEncodes) notFinal
      subst kept
      exact ⟨memory, .of_decRef countAt dropped (.inl ⟨rfl, rfl⟩), relation, counts,
        .refl reserved memory, fun _ _ holds => holds⟩
    · obtain ⟨laterMemory, stored⟩ := DecRef.store_some (.int rc'.toUInt32)
        (writable fun uncounted => same (by
          rw [uncounted] at encodes decremented
          obtain rfl := Option.some.inj decremented
          exact (nextEncodes : rc' = 0).trans (encodes : rc = 0).symm))
      have effect : DecrementMemory memory (allocation.embedding address) laterMemory :=
        ⟨rc, rc', countAt, dropped, stored⟩
      have step := synchronous.decrementNonfinal_of_not_final lookup notFinal check none
      exact ⟨laterMemory, .of_decRef countAt dropped (.inr ⟨same, stored⟩),
        relation.decrement step effect, counts.decrement relation step effect,
        Memory.State.PreservesReservedBlocks.store
          (relation.avoidsReserved address (relation.heapAddressBelow lookup)) stored,
        fun _ keeps holds => keeps relation step effect holds⟩

/--
**The `lean_inc` of the fixed arguments of a shared application against the source increments
(compiler IR → C refinement).** For every list of fixed arguments `fixedArgs` with the source increments
`Increments fixedArgs source incremented`, related C values `fixed`, the world-indexed state
relation and `CountsReady 0` in `memory`: the increments of `fixed` in order
(`ClosureApplicationRuntimeLayer.FixedIncrements`) reach a memory `callMemory` where the relation
and `CountsReady 0` hold of `incremented`, every block set the world avoids is preserved, and every
entry premise kept by `KeepsIncrementZero` holds.
-/
theorem exists_fixedIncrements {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {fixedArgs : List SourceValue} {fixed : List Value}
    {source incremented : CertiLean.Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (counts : CountsReady 0 allocation source memory)
    (increments : CertiLean.Runtime.Increments fixedArgs source incremented)
    (related : allocation.ArgumentsRelation fixedArgs fixed) :
    ∃ callMemory,
      ClosureApplicationRuntimeLayer.FixedIncrements memory fixed callMemory ∧
        AllocationStateRelation ids reserved allocation incremented callMemory ∧
        CountsReady 0 allocation incremented callMemory ∧
        memory.PreservesReservedBlocks reserved callMemory ∧
        ∀ premise, KeepsIncrementZero premise → premise allocation source memory →
          premise allocation incremented callMemory := by
  induction increments generalizing fixed memory with
  | nil state =>
      cases related
      exact ⟨memory, .nil, relation, counts, .refl reserved memory, fun _ _ holds => holds⟩
  | @cons value values state middle final first rest ih =>
      cases related with
      | @cons _ target _ targets head tail =>
        have one : (1 : USize).toNat = 1 := USize.toNat_one
        have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
          rw [USize.le_iff_toNat_le, one, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
          decide
        have step :
            CertiLean.Runtime.Increment value (1 : USize).toNat true false state middle := by
          rw [one]
          exact first
        have exists_step : ∃ middleMemory,
            IncrementTarget allocation value 1 memory middleMemory ∧
              ∀ finalMemory,
                ClosureApplicationRuntimeLayer.FixedIncrements middleMemory targets finalMemory →
                  ClosureApplicationRuntimeLayer.FixedIncrements memory (target :: targets)
                    finalMemory := by
          cases first with
          | taggedChecked payload =>
              have target_eq := ValueRelation.eq_long_of_tagged head.representation
              subst target_eq
              exact ⟨memory, rfl, fun _ rest => .scalar (taggedWord_mod_two payload) rest⟩
          | @heap object address _ _ _ lookup =>
              obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
              obtain ⟨⟨_, count, countEncodes⟩, _, writable⟩ := counts address object lookup
              obtain ⟨middleMemory, increment⟩ :=
                RefCountRuntimeLayer.exists_incrementMemory_of_encodes (n := 1) count countEncodes
                  writable
              exact ⟨middleMemory, increment, fun _ rest => .object increment rest⟩
        obtain ⟨middleMemory, effect, extend⟩ := exists_step
        have below : ∀ address, value = .heap address → address < allocation.sourceNext := by
          intro address equal
          subst equal
          exact (EmbeddedValueRelation.heap_iff.mp head).1
        obtain ⟨callMemory, tailIncrements, finalRelation, finalCounts, preserved, keeps⟩ :=
          ih (relation.increment small step effect)
            (counts.increment_zero relation small step effect) tail
        exact ⟨callMemory, extend callMemory tailIncrements, finalRelation, finalCounts,
          (IncrementTarget.preservesReservedBlocks relation.avoidsReserved below effect).trans
            preserved,
          fun premise keepsPremise holds =>
            keeps premise keepsPremise (keepsPremise relation small step effect holds)⟩

end CertiLean.CompCert.V318.Concrete.Runtime
