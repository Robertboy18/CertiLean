/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.ReleaseKinds
import CertiLean.Simulation.Concrete.Closure.Counts
import CertiLean.Simulation.Concrete.Closure.Release
import CertiLean.Simulation.Concrete.Data.Release

/-!
# The release cascade of `lean_del_core`

`lean_del_core` frees a constructor by running `dec` on each object field: a field above count 1
is decremented, a field at count 1 is pushed on the worklist and freed after the parent (last
in, first out). This module pairs that loop with the source release in every case. The counts need
no bound from the heap: the source release of the object ends, and a release that ends does so in
every order with the same final state (`Runtime.SynchronousReleaseAny`), so an object of count 1
is on the worklist at most once. It is enough that every object that the release may touch is of a
kind that the loop frees (`Runtime.ReleaseKinds`), which `Runtime.ReleaseReadyExcept cells` gives
at every list `cells` of held-out reuse cells. The state relation of every other object reads only
its own block (`AllocationStateRelation.release`), so an object that still names a freed one stays
related:

* `PayloadHeaders`: the headers of the special kinds (`SpecialHeader`) at the blocks of the heap
  objects that a selection of payloads picks (only the counted ones, if asked), kept by every count
  write, every free of another block and every source erasure (`PayloadHeaders.keepsDecrement`,
  `.keepsRelease`, `.eraseObject`);
  `MpzHeaders` is its instance at the big numbers.
* `GeneratedFunctionStateRelation.exists_cascadeDropsOfRuns` (`exists_cascadeDrops` on a worklist
  that is `ReleaseReadyExcept cells`): the `dec` pass over the object fields
  of a constructor or the fixed arguments of a closure (`AllocationStateRelation.childLoad`:
  the words that it reads), with a worklist of blocks of count 1, from a memory related to the
  source state: the C runs `FieldDrops` (a count write, a skip or a push for each field), and the
  source release of the fields, in the order that leaves the pushed fields on the worklist
  (`SynchronousReleaseAny`), reaches a state related to the final memory.
* `GeneratedFunctionStateRelation.exists_cascadeOfRuns` (`exists_cascade` on a worklist that is
  `ReleaseReadyExcept cells`): the whole deletion loop (`Cascade`) from a
  worklist of objects of count 1 exists, and a source release of the same worklist in any order
  reaches a state related to its final memory with `CountsReady` restored. The loop frees
  constructors (`ConstructorRelease`) and, at `ReleaseRuns state worklist
  true` whose closures are related to their blocks (`EmbeddedClosureHeapRelation`), closures
  (`ClosureRelease`), and, at `ReleaseRuns state worklist closures true`
  whose big numbers have the headers of big numbers (`MpzHeaders`), big numbers (`MpzRelease`),
  and, at `ReleaseRuns state worklist closures bigs true` whose strings and
  counted scalar arrays have the headers of their kinds (`PayloadHeaders Payload.ScalarOf true`),
  strings and scalar arrays (`ScalarRelease`).
* `GeneratedFunctionStateRelation.exists_coldRelease`: for an object of single-threaded count 1
  the cold release of `lean_dec_ref_cold` exists and its final memory is related to the final
  state of every source release `SynchronousRelease [.heap address]` of the object: the
  release in any order of `exists_cascade` ends where the depth-first one does
  (`SynchronousReleaseAny.final_unique`).

Each of the three also runs from every memory that preserves the blocks of the start memory, to
a memory that preserves the blocks of its final memory and differs from the start memory only on
the blocks valid in it, as the call step of `lean_dec_ref` asks
(`DecRef.exists_decRefColdExecution_of_coldRelease`). Each also returns the frames of the
kept-fields release (`LocatedEntryRelation.exists_finalReleaseStep_of_keptFields`): its final
memory keeps the allocation premises that are `KeepsDecrement` and `KeepsRelease`, agrees with
the start memory on every local block and preserves every reserved family that holds the block
of no live object (`BlockAllocation.AvoidsLive`), so the block of an object erased before the
release is kept. With it:

* `DecRef.exists_decRefCascadeExecution`: the complete Clight1 call `lean_dec_ref(o)` on such an
  object exists, and its final memory preserves the blocks of a memory related to the final
  state of the source release, with `CountsReady` restored.

All results hold for every source state and memory related by the state relation of the
generated function where the source release ends and its objects are `ReleaseKinds` (claim level
(1)). The loop of `lean_dec_ref_cold` is an external function: its behavior here is the contract
`RefCountRuntimeLayer.ColdRelease` of the reference-count runtime layer, a model of the loop of
Lean 4.37 `object.cpp`; the C++ implementation itself is not verified.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Runtime (ReleaseKinds ReleaseReadyExcept ReleaseRuns SynchronousReleaseAny
  SynchronousReleaseAnyStep SynchronousReleaseStep)

/--
`allocation.AvoidsLive source reserved`: the family `reserved` holds the block of no live object
of `source`. A family that the embedding avoids is one (`AllocationStateRelation.avoidsLive`);
the block of an object that `source` no longer holds may be in it.
-/
def BlockAllocation.AvoidsLive (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
    (reserved : Block → Prop) : Prop :=
  ∀ {address : SourceAddress} {object : CertiLean.Runtime.HeapObject},
    source.heap address = some object → ¬ reserved (allocation.embedding address)

/-- A family that the embedding of a related allocation avoids holds no block of a live object. -/
theorem AllocationStateRelation.avoidsLive {ids : ProjectionHeaderClight.Identifiers}
    {relationReserved reserved : Block → Prop} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation ids relationReserved allocation source memory)
    (avoids : allocation.embedding.Avoids reserved) : allocation.AvoidsLive source reserved :=
  fun lookup => avoids _ (relation.heapAddressBelow lookup)

/-- `AvoidsLive` survives the replacement of a live object. -/
theorem BlockAllocation.AvoidsLive.replaceObject {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {reserved : Block → Prop} {address : SourceAddress}
    {object replacement : CertiLean.Runtime.HeapObject}
    (avoids : allocation.AvoidsLive source reserved) (lookup : source.heap address = some object) :
    allocation.AvoidsLive (source.replaceObject address replacement) reserved := by
  intro candidate candidateObject found
  by_cases same : candidate = address
  · subst same
    exact avoids lookup
  · exact avoids (by
      simpa [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same]
        using found)

/-- `AvoidsLive` survives the erasure of an object. -/
theorem BlockAllocation.AvoidsLive.eraseObject {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {reserved : Block → Prop}
    (avoids : allocation.AvoidsLive source reserved) (address : SourceAddress) :
    allocation.AvoidsLive (source.eraseObject address) reserved :=
  fun found => avoids (CertiLean.Runtime.State.eraseObject_heap_some found).2

/-- The word after the header at which the children that `lean_del_core` drops start in a heap
block: 0 for the object fields of a constructor, 2 for the fixed arguments of a closure (after
the function pointer and the word of `m_arity` and `m_num_fixed`). -/
def _root_.CertiLean.Runtime.Payload.childBase : CertiLean.Runtime.Payload → Nat
  | .closure .. => 2
  | _ => 0

/--
`PayloadHeaders select counted allocation source memory`: the block of every object of the heap of
`source` whose address is below `allocation.sourceNext` and whose payload `select` sends to a
special kind `kind` has the header of that kind (`SpecialHeader kind`), which `lean_del_core` reads
when it frees the block. When `counted = true`, only the objects whose count is not `uncounted`: the
runtime never frees a persistent object (`m_rc = 0`), and a ground string is one with no malloc
size word (`HeapObject.groundString`). The state relation puts every heap address below
`allocation.sourceNext` (`AllocationStateRelation.heapAddressBelow`).
-/
def PayloadHeaders (select : CertiLean.Runtime.Payload → CertiLean.Runtime.SpecialTag → Prop)
    (counted : Bool) (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ∀ address object kind, source.heap address = some object → select object.payload kind →
    (counted = true → object.header.references ≠ .uncounted) →
    address < allocation.sourceNext → SpecialHeader kind memory (allocation.embedding address)

namespace PayloadHeaders

variable {select : CertiLean.Runtime.Payload → CertiLean.Runtime.SpecialTag → Prop}
  {counted : Bool}

/-- The headers are an entry premise kept by the pair of a non-final source decrement of a heap
object and its target count write `DecrementMemory`, for every `select`: the write stores the
count word of the decremented block (`SpecialHeader.iff_of_storeCount`), and every other object's
block differs from the written one. A non-final decrement leaves an `uncounted` count `uncounted`
and makes no other count `uncounted`. -/
theorem keepsDecrement : KeepsDecrement (PayloadHeaders select counted) := by
  intro _ _ allocation _ _ _ _ address _ _ relation step effect headers
  cases step with
  | heap lookup decrement =>
      obtain ⟨_, _, _, _, stored⟩ := effect
      intro candidate candidateObject kind candidateLookup selected isCounted below
      by_cases same : candidate = address
      · subst candidate
        simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
          ↓reduceIte, Option.some.injEq] at candidateLookup
        subst candidateLookup
        refine (SpecialHeader.iff_of_storeCount stored).mpr
          (headers _ _ kind lookup selected (fun countedTrue uncounted => ?_) below)
        rw [uncounted] at decrement
        simp only [CertiLean.Runtime.RefCount.decrementNonfinal, Option.some.injEq]
          at decrement
        exact isCounted countedTrue decrement.symm
      · simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
          same, ↓reduceIte] at candidateLookup
        exact (SpecialHeader.iff_of_agreesAt (Memory.State.store_agreesAt_of_ne
          (fun equal => same (allocation.embedding.injective_below
            (relation.heapAddressBelow candidateLookup) (relation.heapAddressBelow lookup) equal))
          stored)).mpr (headers _ _ kind candidateLookup selected isCounted below)

/-- The headers are an entry premise kept by the pair of the source erasure of a heap object and
the free of a range of its block, for every `select`: every remaining object's block differs from
the freed one. -/
theorem keepsRelease : KeepsRelease (PayloadHeaders select counted) := by
  intro _ _ allocation source _ _ address _ _ _ relation lookup freedEquation headers
  intro candidate candidateObject kind candidateLookup selected isCounted below
  have same : candidate ≠ address := by
    intro equal
    subst equal
    simp [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase]
      at candidateLookup
  have sourceLookup : source.heap candidate = some candidateObject := by
    simpa [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase, same]
      using candidateLookup
  exact (SpecialHeader.iff_of_agreesAt (Memory.State.free_agreesAt_of_ne
    (fun equal => same (allocation.embedding.injective_below
      (relation.heapAddressBelow sourceLookup) (relation.heapAddressBelow lookup) equal))
    freedEquation)).mpr (headers _ _ kind sourceLookup selected isCounted below)

/-- The headers hold of the state with the object at `address` erased and the same memory. -/
theorem eraseObject {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory : Memory.State} (headers : PayloadHeaders select counted allocation source memory)
    (address : SourceAddress) :
    PayloadHeaders select counted allocation (source.eraseObject address) memory :=
  fun candidate object kind found =>
    headers candidate object kind (CertiLean.Runtime.State.eraseObject_heap_some found).2

end PayloadHeaders

/--
`MpzHeaders allocation source memory`: the block of every big number of the heap of `source` whose
address is below `allocation.sourceNext` has the header of a big number (`MpzHeader`), which
`lean_del_core` reads when it frees the block (`RefCountRuntimeLayer.MpzRelease`). The state
relation puts every heap address below it (`AllocationStateRelation.heapAddressBelow`).
-/
def MpzHeaders (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ∀ address object value, source.heap address = some object → object.payload = .mpz value →
    address < allocation.sourceNext → MpzHeader memory (allocation.embedding address)

namespace MpzHeaders

/-- `MpzHeaders` is `PayloadHeaders` at the big numbers. -/
private theorem iff_payloadHeaders {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State} :
    MpzHeaders allocation source memory ↔
      PayloadHeaders (fun payload kind => kind = .mpz ∧ ∃ value, payload = .mpz value) false
        allocation source memory :=
  ⟨fun headers _ _ _ lookup ⟨kindEq, value, payload⟩ _ below =>
      kindEq ▸ headers _ _ value lookup payload below,
    fun headers _ _ value lookup payload below =>
      headers _ _ .mpz lookup ⟨rfl, value, payload⟩ nofun below⟩

/-- The headers are an entry premise kept by the pair of a non-final source decrement of a heap
object and its target count write `DecrementMemory` (`PayloadHeaders.keepsDecrement`). -/
theorem keepsDecrement : KeepsDecrement MpzHeaders :=
  fun relation step effect headers =>
    iff_payloadHeaders.mpr
      (PayloadHeaders.keepsDecrement relation step effect (iff_payloadHeaders.mp headers))

/-- The headers are an entry premise kept by the pair of the source erasure of a heap object and
the free of a range of its block (`PayloadHeaders.keepsRelease`). -/
theorem keepsRelease : KeepsRelease MpzHeaders :=
  fun relation lookup freedEquation headers =>
    iff_payloadHeaders.mpr
      (PayloadHeaders.keepsRelease relation lookup freedEquation (iff_payloadHeaders.mp headers))

end MpzHeaders

/--
The child `index` of an object that the cascade frees (`Payload.Cascades`: a constructor or a
closure; a big number, a string and a scalar array have no child) is the 8-byte word at byte
`8 + 8 * (childBase + index)` of its block, related to the source child. When closures are freed
too (`closures = true`) the closure blocks are related to the source closures
(`EmbeddedClosureHeapRelation`, for some code map). This holds for every such object of every
source state related to a memory.
-/
theorem AllocationStateRelation.childLoad
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State} {memory : Memory.State}
    {closures bigs scalars : Bool} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} {children : List SourceValue} {index : Nat}
    {value : SourceValue}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (closureHeap : closures = true →
      ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (lookup : source.heap address = some object)
    (cascades : object.payload.Cascades closures bigs scalars)
    (released : object.payload.synchronousChildren? = some children)
    (child : children[index]? = some value) :
    ∃ targetValue, ValueRelation allocation.embedding.toBlock value targetValue ∧
      memory.load .int64 (allocation.embedding address)
        (Int.ofNat (8 + 8 * (object.payload.childBase + index))) = some targetValue := by
  rcases cascades with ⟨_, _, _, payload⟩ | ⟨freed, _, _, _, payload, _⟩ | ⟨_, _, payload⟩ |
      ⟨_, _, ⟨_, _, _, _, _, payload⟩ | ⟨_, _, _, _, _, payload⟩⟩ | ⟨⟨⟩, _⟩
  · have base : object.payload.childBase = 0 := by
      rw [payload]
      try rfl
    rw [payload] at released
    simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq] at released
    subst released
    rw [base, Nat.zero_add]
    exact relation.objectFieldLoad lookup payload child
  · rw [payload] at released ⊢
    simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq] at released
    subst released
    obtain ⟨_, closureHeap⟩ := closureHeap freed
    obtain ⟨targetValue, related, load⟩ :=
      (closureHeap address object _ _ _ lookup payload).fixedArgumentLoad child
    exact ⟨targetValue, related.representation, load⟩
  all_goals
    rw [payload] at released
    simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq] at released
    subst released
    simp at child

namespace GeneratedFunctionStateRelation

/--
The `dec` pass of `lean_del_core` over the children of the object at `address` that the cascade
frees (`Payload.Cascades closures bigs scalars`: the object fields of a constructor or, when
`closures` holds, the fixed arguments of a closure; a big number, a string and a scalar array have
none), from child `index` on (`rest`), with the worklist of the blocks of `pending`. The object
stays in `source`; the source release runs on `source` with the object erased, where every pending
object has single-threaded count 1 and the worklist `rest ++ pending` is `ReleaseRuns`.
When `closures` holds, the closure blocks of `memory` are related to the source closures
(`EmbeddedClosureHeapRelation`). Then the C runs `FieldDrops` from word `childBase + index` from
`memory` with the worklist of `pending` to some `dropped` with the worklist of some `laterPending`,
related to a state `later` that still holds the object, with `CountsReady`, the same locals and the
same number of objects; the invariant holds of `laterPending` at `later` with the object erased, and
every source release in any order of `laterPending` from there is one of `rest ++ pending` from the
start; the pass also keeps `ReleaseReadyExcept cells` at every list `cells` of held-out reuse
cells. The same pass runs from every memory `inner` that preserves the blocks of `memory`, to a
memory that preserves the blocks of `dropped`, has the frontier of `inner` and agrees with `inner`
on every block that is not valid in `memory`. The pass keeps every `KeepsDecrement` premise of the
allocation, agrees with `memory` on every local block and preserves every reserved family that holds
the block of no live object of `source`; such a family holds the block of no live object of `later`
either.
-/
theorem exists_cascadeDropsOfRuns
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {closures bigs scalars : Bool}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {children : List SourceValue}
    (cascades : object.payload.Cascades closures bigs scalars)
    (released : object.payload.synchronousChildren? = some children) :
    ∀ (rest : List SourceValue) {index : Nat} {source : CertiLean.Runtime.State}
      {memory : Memory.State} {pending : List SourceAddress},
      children.drop index = rest →
      GeneratedFunctionStateRelation ids composites locals allocation source memory →
      (closures = true → ∃ code,
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) →
      CountsReady headroom allocation source memory →
      source.heap address = some object →
      ReleaseRuns (source.eraseObject address) (rest ++ pending.map .heap) closures bigs
        scalars →
      (∀ pendingAddress ∈ pending, ∃ pendingObject,
        (source.eraseObject address).heap pendingAddress = some pendingObject ∧
          pendingObject.header.references = .singleThreaded 1) →
      ∃ later dropped, ∃ laterPending : List SourceAddress,
        RefCountRuntimeLayer.FieldDrops (allocation.embedding address)
            (object.payload.childBase + index) rest.length memory
            (pending.map allocation.embedding) dropped (laterPending.map allocation.embedding) ∧
          GeneratedFunctionStateRelation ids composites locals allocation later dropped ∧
          CountsReady headroom allocation later dropped ∧
          (∀ premise, KeepsDecrement premise → premise allocation source memory →
            premise allocation later dropped) ∧
          (∀ block, LocalBlock locals block → memory.AgreesAt dropped block) ∧
          (∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
            memory.PreservesReservedBlocks reserved dropped) ∧
          later.heap address = some object ∧
          (∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
            allocation.AvoidsLive later reserved) ∧
          (∀ fvarId, later.read fvarId = source.read fvarId) ∧
          (later.eraseObject address).liveCount = (source.eraseObject address).liveCount ∧
          ReleaseRuns (later.eraseObject address) (laterPending.map .heap) closures bigs
            scalars ∧
          (∀ pendingAddress ∈ laterPending, ∃ pendingObject,
            (later.eraseObject address).heap pendingAddress = some pendingObject ∧
              pendingObject.header.references = .singleThreaded 1) ∧
          (∀ final,
            SynchronousReleaseAny (laterPending.map .heap) (later.eraseObject address) [] final →
              SynchronousReleaseAny (rest ++ pending.map .heap) (source.eraseObject address) []
                final) ∧
          (∀ cells, ReleaseReadyExcept cells (source.eraseObject address)
              (rest ++ pending.map .heap) closures bigs scalars →
            ReleaseReadyExcept cells (later.eraseObject address) (laterPending.map .heap) closures
              bigs scalars) ∧
          ∀ inner, memory.PreservesExistingBlocks inner →
            ∃ innerDropped,
              RefCountRuntimeLayer.FieldDrops (allocation.embedding address)
                  (object.payload.childBase + index) rest.length
                  inner (pending.map allocation.embedding) innerDropped
                  (laterPending.map allocation.embedding) ∧
                dropped.PreservesExistingBlocks innerDropped ∧
                innerDropped.nextBlock = inner.nextBlock ∧
                ∀ block, ¬ memory.validBlock block → inner.AgreesAt innerDropped block
  | [], _, source, memory, pending, _, relation, _, counts, lookup, ready, single =>
      ⟨source, memory, pending, .done, relation, counts, fun _ _ holds => holds,
        fun _ _ => Memory.State.AgreesAt.refl _ _,
        fun reserved _ => Memory.State.PreservesReservedBlocks.refl reserved memory, lookup,
        fun _ avoids => avoids,
        fun _ => rfl, rfl, ready, single,
        fun _ run => run, fun _ held => held, fun inner preservation =>
          ⟨inner, .done, preservation, rfl, fun _ _ => Memory.State.AgreesAt.refl _ _⟩⟩
  | value :: tail, index, source, memory, pending, dropEq, relation, closureHeap, counts, lookup,
      ready, single => by
      have field : children[index]? = some value := by
        have h := congrArg (·[0]?) dropEq
        simpa using h
      have tailEq : children.drop (index + 1) = tail := by
        rw [← List.drop_drop, dropEq]
        rfl
      obtain ⟨targetValue, related, load⟩ :=
        relation.runtime.childLoad closureHeap lookup cascades released field
      have valid : memory.validBlock (allocation.embedding address) :=
        relation.runtime.heapBlockValid lookup
      have isObject : value.IsObject := by
        have valid := relation.runtime.sourceWellFormed.validObjects address object lookup
        have member := List.mem_of_getElem? field
        rcases cascades with ⟨_, _, _, payload⟩ | ⟨_, _, _, _, payload, _⟩ | ⟨_, _, payload⟩ |
            ⟨_, _, ⟨_, _, _, _, _, payload⟩ | ⟨_, _, _, _, _, payload⟩⟩ | ⟨⟨⟩, _⟩ <;>
          rw [payload] at released <;>
          simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq]
            at released <;>
          rw [← released] at member
        · rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
          exact valid.2.2.2.2.2 value member
        · rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
          exact valid.2.2.2.2.2 value member
        all_goals exact absurd member List.not_mem_nil
      match value, isObject with
      | .tagged fieldPayload, _ =>
          cases related
          obtain ⟨later, dropped, laterPending, drops, laterRelation, laterCounts, keeps, agree,
              frame, laterLookup, laterAvoids, reads, live, laterReady, laterSingle, run, kept,
              innerDrops⟩ :=
            exists_cascadeDropsOfRuns cascades released tail tailEq relation closureHeap
              counts lookup (ready.step (.tagged fieldPayload _ _)) single
          exact ⟨later, dropped, laterPending,
            .next load rfl (.scalar (taggedWord_mod_two fieldPayload)) drops, laterRelation,
            laterCounts, keeps, agree, frame, laterLookup, laterAvoids, reads, live, laterReady,
            laterSingle,
            fun final finalRun =>
              .tail (.step (List.Perm.refl _) (.tagged fieldPayload _ _)) (run final finalRun),
            fun cells held => kept cells held.tail,
            fun inner preservation =>
              let ⟨innerDropped, innerFieldDrops, rest⟩ := innerDrops inner preservation
              ⟨innerDropped,
                .next (by rw [← preservation.load valid]; exact load) rfl
                  (.scalar (taggedWord_mod_two fieldPayload)) innerFieldDrops, rest⟩⟩
      | .heap fieldAddress, _ =>
          cases related
          obtain ⟨fieldObject, erasedLookup, counted⟩ := ready.root (List.mem_cons_self ..)
          obtain ⟨different, fieldLookup⟩ :=
            CertiLean.Runtime.State.eraseObject_heap_some erasedLookup
          have fieldBelow := relation.runtime.heapAddressBelow fieldLookup
          have notPending : fieldAddress ∉ pending := by
            intro member
            obtain ⟨pendingObject, pendingLookup, pendingSingle⟩ := single fieldAddress member
            have bound := ready.count_le_one pendingLookup pendingSingle
            rw [List.cons_append, List.count_cons] at bound
            have := List.count_pos_iff.mpr
              (List.mem_append_right tail
                (List.mem_map_of_mem (f := CertiLean.Runtime.Value.heap) member))
            simp only [beq_self_eq_true, ↓reduceIte] at bound
            omega
          have fresh :
              RefCountRuntimeLayer.fieldFresh (allocation.embedding address)
                (pending.map allocation.embedding)
                (.pointer (allocation.embedding fieldAddress) Offset.zero) = true := by
            refine RefCountRuntimeLayer.fieldFresh_pointer.mpr
              ⟨fun same => different (allocation.embedding.address_unique fieldBelow
                (relation.runtime.heapAddressBelow lookup) same), fun member => ?_⟩
            obtain ⟨pendingAddress, member, same⟩ := List.mem_map.mp member
            obtain ⟨pendingObject, pendingLookup, _⟩ := single pendingAddress member
            obtain ⟨_, pendingSourceLookup⟩ :=
              CertiLean.Runtime.State.eraseObject_heap_some pendingLookup
            have equal := allocation.embedding.address_unique
              (relation.runtime.heapAddressBelow pendingSourceLookup) fieldBelow same
            exact notPending (equal ▸ member)
          obtain ⟨⟨rc, count, encodes⟩, _, writable⟩ := counts _ _ fieldLookup
          have fieldValid := relation.runtime.heapBlockValid fieldLookup
          rcases counted with uncounted | stuck | ⟨references, fieldSingle, positive, _⟩
          · rw [uncounted] at encodes
            subst encodes
            obtain ⟨later, dropped, laterPending, drops, laterRelation, laterCounts, keeps, agree,
                frame, laterLookup, laterAvoids, reads, live, laterReady, laterSingle, run, kept,
                innerDrops⟩ :=
              exists_cascadeDropsOfRuns cascades released tail tailEq relation closureHeap
                counts lookup (ready.step (.uncounted erasedLookup uncounted)) single
            exact ⟨later, dropped, laterPending,
              .next load fresh (.neverFreed count (by decide) (by decide) (by decide)) drops,
              laterRelation, laterCounts, keeps, agree, frame, laterLookup, laterAvoids, reads,
              live,
              laterReady, laterSingle,
              fun final finalRun =>
                .tail (.step (List.Perm.refl _) (.uncounted erasedLookup uncounted))
                  (run final finalRun),
              fun cells held => kept cells held.tail,
              fun inner preservation =>
                let ⟨innerDropped, innerFieldDrops, rest⟩ := innerDrops inner preservation
                ⟨innerDropped,
                  .next (by rw [← preservation.load valid]; exact load) fresh
                    (.neverFreed (count.of_preservesExistingBlocks fieldValid preservation)
                      (by decide) (by decide) (by decide))
                    innerFieldDrops, rest⟩⟩
          · rw [stuck] at encodes
            obtain ⟨notAbove, notOne, -, frozen⟩ :=
              CertiLean.Runtime.RcModel.isDropStopped_frozen encodes
            obtain ⟨later, dropped, laterPending, drops, laterRelation, laterCounts, keeps, agree,
                frame, laterLookup, laterAvoids, reads, live, laterReady, laterSingle, run, kept,
                innerDrops⟩ :=
              exists_cascadeDropsOfRuns cascades released tail tailEq relation closureHeap
                counts lookup (ready.step (.stuck erasedLookup stuck)) single
            exact ⟨later, dropped, laterPending,
              .next load fresh (.neverFreed count notAbove notOne frozen) drops,
              laterRelation, laterCounts, keeps, agree, frame, laterLookup, laterAvoids, reads,
              live, laterReady, laterSingle,
              fun final finalRun =>
                .tail (.step (List.Perm.refl _) (.stuck erasedLookup stuck)) (run final finalRun),
              fun cells held => kept cells held.tail,
              fun inner preservation =>
                let ⟨innerDropped, innerFieldDrops, rest⟩ := innerDrops inner preservation
                ⟨innerDropped,
                  .next (by rw [← preservation.load valid]; exact load) fresh
                    (.neverFreed (count.of_preservesExistingBlocks fieldValid preservation)
                      notAbove notOne frozen)
                    innerFieldDrops, rest⟩⟩
          · rw [fieldSingle] at encodes
            have encoded := encodes.2
            by_cases last : references = 1
            · subst last
              have one : rc = 1 := by
                rw [CertiLean.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
                simpa using encoded
              subst one
              have perm :
                  (CertiLean.Runtime.Value.heap fieldAddress :: (tail ++ pending.map .heap)).Perm
                    (tail ++ (fieldAddress :: pending).map .heap) := by
                simpa using
                  (List.perm_middle (a := CertiLean.Runtime.Value.heap fieldAddress)
                    (l₁ := tail) (l₂ := pending.map .heap)).symm
              obtain ⟨later, dropped, laterPending, drops, laterRelation, laterCounts, keeps,
                  agree, frame, laterLookup, laterAvoids, reads, live, laterReady, laterSingle, run, kept,
                  innerDrops⟩ :=
                exists_cascadeDropsOfRuns cascades released tail tailEq relation closureHeap
                  counts lookup (ready.perm perm)
                  (fun pendingAddress member => by
                    rcases List.mem_cons.mp member with rfl | member
                    · exact ⟨fieldObject, erasedLookup, fieldSingle⟩
                    · exact single pendingAddress member)
              exact ⟨later, dropped, laterPending,
                .next load fresh (.last count) drops, laterRelation, laterCounts, keeps, agree,
                frame, laterLookup, laterAvoids, reads, live, laterReady, laterSingle,
                fun final finalRun => (run final finalRun).perm perm,
                fun cells held => kept cells (held.perm perm),
                fun inner preservation =>
                  let ⟨innerDropped, innerFieldDrops, rest⟩ := innerDrops inner preservation
                  ⟨innerDropped,
                    .next (by rw [← preservation.load valid]; exact load) fresh
                      (.last (count.of_preservesExistingBlocks fieldValid preservation))
                      innerFieldDrops, rest⟩⟩
            · have countAbove : (1 : Int32) < rc := by
                rw [Int32.lt_iff_toInt_lt]
                simp only [Int32.reduceToInt]
                omega
              obtain ⟨smaller, rfl⟩ : ∃ smaller, references = smaller + 2 :=
                ⟨references - 2, by omega⟩
              have decrement :
                  fieldObject.header.references.decrementNonfinal =
                    some (.singleThreaded (smaller + 1)) := by
                rw [fieldSingle]
                rfl
              obtain ⟨stored, store⟩ := DecRef.store_some (.int (rc - 1).toUInt32)
                (writable (by rw [fieldSingle]; nofun))
              have step :=
                CertiLean.Runtime.DecrementNonfinal.heap (check := false)
                  (knownObjects := none) fieldLookup decrement
              have effect : DecrementMemory memory _ stored :=
                ⟨rc, rc - 1, count, CertiLean.Runtime.RcModel.decRef_of_one_lt countAbove,
                  store⟩
              obtain ⟨storedRelation, write⟩ := relation.decrement step effect
              have comm :=
                CertiLean.Runtime.State.eraseObject_replaceObject_comm source address
                  fieldAddress (fieldObject.withReferences (.singleThreaded (smaller + 1)))
                  (Ne.symm different)
              have storedLookup :
                  (source.replaceObject fieldAddress
                      (fieldObject.withReferences (.singleThreaded (smaller + 1)))).heap address =
                    some object := by
                simpa [CertiLean.Runtime.State.replaceObject,
                  CertiLean.Runtime.Heap.insert, Ne.symm different] using lookup
              have storedReady := ready.step (.nonfinal erasedLookup decrement)
              rw [← comm] at storedReady
              obtain ⟨later, dropped, laterPending, drops, laterRelation, laterCounts, keeps,
                  agree, frame, laterLookup, laterAvoids, reads, live, laterReady, laterSingle, run, kept,
                  innerDrops⟩ :=
                exists_cascadeDropsOfRuns cascades released tail tailEq storedRelation
                  (fun freed => (closureHeap freed).imp fun code holds =>
                    EmbeddedClosureHeapRelation.keepsDecrement code relation.runtime step effect
                      holds)
                  (counts.decrement relation.runtime step effect) storedLookup storedReady
                  (fun pendingAddress member => by
                    obtain ⟨pendingObject, pendingLookup, pendingSingle⟩ :=
                      single pendingAddress member
                    have other : pendingAddress ≠ fieldAddress := fun equal =>
                      notPending (equal ▸ member)
                    refine ⟨pendingObject, ?_, pendingSingle⟩
                    rw [comm]
                    simpa [CertiLean.Runtime.State.replaceObject,
                      CertiLean.Runtime.Heap.insert, other] using pendingLookup)
              refine ⟨later, dropped, laterPending,
                .next load fresh (.shared_of_lt count countAbove store) drops, laterRelation,
                laterCounts,
                fun _ keepsDecrement holds =>
                  keeps _ keepsDecrement (keepsDecrement relation.runtime step effect holds),
                fun block localBlock => (write.agreesAt block localBlock).trans
                  (agree block localBlock),
                fun reserved avoids =>
                  (Memory.State.PreservesReservedBlocks.store (avoids fieldLookup)
                    store).trans (frame reserved (avoids.replaceObject fieldLookup)),
                laterLookup, fun reserved avoids => laterAvoids reserved
                  (avoids.replaceObject fieldLookup), fun fvarId => (reads fvarId).trans ?_, ?_,
                  laterReady,
                laterSingle, fun final finalRun => ?_, fun cells held => ?_, fun inner preservation => ?_⟩
              · simp [CertiLean.Runtime.State.read, CertiLean.Runtime.State.replaceObject]
              · rw [live, comm]
                exact CertiLean.Runtime.State.liveCount_replaceObject erasedLookup
              · have finalStep :
                    SynchronousReleaseStep (.heap fieldAddress :: (tail ++ pending.map .heap))
                      (source.eraseObject address) (tail ++ pending.map .heap)
                      ((source.replaceObject fieldAddress
                        (fieldObject.withReferences (.singleThreaded (smaller + 1)))).eraseObject
                          address) := by
                  rw [comm]
                  exact .nonfinal erasedLookup decrement
                exact .tail (.step (List.Perm.refl _) finalStep) (run final finalRun)
              · have stored := held.nonfinal erasedLookup decrement
                rw [← comm] at stored
                exact kept cells stored
              · obtain ⟨innerStored, innerStore, storedPreservation⟩ :=
                  preservation.storeExisting fieldValid store
                obtain ⟨innerDropped, innerFieldDrops, droppedPreservation, nextEq, agreeOff⟩ :=
                  innerDrops innerStored storedPreservation
                refine ⟨innerDropped,
                  .next (by rw [← preservation.load valid]; exact load) fresh
                    (.shared_of_lt (count.of_preservesExistingBlocks fieldValid preservation)
                      countAbove innerStore)
                    innerFieldDrops,
                  droppedPreservation, nextEq.trans (Memory.State.nextBlock_store innerStore),
                  fun block notValid => ?_⟩
                have storedNotValid : ¬ stored.validBlock block := by
                  unfold Memory.State.validBlock
                  rw [Memory.State.nextBlock_store store]
                  exact notValid
                exact
                  (Memory.State.store_agreesAt_of_ne
                      (fun equal => notValid (by rw [equal]; exact fieldValid)) innerStore).trans
                    (agreeOff block storedNotValid)

/-- `exists_cascadeDropsOfRuns` on a worklist `ReleaseReadyExcept cells`, which the pass keeps: the
source release ends by the counts (`ReleaseReadyExcept.runs`). -/
theorem exists_cascadeDrops
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {closures bigs scalars : Bool}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {children : List SourceValue}
    {cells : List SourceAddress}
    (cascades : object.payload.Cascades closures bigs scalars)
    (released : object.payload.synchronousChildren? = some children) :
    ∀ (rest : List SourceValue) {index : Nat} {source : CertiLean.Runtime.State}
      {memory : Memory.State} {pending : List SourceAddress},
      children.drop index = rest →
      GeneratedFunctionStateRelation ids composites locals allocation source memory →
      (closures = true → ∃ code,
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) →
      CountsReady headroom allocation source memory →
      source.heap address = some object →
      ReleaseReadyExcept cells (source.eraseObject address) (rest ++ pending.map .heap) closures
        bigs scalars →
      (∀ pendingAddress ∈ pending, ∃ pendingObject,
        (source.eraseObject address).heap pendingAddress = some pendingObject ∧
          pendingObject.header.references = .singleThreaded 1) →
      ∃ later dropped, ∃ laterPending : List SourceAddress,
        RefCountRuntimeLayer.FieldDrops (allocation.embedding address)
            (object.payload.childBase + index) rest.length memory
            (pending.map allocation.embedding) dropped (laterPending.map allocation.embedding) ∧
          GeneratedFunctionStateRelation ids composites locals allocation later dropped ∧
          CountsReady headroom allocation later dropped ∧
          (∀ premise, KeepsDecrement premise → premise allocation source memory →
            premise allocation later dropped) ∧
          (∀ block, LocalBlock locals block → memory.AgreesAt dropped block) ∧
          (∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
            memory.PreservesReservedBlocks reserved dropped) ∧
          later.heap address = some object ∧
          (∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
            allocation.AvoidsLive later reserved) ∧
          (∀ fvarId, later.read fvarId = source.read fvarId) ∧
          (later.eraseObject address).liveCount = (source.eraseObject address).liveCount ∧
          ReleaseReadyExcept cells (later.eraseObject address) (laterPending.map .heap) closures
            bigs scalars ∧
          (∀ pendingAddress ∈ laterPending, ∃ pendingObject,
            (later.eraseObject address).heap pendingAddress = some pendingObject ∧
              pendingObject.header.references = .singleThreaded 1) ∧
          (∀ final,
            SynchronousReleaseAny (laterPending.map .heap) (later.eraseObject address) [] final →
              SynchronousReleaseAny (rest ++ pending.map .heap) (source.eraseObject address) []
                final) ∧
          ∀ inner, memory.PreservesExistingBlocks inner →
            ∃ innerDropped,
              RefCountRuntimeLayer.FieldDrops (allocation.embedding address)
                  (object.payload.childBase + index) rest.length
                  inner (pending.map allocation.embedding) innerDropped
                  (laterPending.map allocation.embedding) ∧
                dropped.PreservesExistingBlocks innerDropped ∧
                innerDropped.nextBlock = inner.nextBlock ∧
                ∀ block, ¬ memory.validBlock block → inner.AgreesAt innerDropped block := by
  intro rest index source memory pending dropEq relation closureHeap counts lookup ready single
  have wellFormed := relation.runtime.sourceWellFormed
  have fields : CertiLean.Runtime.allObjectValues children :=
    cascades.children_objects (wellFormed.validObjects address object lookup) released
  obtain ⟨later, dropped, laterPending, drops, laterRelation, laterCounts, keeps, agree, frame,
      laterLookup, laterAvoids, reads, live, -, laterSingle, run, kept, inner⟩ :=
    exists_cascadeDropsOfRuns cascades released rest dropEq relation closureHeap counts lookup
      (ready.runs (CertiLean.Runtime.State.eraseObject_wellFormed _ _ wellFormed) fun value member =>
        (List.mem_append.mp member).elim
          (fun found => fields value (List.mem_of_mem_drop (dropEq ▸ found)))
          fun found => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp found
            trivial) single
  exact ⟨later, dropped, laterPending, drops, laterRelation, laterCounts, keeps, agree, frame,
    laterLookup, laterAvoids, reads, live, kept cells ready, laterSingle, run, inner⟩

/--
The deletion loop of `lean_dec_ref_cold` on the worklist of the blocks of `pending`, each a source
object of single-threaded count 1, from a memory related to `source` with `CountsReady headroom`, on
a heap where the worklist is `ReleaseRuns state worklist closures bigs scalars` (its source release
ends, and every object that it reaches is uncounted, stuck, or a single-threaded constructor, or a
closure when `closures = true`, or a big number when `bigs = true`, or a string or a scalar array
when `scalars = true`), when `closures = true`, every
closure of the heap is related to its block (`EmbeddedClosureHeapRelation`, for some code map), when
`bigs = true`, the block of every big number of the heap below `allocation.sourceNext` has the
header of a big number (`MpzHeaders`), and, when `scalars = true`, the block of every counted string
and scalar array below it has the header of its kind (`PayloadHeaders Payload.ScalarOf true`): the
loop frees only counted objects. Then a run of
`Cascade` from `memory` exists (`Cascade.next` on a constructor, `Cascade.closure` on a closure,
`Cascade.mpz` on a big number, `Cascade.scalar` on a string or a scalar array), and a source release
of `pending` in any order (`SynchronousReleaseAny`) reaches a state `later` with the same locals,
related to the final memory with `CountsReady headroom`. A field that reaches count 1 is pushed on
the worklist by the C and stays on the source worklist until the C frees it (`exists_cascadeDropsOfRuns`).
The induction is on `bound`, at least the number of objects of `source`. The same loop runs from
every memory `inner` that preserves the blocks of `memory`, to a memory that preserves the blocks of
the final memory, has the frontier of `inner` and agrees with `inner` on every block that is not
valid in `memory`. The loop keeps every premise that is `KeepsDecrement` and `KeepsRelease`, agrees
with `memory` on every local block and preserves every reserved family that holds the block of no
live object of `source`, the frames of the kept-fields release.
-/
theorem exists_cascadeOfRuns
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {closures bigs scalars : Bool} :
    ∀ (bound : Nat) {source : CertiLean.Runtime.State} {memory : Memory.State}
      {pending : List SourceAddress},
      source.liveCount ≤ bound →
      GeneratedFunctionStateRelation ids composites locals allocation source memory →
      (closures = true → ∃ code,
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) →
      (bigs = true → MpzHeaders allocation source memory) →
      (scalars = true →
        PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory) →
      CountsReady headroom allocation source memory →
      ReleaseRuns source (pending.map .heap) closures bigs scalars →
      (∀ pendingAddress ∈ pending, ∃ pendingObject,
        source.heap pendingAddress = some pendingObject ∧
          pendingObject.header.references = .singleThreaded 1) →
      ∃ later finalMemory,
        RefCountRuntimeLayer.Cascade memory (pending.map allocation.embedding) finalMemory ∧
          SynchronousReleaseAny (pending.map .heap) source [] later ∧
          GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
          CountsReady headroom allocation later finalMemory ∧
          (∀ premise, KeepsDecrement premise → KeepsRelease premise →
            premise allocation source memory → premise allocation later finalMemory) ∧
          (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
          (∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
            memory.PreservesReservedBlocks reserved finalMemory) ∧
          (∀ fvarId, later.read fvarId = source.read fvarId) ∧
          ∀ inner, memory.PreservesExistingBlocks inner →
            ∃ innerFinal,
              RefCountRuntimeLayer.Cascade inner (pending.map allocation.embedding) innerFinal ∧
                finalMemory.PreservesExistingBlocks innerFinal ∧
                innerFinal.nextBlock = inner.nextBlock ∧
                ∀ block, ¬ memory.validBlock block → inner.AgreesAt innerFinal block
  | _, source, memory, [], _, relation, _, _, _, counts, _, _ =>
      ⟨source, memory, .done, .refl _ _, relation, counts, fun _ _ _ holds => holds,
        fun _ _ => Memory.State.AgreesAt.refl _ _,
        fun reserved _ => Memory.State.PreservesReservedBlocks.refl reserved memory,
        fun _ => rfl, fun inner preservation =>
        ⟨inner, .done, preservation, rfl, fun _ _ => Memory.State.AgreesAt.refl _ _⟩⟩
  | bound, source, memory, address :: pending, live, relation, closureHeap, headers,
      scalarHeaders, counts, ready, single => by
      obtain ⟨object, lookup, objectSingle⟩ := single address (List.mem_cons_self ..)
      have cascades : object.payload.Cascades closures bigs scalars := by
        rcases ready.kinds address object (.root (List.mem_cons_self ..)) lookup with
          uncounted | stuck | ⟨_, _, cascades⟩
        · rw [objectSingle] at uncounted
          cases uncounted
        · rw [objectSingle] at stuck
          cases stuck
        · exact cascades
      obtain ⟨children, released⟩ :
          ∃ children, object.payload.synchronousChildren? = some children := by
        rcases cascades with ⟨objectFields, _, _, payload⟩ | ⟨_, _, _, fixedArgs, payload, _⟩ |
          ⟨_, _, payload⟩ | ⟨_, _, ⟨_, _, _, _, _, payload⟩ | ⟨_, _, _, _, _, payload⟩⟩ |
          ⟨⟨⟩, _⟩
        · exact ⟨objectFields, by rw [payload]; try rfl⟩
        · exact ⟨fixedArgs, by rw [payload]; try rfl⟩
        all_goals exact ⟨[], by rw [payload]; try rfl⟩
      have bounded := relation.runtime.sourceWellFormed.heapBelowNext
      have final : object.header.references.Final := by
        rw [objectSingle]
        exact .singleThreaded
      have erasedReady := ready.step (.final lookup final released)
      have countOne := ready.count_le_one lookup objectSingle
      have notPending : address ∉ pending := by
        intro member
        have := List.count_pos_iff.mpr
          (List.mem_map_of_mem (f := CertiLean.Runtime.Value.heap) member)
        rw [List.map_cons, List.count_cons] at countOne
        simp only [beq_self_eq_true, ↓reduceIte] at countOne
        omega
      obtain ⟨later, dropped, laterPending, drops, droppedRelation, droppedCounts, dropKeeps,
          dropAgree, dropFrame, keptLookup, dropAvoids, reads, laterLive, laterReady, laterSingle,
          run, -,
          innerDrops⟩ :=
        exists_cascadeDropsOfRuns cascades released children (index := 0) List.drop_zero relation
          closureHeap counts lookup erasedReady
          (fun pendingAddress member => by
            obtain ⟨pendingObject, pendingLookup, pendingSingle⟩ :=
              single pendingAddress (List.mem_cons_of_mem _ member)
            have other : pendingAddress ≠ address := fun equal => notPending (equal ▸ member)
            exact ⟨pendingObject, by
              simpa [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase,
                other] using pendingLookup, pendingSingle⟩)
      rw [Nat.add_zero] at drops innerDrops
      have valid := relation.runtime.heapBlockValid lookup
      have read :
          ∀ {start : Memory.State}, memory.PreservesExistingBlocks start →
            ∀ {type offset bitfield value},
              Memory.dereference type memory (allocation.embedding address) offset bitfield
                  value →
                Memory.dereference type start (allocation.embedding address) offset bitfield
                  value := by
        intro start toStart type offset bitfield value dereference
        unfold Memory.dereference at dereference ⊢
        rw [← toStart.dereferenceLocation valid]
        exact dereference
      -- The free of the block and the release rule of its kind: `ConstructorRelease` for a
      -- constructor, `ClosureRelease` for a closure, `MpzRelease` for a big number,
      -- `ScalarRelease` for a string or a scalar array, from every memory that preserves
      -- `memory`.
      obtain ⟨freed, mallocFreed, headRelease⟩ :
          ∃ freed, dropped.mallocFree (allocation.embedding address) = some freed ∧
            ∀ {start droppedStart freedStart finalStart : Memory.State},
              memory.PreservesExistingBlocks start →
              RefCountRuntimeLayer.FieldDrops (allocation.embedding address)
                  object.payload.childBase children.length start
                  (pending.map allocation.embedding) droppedStart
                  (laterPending.map allocation.embedding) →
              droppedStart.mallocFree (allocation.embedding address) = some freedStart →
              RefCountRuntimeLayer.Cascade freedStart (laterPending.map allocation.embedding)
                  finalStart →
                RefCountRuntimeLayer.Cascade start
                  (allocation.embedding address :: pending.map allocation.embedding)
                  finalStart := by
        have validObject := relation.runtime.sourceWellFormed.validObjects address object lookup
        rcases cascades with ⟨objectFields, usizeFields, scalarBytes, payload⟩ |
          ⟨freedClosures, function, arity, fixedArgs, payload, fit⟩ | ⟨freedBigs, value, payload⟩ |
          ⟨freedScalars, kind, scalarOf⟩ | ⟨⟨⟩, _⟩
        · rw [payload] at released
          simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq]
            at released
          subst released
          have base : object.payload.childBase = 0 := by
            rw [payload]
            try rfl
          rw [base]
          have constructor :=
            relation.runtime.constructors address object objectFields usizeFields scalarBytes
              lookup payload
          rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
          obtain ⟨_, tagBound, otherEq, fieldsBound, scalarBound, _⟩ := validObject
          have fieldsFit : objectFields.length < 256 := fieldsBound
          have scalarsFit : 8 * usizeFields.length + scalarBytes.length < 1024 := scalarBound
          have droppedConstructor :=
            droppedRelation.runtime.constructors address object objectFields usizeFields
              scalarBytes keptLookup payload
          have fits :
              constructorBlockBytes objectFields.length usizeFields.length scalarBytes.length <
                2 ^ 64 := by
            have := constructorBlockBytes_toNat_lt fieldsFit scalarsFit
            have := Int.self_le_toNat
              (constructorBlockBytes objectFields.length usizeFields.length scalarBytes.length)
            omega
          obtain ⟨freed, mallocFreed, _⟩ :=
            droppedConstructor.headerRead.storage.mallocFree_exists
              (fun uncounted => by
                rw [uncounted] at final
                cases final)
              fits
          have otherRead := constructor.headerRead.otherRead (by omega)
          rw [otherEq] at otherRead
          exact ⟨freed, mallocFreed, fun toStart startDrops startFree rest =>
            .next
              (.intro (read toStart constructor.layout.tagRead) (by omega) (read toStart otherRead)
                (Nat.lt_trans fieldsFit (by decide)) startDrops startFree)
              rest⟩
        · rw [payload] at released
          simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq]
            at released
          subst released
          have base : object.payload.childBase = 2 := by
            rw [payload]
            try rfl
          rw [base]
          obtain ⟨code, closureRelation⟩ := closureHeap freedClosures
          have block := closureRelation address object function arity fixedArgs lookup payload
          have droppedBlock :=
            (dropKeeps _ (EmbeddedClosureHeapRelation.keepsDecrement code) closureRelation)
              address object function arity fixedArgs keptLookup payload
          rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
          obtain ⟨_, tag, _⟩ := validObject
          have nonnegative : 0 ≤ closureAllocationBytes fixedArgs.length := by
            simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]
            omega
          have fits : closureAllocationBytes fixedArgs.length < 2 ^ 64 := by
            simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]
            omega
          exact ⟨_,
            Memory.State.mallocFree_eq_clearRange droppedBlock.sizeWord nonnegative fits
              droppedBlock.freeable,
            fun toStart startDrops startFree rest =>
              .closure
                (.intro (read toStart (block.tagRead tag))
                  ((toStart.load valid _ _).symm.trans (block.fixedRead fit))
                  (Nat.lt_of_lt_of_le fit (by decide)) startDrops startFree)
                rest⟩
        · rw [payload] at released
          simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq]
            at released
          subst released
          have below := relation.runtime.heapAddressBelow lookup
          have header := headers freedBigs address object value lookup payload below
          obtain ⟨freed, _, mpzRelease, _⟩ :=
            (dropKeeps _ MpzHeaders.keepsDecrement (headers freedBigs) address object value
              keptLookup payload below).mpzRelease
          refine ⟨freed, ?_, fun toStart startDrops startFree rest => ?_⟩
          · cases mpzRelease with
            | intro _ freeing => exact freeing
          · generalize pending.map allocation.embedding = todo at startDrops ⊢
            generalize laterPending.map allocation.embedding = laterTodo at startDrops rest
            cases startDrops
            exact .mpz (.intro (read toStart header.tagRead) startFree) rest
        · obtain rfl : children = [] := by
            rcases scalarOf with ⟨_, _, _, _, _, payload⟩ | ⟨_, _, _, _, _, payload⟩ <;>
              rw [payload] at released <;>
              simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq]
                at released <;>
              exact released.symm
          have below := relation.runtime.heapAddressBelow lookup
          have isCounted : true = true → object.header.references ≠ .uncounted :=
            fun _ uncounted => by
              rw [uncounted] at final
              cases final
          have header :=
            scalarHeaders freedScalars address object kind lookup scalarOf isCounted below
          obtain ⟨freed, _, mallocFreed, _⟩ :=
            (dropKeeps _ (PayloadHeaders.keepsDecrement
                (select := CertiLean.Runtime.Payload.ScalarOf) (counted := true))
              (scalarHeaders freedScalars) address object kind keptLookup scalarOf isCounted
              below).mallocFree
          refine ⟨freed, mallocFreed, fun toStart startDrops startFree rest => ?_⟩
          generalize pending.map allocation.embedding = todo at startDrops ⊢
          generalize laterPending.map allocation.embedding = laterTodo at startDrops rest
          cases startDrops
          exact .scalar
            (.intro (scalarOf.imp And.left And.left) (read toStart header.tagRead) startFree) rest
      obtain ⟨_, _, freedEquation⟩ := Memory.State.mallocFree_eq_some mallocFreed
      have erasedLive :=
        CertiLean.Runtime.State.liveCount_eraseObject lookup (bounded _ _ lookup)
      cases bound with
      | zero => omega
      | succ bound =>
          obtain ⟨finalState, finalMemory, cascade, finalRun, finalRelation, finalCounts,
              finalKeeps, finalLocal, finalFrame, finalReads, innerCascade⟩ :=
            exists_cascadeOfRuns bound (by omega) (droppedRelation.release keptLookup freedEquation)
              (fun freedClosures => (closureHeap freedClosures).imp fun code holds =>
                EmbeddedClosureHeapRelation.keepsRelease code droppedRelation.runtime keptLookup
                  freedEquation
                  (dropKeeps _ (EmbeddedClosureHeapRelation.keepsDecrement code) holds))
              (fun freedBigs => MpzHeaders.keepsRelease droppedRelation.runtime keptLookup
                freedEquation (dropKeeps _ MpzHeaders.keepsDecrement (headers freedBigs)))
              (fun freedScalars => PayloadHeaders.keepsRelease droppedRelation.runtime keptLookup
                freedEquation (dropKeeps _ PayloadHeaders.keepsDecrement
                  (scalarHeaders freedScalars)))
              (droppedCounts.release droppedRelation.runtime keptLookup freedEquation)
              laterReady laterSingle
          refine ⟨finalState, finalMemory,
            headRelease (Memory.State.PreservesExistingBlocks.refl memory) drops mallocFreed
              cascade,
            .tail (.step (List.Perm.refl _) (.final lookup final released)) (run _ finalRun),
            finalRelation, finalCounts,
            fun _ keepsDecrement keepsRelease holds =>
              finalKeeps _ keepsDecrement keepsRelease
                (keepsRelease droppedRelation.runtime keptLookup freedEquation
                  (dropKeeps _ keepsDecrement holds)),
            fun block localBlock =>
              (dropAgree block localBlock).trans
                ((Memory.State.free_agreesAt_of_ne
                    (fun equal =>
                      droppedRelation.runtime.heapBlock_not_reserved keptLookup
                        (by subst equal; exact localBlock))
                    freedEquation).trans
                  (finalLocal block localBlock)),
            fun reserved avoids => ?_, fun fvarId => (finalReads fvarId).trans (reads fvarId),
            fun inner toInner => ?_⟩
          · have freeFrame : dropped.PreservesReservedBlocks reserved freed :=
              { frontierMonotone := by
                  rw [Memory.State.nextBlock_free freedEquation]
                  exact Nat.le_refl _
                agrees := fun block member =>
                  Memory.State.free_agreesAt_of_ne
                    (fun equal : block = allocation.embedding address =>
                      avoids lookup (equal ▸ member))
                    freedEquation }
            exact ((dropFrame reserved avoids).trans freeFrame).trans
              (finalFrame reserved
                (BlockAllocation.AvoidsLive.eraseObject (dropAvoids reserved avoids) address))
          have droppedValid := droppedRelation.runtime.heapBlockValid keptLookup
          have freedNext : freed.nextBlock = memory.nextBlock :=
            (Memory.State.nextBlock_free freedEquation).trans
              (droppedRelation.runtime.targetNext_eq.trans relation.runtime.targetNext_eq.symm)
          obtain ⟨innerDropped, innerFieldDrops, droppedPreservation, droppedNext, droppedAgree⟩ :=
            innerDrops inner toInner
          obtain ⟨innerFreed, innerFree, freedPreservation⟩ :=
            droppedPreservation.mallocFreeExisting droppedValid mallocFreed
          obtain ⟨innerFinal, innerRest, finalPreservation, finalNext, finalAgree⟩ :=
            innerCascade innerFreed freedPreservation
          refine ⟨innerFinal, headRelease toInner innerFieldDrops innerFree innerRest,
            finalPreservation,
            finalNext.trans ((Memory.State.nextBlock_mallocFree innerFree).trans droppedNext),
            fun block notValid => ?_⟩
          have freedNotValid : ¬ freed.validBlock block := by
            unfold Memory.State.validBlock at notValid ⊢
            rw [freedNext]
            exact notValid
          exact (droppedAgree block notValid).trans
            ((Memory.State.mallocFree_agreesAt_of_ne
                (fun equal => notValid (by rw [equal]; exact valid)) innerFree).trans
              (finalAgree block freedNotValid))

/-- `exists_cascadeOfRuns` on a worklist `ReleaseReadyExcept cells`: its source release ends by the
counts (`ReleaseReadyExcept.runs`). -/
theorem exists_cascade
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {closures bigs scalars : Bool}
    {cells : List SourceAddress} :
    ∀ (bound : Nat) {source : CertiLean.Runtime.State} {memory : Memory.State}
      {pending : List SourceAddress},
      source.liveCount ≤ bound →
      GeneratedFunctionStateRelation ids composites locals allocation source memory →
      (closures = true → ∃ code,
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) →
      (bigs = true → MpzHeaders allocation source memory) →
      (scalars = true →
        PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory) →
      CountsReady headroom allocation source memory →
      ReleaseReadyExcept cells source (pending.map .heap) closures bigs scalars →
      (∀ pendingAddress ∈ pending, ∃ pendingObject,
        source.heap pendingAddress = some pendingObject ∧
          pendingObject.header.references = .singleThreaded 1) →
      ∃ later finalMemory,
        RefCountRuntimeLayer.Cascade memory (pending.map allocation.embedding) finalMemory ∧
          SynchronousReleaseAny (pending.map .heap) source [] later ∧
          GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
          CountsReady headroom allocation later finalMemory ∧
          (∀ premise, KeepsDecrement premise → KeepsRelease premise →
            premise allocation source memory → premise allocation later finalMemory) ∧
          (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
          (∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
            memory.PreservesReservedBlocks reserved finalMemory) ∧
          (∀ fvarId, later.read fvarId = source.read fvarId) ∧
          ∀ inner, memory.PreservesExistingBlocks inner →
            ∃ innerFinal,
              RefCountRuntimeLayer.Cascade inner (pending.map allocation.embedding) innerFinal ∧
                finalMemory.PreservesExistingBlocks innerFinal ∧
                innerFinal.nextBlock = inner.nextBlock ∧
                ∀ block, ¬ memory.validBlock block → inner.AgreesAt innerFinal block :=
  fun bound _ _ _ live relation closureHeap headers scalarHeaders counts ready =>
    exists_cascadeOfRuns bound live relation closureHeap headers scalarHeaders counts
      (ready.runs relation.runtime.sourceWellFormed fun _ member => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
        trivial)

/--
The cold release of `lean_dec_ref_cold` on the block of a source object of single-threaded count 1,
on a heap where the worklist of the object is `ReleaseKinds source [.heap address] closures bigs
scalars` (`kinds`) and its source release ends (`release`), when `closures = true`, every closure is related to its block
(`closureHeap`), when `bigs = true`, every big number has the header of a big number at its block
(`headers`), and, when `scalars = true`, every string and scalar array has the header of its kind at
its block (`scalarHeaders`, closed by `nofun` at `scalars = false`), from a memory related to
`source` with `CountsReady headroom`: it exists (`ColdRelease.released`, the deletion loop of
`exists_cascadeOfRuns`), and its final memory is related, with `CountsReady headroom`, to the final state
of every depth-first source release of the object (`release`): a depth-first release is one in any
order (`SynchronousRelease.synchronousReleaseAny`), and two releases in any order to the empty
worklist end in the same state (`SynchronousReleaseAny.final_unique`). The same cold release runs
from every memory `inner` that preserves the blocks of `memory`, to a memory that preserves the
blocks of the final memory, has the frontier of `inner` and agrees with `inner` on every block that
is not valid in `memory`: the premise `call` of `exists_finalReleaseStep_of_keptFields`. Its final
memory carries the frames of `exists_cascadeOfRuns`: the kept premises, the local blocks and the reserved
families.
-/
theorem exists_coldRelease
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {closures bigs scalars : Bool}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (kinds : ReleaseKinds source [.heap address] closures bigs scalars)
    (release : CertiLean.Runtime.SynchronousRelease [.heap address] source [] later)
    (closureHeap : closures = true →
      ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (headers : bigs = true → MpzHeaders allocation source memory)
    (scalarHeaders : scalars = true →
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
        nofun) :
    ∃ finalMemory,
      RefCountRuntimeLayer.ColdRelease memory (allocation.embedding address) finalMemory ∧
        GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
        CountsReady headroom allocation later finalMemory ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise →
          premise allocation source memory → premise allocation later finalMemory) ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
        (∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
          memory.PreservesReservedBlocks reserved finalMemory) ∧
        (∀ fvarId, later.read fvarId = source.read fvarId) ∧
        ∀ inner, memory.PreservesExistingBlocks inner →
          ∃ innerFinal,
            RefCountRuntimeLayer.ColdRelease inner (allocation.embedding address) innerFinal ∧
              finalMemory.PreservesExistingBlocks innerFinal ∧
              innerFinal.nextBlock = inner.nextBlock ∧
              ∀ block, ¬ memory.validBlock block → inner.AgreesAt innerFinal block := by
  obtain ⟨anyLater, finalMemory, cascade, run, finalRelation, finalCounts, keeps, agree, frame,
      reads, innerCascade⟩ :=
    exists_cascadeOfRuns (pending := [address]) source.liveCount (Nat.le_refl _) relation closureHeap
      headers scalarHeaders counts ⟨kinds, later, release.synchronousReleaseAny⟩
      (fun pendingAddress member => by
        rw [List.mem_singleton.mp member]
        exact ⟨object, lookup, single⟩)
  obtain rfl := run.final_unique release.synchronousReleaseAny
  obtain ⟨⟨rc, count, encodes⟩, _, _⟩ := counts _ _ lookup
  rw [single] at encodes
  have one : rc = 1 := by
    rw [CertiLean.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
    simpa using encodes.2
  subst one
  have valid := relation.runtime.heapBlockValid lookup
  exact ⟨finalMemory, .released count (by decide) cascade, finalRelation, finalCounts, keeps,
    agree, frame, reads,
    fun inner toInner =>
      let ⟨innerFinal, innerRun, rest⟩ := innerCascade inner toInner
      ⟨innerFinal,
        .released (count.of_preservesExistingBlocks valid toInner) (by decide) innerRun, rest⟩⟩

end GeneratedFunctionStateRelation

namespace DecRef

open CertiLean.EmitC.CtorReleaseHeaderClight

/--
**The call `lean_dec_ref(o)` that frees an object of count 1 and its children of count 1.**

On a memory related to `source` with `CountsReady headroom`, for a source object at `address` of
single-threaded count 1 whose worklist is `ReleaseKinds source [.heap address] closures` (every
object that the release reaches is uncounted, stuck, or a single-threaded constructor, or a closure
when `closures = true`), when `closures = true` with every closure
related to its block (`closureHeap`), and a depth-first source release of it to `later` (`release`):
a memory `cascadeMemory` related to `later` with `CountsReady headroom` and a complete Clight1 call
`lean_dec_ref(o)` on the object's block exist, and the final memory of the call preserves every
block of `cascadeMemory`. The call reads the count `1`, so its `lean_dec_ref_cold` runs the deletion
loop of `lean_del_core` (`GeneratedFunctionStateRelation.exists_coldRelease`), which frees every
constructor (and closure, when `closures = true`) of the release whose count reaches zero; that loop
is the external contract `RefCountRuntimeLayer.ColdRelease`, not a verified C++ implementation. The
program premises are those of `exists_decRefColdExecution_of_coldRelease`. The memory
`cascadeMemory` keeps every premise that is `KeepsDecrement` and `KeepsRelease`, agrees with
`memory` on every local block and preserves every reserved family that the embedding avoids.
-/
theorem exists_decRefCascadeExecution (program : CheckedProgram)
    (runtime : Runtime.Interface) {ids : Identifiers}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (pointerType :
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context =
        ids.projection.objectPointerType)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions)
    (decRefColdMember :
      (ids.decRefCold, .function (decRefColdFundef LP64ClightContext.context ids)) ∈
        program.input.definitions)
    (secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (getRcDistinct : ids.getRc ≠ ids.projection.objectParameter)
    (decRefColdDistinct : ids.decRefCold ≠ ids.projection.objectParameter)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {closures : Bool}
    (relation :
      GeneratedFunctionStateRelation projectionIds composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (kinds : ReleaseKinds source [.heap address] closures)
    (release : CertiLean.Runtime.SynchronousRelease [.heap address] source [] later)
    (closureHeap : closures = true →
      ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) :
    ∃ cascadeMemory finalMemory,
      GeneratedFunctionStateRelation projectionIds composites locals allocation later
          cascadeMemory ∧
        CountsReady headroom allocation later cascadeMemory ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise →
          premise allocation source memory → premise allocation later cascadeMemory) ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt cascadeMemory block) ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          memory.PreservesReservedBlocks reserved cascadeMemory) ∧
        (∀ fvarId, later.read fvarId = source.read fvarId) ∧
        Nonempty
          (Σ entryMemory, Σ countMemory, Σ innerCountMemory, Σ callMemory,
            GeneratedMain.Clight1Execution.RefCount.DecRefColdExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime) ids
              (ToClight.externalFunction LP64ClightContext.context "lean_dec_ref_cold"
                (ToClight.externalSignature [ids.projection.objectPointerType] .void
                  Clight.defaultCallingConvention))
              (.pointer (allocation.embedding address) Offset.zero) (.int (1 : Int32).toUInt32)
              (Scalar.valueOfBool false) (.int (1 : Int32).toUInt32)
              (Scalar.valueOfBool true) .undefined memory entryMemory countMemory
              innerCountMemory callMemory finalMemory) ∧
        cascadeMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨cascadeMemory, _, cascadeRelation, cascadeCounts, keeps, agree, frame, reads, cold⟩ :=
    GeneratedFunctionStateRelation.exists_coldRelease relation counts lookup single
      kinds release closureHeap nofun
  obtain ⟨⟨rc, count, encodes⟩, _, _⟩ := counts _ _ lookup
  rw [single] at encodes
  have one : rc = 1 := by
    rw [CertiLean.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
    simpa using encodes.2
  subst one
  obtain ⟨finalMemory, execution, preservation⟩ :=
    exists_decRefColdExecution_of_coldRelease program runtime includes pointerType objectLayout
      namesNodup getRcMember decRefColdMember secondDistinct callDistinct getRcDistinct
      decRefColdDistinct (relation.runtime.heapBlockValid lookup) count (by decide) (by decide)
      (cascadeRelation.runtime.targetNext_eq.trans relation.runtime.targetNext_eq.symm) cold
  exact ⟨cascadeMemory, finalMemory, cascadeRelation, cascadeCounts, keeps, agree,
    fun reserved avoids => frame reserved (relation.runtime.avoidsLive avoids), reads,
    execution, preservation⟩

end DecRef

end CertiLean.CompCert.V318.Concrete.Runtime
