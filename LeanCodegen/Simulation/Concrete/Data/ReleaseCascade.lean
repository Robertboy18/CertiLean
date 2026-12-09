/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.RefCount.ReleaseReady
import LeanCodegen.Simulation.Concrete.Data.Release

/-!
# The release cascade of `lean_del_core`

`lean_del_core` frees a constructor by running `dec` on each object field: a field above count 1
is decremented, a field at count 1 is pushed on the worklist and freed after the parent (last
in, first out). This module pairs that loop with the source release in every case, on a heap
whose counts are sufficient (`Runtime.ReleaseReady`):

* `GeneratedFunctionStateRelation.exists_cascadeDrops`: the `dec` pass over the object fields
  of a constructor, with a worklist of blocks of count 1, from a memory related to the source
  state: the C runs `FieldDrops` (a count write, a skip or a push for each field), and the
  source release of the fields, in the order that leaves the pushed fields on the worklist
  (`SynchronousReleaseAny`), reaches a state related to the final memory.
* `GeneratedFunctionStateRelation.exists_cascade`: the whole deletion loop (`Cascade`) from a
  worklist of constructors of count 1 exists, and a source release of the same worklist in any
  order reaches a state related to its final memory with `CountsReady` restored.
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
the start memory on every local block and preserves every reserved family that the embedding
avoids. With it:

* `DecRef.exists_decRefCascadeExecution`: the complete Clight1 call `lean_dec_ref(o)` on such an
  object exists, and its final memory preserves the blocks of a memory related to the final
  state of the source release, with `CountsReady` restored.

All results hold for every source state and memory related by the state relation of the
generated function, on every heap where `ReleaseReady` holds (claim level (1)). The loop of
`lean_dec_ref_cold` is an external function: its behavior here is the contract
`RefCountRuntimeLayer.ColdRelease` of the reference-count runtime layer, a model of the loop of
Lean 4.35 `object.cpp`; the C++ implementation itself is not verified.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Runtime (ReleaseReady SynchronousReleaseAny SynchronousReleaseAnyStep
  SynchronousReleaseStep)

namespace GeneratedFunctionStateRelation

/--
The `dec` pass of `lean_del_core` over the object fields of the constructor at `address`, from
field `index` on (`rest`), with the worklist of the blocks of `pending`. The constructor stays
in `source`; the source release runs on `source` with the constructor erased, where every
pending object has single-threaded count 1 and the worklist `rest ++ pending` is
`ReleaseReady`. Then the C runs `FieldDrops` from `memory` with the worklist of `pending` to some
`dropped` with the worklist of some `laterPending`, related to a state `later` that still holds
the constructor, with `CountsReady`, the same locals and the same number of objects; the
invariant holds of `laterPending` at `later` with the constructor erased, and every source
release in any order of `laterPending` from there is one of `rest ++ pending` from the start.
The same pass runs from every memory `inner` that preserves the blocks of `memory`, to a memory
that preserves the blocks of `dropped`, has the frontier of `inner` and agrees with `inner` on
every block that is not valid in `memory`. The pass keeps every `KeepsDecrement` premise of
the allocation, agrees with `memory` on every local block and preserves every reserved family
that the embedding avoids.
-/
theorem exists_cascadeDrops
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {address : SourceAddress}
    {object : LeanCodegen.Runtime.HeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes) :
    ∀ (rest : List SourceValue) {index : Nat} {source : LeanCodegen.Runtime.State}
      {memory : Memory.State} {pending : List SourceAddress},
      objectFields.drop index = rest →
      GeneratedFunctionStateRelation ids composites locals allocation source memory →
      CountsReady headroom allocation source memory →
      source.heap address = some object →
      ReleaseReady (source.eraseObject address) (rest ++ pending.map .heap) →
      (∀ pendingAddress ∈ pending, ∃ pendingObject,
        (source.eraseObject address).heap pendingAddress = some pendingObject ∧
          pendingObject.header.references = .singleThreaded 1) →
      ∃ later dropped, ∃ laterPending : List SourceAddress,
        RefCountRuntimeLayer.FieldDrops (allocation.embedding address) index rest.length memory
            (pending.map allocation.embedding) dropped (laterPending.map allocation.embedding) ∧
          GeneratedFunctionStateRelation ids composites locals allocation later dropped ∧
          CountsReady headroom allocation later dropped ∧
          (∀ premise, KeepsDecrement premise → premise allocation source memory →
            premise allocation later dropped) ∧
          (∀ block, LocalBlock locals block → memory.AgreesAt dropped block) ∧
          (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
            memory.PreservesReservedBlocks reserved dropped) ∧
          later.heap address = some object ∧
          (∀ fvarId, later.read fvarId = source.read fvarId) ∧
          (later.eraseObject address).liveCount = (source.eraseObject address).liveCount ∧
          ReleaseReady (later.eraseObject address) (laterPending.map .heap) ∧
          (∀ pendingAddress ∈ laterPending, ∃ pendingObject,
            (later.eraseObject address).heap pendingAddress = some pendingObject ∧
              pendingObject.header.references = .singleThreaded 1) ∧
          (∀ final,
            SynchronousReleaseAny (laterPending.map .heap) (later.eraseObject address) [] final →
              SynchronousReleaseAny (rest ++ pending.map .heap) (source.eraseObject address) []
                final) ∧
          ∀ inner, memory.PreservesExistingBlocks inner →
            ∃ innerDropped,
              RefCountRuntimeLayer.FieldDrops (allocation.embedding address) index rest.length
                  inner (pending.map allocation.embedding) innerDropped
                  (laterPending.map allocation.embedding) ∧
                dropped.PreservesExistingBlocks innerDropped ∧
                innerDropped.nextBlock = inner.nextBlock ∧
                ∀ block, ¬ memory.validBlock block → inner.AgreesAt innerDropped block
  | [], _, source, memory, pending, _, relation, counts, lookup, ready, single =>
      ⟨source, memory, pending, .done, relation, counts, fun _ _ holds => holds,
        fun _ _ => Memory.State.AgreesAt.refl _ _,
        fun reserved _ => Memory.State.PreservesReservedBlocks.refl reserved memory, lookup,
        fun _ => rfl, rfl, ready, single,
        fun _ run => run, fun inner preservation =>
          ⟨inner, .done, preservation, rfl, fun _ _ => Memory.State.AgreesAt.refl _ _⟩⟩
  | value :: tail, index, source, memory, pending, dropEq, relation, counts, lookup, ready,
      single => by
      have field : objectFields[index]? = some value := by
        have h := congrArg (·[0]?) dropEq
        simpa using h
      have tailEq : objectFields.drop (index + 1) = tail := by
        rw [← List.drop_drop, dropEq]
        rfl
      obtain ⟨targetValue, related, load⟩ :=
        relation.runtime.objectFieldLoad lookup payload field
      have valid : memory.validBlock (allocation.embedding address) :=
        relation.runtime.heapBlockValid lookup
      have isObject : value.IsObject := by
        have valid := relation.runtime.sourceWellFormed.validObjects address object lookup
        rw [LeanCodegen.Runtime.HeapObject.Valid, payload] at valid
        exact valid.2.2.2.2.2 value (List.mem_of_getElem? field)
      match value, isObject with
      | .tagged fieldPayload, _ =>
          cases related
          obtain ⟨later, dropped, laterPending, drops, laterRelation, laterCounts, keeps, agree,
              frame, laterLookup, reads, live, laterReady, laterSingle, run, innerDrops⟩ :=
            exists_cascadeDrops payload tail tailEq relation counts lookup ready.tail single
          exact ⟨later, dropped, laterPending,
            .next load rfl (.scalar (taggedWord_mod_two fieldPayload)) drops, laterRelation,
            laterCounts, keeps, agree, frame, laterLookup, reads, live, laterReady, laterSingle,
            fun final finalRun =>
              .tail (.step (List.Perm.refl _) (.tagged fieldPayload _ _)) (run final finalRun),
            fun inner preservation =>
              let ⟨innerDropped, innerFieldDrops, rest⟩ := innerDrops inner preservation
              ⟨innerDropped,
                .next (by rw [← preservation.load valid]; exact load) rfl
                  (.scalar (taggedWord_mod_two fieldPayload)) innerFieldDrops, rest⟩⟩
      | .heap fieldAddress, _ =>
          cases related
          obtain ⟨fieldObject, erasedLookup, counted⟩ :=
            ready fieldAddress (.root (List.mem_cons_self ..))
          obtain ⟨different, fieldLookup⟩ :=
            LeanCodegen.Runtime.State.eraseObject_heap_some erasedLookup
          have fieldBelow := relation.runtime.heapAddressBelow fieldLookup
          have notPending : fieldAddress ∉ pending := by
            intro member
            obtain ⟨pendingObject, pendingLookup, pendingSingle⟩ := single fieldAddress member
            have bound :=
              ready.count_le_one
                (List.mem_append_right _ (List.mem_map_of_mem member)) pendingLookup
                pendingSingle
            rw [List.cons_append, List.count_cons] at bound
            have := List.count_pos_iff.mpr
              (List.mem_append_right tail
                (List.mem_map_of_mem (f := LeanCodegen.Runtime.Value.heap) member))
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
              LeanCodegen.Runtime.State.eraseObject_heap_some pendingLookup
            have equal := allocation.embedding.address_unique
              (relation.runtime.heapAddressBelow pendingSourceLookup) fieldBelow same
            exact notPending (equal ▸ member)
          obtain ⟨⟨rc, count, encodes⟩, _, writable⟩ := counts _ _ fieldLookup
          have fieldValid := relation.runtime.heapBlockValid fieldLookup
          rcases counted with uncounted | ⟨references, fieldFields, fieldUsize, fieldBytes,
            fieldSingle, fieldPayload, bound⟩
          · rw [uncounted] at encodes
            subst encodes
            obtain ⟨later, dropped, laterPending, drops, laterRelation, laterCounts, keeps, agree,
                frame, laterLookup, reads, live, laterReady, laterSingle, run, innerDrops⟩ :=
              exists_cascadeDrops payload tail tailEq relation counts lookup ready.tail single
            exact ⟨later, dropped, laterPending,
              .next load fresh (.neverFreed count (by decide) (by decide) (by decide)) drops,
              laterRelation, laterCounts, keeps, agree, frame, laterLookup, reads, live,
              laterReady, laterSingle,
              fun final finalRun =>
                .tail (.step (List.Perm.refl _) (.uncounted erasedLookup uncounted))
                  (run final finalRun),
              fun inner preservation =>
                let ⟨innerDropped, innerFieldDrops, rest⟩ := innerDrops inner preservation
                ⟨innerDropped,
                  .next (by rw [← preservation.load valid]; exact load) fresh
                    (.neverFreed (count.of_preservesExistingBlocks fieldValid preservation)
                      (by decide) (by decide) (by decide))
                    innerFieldDrops, rest⟩⟩
          · rw [fieldSingle] at encodes
            rw [List.cons_append, List.count_cons] at bound
            simp only [beq_self_eq_true, ↓reduceIte] at bound
            have encoded := encodes.2
            by_cases last : references = 1
            · subst last
              have one : rc = 1 := by
                rw [LeanCodegen.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
                simpa using encoded
              subst one
              have perm :
                  (LeanCodegen.Runtime.Value.heap fieldAddress :: (tail ++ pending.map .heap)).Perm
                    (tail ++ (fieldAddress :: pending).map .heap) := by
                simpa using
                  (List.perm_middle (a := LeanCodegen.Runtime.Value.heap fieldAddress)
                    (l₁ := tail) (l₂ := pending.map .heap)).symm
              obtain ⟨later, dropped, laterPending, drops, laterRelation, laterCounts, keeps,
                  agree, frame, laterLookup, reads, live, laterReady, laterSingle, run,
                  innerDrops⟩ :=
                exists_cascadeDrops payload tail tailEq relation counts lookup (ready.perm perm)
                  (fun pendingAddress member => by
                    rcases List.mem_cons.mp member with rfl | member
                    · exact ⟨fieldObject, erasedLookup, fieldSingle⟩
                    · exact single pendingAddress member)
              exact ⟨later, dropped, laterPending,
                .next load fresh (.last count) drops, laterRelation, laterCounts, keeps, agree,
                frame, laterLookup, reads, live, laterReady, laterSingle,
                fun final finalRun => (run final finalRun).perm perm,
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
              obtain ⟨stored, store⟩ := DecRef.store_some (.int (rc - 1).toUInt32) writable
              have step :=
                LeanCodegen.Runtime.DecrementNonfinal.heap (check := false)
                  (knownObjects := none) fieldLookup decrement
              have effect : DecrementMemory memory _ stored :=
                ⟨rc, rc - 1, count, LeanCodegen.Runtime.RcModel.decRef_of_one_lt countAbove,
                  store⟩
              obtain ⟨storedRelation, write⟩ := relation.decrement step effect
              have comm :=
                LeanCodegen.Runtime.State.eraseObject_replaceObject_comm source address
                  fieldAddress (fieldObject.withReferences (.singleThreaded (smaller + 1)))
                  (Ne.symm different)
              have storedLookup :
                  (source.replaceObject fieldAddress
                      (fieldObject.withReferences (.singleThreaded (smaller + 1)))).heap address =
                    some object := by
                simpa [LeanCodegen.Runtime.State.replaceObject,
                  LeanCodegen.Runtime.Heap.insert, Ne.symm different] using lookup
              have storedReady := ready.nonfinal erasedLookup decrement
              rw [← comm] at storedReady
              obtain ⟨later, dropped, laterPending, drops, laterRelation, laterCounts, keeps,
                  agree, frame, laterLookup, reads, live, laterReady, laterSingle, run,
                  innerDrops⟩ :=
                exists_cascadeDrops payload tail tailEq storedRelation
                  (counts.decrement relation.runtime step effect) storedLookup storedReady
                  (fun pendingAddress member => by
                    obtain ⟨pendingObject, pendingLookup, pendingSingle⟩ :=
                      single pendingAddress member
                    have other : pendingAddress ≠ fieldAddress := fun equal =>
                      notPending (equal ▸ member)
                    refine ⟨pendingObject, ?_, pendingSingle⟩
                    rw [comm]
                    simpa [LeanCodegen.Runtime.State.replaceObject,
                      LeanCodegen.Runtime.Heap.insert, other] using pendingLookup)
              refine ⟨later, dropped, laterPending,
                .next load fresh (.shared_of_lt count countAbove store) drops, laterRelation,
                laterCounts,
                fun _ keepsDecrement holds =>
                  keeps _ keepsDecrement (keepsDecrement relation.runtime step effect holds),
                fun block localBlock => (write.agreesAt block localBlock).trans
                  (agree block localBlock),
                fun reserved avoids =>
                  (Memory.State.PreservesReservedBlocks.store (avoids fieldAddress fieldBelow)
                    store).trans (frame reserved avoids),
                laterLookup, fun fvarId => (reads fvarId).trans ?_, ?_, laterReady,
                laterSingle, fun final finalRun => ?_, fun inner preservation => ?_⟩
              · simp [LeanCodegen.Runtime.State.read, LeanCodegen.Runtime.State.replaceObject]
              · rw [live, comm]
                exact LeanCodegen.Runtime.State.liveCount_replaceObject erasedLookup
              · have finalStep :
                    SynchronousReleaseStep (.heap fieldAddress :: (tail ++ pending.map .heap))
                      (source.eraseObject address) (tail ++ pending.map .heap)
                      ((source.replaceObject fieldAddress
                        (fieldObject.withReferences (.singleThreaded (smaller + 1)))).eraseObject
                          address) := by
                  rw [comm]
                  exact .nonfinal erasedLookup decrement
                exact .tail (.step (List.Perm.refl _) finalStep) (run final finalRun)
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

/--
The deletion loop of `lean_dec_ref_cold` on the worklist of the blocks of `pending`, each a
source object of single-threaded count 1, from a memory related to `source` with
`CountsReady headroom`, on a heap where the worklist is `ReleaseReady` (every object that it
reaches is uncounted or a single-threaded constructor with a sufficient count). Then a run of
`Cascade` from `memory` exists, and a source release of `pending` in any order
(`SynchronousReleaseAny`) reaches a state `later` with the same locals, related to the final
memory with `CountsReady headroom`. A field that reaches count 1 is pushed on the worklist by
the C and stays on the source worklist until the C frees it (`exists_cascadeDrops`). The
induction is on `bound`, at least the number of objects of `source`. The same loop runs from
every memory `inner` that preserves the blocks of `memory`, to a memory that preserves the blocks
of the final memory, has the frontier of `inner` and agrees with `inner` on every block that is
not valid in `memory`. The loop keeps every premise that is `KeepsDecrement` and
`KeepsRelease`, agrees with `memory` on every local block and preserves every reserved family
that the embedding avoids, the frames of the kept-fields release.
-/
theorem exists_cascade
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat} :
    ∀ (bound : Nat) {source : LeanCodegen.Runtime.State} {memory : Memory.State}
      {pending : List SourceAddress},
      source.liveCount ≤ bound →
      GeneratedFunctionStateRelation ids composites locals allocation source memory →
      CountsReady headroom allocation source memory →
      ReleaseReady source (pending.map .heap) →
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
          (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
            memory.PreservesReservedBlocks reserved finalMemory) ∧
          (∀ fvarId, later.read fvarId = source.read fvarId) ∧
          ∀ inner, memory.PreservesExistingBlocks inner →
            ∃ innerFinal,
              RefCountRuntimeLayer.Cascade inner (pending.map allocation.embedding) innerFinal ∧
                finalMemory.PreservesExistingBlocks innerFinal ∧
                innerFinal.nextBlock = inner.nextBlock ∧
                ∀ block, ¬ memory.validBlock block → inner.AgreesAt innerFinal block
  | _, source, memory, [], _, relation, counts, _, _ =>
      ⟨source, memory, .done, .refl _ _, relation, counts, fun _ _ _ holds => holds,
        fun _ _ => Memory.State.AgreesAt.refl _ _,
        fun reserved _ => Memory.State.PreservesReservedBlocks.refl reserved memory,
        fun _ => rfl, fun inner preservation =>
        ⟨inner, .done, preservation, rfl, fun _ _ => Memory.State.AgreesAt.refl _ _⟩⟩
  | bound, source, memory, address :: pending, live, relation, counts, ready, single => by
      obtain ⟨object, lookup, objectSingle⟩ := single address (List.mem_cons_self ..)
      obtain ⟨found, foundLookup, counted⟩ := ready address (.root (List.mem_cons_self ..))
      obtain rfl : object = found := Option.some.inj (lookup.symm.trans foundLookup)
      obtain ⟨objectFields, usizeFields, scalarBytes, payload⟩ :
          ∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes := by
        rcases counted with uncounted | ⟨_, objectFields, usizeFields, scalarBytes, _, payload, _⟩
        · rw [objectSingle] at uncounted
          cases uncounted
        · exact ⟨objectFields, usizeFields, scalarBytes, payload⟩
      have bounded := relation.runtime.sourceWellFormed.heapBelowNext
      have final : object.header.references.Final := by
        rw [objectSingle]
        exact .singleThreaded
      have children : object.payload.synchronousChildren? = some objectFields := by
        rw [payload]
        rfl
      have erasedReady := ready.final lookup bounded final children
      have countOne := ready.count_le_one (List.mem_cons_self ..) lookup objectSingle
      have notPending : address ∉ pending := by
        intro member
        have := List.count_pos_iff.mpr
          (List.mem_map_of_mem (f := LeanCodegen.Runtime.Value.heap) member)
        rw [List.map_cons, List.count_cons] at countOne
        simp only [beq_self_eq_true, ↓reduceIte] at countOne
        omega
      obtain ⟨later, dropped, laterPending, drops, droppedRelation, droppedCounts, dropKeeps,
          dropAgree, dropFrame, keptLookup, reads, laterLive, laterReady, laterSingle, run,
          innerDrops⟩ :=
        exists_cascadeDrops payload objectFields (index := 0) List.drop_zero relation counts
          lookup erasedReady
          (fun pendingAddress member => by
            obtain ⟨pendingObject, pendingLookup, pendingSingle⟩ :=
              single pendingAddress (List.mem_cons_of_mem _ member)
            have other : pendingAddress ≠ address := fun equal => notPending (equal ▸ member)
            exact ⟨pendingObject, by
              simpa [LeanCodegen.Runtime.State.eraseObject, LeanCodegen.Runtime.Heap.erase,
                other] using pendingLookup, pendingSingle⟩)
      have constructor :=
        relation.runtime.constructors address object objectFields usizeFields scalarBytes lookup
          payload
      have validObject := relation.runtime.sourceWellFormed.validObjects address object lookup
      rw [LeanCodegen.Runtime.HeapObject.Valid, payload] at validObject
      obtain ⟨_, tagBound, otherEq, fieldsBound, scalarBound, _⟩ := validObject
      have fieldsFit : objectFields.length < 256 := fieldsBound
      have scalarsFit : 8 * usizeFields.length + scalarBytes.length < 1024 := scalarBound
      have droppedConstructor :=
        droppedRelation.runtime.constructors address object objectFields usizeFields scalarBytes
          keptLookup payload
      have fits :
          constructorBlockBytes objectFields.length usizeFields.length scalarBytes.length <
            2 ^ 64 := by
        have := constructorBlockBytes_toNat_lt fieldsFit scalarsFit
        have := Int.self_le_toNat
          (constructorBlockBytes objectFields.length usizeFields.length scalarBytes.length)
        omega
      obtain ⟨freed, mallocFreed, freedEquation⟩ :=
        droppedConstructor.headerRead.storage.mallocFree_exists
          (fun uncounted => by
            rw [uncounted] at final
            cases final)
          fits
      have otherRead := constructor.headerRead.otherRead (by omega)
      rw [otherEq] at otherRead
      have release :
          RefCountRuntimeLayer.ConstructorRelease memory (allocation.embedding address)
            (pending.map allocation.embedding) freed (laterPending.map allocation.embedding) :=
        .intro constructor.layout.tagRead (by omega) otherRead
          (Nat.lt_trans fieldsFit (by decide)) drops mallocFreed
      have erasedLive :=
        LeanCodegen.Runtime.State.liveCount_eraseObject lookup (bounded _ _ lookup)
      cases bound with
      | zero => omega
      | succ bound =>
          obtain ⟨finalState, finalMemory, cascade, finalRun, finalRelation, finalCounts,
              finalKeeps, finalLocal, finalFrame, finalReads, innerCascade⟩ :=
            exists_cascade bound (by omega) (droppedRelation.release keptLookup freedEquation)
              (droppedCounts.release droppedRelation.runtime keptLookup freedEquation)
              laterReady laterSingle
          refine ⟨finalState, finalMemory, .next release cascade,
            .tail (.step (List.Perm.refl _) (.final lookup final children)) (run _ finalRun),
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
                      avoids address (relation.runtime.heapAddressBelow lookup) (equal ▸ member))
                    freedEquation }
            exact ((dropFrame reserved avoids).trans freeFrame).trans (finalFrame reserved avoids)
          have valid := relation.runtime.heapBlockValid lookup
          have droppedValid := droppedRelation.runtime.heapBlockValid keptLookup
          have freedNext : freed.nextBlock = memory.nextBlock :=
            (Memory.State.nextBlock_free freedEquation).trans
              (droppedRelation.runtime.targetNext_eq.trans relation.runtime.targetNext_eq.symm)
          have read :
              ∀ {type offset bitfield value},
                Memory.dereference type memory (allocation.embedding address) offset bitfield
                    value →
                  Memory.dereference type inner (allocation.embedding address) offset bitfield
                    value := by
            intro type offset bitfield value dereference
            unfold Memory.dereference at dereference ⊢
            rw [← toInner.dereferenceLocation valid]
            exact dereference
          obtain ⟨innerDropped, innerFieldDrops, droppedPreservation, droppedNext, droppedAgree⟩ :=
            innerDrops inner toInner
          obtain ⟨innerFreed, innerFree, freedPreservation⟩ :=
            droppedPreservation.mallocFreeExisting droppedValid mallocFreed
          obtain ⟨innerFinal, innerRest, finalPreservation, finalNext, finalAgree⟩ :=
            innerCascade innerFreed freedPreservation
          refine ⟨innerFinal,
            .next
              (.intro (read constructor.layout.tagRead) (by omega) (read otherRead)
                (Nat.lt_trans fieldsFit (by decide)) innerFieldDrops innerFree)
              innerRest,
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

/--
The cold release of `lean_dec_ref_cold` on the block of a source object of single-threaded
count 1, on a heap where the worklist of the object is `ReleaseReady`, from a memory related to
`source` with `CountsReady headroom`: it exists (`ColdRelease.released`, the deletion loop of
`exists_cascade`), and its final memory is related, with `CountsReady headroom`, to the final
state of every depth-first source release of the object (`release`): a depth-first release is
one in any order (`SynchronousRelease.synchronousReleaseAny`), and two releases in any order to
the empty worklist end in the same state (`SynchronousReleaseAny.final_unique`). The same cold
release runs from every memory `inner` that preserves the blocks of `memory`, to a memory that
preserves the blocks of the final memory, has the frontier of `inner` and agrees with `inner` on
every block that is not valid in `memory`: the premise `call` of
`exists_finalReleaseStep_of_keptFields`. Its final memory carries the frames of
`exists_cascade`: the kept premises, the local blocks and the reserved families.
-/
theorem exists_coldRelease
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {object : LeanCodegen.Runtime.HeapObject}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (ready : ReleaseReady source [.heap address])
    (release : LeanCodegen.Runtime.SynchronousRelease [.heap address] source [] later) :
    ∃ finalMemory,
      RefCountRuntimeLayer.ColdRelease memory (allocation.embedding address) finalMemory ∧
        GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
        CountsReady headroom allocation later finalMemory ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise →
          premise allocation source memory → premise allocation later finalMemory) ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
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
    exists_cascade (pending := [address]) source.liveCount (Nat.le_refl _) relation counts ready
      (fun pendingAddress member => by
        rw [List.mem_singleton.mp member]
        exact ⟨object, lookup, single⟩)
  obtain rfl := run.final_unique release.synchronousReleaseAny
  obtain ⟨⟨rc, count, encodes⟩, _, _⟩ := counts _ _ lookup
  rw [single] at encodes
  have one : rc = 1 := by
    rw [LeanCodegen.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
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

open LeanCodegen.EmitC.CtorReleaseHeaderClight

/--
**The call `lean_dec_ref(o)` that frees a constructor and its fields of count 1.**

On a memory related to `source` with `CountsReady headroom`, for a source object at `address`
of single-threaded count 1 whose worklist is `ReleaseReady` (every object that the release
reaches is uncounted or a single-threaded constructor whose count covers its references), and
a depth-first source release of it to `later` (`release`): a memory `cascadeMemory` related to
`later` with `CountsReady headroom` and a complete Clight1 call `lean_dec_ref(o)` on the
object's block exist, and the final memory of the call preserves every block of
`cascadeMemory`. The call reads the count `1`, so its `lean_dec_ref_cold` runs the deletion
loop of `lean_del_core` (`GeneratedFunctionStateRelation.exists_coldRelease`), which frees
every constructor of the release whose count reaches zero; that loop is the external contract
`RefCountRuntimeLayer.ColdRelease`, not a verified C++ implementation. The program premises are
those of `exists_decRefColdExecution_of_coldRelease`. The memory `cascadeMemory` keeps every premise
that is `KeepsDecrement` and `KeepsRelease`, agrees with `memory` on every local block and
preserves every reserved family that the embedding avoids.
-/
theorem exists_decRefCascadeExecution (program : CheckedProgram)
    (runtime : Runtime.Interface) {ids : Identifiers}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (pointerType :
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context =
        objectPointerType ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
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
    {source later : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {object : LeanCodegen.Runtime.HeapObject}
    (relation :
      GeneratedFunctionStateRelation projectionIds composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (ready : ReleaseReady source [.heap address])
    (release : LeanCodegen.Runtime.SynchronousRelease [.heap address] source [] later) :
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
                (ToClight.externalSignature [objectPointerType ids] .void
                  Clight.defaultCallingConvention))
              (.pointer (allocation.embedding address) Offset.zero) (.int (1 : Int32).toUInt32)
              (Scalar.valueOfBool false) (.int (1 : Int32).toUInt32)
              (Scalar.valueOfBool true) .undefined memory entryMemory countMemory
              innerCountMemory callMemory finalMemory) ∧
        cascadeMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨cascadeMemory, _, cascadeRelation, cascadeCounts, keeps, agree, frame, reads, cold⟩ :=
    GeneratedFunctionStateRelation.exists_coldRelease relation counts lookup single ready release
  obtain ⟨⟨rc, count, encodes⟩, _, _⟩ := counts _ _ lookup
  rw [single] at encodes
  have one : rc = 1 := by
    rw [LeanCodegen.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
    simpa using encodes.2
  subst one
  obtain ⟨finalMemory, execution, preservation⟩ :=
    exists_decRefColdExecution_of_coldRelease program runtime includes pointerType objectLayout
      namesNodup getRcMember decRefColdMember secondDistinct callDistinct getRcDistinct
      decRefColdDistinct (relation.runtime.heapBlockValid lookup) count
      (cascadeRelation.runtime.targetNext_eq.trans relation.runtime.targetNext_eq.symm) cold
  exact ⟨cascadeMemory, finalMemory, cascadeRelation, cascadeCounts, keeps, agree, frame, reads,
    execution, preservation⟩

end DecRef

end LeanCodegen.CompCert.V318.Concrete.Runtime
