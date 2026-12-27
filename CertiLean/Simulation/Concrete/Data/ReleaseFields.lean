/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Ownership
public import CertiLean.Simulation.Concrete.Data.Decrement

/-!
# Releasing the object fields of a freed constructor

When `lean_del_core` frees a constructor, it runs `dec` on each object field. This module pairs
that pass with the source release in the case where every field stays alive: the fields are
`KeptFields` (`Runtime.RefCount.KeptFields`), so every heap object they name is uncounted,
saturated (`dec` leaves both alone), or has a single-threaded count above the number of times
they name it, and the source release of the fields decrements each such object and frees none.

* `AllocationStateRelation.objectFieldLoad`: the field words that the pass reads, from the
  constructor relation.
* `GeneratedFunctionStateRelation.exists_fieldDrops`: the source release of the fields of
  a constructor that stays in the source state, from the state with the constructor erased,
  and `RefCountRuntimeLayer.FieldDrops` over the same fields from the related memory keep the
  state relation and `CountsReady`; the same `FieldDrops` runs from every memory that
  preserves the blocks of the first one.

A field whose count reaches zero is pushed onto the worklist by the C loop and freed after the
parent (last in, first out), while the source release frees it at once, depth first; that
case is not covered here.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace AllocationStateRelation

/--
The object field `index` of the constructor at `address` is the 8-byte word at byte
`8 + 8 * index` of its block, related to the source field.
-/
theorem objectFieldLoad
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {index : Nat}
    {value : SourceValue}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (lookup : source.heap address = some object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (field : objectFields[index]? = some value) :
    ∃ targetValue,
      ValueRelation allocation.embedding.toBlock value targetValue ∧
        memory.load .int64 (allocation.embedding address) (Int.ofNat (8 + 8 * index)) =
          some targetValue := by
  obtain ⟨below, _⟩ := List.getElem?_eq_some_iff.mp field
  have fieldsFit :=
    objectFields_length_lt_of_wellFormed relation.sourceWellFormed address object
      objectFields usizeFields scalarBytes lookup payload
  obtain ⟨targetValue, related, fieldRead⟩ :=
    (relation.constructors address object objectFields usizeFields scalarBytes lookup
      payload).layout.objectFieldRead index value field
  refine ⟨targetValue, related, ?_⟩
  rw [← constructorObjectFieldOffset_intOfNat index (by omega), ← Memory.State.loadPointer_eq]
  exact fieldRead

end AllocationStateRelation

namespace GeneratedFunctionStateRelation

/--
The `dec` pass of `lean_del_core` over the object fields of a constructor that the source
release keeps alive. The constructor at `address` stays in `source` while its fields from
`index` on, `rest`, are released from the state with the constructor erased
(`release`), each field being tagged, or an uncounted object, or a single-threaded object
whose count is above the number of times `rest` names it (`kept`). Then the C runs
`FieldDrops` over those fields from `memory` with an empty worklist to some `dropped` with
an empty worklist, and the relation and `CountsReady headroom` hold at a source state `kept`
and `dropped` with `release` reaching `kept` with the constructor erased; `kept` still holds
the constructor, every floor drops by at most the number of heap fields, the local
blocks are unchanged, and `dropped` preserves the blocks and frontier of `memory` on every
block set `reserved` that `allocation.embedding` avoids. Every further entry premise kept by the
count writes (`KeepsDecrement`) holds at `kept` and `dropped` if it holds at `source` and
`memory`. The same pass runs from every memory `inner` that preserves the
blocks of `memory`, to a memory that preserves the blocks of `dropped`, has the frontier of
`inner` and agrees with `inner` on every block that is not valid in `memory`.
-/
theorem exists_fieldDrops
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes) :
    ∀ (rest : List SourceValue) {index : Nat} {floor : FVarId → Nat}
      {source later : CertiLean.Runtime.State} {memory : Memory.State},
      objectFields.drop index = rest →
      GeneratedFunctionStateRelation ids composites locals allocation source memory →
      CountsReady headroom allocation source memory →
      CountsAbove floor source →
      source.heap address = some object →
      CertiLean.Runtime.KeptFields source rest →
      CertiLean.Runtime.SynchronousRelease rest (source.eraseObject address) [] later →
      ∃ kept dropped,
        RefCountRuntimeLayer.FieldDrops (allocation.embedding address) index rest.length memory []
            dropped [] ∧
          GeneratedFunctionStateRelation ids composites locals allocation kept dropped ∧
          CountsReady headroom allocation kept dropped ∧
          (∀ premise, KeepsDecrement premise → premise allocation source memory →
            premise allocation kept dropped) ∧
          CountsAbove (fun fvarId => floor fvarId - CertiLean.Runtime.heapCount rest) kept ∧
          (∀ block, LocalBlock locals block → memory.AgreesAt dropped block) ∧
          (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
            memory.PreservesReservedBlocks reserved dropped) ∧
          kept.heap address = some object ∧
          (∀ fvarId, kept.read fvarId = source.read fvarId) ∧
          later = kept.eraseObject address ∧
          ∀ inner, memory.PreservesExistingBlocks inner →
            ∃ innerDropped,
              RefCountRuntimeLayer.FieldDrops (allocation.embedding address) index rest.length
                  inner [] innerDropped [] ∧
                dropped.PreservesExistingBlocks innerDropped ∧
                innerDropped.nextBlock = inner.nextBlock ∧
                ∀ block, ¬ memory.validBlock block → inner.AgreesAt innerDropped block
  | [], _, floor, source, later, memory, _, relation, counts, above, lookup, _, release => by
      cases release with
      | refl =>
          refine ⟨source, memory, .done, relation, counts, fun _ _ holds => holds,
            above.mono (fun _ => Nat.sub_le _ _), fun _ _ => Memory.State.AgreesAt.refl _ _,
            fun reserved _ => Memory.State.PreservesReservedBlocks.refl reserved memory, lookup, fun _ => rfl, rfl, fun inner preservation => ⟨inner, .done, preservation, rfl,
              fun _ _ => Memory.State.AgreesAt.refl _ _⟩⟩
      | tail step _ => cases step
  | value :: tail, index, floor, source, later, memory, dropEq, relation, counts, above,
      lookup, kept, release => by
      have field : objectFields[index]? = some value := by
        have h := congrArg (·[0]?) dropEq
        simpa using h
      have tailEq : objectFields.drop (index + 1) = tail := by
        rw [← List.drop_drop, dropEq]
        rfl
      have valid : memory.validBlock (allocation.embedding address) :=
        relation.runtime.heapBlockValid lookup
      obtain ⟨targetValue, related, load⟩ :=
        relation.runtime.objectFieldLoad lookup payload field
      cases release with
      | tail step rest =>
          cases step with
          | tagged fieldPayload =>
              cases related
              obtain ⟨kept', dropped, drops, laterRelation, laterCounts, laterKeeps, laterAbove,
                  agree, frame, keptLookup, keptReads, laterEq, innerDrops⟩ :=
                exists_fieldDrops payload tail tailEq relation counts above lookup kept.tail
                  rest
              refine ⟨kept', dropped, .next load rfl (.scalar (taggedWord_mod_two fieldPayload))
                drops, laterRelation, laterCounts, laterKeeps, laterAbove.mono (fun _ => ?_), agree,
                frame, keptLookup, keptReads, laterEq, fun inner preservation => ?_⟩
              · show _ - (0 + _) ≤ _
                omega
              · obtain ⟨innerDropped, innerFieldDrops, rest⟩ := innerDrops inner preservation
                exact ⟨innerDropped,
                  .next (by rw [← preservation.load valid]; exact load) rfl
                    (.scalar (taggedWord_mod_two fieldPayload)) innerFieldDrops, rest⟩
          | @uncounted fieldObject fieldAddress _ _ fieldLookup uncounted =>
              obtain ⟨different, sourceLookup⟩ :=
                CertiLean.Runtime.State.eraseObject_heap_some fieldLookup
              cases related
              have fresh :
                  RefCountRuntimeLayer.fieldFresh (allocation.embedding address) []
                    (.pointer (allocation.embedding fieldAddress) Offset.zero) = true :=
                RefCountRuntimeLayer.fieldFresh_pointer.mpr
                  ⟨fun same => different (allocation.embedding.address_unique
                    (relation.runtime.heapAddressBelow sourceLookup)
                    (relation.runtime.heapAddressBelow lookup) same), by simp⟩
              obtain ⟨⟨rc, count, encodes⟩, _, _⟩ := counts _ _ sourceLookup
              rw [uncounted] at encodes
              subst encodes
              have fieldValid := relation.runtime.heapBlockValid sourceLookup
              obtain ⟨kept', dropped, drops, laterRelation, laterCounts, laterKeeps, laterAbove,
                  agree, frame, keptLookup, keptReads, laterEq, innerDrops⟩ :=
                exists_fieldDrops payload tail tailEq relation counts above lookup kept.tail
                  rest
              refine ⟨kept', dropped,
                .next load fresh (.neverFreed count (by decide) (by decide) (by decide)) drops,
                laterRelation, laterCounts, laterKeeps, laterAbove.mono (fun _ => ?_), agree, frame,
                keptLookup, keptReads, laterEq, fun inner preservation => ?_⟩
              · show _ - (1 + _) ≤ _
                omega
              · obtain ⟨innerDropped, innerFieldDrops, rest⟩ := innerDrops inner preservation
                exact ⟨innerDropped,
                  .next (by rw [← preservation.load valid]; exact load) fresh
                    (.neverFreed (count.of_preservesExistingBlocks fieldValid preservation)
                      (by decide) (by decide) (by decide))
                    innerFieldDrops, rest⟩
          | @nonfinal fieldObject references fieldAddress _ _ fieldLookup decrement =>
              obtain ⟨different, sourceLookup⟩ :=
                CertiLean.Runtime.State.eraseObject_heap_some fieldLookup
              cases related
              have fresh :
                  RefCountRuntimeLayer.fieldFresh (allocation.embedding address) []
                    (.pointer (allocation.embedding fieldAddress) Offset.zero) = true :=
                RefCountRuntimeLayer.fieldFresh_pointer.mpr
                  ⟨fun same => different (allocation.embedding.address_unique
                    (relation.runtime.heapAddressBelow sourceLookup)
                    (relation.runtime.heapAddressBelow lookup) same), by simp⟩
              obtain ⟨⟨rc, count, encodes⟩, _, writable⟩ := counts _ _ sourceLookup
              have fieldValid := relation.runtime.heapBlockValid sourceLookup
              obtain ⟨found, foundLookup, counted⟩ := kept fieldAddress (List.mem_cons_self ..)
              obtain rfl : fieldObject = found :=
                Option.some.inj (sourceLookup.symm.trans foundLookup)
              rcases counted with uncounted | stuck | ⟨references', single, below⟩
              · rw [uncounted] at decrement encodes
                simp only [CertiLean.Runtime.RefCount.decrementNonfinal,
                  Option.some.injEq] at decrement
                subst decrement
                subst encodes
                rw [← uncounted, CertiLean.Runtime.State.replaceObject_withReferences_self
                  fieldLookup] at rest
                obtain ⟨kept', dropped, drops, laterRelation, laterCounts, laterKeeps, laterAbove,
                    agree, frame, keptLookup, keptReads, laterEq, innerDrops⟩ :=
                  exists_fieldDrops payload tail tailEq relation counts above lookup kept.tail
                    rest
                refine ⟨kept', dropped,
                  .next load fresh (.neverFreed count (by decide) (by decide) (by decide)) drops,
                  laterRelation, laterCounts, laterKeeps, laterAbove.mono (fun _ => ?_), agree,
                  frame, keptLookup, keptReads, laterEq, fun inner preservation => ?_⟩
                · show _ - (1 + _) ≤ _
                  omega
                · obtain ⟨innerDropped, innerFieldDrops, rest⟩ := innerDrops inner preservation
                  exact ⟨innerDropped,
                    .next (by rw [← preservation.load valid]; exact load) fresh
                      (.neverFreed (count.of_preservesExistingBlocks fieldValid preservation)
                        (by decide) (by decide) (by decide))
                      innerFieldDrops, rest⟩
              · rw [stuck] at decrement encodes
                simp only [CertiLean.Runtime.RefCount.decrementNonfinal,
                  Option.some.injEq] at decrement
                subst decrement
                obtain ⟨notAbove, notOne, -, frozen⟩ :=
                  CertiLean.Runtime.RcModel.isDropStopped_frozen encodes
                rw [← stuck, CertiLean.Runtime.State.replaceObject_withReferences_self
                  fieldLookup] at rest
                obtain ⟨kept', dropped, drops, laterRelation, laterCounts, laterKeeps, laterAbove,
                    agree, frame, keptLookup, keptReads, laterEq, innerDrops⟩ :=
                  exists_fieldDrops payload tail tailEq relation counts above lookup kept.tail
                    rest
                refine ⟨kept', dropped,
                  .next load fresh (.neverFreed count notAbove notOne frozen) drops,
                  laterRelation, laterCounts, laterKeeps, laterAbove.mono (fun _ => ?_), agree,
                  frame, keptLookup, keptReads, laterEq, fun inner preservation => ?_⟩
                · show _ - (1 + _) ≤ _
                  omega
                · obtain ⟨innerDropped, innerFieldDrops, rest⟩ := innerDrops inner preservation
                  exact ⟨innerDropped,
                    .next (by rw [← preservation.load valid]; exact load) fresh
                      (.neverFreed (count.of_preservesExistingBlocks fieldValid preservation)
                        notAbove notOne frozen)
                      innerFieldDrops, rest⟩
              · rw [single] at encodes
                rw [List.countP_cons] at below
                simp only [decide_true, ↓reduceIte] at below
                have encoded := encodes.2
                have countAbove : (1 : Int32) < rc := by
                  rw [Int32.lt_iff_toInt_lt]
                  simp only [Int32.reduceToInt]
                  omega
                obtain ⟨stored, store⟩ := DecRef.store_some (.int (rc - 1).toUInt32)
                  (writable (by rw [single]; nofun))
                have step :=
                  CertiLean.Runtime.DecrementNonfinal.heap (check := false)
                    (knownObjects := none) sourceLookup decrement
                have effect : DecrementMemory memory _ stored :=
                  ⟨rc, rc - 1, count, CertiLean.Runtime.RcModel.decRef_of_one_lt countAbove,
                    store⟩
                obtain ⟨storedRelation, write⟩ := relation.decrement step effect
                have storedLookup :
                    (source.replaceObject fieldAddress
                        (fieldObject.withReferences references)).heap address =
                      some object := by
                  simpa [CertiLean.Runtime.State.replaceObject,
                    CertiLean.Runtime.Heap.insert, Ne.symm different] using lookup
                rw [← CertiLean.Runtime.State.eraseObject_replaceObject_comm _ _ _ _
                  (Ne.symm different)] at rest
                obtain ⟨kept', dropped, drops, laterRelation, laterCounts, laterKeeps, laterAbove,
                    agree, frame, keptLookup, keptReads, laterEq, innerDrops⟩ :=
                  exists_fieldDrops payload tail tailEq storedRelation
                    (counts.decrement relation.runtime step effect) (above.decrementNonfinal step)
                    storedLookup
                    (kept.decrementNonfinal sourceLookup decrement) rest
                refine ⟨kept', dropped,
                  .next load fresh (.shared_of_lt count countAbove store) drops,
                  laterRelation, laterCounts,
                  fun _ keepsDecrement holds =>
                    laterKeeps _ keepsDecrement
                      (keepsDecrement relation.runtime step effect holds),
                  laterAbove.mono (fun _ => ?_),
                  fun block localBlock => (write.agreesAt block localBlock).trans
                    (agree block localBlock),
                  fun reserved avoids =>
                    (Memory.State.PreservesReservedBlocks.store
                      (avoids fieldAddress (relation.runtime.heapAddressBelow sourceLookup))
                      store).trans (frame reserved avoids),
                  keptLookup, keptReads, laterEq, fun inner preservation => ?_⟩
                · show _ - (1 + _) ≤ _ - 1 - _
                  omega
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
          | @final fieldObject _ fieldAddress _ _ fieldLookup finalCount _ =>
              obtain ⟨_, sourceLookup⟩ :=
                CertiLean.Runtime.State.eraseObject_heap_some fieldLookup
              obtain ⟨found, foundLookup, counted⟩ := kept fieldAddress (List.mem_cons_self ..)
              obtain rfl : fieldObject = found :=
                Option.some.inj (sourceLookup.symm.trans foundLookup)
              rcases counted with uncounted | stuck | ⟨references', single, below⟩
              · rw [uncounted] at finalCount
                cases finalCount
              · rw [stuck] at finalCount
                cases finalCount
              · rw [single] at finalCount
                cases finalCount
                rw [List.countP_cons] at below
                simp only [decide_true, ↓reduceIte] at below
                omega

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime
