/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.ArrayEmpty
import CertiLean.Runtime.Contract.ArrayGet
import CertiLean.Runtime.Contract.ArrayPop
import CertiLean.Runtime.Contract.ArrayPush
import CertiLean.Runtime.Contract.ArrayReplicate
import CertiLean.Runtime.Contract.ArraySet
import CertiLean.Runtime.Contract.ArraySize
import CertiLean.Runtime.Contract.ArraySwapIfInBounds
import CertiLean.Runtime.Contract.IntOfNat
import CertiLean.Runtime.Contract.StringExtract
import CertiLean.Simulation.Concrete.Call.External
import CertiLean.Simulation.Concrete.Data.LetCall
import CertiLean.Source.Claim.ArrayCall
import CertiLean.Source.Claim.StringData
import CertiLean.Tactic.Header.ArraySize
import CertiLean.Tactic.Certify.StringCall
import CertiLean.Tactic.Certify.ArrayTie
import CertiLean.Tactic.Certify.ThunkCall
import CertiLean.Simulation.Concrete.Layers.CountedIncrement
import CertiLean.Runtime.Contract.Counted

/-!
# The call of an `Array` extern as a call run

The tie of the array objects of the source heap to memory (`ArrayTie`), the tie of the array
route with the string tie (`RouteTie`) and with the counts (`GatedCountedTie`), all in
`CertiLean.Tactic.Certify.ArrayTie`, are the invariants `good` of `ClightCallRunAt` and
`ExternalCallRunAt` at the calls of the `Array` externs. This module proves the call steps over
them, one per operation of the table.

* `size_callRunAt`: **the call step of `Array.size`.** Every source step of `ArrayOp.size` (the
  erased type argument first) has a `ClightCallRunAt ArrayTie` of the Clight1
  `lean_array_get_size`, on the arguments without the erased one, as the C call passes them.
* `push_callRunAt`: **the call step of `Array.push`.** At every runtime that includes the
  contract of `lean_array_push`, every source step of `ArrayOp.push` has an
  `ExternalCallRunAt GatedCountedTie` of `lean_array_push` on the arguments without the erased one.
* `empty_callRunAt`: **the call step of `Array.mkEmpty` and `Array.emptyWithCapacity`.** At every
  runtime that includes the contract of `lean_mk_empty_array_with_capacity`, every source step of
  either has an `ExternalCallRunAt GatedCountedTie` of `lean_mk_empty_array_with_capacity` on the boxed
  capacity, in a world with one more address, the fresh array tied.
* `replicate_callRunAt`: **the call step of `Array.replicate`.** At every runtime that includes
  the contract of `lean_mk_array`, every source step of `ArrayOp.replicate` has an
  `ExternalCallRunAt (GatedCountedTie True)` of `lean_mk_array` on the boxed size and the element, in a
  world with one more address, the fresh array of `n` copies tied and the count of a heap element
  raised by `n - 1` under the counts.
* `arrayReadExternal_callRunAt`: **the external call that reads one array.** At every runtime that
  includes a contract whose rule admits one C value in the same memory on every block with the array
  fields, the source call on the one array argument back to the same state has an
  `ExternalCallRunAt good` (at every `good` that gives the array tie) of it, which returns that
  value: the step of `Array.size` and `Array.usize` (`keptCallee_callRunAt`).
* `extractExternal_callRunAt`: **the external call step of `String.extract`.** At every runtime
  that includes the contract of `lean_string_utf8_extract_fast`, every source step of
  `ArrayOp.extract` has an `ExternalCallRunAt GatedCountedTie` of it, in a world with one more address,
  the fresh string tied.
* `arraySlotExternal_callRunAt`: **the external call that reads one slot of an array.** At every
  runtime that includes a contract whose rule admits, on the pointer to every block with the array
  fields and the word of an index, the word of the slot of the index in the same memory, the source
  call on the array and the index back to the same state, with the element as its result, has an
  `ExternalCallRunAt good` (at every `good` that gives the array tie) of it, after any list of
  leading values that the rule admits at every C value of the same length: the shared step of
  `Array.getInternalBorrowed`, `Array.ugetBorrowed` and `Array.get!InternalBorrowed`.
* `getBorrowedExternal_callRunAt`: **the external call step of `Array.getInternalBorrowed`.** At
  every runtime that includes the contract of `lean_array_fget_borrowed`, every source step of
  `ArrayOp.getBorrowed` has an `ExternalCallRunAt good` (at every `good` that gives the array tie)
  of it on the array and the boxed index (the erased type and proof arguments dropped), which
  returns the word of the slot, related to the element by the array tie, in the same memory and the
  same world.
* `ugetBorrowedExternal_callRunAt`: **the external call step of `Array.ugetBorrowed`.** The same for
  `lean_array_uget_borrowed` on the array and the `USize` word of the index.
* `getBangBorrowedExternal_callRunAt`: **the external call step of `Array.get!InternalBorrowed`.**
  The same for `lean_array_get_borrowed` on the default value, the array and the boxed index, in
  bounds.
* `setExternal_callRunAt`: **the external call step of `Array.set`.** At every runtime that
  includes the contract of `lean_array_fset`, every source step of `ArrayOp.set` has an
  `ExternalCallRunAt GatedCountedTie` of it on the array, the boxed index and the value, which stores the
  value into the slot of the exclusive array in place and returns the array, the arrays and strings
  tied in the same world.
* `popExternal_callRunAt`: **the external call step of `Array.pop`.** At every runtime that
  includes the contract of `lean_array_pop`, every source step of `ArrayOp.pop` has an
  `ExternalCallRunAt GatedCountedTie` of it on the array, which lowers the size word of the exclusive
  array in place (an empty array is kept) and returns the array, the arrays and strings tied in
  the same world.
* `swapInPlaceExternal_callRunAt`, `swapExternal_callRunAt`: **the external call step of
  `Array.swap`.** At every runtime that includes a contract whose rule admits the in-place swap of
  `lean_array_fswap` (that of `lean_array_fswap`, or of `lean_array_swap`), every source step of
  `ArrayOp.swap` has an `ExternalCallRunAt GatedCountedTie` of it on the array and the two boxed
  indices, which exchanges the two slots of the exclusive array in place and returns the array,
  the arrays and strings tied in the same world.
* `swapIfInBoundsExternal_callRunAt`: **the external call step of `Array.swapIfInBounds`.** At
  every runtime that includes the contract of `lean_array_swap`, every source step of
  `ArrayOp.swapIfInBounds` has an `ExternalCallRunAt GatedCountedTie` of it on the array and the two
  boxed indices: the in-place swap, or, at an index without an element, the array returned in the
  same memory and the same world.
* `countedGetOwnedExternal_callRunAt`: **the external call that reads one slot of an array with one
  more reference**, under the counts (`WithCounts 0`) and every invariant `good` that gives the
  array tie at some count and is kept by an increment with its count write
  (`KeepsIncrementZero`): a tagged element keeps the memory; for a heap element the counts give its
  count word and its write (`Contract.IncrementWord`), which keep the relation, the counts
  (`CountsReady.increment_zero`), `good` and every reserved block.
* `GatedRouteTie.keepsIncrementZero`, `GatedCountedTie.eq_withCounts`: the gated tie of the array
  route is kept by increments, and `GatedCountedTie True` is `WithCounts 0` of it;
  `arrayGetOwnedExternal_callRunAt`: the read under `GatedCountedTie True`, a corollary.
* `getOwnedExternal_callRunAt`, `ugetOwnedExternal_callRunAt`: the steps at the contracts of
  `lean_array_fget` and `lean_array_uget`, on the boxed and the `USize` index.
* `arrayEntries`, `callee`, `calleeParameters`, `callee_callRunAt`: **the table.** The Clight
  definition that the call of each operation runs, the `EF_external` of its contract, and for every
  operation one `FundefCallRunAt GatedCountedTie` of it, at every runtime that includes the contracts of
  the table (`ContractLayer.includesOf_union` at every base runtime), on the values that the C call
  passes (`presentBy op.dropped`; `Source.Model.ArrayOp.dropped` marks the type argument of an
  `Array` extern and the proof argument of `Array.getInternalBorrowed`, `Array.set` and
  `Array.ugetBorrowed`, `Array.uset`, `Array.getInternal` and `Array.uget`, the two proof
  arguments of `Array.swap`, the type argument of `Array.get!InternalBorrowed` and of
  `Array.swapIfInBounds`, and of the string externs only the proof argument of
  `String.getUTF8Byte`, `String.decodeChar`, `String.Pos.next`, `String.Pos.Raw.next'` and
  `String.Pos.Raw.get'` and the two proof arguments of the comparisons of string slices; the steps
  of the string externs are `StringCall.measureExternal_callRunAt`,
  `StringCall.decEqExternal_callRunAt`, `StringCall.stringReadExternal_callRunAt`,
  `extractExternal_callRunAt`, `StringCall.stringPositionExternal_callRunAt` and
  `StringCall.memcmpExternal_callRunAt`); `callee_calls` gives it
  from every call of the name of an operation at the source model, with the local reads kept
  (`ArrayOp.Step.reads`).
* `keptOp`, `keptCallee_callRunAt`: **the reads of the table**, the operations whose calls keep the
  state and the memory. Their call step holds at every invariant `good` of the world that gives the
  array tie and, at the operations on strings, the string tie, not only at `GatedCountedTie`
  (`callee_callRunAt` takes it at the reads); `ContractLayer.IncludesOf.one`: a runtime that
  includes a list of contracts includes each of them alone.

## Scope

`size_callRunAt` holds for every checked program whose global environment resolves the three
calls of `lean_array_get_size` to their bodies (`CallTarget`s) and whose `lean_array_object`
layout puts `m_size` at byte 8; `arrayReadExternal_callRunAt`, `push_callRunAt`, `empty_callRunAt`
and `extractExternal_callRunAt` for every runtime that includes the contract; all of them for every
array of the heap tied by `ArrayTie`, the external steps also for every string of the heap tied by
`StringCall.StringTie`. The table runs every operation as the external of its contract, so the
array route of `certilean` lowers bodies with calls of `Array.mkEmpty`,
`Array.emptyWithCapacity`, `Array.push`, `Array.size`, `String.utf8ByteSize`, `String.decEq`,
`String.Pos.Raw.get`, `String.extract`, `String.Pos.Raw.extract`, `Array.getInternalBorrowed`,
`Array.set`, `Array.usize`, `Array.ugetBorrowed`, `Array.uset` and `String.Pos.Raw.next`
(`EndToEnd.ArrayCallRefines`),
and under the counts `Array.getInternal`, `Array.uget` and `Array.replicate` (`ownedOp`): the
count word of the object of the element is a premise of the counts alone.
-/

namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.StringSizeClight (Identifiers sizeFunction toStringFunction)
open CertiLean.EmitC.ArraySizeClight
open CertiLean.Source.Claim (ArrayFields ArraySlots ArrayWritable arrayRep valueRep
  arrayDataOffset arrayAllocationMemory_exists)
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Tactic.Header.ArraySize (callReturnsFrom_getSize_small)

/-- The LP64 `lean_object *`. -/
local notation "objectPointer" =>
  InitializationHeaderClight.objectPointerType LP64ClightContext.context

/-- **The call step of `Array.size`.** In every program whose `lean_array_size` at `ids.size`,
`lean_to_array` at `ids.toString` and `lean_box` at `ids.box` are the bodies of
`ArraySize.callReturnsFrom_getSize` (`CallTarget`s) and whose composite environment places
`m_size` of `lean_array_object` at byte 8, every source step of `ArrayOp.size` on the erased type
argument `t` and `arguments` from `state` to `finalState` with a result that satisfies
`resultTyped` has a `ClightCallRunAt ArrayTie` of the Clight1 `lean_array_get_size` on
`arguments`: from every memory related to `state` with its arrays tied, the call returns
`lean_box` of the size, related to the tagged result, in a memory related to `finalState = state`
with its arrays tied again. -/
theorem size_callRunAt [ObjectReading] {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} (ids : Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers)
    (sizeTarget : CallTarget program (getSizeFunction objectPointer ids) ids.size
      (sizeFunction objectPointer ids))
    (toArrayTarget : CallTarget program (sizeFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids))
    (boxTarget : CallTarget program (getSizeFunction objectPointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full))
    {resultTyped : CertiLean.Runtime.Value → Prop} {t : CertiLean.Runtime.Value}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .size (t :: arguments) state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt ArrayTie program runtime projectionIds (getSizeFunction objectPointer ids)
      resultTyped arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation tie reservedValid related _casted
  obtain ⟨_, a, o, n, c, elements, same, found, payload, small, rfl, rfl⟩ := step
  obtain rfl : arguments = [.heap a] := (List.cons.inj same).2
  obtain ⟨target, rfl, pointer⟩ : ∃ target, argumentValues = [target] ∧
      allocation.ValueRelation (.heap a) target := by
    cases related with
    | cons head rest => cases rest; exact ⟨_, rfl, head⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain ⟨values, array, -⟩ := tie a o n c elements found payload
  have count : values.length = n := array.2.1
  obtain ⟨finalMemory, preservation, run, -⟩ :=
    callReturnsFrom_getSize_small (runtime := runtime) ids boxIds sizeTarget toArrayTarget boxTarget
      sizeOffset (relation.heapBlockValid found) array.rep (count ▸ small)
  obtain ⟨traces, steps⟩ := run (.call (some temporary) caller callerLocals callerTemps continuation)
  obtain ⟨laterAllocation, extension, -, laterRelation⟩ := relation.preserveTarget preservation
  refine ⟨_, finalMemory, laterAllocation, _, steps.trans (.single .returnState), extension,
    preservation.preservesReservedBlocks reservedValid, laterRelation,
    tie.preserveTarget relation preservation extension, ?_, typed⟩
  rw [count]
  exact ⟨.tagged n (by rw [CertiLean.Runtime.smallNatBound_lean64]; exact small), trivial⟩

/-- **The call step of `Array.push`.** At every runtime that includes the contract of
`lean_array_push` (`ContractLayer.IncludesOf`), every source step of `ArrayOp.push` on the erased
type argument `t` and `arguments` from `state` to `finalState` with a result that satisfies
`resultTyped` has an `ExternalCallRunAt GatedCountedTie` of `lean_array_push` on `arguments`, at every
list of parameter types: from every memory related to `state` with its arrays and strings tied, the
runtime call writes the pushed value in place and returns the array, related to the result, in a
memory related to `finalState` with its arrays and strings tied, in the same world: the store
changes only the block of the array, which is no string (`StringCall.StringTie.replaceObject`). -/
theorem push_callRunAt [ObjectReading] {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {counts strings thunks : Prop}
    {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.arrayPushEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {t : CertiLean.Runtime.Value} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .push (t :: arguments) state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie counts strings thunks) program runtime projectionIds
      Contract.arrayPushEntry.external
      parameterTypes resultTyped arguments state finalState result := by
  intro reserved allocation memory argumentValues relation ⟨⟨tie, strings⟩, counts⟩ _reservedValid
    related _casted
  have wellFormed := ArrayOp.Step.wellFormed relation.sourceWellFormed step
  obtain ⟨_, a, o, v, n, c, elements, same, found, exclusive, payload, room, isObject, rfl, rfl⟩ :=
    step
  obtain rfl : arguments = [.heap a, v] := (List.cons.inj same).2
  obtain ⟨target, x, rfl, pointer, pushed⟩ : ∃ target x, argumentValues = [target, x] ∧
      allocation.ValueRelation (.heap a) target ∧ allocation.ValueRelation v x := by
    cases related with
    | cons head rest =>
        cases rest with
        | cons second last => cases last; exact ⟨_, _, rfl, head, second⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain ⟨values, ⟨fields, length, slots, writable, counted⟩, elementsRelated⟩ :=
    tie a o n c elements found payload
  have writable := writable fun _ none => nomatch exclusive.symm.trans none
  have objectValid := relation.sourceWellFormed.validObjects a o found
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at objectValid
  obtain ⟨-, -, -, -, sized, -⟩ := objectValid
  have canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x := by
    cases pushed.representation <;>
      first | trivial | simp [CertiLean.Runtime.Value.IsObject] at isObject
  obtain ⟨_, finalMemory, -, call⟩ := Contract.arrayPush_model fields room (counted exclusive)
    canonical (writable.2 n room) writable.1
  obtain ⟨fields', kept, access, below, last⟩ := call.after fields
  obtain ⟨block, size, capacity, x', same', fieldsCall, -, -, -, stores, rfl⟩ := call
  obtain ⟨rfl, rfl⟩ : allocation.embedding a = block ∧ x = x' := by simpa using same'
  obtain rfl := fields.size_eq fieldsCall
  obtain ⟨filled, filledStore, finalStore⟩ := Option.bind_eq_some_iff.mp stores
  have frontier : finalMemory.nextBlock = memory.nextBlock := by
    rw [Memory.State.nextBlock_store finalStore, Memory.State.nextBlock_store filledStore]
  have agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt finalMemory block :=
    fun block ne => (Memory.State.store_agreesAt_of_ne ne filledStore).trans
      (Memory.State.store_agreesAt_of_ne ne finalStore)
  have apart : ∀ {address object}, state.heap address = some object → address ≠ a →
      allocation.embedding address ≠ allocation.embedding a :=
    fun lookup ne same => ne (allocation.embedding.injective_below
      (relation.heapAddressBelow lookup) (relation.heapAddressBelow found) same)
  have lookup : ∀ {address object}, (state.replaceObject a
      { o with payload := .array (n + 1) c (elements ++ [v]) }).heap address = some object →
      address ≠ a → state.heap address = some object := fun lookup ne => by
    dsimp only [CertiLean.Runtime.State.replaceObject] at lookup
    rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ ne] at lookup
  refine ⟨_, _, finalMemory, allocation, includes.call (.entry (List.mem_singleton_self _) rfl rfl
    ⟨_, n, c, _, rfl, fields, room, counted exclusive, canonical, stores, rfl⟩),
    BlockAllocation.Extends.refl allocation,
    ⟨by rw [frontier]; exact Nat.le_refl _, fun block reservedBlock => agree block fun same =>
      relation.heapBlock_not_reserved found (same ▸ reservedBlock)⟩,
    { sourceNext_eq := relation.sourceNext_eq
      targetNext_eq := by rw [frontier]; exact relation.targetNext_eq
      sourceWellFormed := wellFormed
      avoidsReserved := relation.avoidsReserved
      constructors := fun address object objectFields usizeFields scalarBytes found' payload' => by
        by_cases here : address = a
        · subst here
          dsimp only [CertiLean.Runtime.State.replaceObject] at found'
          rw [CertiLean.Runtime.Heap.insert_self] at found'
          cases found'
          cases payload'
        · exact (relation.constructors address object objectFields usizeFields scalarBytes
            (lookup found' here) payload').ofAgreesAt frontier
            (agree _ (apart (lookup found' here) here)) },
    ⟨⟨fun address object size capacity elements' found' payload' => ?_,
      fun used => ⟨(strings used).1.replaceObject relation found
        (fun _ _ _ _ same => by cases same) agree,
        fun thunked => ((strings used).2 thunked).replaceObject relation found
          (fun _ _ same => by cases same) agree⟩⟩,
      fun held => (counts held).replaceObject_kept relation found rfl kept (access _ _ _) agree⟩,
    pointer, typed⟩
  by_cases here : address = a
  · subst here
    dsimp only [CertiLean.Runtime.State.replaceObject] at found'
    rw [CertiLean.Runtime.Heap.insert_self] at found'
    cases found'
    cases payload'
    refine ⟨values ++ [x], ⟨fields', by simp [length], fun i hi => ?_,
      fun _ => ⟨by rw [access]; exact writable.1,
        fun i hi => by rw [access]; exact writable.2 i hi⟩,
      fun one => by rw [kept]; exact counted one⟩, fun i he hv => ?_⟩
    · by_cases old : i < values.length
      · rw [below i (length ▸ old), List.getElem_append_left old]
        exact slots i old
      · have atEnd : i = values.length := by simp at hi; omega
        subst atEnd
        rw [List.getElem_concat_length rfl, length]
        exact last
    · by_cases old : i < elements.length
      · rw [List.getElem_append_left old, List.getElem_append_left (by omega)]
        exact elementsRelated i old (by omega)
      · have atEnd : i = elements.length := by simp at he; omega
        subst atEnd
        rw [List.getElem_concat_length rfl, List.getElem_concat_length (by omega)]
        exact pushed
  · obtain ⟨values', array, related'⟩ :=
      tie address object size capacity elements' (lookup found' here) payload'
    exact ⟨values', array.ofAgreesAt (agree _ (apart (lookup found' here) here)), related'⟩

/-- **The call step of `Array.mkEmpty` and `Array.emptyWithCapacity`.** At every runtime that
includes the contract of `lean_mk_empty_array_with_capacity` (`ContractLayer.IncludesOf`), every
source step of `ArrayOp.mkEmpty` or `ArrayOp.emptyWithCapacity` on the erased type argument `t`
and `arguments` from `state` to `finalState` with a result that satisfies `resultTyped` has an
`ExternalCallRunAt GatedCountedTie` of `lean_mk_empty_array_with_capacity` on `arguments`, at every list
of parameter types: from every memory related to `state` with its arrays and strings tied, the
runtime call allocates the empty array at the next block, and in a world with one more address,
mapped to that block (`AllocationStateRelation.allocateFresh`), the result is related to the
pointer, the arrays of `finalState`, the new one included, are tied, and so are its strings
(`StringCall.StringTie.allocate`). -/
theorem empty_callRunAt [ObjectReading] {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {counts strings thunks : Prop}
    {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.arrayEmptyEntry] runtime ghost)
    {op : ArrayOp} (empty : op = .mkEmpty ∨ op = .emptyWithCapacity)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {t : CertiLean.Runtime.Value} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step op (t :: arguments) state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie counts strings thunks) program runtime projectionIds
      Contract.arrayEmptyEntry.external
      parameterTypes resultTyped arguments state finalState result := by
  intro reserved allocation memory argumentValues relation ⟨⟨tie, strings⟩, counts⟩ reservedValid
    related _casted
  obtain ⟨_, c, same, fits, allocated⟩ : ∃ t' c, t :: arguments = [t', .tagged c] ∧
      CertiLean.Source.Model.CapacityFits c ∧
      (finalState, result) = state.allocate (CertiLean.Source.Model.arrayObject c []) := by
    rcases empty with rfl | rfl <;> exact step
  obtain rfl : arguments = [.tagged c] := (List.cons.inj same).2
  obtain rfl : finalState = (state.allocate (CertiLean.Source.Model.arrayObject c [])).1 :=
    congrArg Prod.fst allocated
  obtain rfl : result = (state.allocate (CertiLean.Source.Model.arrayObject c [])).2 :=
    congrArg Prod.snd allocated
  obtain ⟨word, rfl, boxed⟩ : ∃ word, argumentValues = [word] ∧
      allocation.ValueRelation (.tagged c) word := by
    cases related with
    | cons head rest => cases rest; exact ⟨_, rfl, head⟩
  obtain ⟨representation, -⟩ := boxed
  obtain ⟨small, rfl⟩ : c < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 ∧
      word = .long (taggedWord c) := by
    cases representation with
    | tagged _ small => exact ⟨small, rfl⟩
  have fits' : arrayDataOffset + 8 * c < UInt64.size := by
    unfold CertiLean.Source.Model.CapacityFits at fits
    unfold arrayDataOffset
    exact fits
  obtain ⟨finalMemory, allocation_eq, fields, counted, writable, validNew⟩ :=
    arrayAllocationMemory_exists memory fits'
  have preservation := Contract.arrayAllocationMemory_preservesExistingBlocks allocation_eq
  have notReserved : ¬ reserved memory.nextBlock := fun reservedBlock => by
    have stale := reservedValid _ reservedBlock
    unfold Memory.State.validBlock at stale
    omega
  obtain ⟨later, extension, -, mapped, laterRelation, pointer⟩ :=
    relation.allocateFresh preservation (Nat.le_refl _) validNew notReserved
      (CertiLean.Source.Model.arrayObject c [])
      (CertiLean.Source.Model.ArrayOp.arrayObject_valid (Nat.zero_le _)
        (fun _ member => nomatch member))
      (fun _ _ _ => by simp [CertiLean.Source.Model.arrayObject])
  have one_eq : (1 : Int32).toUInt32 = Word32.one := by decide
  refine ⟨_, _, finalMemory, later, includes.call (.entry (List.mem_singleton_self _) rfl rfl
    ⟨c, rfl, small, fits', allocation_eq, rfl⟩), extension,
    preservation.preservesReservedBlocks reservedValid, laterRelation,
    ⟨⟨fun address object size capacity elements found payload => ?_,
      fun used => ⟨(strings used).1.allocate relation preservation extension
        (fun _ _ _ _ same => by cases same),
        fun thunked => ((strings used).2 thunked).allocate relation preservation extension
          fun _ _ same => by cases same⟩⟩,
      fun held => (counts held).allocateAt relation extension preservation
        ⟨1, by unfold DecRef.CountAt; rw [mapped, one_eq]; exact counted,
          show CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) 1 from
            ⟨by decide, by decide⟩⟩
        (show 1 + 0 < 2 ^ 31 by decide)
        (by rw [mapped]; exact arrayAllocationMemory_countWritable allocation_eq)⟩,
    pointer, typed⟩
  by_cases fresh : address = state.next
  · subst fresh
    rw [CertiLean.Runtime.State.allocate_lookup] at found
    cases found
    cases payload
    refine ⟨[], ?_, fun _ he => absurd he (Nat.not_lt_zero _)⟩
    rw [relation.sourceNext_eq, mapped]
    exact ⟨fields, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => writable,
      fun _ => counted⟩
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address fresh] at found
    exact tie.preserveTarget relation preservation extension address object size capacity
      elements found payload

/-- **The call step of `Array.replicate`.** At every runtime that includes the contract of
`lean_mk_array` (`ContractLayer.IncludesOf`), every source step of `ArrayOp.replicate` on the
erased type argument `t` and `arguments` (a tagged size `n` and an object element `v`) from `state`
to `finalState` with a result that satisfies `resultTyped` has an `ExternalCallRunAt (GatedCountedTie
True strings)` of `lean_mk_array` on `arguments`, at every list of parameter types: from every
memory related to `state` with its arrays and strings tied and its counts ready, the runtime call
allocates the array of `n` copies of the word of `v` at the next block (`arrayLiteral_exists`),
and in a world with one more address, mapped to that block
(`AllocationStateRelation.allocateFresh`), the result is related to the pointer, the arrays of the
allocated state, the new one included, are tied, so are its strings (`StringCall.StringTie.allocate`) and its counts
(`CountsReady.allocateAt`); at a heap `v` the counts give the count word of its block and the
write of `lean_inc_ref_n(v, n - 1)`, which keeps the relation, the tie and the counts
(`AllocationStateRelation.increment`, `RouteTie.increment`, `CountsReady.increment_zero`). -/
theorem replicate_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {strings thunks : Prop}
    {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.arrayReplicateEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {t : CertiLean.Runtime.Value} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .replicate (t :: arguments) state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie True strings thunks) program runtime projectionIds
      Contract.arrayReplicateEntry.external
      parameterTypes resultTyped arguments state finalState result := by
  intro reserved allocation memory argumentValues relation ⟨⟨tie, stringTie⟩, counts⟩ reservedValid
    related _casted
  obtain ⟨_, n, v, middle, same, fits, object, bound, allocated, increment⟩ := step
  obtain rfl : arguments = [.tagged n, v] := (List.cons.inj same).2
  obtain rfl : middle = (state.allocate
      (CertiLean.Source.Model.arrayObject n (List.replicate n v))).1 :=
    congrArg Prod.fst allocated
  obtain rfl : result = (state.allocate
      (CertiLean.Source.Model.arrayObject n (List.replicate n v))).2 :=
    congrArg Prod.snd allocated
  obtain ⟨sizeWord, elementWord, rfl, sized, element⟩ : ∃ sizeWord elementWord,
      argumentValues = [sizeWord, elementWord] ∧ allocation.ValueRelation (.tagged n) sizeWord ∧
        allocation.ValueRelation v elementWord := by
    cases related with
    | cons head rest =>
        cases rest with
        | cons head' rest' => cases rest'; exact ⟨_, _, rfl, head, head'⟩
  obtain ⟨small, rfl⟩ : n < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 ∧
      sizeWord = .long (taggedWord n) := by
    cases sized.representation with
    | tagged _ small => exact ⟨small, rfl⟩
  have fits' : arrayDataOffset + 8 * n < UInt64.size := by
    unfold CertiLean.Source.Model.CapacityFits at fits
    unfold arrayDataOffset
    exact fits
  have canonical : ∀ y ∈ List.replicate n elementWord,
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) y := by
    intro y member
    rw [List.eq_of_mem_replicate member]
    cases v with
    | tagged k =>
        cases element.representation with
        | tagged _ _ => trivial
    | heap b =>
        rw [(EmbeddedValueRelation.heap_iff.mp element).2]
        trivial
    | scalar _ => exact False.elim object
  obtain ⟨allocatedMemory, pushed, allocation_eq, pushes, holds, validNew, fields, counted,
      writable⟩ := Contract.arrayLiteral_exists memory (List.replicate n elementWord)
    (by rw [List.length_replicate]; exact fits') canonical
  rw [List.length_replicate] at allocation_eq fields writable
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    unfold Memory.State.validBlock
    omega
  have preservation := pushes.preservesExistingBlocks fresh
    (Contract.arrayAllocationMemory_preservesExistingBlocks allocation_eq)
  have countWritable : pushed.validAccess .int32 memory.nextBlock 0 .writable = true := by
    rw [pushes.validAccess]
    exact arrayAllocationMemory_countWritable allocation_eq
  have notReserved : ¬ reserved memory.nextBlock := fun reservedBlock => by
    have stale := reservedValid _ reservedBlock
    unfold Memory.State.validBlock at stale
    omega
  obtain ⟨later, extension, -, mapped, laterRelation, pointer⟩ :=
    relation.allocateFresh preservation (Nat.le_refl _) validNew notReserved
      (CertiLean.Source.Model.arrayObject n (List.replicate n v))
      (CertiLean.Source.Model.ArrayOp.arrayObject_valid (by simp)
        (fun _ member => by rw [List.eq_of_mem_replicate member]; exact object))
      (fun _ _ _ => by simp [CertiLean.Source.Model.arrayObject])
  have one_eq : (1 : Int32).toUInt32 = Word32.one := by decide
  have tied : GatedRouteTie strings thunks later
      (state.allocate (CertiLean.Source.Model.arrayObject n (List.replicate n v))).1 pushed := by
    refine ⟨fun address object size capacity elements found payload => ?_,
      fun used => ⟨(stringTie used).1.allocate relation preservation extension
        (fun _ _ _ _ same => by cases same),
        fun thunked => ((stringTie used).2 thunked).allocate relation preservation extension
          fun _ _ same => by cases same⟩⟩
    by_cases fresh : address = state.next
    · subst fresh
      rw [CertiLean.Runtime.State.allocate_lookup] at found
      cases found
      cases payload
      refine ⟨List.replicate n elementWord, ?_, fun i he hv => ?_⟩
      · rw [relation.sourceNext_eq, mapped]
        have array := ArrayBlock.of_rep (references := .singleThreaded 1) holds
          (by rw [List.length_replicate]; exact fields) writable counted
        rw [List.length_replicate] at array ⊢
        exact array
      · rw [List.getElem_replicate, List.getElem_replicate]
        exact element.transport extension
    · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address fresh] at found
      exact tie.preserveTarget relation preservation extension address object size capacity
        elements found payload
  have ready : CountsReady 0 later
      (state.allocate (CertiLean.Source.Model.arrayObject n (List.replicate n v))).1 pushed :=
    (counts trivial).allocateAt relation extension preservation
    ⟨1, by unfold DecRef.CountAt; rw [mapped, one_eq]; exact counted,
      show CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) 1 from
        ⟨by decide, by decide⟩⟩
    (show 1 + 0 < 2 ^ 31 by decide)
    (by rw [mapped]; exact countWritable)
  cases increment with
  | taggedChecked k =>
      obtain ⟨smallK, rfl⟩ :
          k < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 ∧
            elementWord = .long (taggedWord k) := by
        cases element.representation with
        | tagged _ small => exact ⟨small, rfl⟩
      exact ⟨_, _, pushed, later, includes.call (.entry (List.mem_singleton_self _) rfl rfl
        ⟨n, _, allocatedMemory, pushed, rfl, small, fits', allocation_eq, pushes,
          Or.inl ⟨k, smallK, rfl, rfl⟩, rfl⟩), extension,
        preservation.preservesReservedBlocks reservedValid, laterRelation,
        ⟨tied, fun _ => ready⟩, pointer, typed⟩
  | @heap object' b _ _ _ lookup =>
      obtain ⟨positive, room⟩ : 0 < n ∧ n - 1 ≤ 0x10000 := by
        rcases bound with ⟨_, same⟩ | bound
        · cases same
        · exact bound
      obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp (element.transport extension)
      obtain ⟨⟨rc, count, countEncodes⟩, -, countWritable'⟩ := ready b object' lookup
      obtain ⟨finalMemory, effect⟩ :=
        RefCountRuntimeLayer.exists_incrementMemory_of_encodes (n := USize.ofNat (n - 1)) count
          countEncodes countWritable'
      have target : IncrementTarget later (.heap b) (USize.ofNat (n - 1)) pushed finalMemory :=
        effect
      have toNat : (USize.ofNat (n - 1)).toNat = n - 1 := USize.toNat_ofNat_of_lt_32 (by omega)
      have smallCount : USize.ofNat (n - 1) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
        rw [USize.le_iff_toNat_le, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX, toNat]
        exact room
      have counted' : CertiLean.Runtime.Increment (.heap b) (USize.ofNat (n - 1)).toNat true
          false (state.allocate
            (CertiLean.Source.Model.arrayObject n (List.replicate n (.heap b)))).1
          ((state.allocate
            (CertiLean.Source.Model.arrayObject n (List.replicate n (.heap b)))).1.replaceObject
              b (object'.withReferences (object'.header.references.increment (n - 1)))) := by
        rw [toNat]
        exact .heap lookup
      have routed := tied.increment laterRelation lookup
        (fun _ _ _ _ => (laterRelation.sourceWellFormed.validObjects b object' lookup).1) effect
      rw [toNat] at routed
      exact ⟨_, _, finalMemory, later, includes.call (.entry (List.mem_singleton_self _) rfl rfl
        ⟨n, _, allocatedMemory, pushed, rfl, small, fits', allocation_eq, pushes,
          Or.inr ⟨_, rfl, positive, effect⟩, rfl⟩), extension,
        (preservation.preservesReservedBlocks reservedValid).trans
          (IncrementTarget.preservesReservedBlocks laterRelation.avoidsReserved
            (fun _ same => by cases same; exact laterRelation.heapAddressBelow lookup) target),
        laterRelation.increment smallCount counted' target,
        ⟨routed, fun _ => ready.increment_zero laterRelation smallCount counted' target⟩,
        pointer, typed⟩

/-- **The external call step of `String.extract` and `String.Pos.Raw.extract`.** At every runtime
that includes the contract `Contract.stringExtractEntry symbol` of a C function `symbol`
(`ContractLayer.IncludesOf`; `lean_string_utf8_extract_fast` and `lean_string_utf8_extract`), every
source step of `ArrayOp.extract` (the step of `ArrayOp.rawExtract` too) on `arguments` from `state`
to `finalState` with a result that satisfies `resultTyped` has an `ExternalCallRunAt (GatedCountedTie
counts strings)` of `symbol` on `arguments`, at every list of parameter types, every premise
`counts` and every premise `strings` that holds (`used`): from every memory related to `state` with
its arrays and strings tied, the runtime call allocates a fresh string object of `text.extract start
stop` at the next block (`Contract.stringExtractFast_fresh`), and in a world with one more address,
mapped to that block (`AllocationStateRelation.allocateFresh`), the result is related to the
pointer, the arrays of `finalState` are tied (the new object is no array) and so are its strings,
the new one included (`StringCall.StringTie.allocateString`), and at `counts` the counts too
(`CountsReady.allocateAt`). -/
theorem extractExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {counts strings thunks : Prop}
    {ghost : MpzGhost}
    {symbol : String} (used : strings)
    (includes : ContractLayer.IncludesOf [Contract.stringExtractEntry symbol] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .extract arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie counts strings thunks) program runtime projectionIds
      (Contract.stringExtractEntry symbol).external parameterTypes resultTyped arguments state
      finalState result := by
  intro reserved allocation memory argumentValues relation ⟨⟨tie, strings⟩, counts⟩ reservedValid
    related _casted
  obtain ⟨a, o, size, capacity, length, bytes, text, b, e, rfl, found, payload, encoded, smallB,
    smallE, start, stop, rfl, rfl, allocated⟩ := step
  obtain rfl : finalState = (state.allocate
      (CertiLean.Runtime.HeapObject.initialString (text.extract start stop))).1 :=
    congrArg Prod.fst allocated
  obtain rfl : result = (state.allocate
      (CertiLean.Runtime.HeapObject.initialString (text.extract start stop))).2 :=
    congrArg Prod.snd allocated
  obtain ⟨target, word, word', rfl, pointer, boxed, boxed'⟩ : ∃ target word word',
      argumentValues = [target, word, word'] ∧ allocation.ValueRelation (.heap a) target ∧
        allocation.ValueRelation (.tagged start.offset.byteIdx) word ∧
        allocation.ValueRelation (.tagged stop.offset.byteIdx) word' := by
    cases related with
    | cons head rest =>
        cases rest with
        | cons head' rest' =>
            cases rest' with
            | cons head'' rest'' => cases rest''; exact ⟨_, _, _, rfl, head, head', head''⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain ⟨representation, -⟩ := boxed
  obtain rfl : word = .long (taggedWord start.offset.byteIdx) := by
    cases representation with
    | tagged _ _ => rfl
  obtain ⟨representation', -⟩ := boxed'
  obtain rfl : word' = .long (taggedWord stop.offset.byteIdx) := by
    cases representation' with
    | tagged _ _ => rfl
  obtain ⟨text', encoded', holds⟩ :=
    (strings used).1 a o size capacity length bytes found payload
  have sameText : text' = text :=
    CertiLean.Runtime.stringRuntimeBytes_inj.mp (encoded'.trans encoded.symm)
  subst text'
  replace holds := ObjectReading.object holds
  have valid := relation.heapBlockValid found
  obtain ⟨finalMemory, allocation_eq⟩ := Contract.stringExtractFast_memory start stop holds valid
  have preservation := stringAllocationMemory_preservesExistingBlocks allocation_eq
  have fresh := Contract.stringExtractFast_fresh holds valid allocation_eq
  have notReserved : ¬ reserved memory.nextBlock := fun reservedBlock => by
    have stale := reservedValid _ reservedBlock
    unfold Memory.State.validBlock at stale
    omega
  obtain ⟨later, extension, -, mapped, laterRelation, resultPointer⟩ :=
    relation.allocateFresh preservation (Nat.le_refl _)
      (stringAllocationMemory_objectAllocationMemory allocation_eq).freshBlockValid notReserved
      (CertiLean.Runtime.HeapObject.initialString (text.extract start stop))
      (CertiLean.Runtime.HeapObject.initialString_valid _)
      (fun _ _ _ => by simp [CertiLean.Runtime.HeapObject.initialString])
  have one_eq : (1 : Int32).toUInt32 = Word32.one := by decide
  refine ⟨_, _, finalMemory, later, includes.call (.entry (List.mem_singleton_self _) rfl rfl
    ⟨_, text, start, stop, rfl, holds, valid, smallB, smallE, allocation_eq, rfl⟩), extension,
    preservation.preservesReservedBlocks reservedValid, laterRelation,
    ⟨⟨fun address object size capacity elements found payload => ?_,
      fun _ => ⟨(strings used).1.allocateString relation preservation extension mapped fresh.1,
        fun thunked => ((strings used).2 thunked).allocate relation preservation extension
          fun _ _ same => by cases same⟩⟩,
      fun held => (counts held).allocateAt relation extension preservation
        ⟨1, by
          unfold DecRef.CountAt
          rw [mapped, one_eq]
          exact (stringAllocationMemory_headerReads allocation_eq).1,
          show CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) 1 from
            ⟨by decide, by decide⟩⟩
        (show 1 + 0 < 2 ^ 31 by decide)
        (by
          rw [mapped]
          exact CertiLean.Source.Claim.stringAllocationMemory_countWritable allocation_eq)⟩,
    resultPointer, typed⟩
  by_cases isFresh : address = state.next
  · subst isFresh
    rw [CertiLean.Runtime.State.allocate_lookup] at found
    cases found
    simp [CertiLean.Runtime.HeapObject.initialString] at payload
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address isFresh] at found
    exact tie.preserveTarget relation preservation extension address object size capacity
      elements found payload

/-- **The external call that reads one array.** At every runtime that includes the contract `entry`
(`ContractLayer.IncludesOf`), whose rule admits the C value `value` in the same memory on the
pointer to every block with the array fields of size `n` and capacity `c`, the source call on the
single argument `.heap a` of such an array object, from `state` back to `state` with a result
`result` related to `value` and satisfying `resultTyped`, has an `ExternalCallRunAt good` of `entry`
at every list of parameter types and every invariant `good` of the world that gives the array tie
(`arrays`; `GatedCountedTie`, or `RouteTie`): the array tie gives the pointer and the fields of the block
of `a`, and the runtime call returns `value` in the same memory and the same world. -/
theorem arrayReadExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (arrays : ∀ {allocation state memory}, good allocation state memory →
      ArrayTie allocation state memory)
    {entry : Contract.Entry} (includes : ContractLayer.IncludesOf [entry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} {a} {o} {n c} {elements}
    (arguments_eq : arguments = [.heap a])
    (found : state.heap a = some o) (payload : o.payload = .array n c elements) (value : Value)
    (rule : ∀ memory block, ArrayFields memory block n c →
      entry.rule ghost [.pointer block Offset.zero] memory value memory)
    (relatedResult : ∀ allocation : BlockAllocation, allocation.ValueRelation result value)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds entry.external
      parameterTypes resultTyped arguments state state result := by
  intro reserved allocation memory argumentValues relation tie _reservedValid related _casted
  subst arguments_eq
  obtain ⟨target, rfl, pointer⟩ : ∃ target, argumentValues = [target] ∧
      allocation.ValueRelation (.heap a) target := by
    cases related with
    | cons head rest => cases rest; exact ⟨_, rfl, head⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain ⟨_, array, -⟩ := arrays tie a o n c elements found payload
  exact ⟨_, _, memory, allocation, includes.call (.entry (List.mem_singleton_self _) rfl rfl
    (rule memory _ array.1)), BlockAllocation.Extends.refl allocation,
    Memory.State.PreservesReservedBlocks.refl _ _, relation, tie, relatedResult allocation, typed⟩

/-- **The external call that reads one slot of an array.** At every runtime that includes the
contract `entry` (`ContractLayer.IncludesOf`), whose rule admits, on every list of C values as long
as `pre`, the pointer to every block with the array fields of size `n` and capacity `c` and the C
value `word`, the word of the slot of `i` in the same memory, the source call on the values `pre`,
`.heap a` of such an array object and an index value `index` that is related only to `word`, from
`state` back to `state` with the element `i < n` of the array as its result, satisfying
`resultTyped`, has an `ExternalCallRunAt good` of `entry` at every list of parameter types and every
invariant `good` of the world that gives the array tie (`arrays`; `GatedCountedTie`, or `RouteTie`): the
array tie gives the pointer, the fields and the slots of the block of `a` and relates the word of
the slot to the element, and the runtime call returns it in the same memory and the same world. -/
theorem arraySlotExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (arrays : ∀ {allocation state memory}, good allocation state memory →
      ArrayTie allocation state memory)
    {entry : Contract.Entry} (includes : ContractLayer.IncludesOf [entry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {a} {o} {n c : Nat}
    {elements : List CertiLean.Runtime.Value} (found : state.heap a = some o)
    (payload : o.payload = .array n c elements) {i : Nat} (below : i < n)
    (got : elements[i]? = some result) (pre : List CertiLean.Runtime.Value)
    (index : CertiLean.Runtime.Value) (word : Value)
    (indexWord : ∀ (allocation : BlockAllocation) target,
      allocation.ValueRelation index target → target = word)
    (rule : ∀ memory block slot (firsts : List Value), firsts.length = pre.length →
      ArrayFields memory block n c →
      memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) = some slot →
        entry.rule ghost (firsts ++ [.pointer block Offset.zero, word]) memory slot memory)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds entry.external
      parameterTypes resultTyped (pre ++ [.heap a, index]) state state result := by
  intro reserved allocation memory argumentValues relation tie _reservedValid related _casted
  obtain ⟨firsts, target, target', sameLength, rfl, pointer, indexed⟩ : ∃ firsts target target',
      firsts.length = pre.length ∧ argumentValues = firsts ++ [target, target'] ∧
        allocation.ValueRelation (.heap a) target ∧ allocation.ValueRelation index target' := by
    clear relation tie _reservedValid _casted rule
    induction pre generalizing argumentValues with
    | nil =>
        cases related with
        | cons head rest =>
            cases rest with
            | cons head' rest' => cases rest'; exact ⟨[], _, _, rfl, rfl, head, head'⟩
    | cons _ _ ih =>
        cases related with
        | cons _ rest =>
            obtain ⟨firsts, target, target', same, rfl, pointer, indexed⟩ := ih _ rest
            exact ⟨_ :: firsts, target, target', by simp [same], rfl, pointer, indexed⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain rfl := indexWord allocation _ indexed
  obtain ⟨slotValues, ⟨fields, length, slots, -, -⟩, elementsRelated⟩ :=
    arrays tie a o n c elements found payload
  obtain ⟨he, rfl⟩ := List.getElem?_eq_some_iff.mp got
  have hv : i < slotValues.length := length ▸ below
  exact ⟨_, _, memory, allocation, includes.call (.entry (List.mem_singleton_self _) rfl rfl
    (rule memory _ _ firsts sameLength fields (slots i hv))),
    BlockAllocation.Extends.refl allocation, Memory.State.PreservesReservedBlocks.refl _ _,
    relation, tie, elementsRelated i he hv, typed⟩

/-- **The external call step of `Array.getInternalBorrowed`.** At every runtime that includes the
contract of `lean_array_fget_borrowed` (`ContractLayer.IncludesOf`), every source step of
`ArrayOp.getBorrowed` on `values` from `state` to `finalState` with a result that satisfies
`resultTyped` has an `ExternalCallRunAt good` of `lean_array_fget_borrowed` on the values at the
arguments that the C call passes (`presentBy`: the array and the boxed index, without the erased
type and proof arguments), at every list of parameter types and every invariant `good` of the world
that gives the array tie (`arrays`; `GatedCountedTie`, or `RouteTie`): from every memory related to
`state` in a world of `good`, the runtime call returns the word of the slot of the index, which the
array tie relates to the element, in the same memory and the same world
(`arraySlotExternal_callRunAt` at the boxed index). -/
theorem getBorrowedExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (arrays : ∀ {allocation state memory}, good allocation state memory →
      ArrayTie allocation state memory)
    (includes : ContractLayer.IncludesOf [Contract.arrayGetBorrowedEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .getBorrowed values state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds
      Contract.arrayGetBorrowedEntry.external parameterTypes resultTyped
      (presentBy (ArrayOp.dropped .getBorrowed) values) state finalState result := by
  obtain ⟨_, a, o, n, c, elements, i, _, rfl, found, payload, below, got, -, rfl⟩ := step
  exact arraySlotExternal_callRunAt arrays includes found payload below got [] (.tagged i)
    (.long (taggedWord i))
    (fun _ _ related => by obtain ⟨representation, -⟩ := related; cases representation; rfl)
    (fun _ _ _ _ same fields loaded => by
      obtain rfl := List.eq_nil_of_length_eq_zero same
      exact ⟨_, n, c, i, rfl, fields, below, rfl, loaded⟩) typed

/-- **The external call step of `Array.ugetBorrowed`.** At every runtime that includes the contract
of `lean_array_uget_borrowed` (`ContractLayer.IncludesOf`), every source step of
`ArrayOp.ugetBorrowed` on `values` from `state` to `finalState` with a result that satisfies
`resultTyped` has an `ExternalCallRunAt good` of `lean_array_uget_borrowed` on the values at the
arguments that the C call passes (`presentBy`: the array and the `USize` index, without the erased
type and proof arguments), at every list of parameter types and every invariant `good` of the world
that gives the array tie (`arrays`; `GatedCountedTie`, or `RouteTie`): from every memory related to
`state` in a world of `good`, the runtime call returns the word of the slot of the word of the
index, which the array tie relates to the element, in the same memory and the same world
(`arraySlotExternal_callRunAt` at the `USize` index). -/
theorem ugetBorrowedExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (arrays : ∀ {allocation state memory}, good allocation state memory →
      ArrayTie allocation state memory)
    (includes : ContractLayer.IncludesOf [Contract.arrayUgetBorrowedEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .ugetBorrowed values state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds
      Contract.arrayUgetBorrowedEntry.external parameterTypes resultTyped
      (presentBy (ArrayOp.dropped .ugetBorrowed) values) state finalState result := by
  obtain ⟨_, a, o, n, c, elements, w, _, rfl, found, payload, below, got, -, rfl⟩ := step
  exact arraySlotExternal_callRunAt arrays includes found payload below got []
    (.scalar (.usize w)) (.long w)
    (fun _ _ related => by obtain ⟨representation, -⟩ := related; cases representation; rfl)
    (fun _ _ _ _ same fields loaded => by
      obtain rfl := List.eq_nil_of_length_eq_zero same
      exact ⟨_, n, c, w, rfl, fields, below, rfl, loaded⟩) typed

/-- **The external call step of `Array.get!InternalBorrowed`.** At every runtime that includes the
contract of `lean_array_get_borrowed` (`ContractLayer.IncludesOf`), every source step of
`ArrayOp.getBangBorrowed` on `values` from `state` to `finalState` with a result that satisfies
`resultTyped` has an `ExternalCallRunAt good` of `lean_array_get_borrowed` on the values at the
arguments that the C call passes (`presentBy`: the default value, the array and the boxed index,
without the erased type argument), at every list of parameter types and every invariant `good` of
the world that gives the array tie (`arrays`; `GatedCountedTie`, or `RouteTie`): from every memory
related to `state` in a world of `good`, the runtime call returns the word of the slot of the index
below the size, which the array tie relates to the element, in the same memory and the same world
(`arraySlotExternal_callRunAt` after the default value, at the boxed index). -/
theorem getBangBorrowedExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (arrays : ∀ {allocation state memory}, good allocation state memory →
      ArrayTie allocation state memory)
    (includes : ContractLayer.IncludesOf [Contract.arrayGetBangBorrowedEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .getBangBorrowed values state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds
      Contract.arrayGetBangBorrowedEntry.external parameterTypes resultTyped
      (presentBy (ArrayOp.dropped .getBangBorrowed) values) state finalState result := by
  obtain ⟨_, a, o, n, c, elements, i, d, rfl, found, payload, below, got, -, rfl⟩ := step
  exact arraySlotExternal_callRunAt arrays includes found payload below got [d] (.tagged i)
    (.long (taggedWord i))
    (fun _ _ related => by obtain ⟨representation, -⟩ := related; cases representation; rfl)
    (fun _ _ _ _ same fields loaded => by
      obtain ⟨first, rfl⟩ := List.length_eq_one_iff.mp same
      exact ⟨first, _, rfl, _, n, c, i, rfl, fields, below, rfl, loaded⟩) typed

/-- **The external call that stores into one slot of an exclusive array.** At every runtime that
includes the contract `entry` (`ContractLayer.IncludesOf`), whose rule admits the in-place stores
of `Contract.ArraySetInPlace word` at a word `word` of the indices that `unword` reads back, the
source call on `.heap a` of an exclusive array object of size `n` and capacity `c`, an index value
`index` that is related only to `word i` for `i < n` whose old element is a scalar object, and an
object `v`, from `state` to the state that replaces the element `i` by `v`, with the array as its
result, satisfying `resultTyped`, has an `ExternalCallRunAt GatedCountedTie` of `entry` at every list
of parameter types: from every memory related to `state` with its arrays and strings tied, the
runtime call stores the word of `v` into the slot of `i` and returns the array, related to the
result, in a memory related to the final state with its arrays and strings tied, in the same
world: the store changes only the block of the array, which is no string
(`StringCall.StringTie.replaceObject`). -/
theorem arrayStoreExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {counts strings thunks : Prop}
    {ghost : MpzGhost}
    {entry : Contract.Entry} (includes : ContractLayer.IncludesOf [entry] runtime ghost)
    {word : Nat → UInt64} {unword : UInt64 → Nat}
    (unboxed : ∀ i, i < Source.Model.bound → unword (word i) = i)
    (rule : ∀ arguments memory result finalMemory,
      Contract.ArraySetInPlace word arguments memory result finalMemory →
        entry.rule ghost arguments memory result finalMemory)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State} {a} {o} {n c : Nat}
    {elements : List CertiLean.Runtime.Value} {i k : Nat} {v : CertiLean.Runtime.Value}
    (wellFormedOf : state.WellFormed RuntimeLimits.lean64 →
      (state.replaceObject a { o with payload := .array n c (elements.set i v) }).WellFormed
        RuntimeLimits.lean64)
    (found : state.heap a = some o) (exclusive : o.header.references = .singleThreaded 1)
    (payload : o.payload = .array n c elements) (below : i < n)
    (old : elements[i]? = some (.tagged k)) (isObject : v.IsObject)
    (index : CertiLean.Runtime.Value)
    (indexWord : ∀ (allocation : BlockAllocation) target,
      allocation.ValueRelation index target → target = .long (word i))
    (typed : resultTyped (.heap a)) :
    ExternalCallRunAt (GatedCountedTie counts strings thunks) program runtime projectionIds
      entry.external parameterTypes resultTyped [.heap a, index, v] state
      (state.replaceObject a { o with payload := .array n c (elements.set i v) }) (.heap a) := by
  intro reserved allocation memory argumentValues relation ⟨⟨tie, strings⟩, counts⟩ _reservedValid
    related _casted
  have wellFormed := wellFormedOf relation.sourceWellFormed
  obtain ⟨target, w, x, rfl, pointer, indexed, stored⟩ : ∃ target w x,
      argumentValues = [target, w, x] ∧ allocation.ValueRelation (.heap a) target ∧
        allocation.ValueRelation index w ∧ allocation.ValueRelation v x := by
    cases related with
    | cons head rest =>
        cases rest with
        | cons second rest' =>
            cases rest' with
            | cons third last => cases last; exact ⟨_, _, _, rfl, head, second, third⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain rfl := indexWord allocation _ indexed
  obtain ⟨slotValues, ⟨fields, length, slots, writable, counted⟩, elementsRelated⟩ :=
    tie a o n c elements found payload
  have writable := writable fun _ none => nomatch exclusive.symm.trans none
  obtain ⟨he, oldElement⟩ := List.getElem?_eq_some_iff.mp old
  have hv : i < slotValues.length := length ▸ below
  have oldSlot : slotValues[i] = .long (taggedWord k) := by
    have oldRelated := elementsRelated i he hv
    rw [oldElement] at oldRelated
    obtain ⟨oldRepresentation, -⟩ := oldRelated
    generalize slotValues[i] = slot at oldRepresentation ⊢
    cases oldRepresentation with
    | tagged _ _ => rfl
  have canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x := by
    cases stored.representation <;>
      first | trivial | simp [CertiLean.Runtime.Value.IsObject] at isObject
  obtain ⟨_, finalMemory, -, call⟩ := Contract.arraySet_model unboxed fields below
    (counted exclusive) (by rw [slots i hv, oldSlot]) canonical
    (writable.2 i (by have := fields.2.2.2.1; omega))
  obtain ⟨rfl, fields', kept, access, others, last, frontier, agree⟩ :=
    call.after unboxed fields below
  have apart : ∀ {address object}, state.heap address = some object → address ≠ a →
      allocation.embedding address ≠ allocation.embedding a :=
    fun lookup ne same => ne (allocation.embedding.injective_below
      (relation.heapAddressBelow lookup) (relation.heapAddressBelow found) same)
  have lookup : ∀ {address object}, (state.replaceObject a
      { o with payload := .array n c (elements.set i v) }).heap address = some object →
      address ≠ a → state.heap address = some object := fun lookup ne => by
    dsimp only [CertiLean.Runtime.State.replaceObject] at lookup
    rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ ne] at lookup
  refine ⟨_, _, finalMemory, allocation, includes.call (.entry (List.mem_singleton_self _) rfl rfl
    (rule _ _ _ _ call)), BlockAllocation.Extends.refl allocation,
    ⟨by rw [frontier]; exact Nat.le_refl _, fun block reservedBlock => agree block fun same =>
      relation.heapBlock_not_reserved found (same ▸ reservedBlock)⟩,
    { sourceNext_eq := relation.sourceNext_eq
      targetNext_eq := by rw [frontier]; exact relation.targetNext_eq
      sourceWellFormed := wellFormed
      avoidsReserved := relation.avoidsReserved
      constructors := fun address object objectFields usizeFields scalarBytes found' payload' => by
        by_cases here : address = a
        · subst here
          dsimp only [CertiLean.Runtime.State.replaceObject] at found'
          rw [CertiLean.Runtime.Heap.insert_self] at found'
          cases found'
          cases payload'
        · exact (relation.constructors address object objectFields usizeFields scalarBytes
            (lookup found' here) payload').ofAgreesAt frontier
            (agree _ (apart (lookup found' here) here)) },
    ⟨⟨fun address object size capacity elements' found' payload' => ?_,
      fun used => ⟨(strings used).1.replaceObject relation found
        (fun _ _ _ _ same => by cases same) agree,
        fun thunked => ((strings used).2 thunked).replaceObject relation found
          (fun _ _ same => by cases same) agree⟩⟩,
      fun held => (counts held).replaceObject_kept relation found rfl kept (access _ _ _) agree⟩,
    pointer, typed⟩
  by_cases here : address = a
  · subst here
    dsimp only [CertiLean.Runtime.State.replaceObject] at found'
    rw [CertiLean.Runtime.Heap.insert_self] at found'
    cases found'
    cases payload'
    refine ⟨slotValues.set i x, ⟨fields', by simp [length], fun j hj => ?_,
      fun _ => ⟨by rw [access]; exact writable.1,
        fun j hj => by rw [access]; exact writable.2 j hj⟩,
      fun one => by rw [kept]; exact counted one⟩, fun j he' hv' => ?_⟩
    · by_cases same : j = i
      · subst same
        rw [last, List.getElem_set_self]
      · rw [others j same, List.getElem_set_ne (Ne.symm same)]
        exact slots j (by simpa using hj)
    · by_cases same : j = i
      · subst same
        rw [List.getElem_set_self, List.getElem_set_self]
        exact stored
      · rw [List.getElem_set_ne (Ne.symm same), List.getElem_set_ne (Ne.symm same)]
        exact elementsRelated j (by simpa using he') (by simpa using hv')
  · obtain ⟨values', array, related'⟩ :=
      tie address object size capacity elements' (lookup found' here) payload'
    exact ⟨values', array.ofAgreesAt (agree _ (apart (lookup found' here) here)), related'⟩


/-- **The external call step of `Array.set`.** At every runtime that includes the contract of
`lean_array_fset` (`ContractLayer.IncludesOf`), every source step of `ArrayOp.set` on `values`
from `state` to `finalState` with a result that satisfies `resultTyped` has an
`ExternalCallRunAt GatedCountedTie` of `lean_array_fset` on the values at the arguments that the C call
passes (`presentBy`: the array, the boxed index and the value, without the erased type and proof
arguments), at every list of parameter types: from every memory related to `state` with its
arrays and strings tied, the runtime call stores the value into the slot of the index of the
exclusive array, whose old word is the scalar object that the array tie relates to the old
element, and returns the array, related to the result, in a memory related to `finalState` with
its arrays and strings tied, in the same world (`arrayStoreExternal_callRunAt` at the boxed
index). -/
theorem setExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {counts strings thunks : Prop}
    {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.arraySetEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .set values state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie counts strings thunks) program runtime projectionIds
      Contract.arraySetEntry.external parameterTypes resultTyped
      (presentBy (ArrayOp.dropped .set) values) state finalState result := by
  have wellFormedOf := fun valid => ArrayOp.Step.wellFormed valid step
  obtain ⟨_, a, o, i, v, _, n, c, elements, k, rfl, found, exclusive, payload, below, old, isObject,
    rfl, rfl⟩ := step
  exact arrayStoreExternal_callRunAt (word := taggedWord) (unword := fun w => w.toNat / 2) includes
    (fun _ small => by rw [MpzGhost.taggedWord_toNat small]; omega)
    (fun _ _ _ _ call => call) wellFormedOf found exclusive payload below old isObject (.tagged i)
    (fun _ _ related => by
      obtain ⟨representation, -⟩ := related
      cases representation with
      | tagged _ _ => rfl)
    typed

/-- **The external call step of `Array.uset`.** At every runtime that includes the contract of
`lean_array_uset` (`ContractLayer.IncludesOf`), every source step of `ArrayOp.uset` on `values`
from `state` to `finalState` with a result that satisfies `resultTyped` has an
`ExternalCallRunAt GatedCountedTie` of `lean_array_uset` on the values at the arguments that the C call
passes (`presentBy`: the array, the `USize` index and the value, without the erased type and proof
arguments), at every list of parameter types: from every memory related to `state` with its
arrays and strings tied, the runtime call stores the value into the slot of the word of the index
of the exclusive array and returns the array, related to the result, in a memory related to
`finalState` with its arrays and strings tied, in the same world (`arrayStoreExternal_callRunAt`
at the `USize` index). -/
theorem usetExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {counts strings thunks : Prop}
    {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.arrayUsetEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .uset values state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie counts strings thunks) program runtime projectionIds
      Contract.arrayUsetEntry.external parameterTypes resultTyped
      (presentBy (ArrayOp.dropped .uset) values) state finalState result := by
  have wellFormedOf := fun valid => ArrayOp.Step.wellFormed valid step
  obtain ⟨_, a, o, w, v, _, n, c, elements, k, rfl, found, exclusive, payload, below, old, isObject,
    rfl, rfl⟩ := step
  exact arrayStoreExternal_callRunAt (word := UInt64.ofNat) (unword := UInt64.toNat) includes
    (fun _ small => UInt64.toNat_ofNat_of_lt' (by
      have : Source.Model.bound = 2 ^ 63 := rfl
      have : UInt64.size = 2 ^ 64 := rfl
      omega))
    (fun _ _ _ _ call => call) wellFormedOf found exclusive payload below old isObject
    (.scalar (.usize w))
    (fun _ _ related => by
      obtain ⟨representation, -⟩ := related
      cases representation
      simp)
    typed

/-- **The external call step of `Array.pop`.** At every runtime that includes the contract of
`lean_array_pop` (`ContractLayer.IncludesOf`), every source step of `ArrayOp.pop` on `values` from
`state` to `finalState` with a result that satisfies `resultTyped` has an
`ExternalCallRunAt GatedCountedTie` of `lean_array_pop` on the values at the arguments that the C call
passes (`presentBy`: the array, without the erased type argument), at every list of parameter
types: from every memory related to `state` with its arrays and strings tied, the runtime call
keeps an empty exclusive array and otherwise lowers its size word, its last slot the scalar object
that the array tie relates to the last element (`Contract.arrayPop_model`), and returns the array,
related to the result, in a memory related to `finalState` with its arrays and strings tied, in
the same world: the call changes only the size word of the block of the array, which is no
string. -/
theorem popExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {counts strings thunks : Prop}
    {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.arrayPopEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .pop values state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie counts strings thunks) program runtime projectionIds
      Contract.arrayPopEntry.external parameterTypes resultTyped
      (presentBy (ArrayOp.dropped .pop) values) state finalState result := by
  have wellFormedOf := fun valid => ArrayOp.Step.wellFormed valid step
  obtain ⟨_, a, o, n, c, elements, rfl, found, exclusive, payload, lastTagged, rfl, rfl⟩ := step
  intro reserved allocation memory argumentValues relation ⟨⟨tie, strings⟩, counts⟩ _reservedValid
    related _casted
  have wellFormed := wellFormedOf relation.sourceWellFormed
  obtain ⟨target, rfl, pointer⟩ : ∃ target,
      argumentValues = [target] ∧ allocation.ValueRelation (.heap a) target := by
    cases related with
    | cons head rest => cases rest; exact ⟨_, rfl, head⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain ⟨slotValues, ⟨fields, length, slots, writable, counted⟩, elementsRelated⟩ :=
    tie a o n c elements found payload
  have writable := writable fun _ none => nomatch exclusive.symm.trans none
  have lastSlot : 0 < n → ∃ old, memory.load .int64 (allocation.embedding a)
      ((arrayDataOffset + 8 * (n - 1) : Nat) : Int) = some (.long (taggedWord old)) := by
    intro positive
    rcases lastTagged with empty | ⟨k, last⟩
    · omega
    obtain ⟨he, lastElement⟩ := List.getElem?_eq_some_iff.mp last
    have hv : n - 1 < slotValues.length := by omega
    refine ⟨k, ?_⟩
    rw [slots (n - 1) hv]
    have lastRelated := elementsRelated (n - 1) he hv
    rw [lastElement] at lastRelated
    obtain ⟨lastRepresentation, -⟩ := lastRelated
    generalize slotValues[n - 1] = slot at lastRepresentation ⊢
    cases lastRepresentation with
    | tagged _ _ => rfl
  obtain ⟨_, finalMemory, -, call⟩ :=
    Contract.arrayPop_model fields (counted exclusive) lastSlot writable.1
  obtain ⟨rfl, fields', kept, access, below, frontier, agree⟩ := call.after fields
  have apart : ∀ {address object}, state.heap address = some object → address ≠ a →
      allocation.embedding address ≠ allocation.embedding a :=
    fun lookup ne same => ne (allocation.embedding.injective_below
      (relation.heapAddressBelow lookup) (relation.heapAddressBelow found) same)
  have lookup : ∀ {address object}, (state.replaceObject a
      { o with payload := .array (n - 1) c elements.dropLast }).heap address = some object →
      address ≠ a → state.heap address = some object := fun lookup ne => by
    dsimp only [CertiLean.Runtime.State.replaceObject] at lookup
    rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ ne] at lookup
  refine ⟨_, _, finalMemory, allocation, includes.call (.entry (List.mem_singleton_self _) rfl rfl
    call), BlockAllocation.Extends.refl allocation,
    ⟨by rw [frontier]; exact Nat.le_refl _, fun block reservedBlock => agree block fun same =>
      relation.heapBlock_not_reserved found (same ▸ reservedBlock)⟩,
    { sourceNext_eq := relation.sourceNext_eq
      targetNext_eq := by rw [frontier]; exact relation.targetNext_eq
      sourceWellFormed := wellFormed
      avoidsReserved := relation.avoidsReserved
      constructors := fun address object objectFields usizeFields scalarBytes found' payload' => by
        by_cases here : address = a
        · subst here
          dsimp only [CertiLean.Runtime.State.replaceObject] at found'
          rw [CertiLean.Runtime.Heap.insert_self] at found'
          cases found'
          cases payload'
        · exact (relation.constructors address object objectFields usizeFields scalarBytes
            (lookup found' here) payload').ofAgreesAt frontier
            (agree _ (apart (lookup found' here) here)) },
    ⟨⟨fun address object size capacity elements' found' payload' => ?_,
      fun used => ⟨(strings used).1.replaceObject relation found
        (fun _ _ _ _ same => by cases same) agree,
        fun thunked => ((strings used).2 thunked).replaceObject relation found
          (fun _ _ same => by cases same) agree⟩⟩,
      fun held => (counts held).replaceObject_kept relation found rfl kept (access _ _ _) agree⟩,
    pointer, typed⟩
  by_cases here : address = a
  · subst here
    dsimp only [CertiLean.Runtime.State.replaceObject] at found'
    rw [CertiLean.Runtime.Heap.insert_self] at found'
    cases found'
    cases payload'
    refine ⟨slotValues.dropLast, ⟨fields', by simp [length], fun j hj => ?_,
      fun _ => ⟨by rw [access]; exact writable.1,
        fun j hj => by rw [access]; exact writable.2 j hj⟩,
      fun one => by rw [kept]; exact counted one⟩, fun j he' hv' => ?_⟩
    · simp only [List.length_dropLast] at hj
      rw [below j (by omega), List.getElem_dropLast]
      exact slots j (by omega)
    · rw [List.getElem_dropLast, List.getElem_dropLast]
      exact elementsRelated j (by simp at he'; omega) (by simp at hv'; omega)
  · obtain ⟨values', array, related'⟩ :=
      tie address object size capacity elements' (lookup found' here) payload'
    exact ⟨values', array.ofAgreesAt (agree _ (apart (lookup found' here) here)), related'⟩

/-- **The external call of an in-place swap.** At every runtime that includes the contract `entry`
(`ContractLayer.IncludesOf`) whose rule admits every in-place swap (`Contract.ArraySwapInPlace`, as
the contracts of `lean_array_fswap` and `lean_array_swap` do), every source step of `ArrayOp.swap`
on `values` from `state` to `finalState` with a result that satisfies `resultTyped` has an
`ExternalCallRunAt GatedCountedTie` of `entry` on the values at the arguments that the C call passes
(`presentBy`: the array and the two boxed indices, without the erased type and proof arguments), at
every list of parameter types: from every memory related to `state` with its arrays and strings
tied, the runtime call exchanges the slots of the two indices of the exclusive array
(`Contract.arraySwap_model`), whose words the array tie relates to the two elements, and returns the
array, related to the result, in a memory related to `finalState` with its arrays and strings tied,
in the same world: the call changes only two slots of the block of the array, which is no string. -/
theorem swapInPlaceExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {counts strings thunks : Prop}
    {ghost : MpzGhost}
    {entry : Contract.Entry} (includes : ContractLayer.IncludesOf [entry] runtime ghost)
    (admits : ∀ arguments memory result finalMemory,
      Contract.ArraySwapInPlace arguments memory result finalMemory →
        entry.rule ghost arguments memory result finalMemory)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .swap values state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie counts strings thunks) program runtime projectionIds
      entry.external parameterTypes resultTyped
      (presentBy (ArrayOp.dropped .swap) values) state finalState result := by
  have wellFormedOf := fun valid => ArrayOp.Step.wellFormed valid step
  obtain ⟨_, a, o, i, j, _, _, n, c, elements, x, y, rfl, found, exclusive, payload, gotI, gotJ,
    rfl, rfl⟩ := step
  intro reserved allocation memory argumentValues relation ⟨⟨tie, strings⟩, counts⟩ _reservedValid
    related _casted
  have wellFormed := wellFormedOf relation.sourceWellFormed
  obtain ⟨target, wi, wj, rfl, pointer, indexedI, indexedJ⟩ : ∃ target wi wj,
      argumentValues = [target, wi, wj] ∧ allocation.ValueRelation (.heap a) target ∧
        allocation.ValueRelation (.tagged i) wi ∧ allocation.ValueRelation (.tagged j) wj := by
    cases related with
    | cons head rest =>
        cases rest with
        | cons second rest' =>
            cases rest' with
            | cons third last => cases last; exact ⟨_, _, _, rfl, head, second, third⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain rfl : wi = .long (taggedWord i) := by
    obtain ⟨representation, -⟩ := indexedI
    cases representation with
    | tagged _ _ => rfl
  obtain rfl : wj = .long (taggedWord j) := by
    obtain ⟨representation, -⟩ := indexedJ
    cases representation with
    | tagged _ _ => rfl
  obtain ⟨slotValues, ⟨fields, length, slots, writable, counted⟩, elementsRelated⟩ :=
    tie a o n c elements found payload
  have writable := writable fun _ none => nomatch exclusive.symm.trans none
  have objectValid := relation.sourceWellFormed.validObjects a o found
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at objectValid
  obtain ⟨-, -, -, -, sized, objects⟩ := objectValid
  obtain ⟨hei, elementI⟩ := List.getElem?_eq_some_iff.mp gotI
  obtain ⟨hej, elementJ⟩ := List.getElem?_eq_some_iff.mp gotJ
  have hi : i < n := by omega
  have hj : j < n := by omega
  have hvi : i < slotValues.length := by omega
  have hvj : j < slotValues.length := by omega
  have canonical : ∀ k (he : k < elements.length) (hv : k < slotValues.length),
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        slotValues[k] := fun k he hv => by
    have related := elementsRelated k he hv
    have isObject := objects _ (List.getElem_mem he)
    generalize elements[k] = element at related isObject
    generalize slotValues[k] = slot at related ⊢
    cases related.representation <;>
      first | trivial | simp [CertiLean.Runtime.Value.IsObject] at isObject
  obtain ⟨_, finalMemory, -, call⟩ := Contract.arraySwap_model fields hi hj (counted exclusive)
    (slots i hvi) (slots j hvj) (canonical i hei hvi) (canonical j hej hvj)
    (writable.2 i (by have := fields.2.2.2.1; omega))
    (writable.2 j (by have := fields.2.2.2.1; omega))
  obtain ⟨rfl, fields', kept, access, others, slotI, slotJ, frontier, agree⟩ :=
    call.after fields hi hj
  have apart : ∀ {address object}, state.heap address = some object → address ≠ a →
      allocation.embedding address ≠ allocation.embedding a :=
    fun lookup ne same => ne (allocation.embedding.injective_below
      (relation.heapAddressBelow lookup) (relation.heapAddressBelow found) same)
  have lookup : ∀ {address object}, (state.replaceObject a
      { o with payload := .array n c ((elements.set i y).set j x) }).heap address = some object →
      address ≠ a → state.heap address = some object := fun lookup ne => by
    dsimp only [CertiLean.Runtime.State.replaceObject] at lookup
    rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ ne] at lookup
  refine ⟨_, _, finalMemory, allocation, includes.call (.entry (List.mem_singleton_self _) rfl rfl
    (admits _ _ _ _ call)), BlockAllocation.Extends.refl allocation,
    ⟨by rw [frontier]; exact Nat.le_refl _, fun block reservedBlock => agree block fun same =>
      relation.heapBlock_not_reserved found (same ▸ reservedBlock)⟩,
    { sourceNext_eq := relation.sourceNext_eq
      targetNext_eq := by rw [frontier]; exact relation.targetNext_eq
      sourceWellFormed := wellFormed
      avoidsReserved := relation.avoidsReserved
      constructors := fun address object objectFields usizeFields scalarBytes found' payload' => by
        by_cases here : address = a
        · subst here
          dsimp only [CertiLean.Runtime.State.replaceObject] at found'
          rw [CertiLean.Runtime.Heap.insert_self] at found'
          cases found'
          cases payload'
        · exact (relation.constructors address object objectFields usizeFields scalarBytes
            (lookup found' here) payload').ofAgreesAt frontier
            (agree _ (apart (lookup found' here) here)) },
    ⟨⟨fun address object size capacity elements' found' payload' => ?_,
      fun used => ⟨(strings used).1.replaceObject relation found
        (fun _ _ _ _ same => by cases same) agree,
        fun thunked => ((strings used).2 thunked).replaceObject relation found
          (fun _ _ same => by cases same) agree⟩⟩,
      fun held => (counts held).replaceObject_kept relation found rfl kept (access _ _ _) agree⟩,
    pointer, typed⟩
  by_cases here : address = a
  · subst here
    dsimp only [CertiLean.Runtime.State.replaceObject] at found'
    rw [CertiLean.Runtime.Heap.insert_self] at found'
    cases found'
    cases payload'
    refine ⟨(slotValues.set i slotValues[j]).set j slotValues[i], ⟨fields', by simp [length],
      fun k hk => ?_, fun _ => ⟨by rw [access]; exact writable.1,
        fun k hk => by rw [access]; exact writable.2 k hk⟩,
      fun one => by rw [kept]; exact counted one⟩, fun k he' hv' => ?_⟩
    · by_cases kj : k = j
      · subst kj
        rw [slotJ, slots i hvi, List.getElem_set_self]
      · by_cases ki : k = i
        · subst ki
          rw [slotI, slots j hvj, List.getElem_set_ne (Ne.symm kj), List.getElem_set_self]
        · rw [others k ki kj, List.getElem_set_ne (Ne.symm kj), List.getElem_set_ne (Ne.symm ki)]
          exact slots k (by simpa using hk)
    · by_cases kj : k = j
      · subst kj
        rw [List.getElem_set_self, List.getElem_set_self, ← elementI]
        exact elementsRelated i hei hvi
      · by_cases ki : k = i
        · subst ki
          rw [List.getElem_set_ne (Ne.symm kj), List.getElem_set_ne (Ne.symm kj),
            List.getElem_set_self, List.getElem_set_self, ← elementJ]
          exact elementsRelated j hej hvj
        · rw [List.getElem_set_ne (Ne.symm kj), List.getElem_set_ne (Ne.symm kj),
            List.getElem_set_ne (Ne.symm ki), List.getElem_set_ne (Ne.symm ki)]
          exact elementsRelated k (by simpa using he') (by simpa using hv')
  · obtain ⟨values', array, related'⟩ :=
      tie address object size capacity elements' (lookup found' here) payload'
    exact ⟨values', array.ofAgreesAt (agree _ (apart (lookup found' here) here)), related'⟩

/-- **The external call step of `Array.swap`.** At every runtime that includes the contract of
`lean_array_fswap` (`ContractLayer.IncludesOf`), every source step of `ArrayOp.swap` has an
`ExternalCallRunAt GatedCountedTie` of `lean_array_fswap` on the values at the arguments that the C call
passes: `swapInPlaceExternal_callRunAt` at `Contract.arraySwapEntry`, whose rule is
`Contract.ArraySwapInPlace`. -/
theorem swapExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {counts strings thunks : Prop}
    {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.arraySwapEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .swap values state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie counts strings thunks) program runtime projectionIds
      Contract.arraySwapEntry.external parameterTypes resultTyped
      (presentBy (ArrayOp.dropped .swap) values) state finalState result :=
  swapInPlaceExternal_callRunAt includes (fun _ _ _ _ call => call) step typed

/-- **The external call step of `Array.swapIfInBounds`.** At every runtime that includes the
contract of `lean_array_swap` (`ContractLayer.IncludesOf`), every source step of
`ArrayOp.swapIfInBounds` on `values` from `state` to `finalState` with a result that satisfies
`resultTyped` has an `ExternalCallRunAt GatedCountedTie` of `lean_array_swap` on the values at the
arguments that the C call passes (`presentBy`: the array and the two boxed indices, without the
erased type argument), at every list of parameter types: the in-place swap is that of
`Array.swap` (`swapInPlaceExternal_callRunAt`, the first branch of
`Contract.ArraySwapIfInBounds`), and at an index without an element, which the valid object puts
at or above its size, the call returns the array in the same memory and the same world (the
second branch, at the two indices below `2 ^ 63` that the boxed indices give). -/
theorem swapIfInBoundsExternal_callRunAt [ObjectReading] {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {counts strings thunks : Prop} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.arraySwapIfInBoundsEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .swapIfInBounds values state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie counts strings thunks) program runtime projectionIds
      Contract.arraySwapIfInBoundsEntry.external parameterTypes resultTyped
      (presentBy (ArrayOp.dropped .swapIfInBounds) values) state finalState result := by
  obtain ⟨t, a, o, i, j, n, c, elements, rfl, found, payload, rfl,
    ⟨x, y, exclusive, gotI, gotJ, rfl⟩ | ⟨outside, rfl⟩⟩ := step
  · exact swapInPlaceExternal_callRunAt (values := [t, .heap a, .tagged i, .tagged j, t, t])
      includes (fun _ _ _ _ call => Or.inl call)
      ⟨t, a, o, i, j, t, t, n, c, elements, x, y, rfl, found, exclusive, payload, gotI, gotJ, rfl,
        rfl⟩ typed
  intro reserved allocation memory argumentValues relation tie _reservedValid related _casted
  obtain ⟨target, wi, wj, rfl, pointer, indexedI, indexedJ⟩ : ∃ target wi wj,
      argumentValues = [target, wi, wj] ∧ allocation.ValueRelation (.heap a) target ∧
        allocation.ValueRelation (.tagged i) wi ∧ allocation.ValueRelation (.tagged j) wj := by
    cases related with
    | cons head rest =>
        cases rest with
        | cons second rest' =>
            cases rest' with
            | cons third last => cases last; exact ⟨_, _, _, rfl, head, second, third⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain ⟨hi, rfl⟩ : i < Source.Model.bound ∧ wi = .long (taggedWord i) := by
    obtain ⟨representation, -⟩ := indexedI
    cases representation with
    | tagged _ fits => exact ⟨fits, rfl⟩
  obtain ⟨hj, rfl⟩ : j < Source.Model.bound ∧ wj = .long (taggedWord j) := by
    obtain ⟨representation, -⟩ := indexedJ
    cases representation with
    | tagged _ fits => exact ⟨fits, rfl⟩
  obtain ⟨_, ⟨fields, -⟩, -⟩ := tie.1.1 a o n c elements found payload
  have objectValid := relation.sourceWellFormed.validObjects a o found
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at objectValid
  obtain ⟨-, -, -, -, sized, -⟩ := objectValid
  have above : n ≤ i ∨ n ≤ j := by
    rcases outside with none | none
    · exact .inl (by have := List.getElem?_eq_none_iff.mp none; omega)
    · exact .inr (by have := List.getElem?_eq_none_iff.mp none; omega)
  exact ⟨_, _, memory, allocation, includes.call (.entry (List.mem_singleton_self _) rfl rfl
    (Or.inr ⟨_, n, c, i, j, rfl, fields, hi, hj, above, rfl, rfl⟩)),
    BlockAllocation.Extends.refl allocation, Memory.State.PreservesReservedBlocks.refl _ _,
    relation, tie, pointer, typed⟩

/-- **The external call that reads one slot of an array with one more reference, under the
counts.** For every invariant `good` that gives the array tie at some count `count` (`arrays`) and
is kept by an increment with its count write (`keeps`), at every runtime that includes the contract
`entry` (`ContractLayer.IncludesOf`), whose rule admits, on the pointer to every block with the
array fields of size `n` and capacity `c` and the C value `word`, the word of the slot of `i` with
the count write `Contract.IncrementWord` of that word, the source call on `.heap a` of such an
array object and an index value `index` that is related only to `word`, from `state` to
`finalState` by the increment by one of the element `i < n` of the array, with that element as its
result, satisfying `resultTyped`, has an `ExternalCallRunAt (WithCounts 0 good)` of `entry` at
every list of parameter types: a tagged element keeps the memory and the state; for a heap element
the counts give its count word and its write, which keeps the relation, the counts
(`CountsReady.increment_zero`), `good` and every reserved block, in the same world. It holds for
every program and every array object of the source heap. -/
theorem countedGetOwnedExternal_callRunAt [ObjectReading]
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    (arrays : ∀ {allocation state memory}, good allocation state memory →
      ArrayTieAt count allocation state memory)
    (keeps : KeepsIncrementZero good)
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {entry : Contract.Entry} (includes : ContractLayer.IncludesOf [entry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {a} {o}
    {n c : Nat} {elements : List CertiLean.Runtime.Value} (found : state.heap a = some o)
    (payload : o.payload = .array n c elements) {i : Nat} (below : i < n)
    (got : elements[i]? = some result)
    (increment : CertiLean.Runtime.Increment result 1 true false state finalState)
    (index : CertiLean.Runtime.Value) (word : Value)
    (indexWord : ∀ (allocation : BlockAllocation) target,
      allocation.ValueRelation index target → target = word)
    (rule : ∀ memory block slot finalMemory, ArrayFields memory block n c →
      memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) = some slot →
        Contract.IncrementWord memory slot finalMemory →
          entry.rule ghost [.pointer block Offset.zero, word] memory slot finalMemory)
    (typed : resultTyped result) :
    ExternalCallRunAt (WithCounts 0 good) program runtime projectionIds entry.external
      parameterTypes resultTyped [.heap a, index] state finalState result := by
  intro reserved allocation memory argumentValues relation tie _reservedValid related _casted
  obtain ⟨target, target', rfl, pointer, indexed⟩ : ∃ target target',
      argumentValues = [target, target'] ∧ allocation.ValueRelation (.heap a) target ∧
        allocation.ValueRelation index target' := by
    cases related with
    | cons head rest =>
        cases rest with
        | cons head' rest' => cases rest'; exact ⟨_, _, rfl, head, head'⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain rfl := indexWord allocation _ indexed
  obtain ⟨slotValues, ⟨fields, length, slots, -, -⟩, elementsRelated⟩ :=
    arrays tie.2 a o n c elements found payload
  obtain ⟨he, element⟩ := List.getElem?_eq_some_iff.mp got
  have hv : i < slotValues.length := length ▸ below
  have slotRelated : allocation.ValueRelation result slotValues[i] :=
    element ▸ elementsRelated i he hv
  have counts := tie.1
  have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    simp
  cases increment with
  | taggedChecked k =>
      have slotWord := ValueRelation.eq_long_of_tagged
        (show EmbeddedValueRelation allocation.embedding _ _ from slotRelated).representation
      exact ⟨_, _, memory, allocation, includes.call (.entry (List.mem_singleton_self _) rfl rfl
        (rule memory _ _ memory fields (slots i hv)
          (Or.inl ⟨_, slotWord, taggedWord_mod_two k, rfl⟩))),
        BlockAllocation.Extends.refl allocation, Memory.State.PreservesReservedBlocks.refl _ _,
        relation, tie, slotRelated, typed⟩
  | @heap object b _ _ _ lookup =>
      obtain ⟨⟨rc, count, countEncodes⟩, -, writable⟩ := counts b object lookup
      obtain ⟨finalMemory, effect⟩ :=
        RefCountRuntimeLayer.exists_incrementMemory_of_encodes (n := 1) count countEncodes writable
      have slotWord := (EmbeddedValueRelation.heap_iff.mp slotRelated).2
      have target : IncrementTarget allocation (.heap b) 1 memory finalMemory := effect
      have one : (1 : USize).toNat = 1 := by simp
      have step : CertiLean.Runtime.Increment (.heap b) (1 : USize).toNat true false state
          (state.replaceObject b
            (object.withReferences (object.header.references.increment 1))) := by
        rw [one]
        exact .heap lookup
      exact ⟨_, _, finalMemory, allocation,
        includes.call (.entry (List.mem_singleton_self _) rfl rfl
          (rule memory _ _ finalMemory fields (slots i hv) (Or.inr ⟨_, slotWord, effect⟩))),
        BlockAllocation.Extends.refl allocation,
        IncrementTarget.preservesReservedBlocks relation.avoidsReserved
          (fun _ same => by cases same; exact relation.heapAddressBelow lookup) target,
        relation.increment small step target,
        ⟨counts.increment_zero relation small step target, keeps relation small step target tie.2⟩,
        slotRelated, typed⟩

/-- The tie of the array route is kept by an increment and its count write
(`KeepsIncrementZero`): a checked increment of a tagged value changes nothing, and the increment
of a heap object is `GatedRouteTie.increment`, whose array count is live in every valid state. -/
theorem GatedRouteTie.keepsIncrementZero [ObjectReading] (strings thunks : Prop) :
    KeepsIncrementZero (GatedRouteTie strings thunks) := by
  intro _ _ _ _ _ _ _ _ _ _ relation _ step effect tied
  cases step with
  | taggedChecked payload =>
      have memory_eq : _ = _ := effect
      subst memory_eq
      exact tied
  | heap lookup =>
      exact tied.increment relation lookup
        (fun _ _ _ _ => (relation.sourceWellFormed.validObjects _ _ lookup).1) effect

/-- The tie of the array route under the counts is the tie of the array route beside the counts
(`WithCounts 0`). -/
theorem GatedCountedTie.eq_withCounts [ObjectReading] (strings thunks : Prop) :
    GatedCountedTie True strings thunks = WithCounts 0 (GatedRouteTie strings thunks) := by
  funext allocation state memory
  simp [GatedCountedTie, WithCounts, and_comm]

/-- **The external call that reads one slot of an array with one more reference.** At every
runtime that includes the contract `entry` (`ContractLayer.IncludesOf`), whose rule admits, on
the pointer to every block with the array fields of size `n` and capacity `c` and the C value
`word`, the word of the slot of `i` with the count write `Contract.IncrementWord` of that word,
the source call on `.heap a` of such an array object and an index value `index` that is related
only to `word`, from `state` to `finalState` by the increment by one of the element `i < n` of
the array, with that element as its result, satisfying `resultTyped`, has an
`ExternalCallRunAt (GatedCountedTie True strings thunks)` of `entry` at every list of parameter types: a
tagged element keeps the memory and the state; for a heap element the counts give its count word
and its write, which keeps the relation, the tie of the array route at the live count of a valid
state, the counts and every reserved block, in the same world. It is
`countedGetOwnedExternal_callRunAt` at the tie of the array route
(`GatedRouteTie.keepsIncrementZero`, `GatedCountedTie.eq_withCounts`). -/
theorem arrayGetOwnedExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {strings thunks : Prop}
    {ghost : MpzGhost}
    {entry : Contract.Entry} (includes : ContractLayer.IncludesOf [entry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {a} {o}
    {n c : Nat} {elements : List CertiLean.Runtime.Value} (found : state.heap a = some o)
    (payload : o.payload = .array n c elements) {i : Nat} (below : i < n)
    (got : elements[i]? = some result)
    (increment : CertiLean.Runtime.Increment result 1 true false state finalState)
    (index : CertiLean.Runtime.Value) (word : Value)
    (indexWord : ∀ (allocation : BlockAllocation) target,
      allocation.ValueRelation index target → target = word)
    (rule : ∀ memory block slot finalMemory, ArrayFields memory block n c →
      memory.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int) = some slot →
        Contract.IncrementWord memory slot finalMemory →
          entry.rule ghost [.pointer block Offset.zero, word] memory slot finalMemory)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie True strings thunks) program runtime projectionIds entry.external
      parameterTypes resultTyped [.heap a, index] state finalState result := by
  rw [GatedCountedTie.eq_withCounts]
  exact countedGetOwnedExternal_callRunAt (fun tied => tied.1)
    (GatedRouteTie.keepsIncrementZero strings thunks) includes found payload below got increment
    index word indexWord rule typed

/-- **The external call step of `Array.getInternal` under the counts.** At every runtime that
includes the contract of `lean_array_fget`, the read of the element `i < n` of an array object
at the boxed index with its increment by one has an
`ExternalCallRunAt (GatedCountedTie True strings thunks)` of `lean_array_fget` on the array and the boxed
index (`arrayGetOwnedExternal_callRunAt`). -/
theorem getOwnedExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {strings thunks : Prop}
    {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.arrayFgetEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {a} {o}
    {n c : Nat} {elements : List CertiLean.Runtime.Value} (found : state.heap a = some o)
    (payload : o.payload = .array n c elements) {i : Nat} (below : i < n)
    (got : elements[i]? = some result)
    (increment : CertiLean.Runtime.Increment result 1 true false state finalState)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie True strings thunks) program runtime projectionIds
      Contract.arrayFgetEntry.external parameterTypes resultTyped [.heap a, .tagged i] state
      finalState result :=
  arrayGetOwnedExternal_callRunAt includes found payload below got increment (.tagged i)
    (.long (taggedWord i))
    (fun _ _ related => by obtain ⟨representation, -⟩ := related; cases representation; rfl)
    (fun _ _ _ _ fields loaded incremented =>
      ⟨_, n, c, i, rfl, fields, below, loaded, incremented⟩) typed

/-- **The external call step of `Array.uget` under the counts.** The same for `lean_array_uget`
on the array and the `USize` index `w`, `w.toNat < n` (`arrayGetOwnedExternal_callRunAt`). -/
theorem ugetOwnedExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {strings thunks : Prop}
    {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.arrayUgetEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {a} {o}
    {n c : Nat} {elements : List CertiLean.Runtime.Value} (found : state.heap a = some o)
    (payload : o.payload = .array n c elements) {w : UInt64} (below : w.toNat < n)
    (got : elements[w.toNat]? = some result)
    (increment : CertiLean.Runtime.Increment result 1 true false state finalState)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie True strings thunks) program runtime projectionIds
      Contract.arrayUgetEntry.external parameterTypes resultTyped [.heap a, .scalar (.usize w)]
      state finalState result :=
  arrayGetOwnedExternal_callRunAt includes found payload below got increment (.scalar (.usize w))
    (.long (UInt64.ofNat w.toNat))
    (fun _ _ related => by
      obtain ⟨representation, -⟩ := related
      cases representation
      simp)
    (fun _ _ _ _ fields loaded incremented =>
      ⟨_, n, c, w.toNat, rfl, fields, below, loaded, incremented⟩) typed


/-! ## The table -/

/-- The contracts of the `Array` externs that the C code calls as runtime functions, generated
from their contract rows (`contract_rows%`): those of `lean_mk_empty_array_with_capacity`
(`Contract.arrayEmptyEntry`), `lean_array_push` (`Contract.arrayPushEntry`),
`lean_array_get_size` (`Contract.arraySizeEntry`), `lean_string_utf8_byte_size`
(`Contract.stringUtf8ByteSizeEntry`), `lean_string_dec_eq` (`Contract.stringDecEqEntry`) and
`lean_string_utf8_get` (`Contract.stringUtf8GetEntry`), `lean_string_utf8_extract_fast`
(`Contract.stringExtractFastEntry`), `lean_string_utf8_extract`
(`Contract.stringExtractRawEntry`), `lean_array_fget_borrowed`
(`Contract.arrayGetBorrowedEntry`), `lean_array_fset` (`Contract.arraySetEntry`) and
`lean_array_size` (`Contract.arrayUsizeEntry`), `lean_array_uget_borrowed`
(`Contract.arrayUgetBorrowedEntry`), `lean_array_uset` (`Contract.arrayUsetEntry`),
`lean_array_fget` (`Contract.arrayFgetEntry`), `lean_array_uget` (`Contract.arrayUgetEntry`) and
`lean_string_utf8_next` (`Contract.stringUtf8NextEntry`), `lean_string_utf8_prev`
(`Contract.stringUtf8PrevEntry`), `lean_mk_array` (`Contract.arrayReplicateEntry`),
`lean_string_get_byte_fast` (`Contract.stringGetByteEntry`), `lean_string_utf8_get_fast`
(`Contract.stringDecodeCharEntry`), `lean_array_get_borrowed`
(`Contract.arrayGetBangBorrowedEntry`), `lean_string_utf8_next_fast`
(`Contract.stringNextFastEntry`), `lean_string_utf8_at_end` (`Contract.stringAtEndEntry`),
`lean_string_length` (`Contract.stringLengthEntry`), `lean_array_pop`
(`Contract.arrayPopEntry`), `lean_array_fswap` (`Contract.arraySwapEntry`), `lean_thunk_get_own`
(`Contract.thunkGetEntry`), `lean_array_swap` (`Contract.arraySwapIfInBoundsEntry`) and
`lean_string_memcmp`, `lean_string_memcmp_lt`, `lean_string_memcmp_compare`
(`Contract.stringMemcmpEqEntry`, `Contract.stringMemcmpLtEntry`,
`Contract.stringMemcmpCompareEntry`). -/
def arrayEntries : List Contract.Entry :=
  contract_rows% [Array.mkEmpty, Array.emptyWithCapacity, Array.push, Array.size,
    String.utf8ByteSize, String.decEq, String.Pos.Raw.get, String.extract, String.Pos.Raw.extract,
    Array.getInternalBorrowed, Array.set, Array.usize, Array.ugetBorrowed, Array.uset,
    Array.getInternal, Array.uget, String.Pos.Raw.next, String.Pos.Raw.prev, Array.replicate,
    String.getUTF8Byte, String.decodeChar, Array.get!InternalBorrowed, String.Pos.next,
    String.Pos.Raw.atEnd, String.length, Array.pop, Array.swap, Thunk.get, Array.swapIfInBounds,
    String.Slice.Pattern.Internal.memcmpStr, String.Slice.Pattern.Internal.memcmpStrLt,
    String.Slice.Pattern.Internal.memcmpStrCompare]

/-- The Clight definition that the call of each operation runs: the `EF_external` of its contract
with the LP64 `lean_object *` parameters, and the `lean_object *` result or, for `String.decEq`
and `String.Pos.Raw.get`, the `uint8_t` and the `uint32_t` result, for `Array.usize` the
`size_t` result, for `Array.ugetBorrowed`, `Array.uset` and `Array.uget` the `size_t` index, at the
default
calling convention (`String.extract`: three `lean_object *` parameters; `String.Pos.Raw.next` and
`String.Pos.Raw.prev`: the `lean_object *` result of the boxed position; `Array.replicate`: the
size and the element; `String.getUTF8Byte`: the `uint8_t` result; `String.decodeChar` and
`String.Pos.Raw.get'`: the `uint32_t` result; `Array.get!InternalBorrowed`: three
`lean_object *` parameters;
`String.Pos.next` and `String.Pos.Raw.next'`: the `lean_object *` result of the boxed position;
`String.Pos.Raw.atEnd`: the `uint8_t` result; the comparisons of string slices: five
`lean_object *` parameters and the `uint8_t` result; an alias `String.Internal.*`: the callee of
the function with its C function). -/
def callee : ArrayOp → Clight.Fundef
  | .mkEmpty | .emptyWithCapacity =>
      .external Contract.arrayEmptyEntry.external [objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .push =>
      .external Contract.arrayPushEntry.external [objectPointer, objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .size =>
      .external Contract.arraySizeEntry.external [objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .utf8ByteSize =>
      .external Contract.stringUtf8ByteSizeEntry.external [objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .decEq =>
      .external Contract.stringDecEqEntry.external [objectPointer, objectPointer]
        ScalarClight.uint8Type Clight.defaultCallingConvention
  | .utf8Get | .internalGet =>
      .external Contract.stringUtf8GetEntry.external [objectPointer, objectPointer]
        ScalarClight.uint32Type Clight.defaultCallingConvention
  | .extract =>
      .external Contract.stringExtractFastEntry.external
        [objectPointer, objectPointer, objectPointer] objectPointer Clight.defaultCallingConvention
  | .rawExtract | .internalExtract =>
      .external Contract.stringExtractRawEntry.external
        [objectPointer, objectPointer, objectPointer] objectPointer Clight.defaultCallingConvention
  | .getBorrowed =>
      .external Contract.arrayGetBorrowedEntry.external [objectPointer, objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .set =>
      .external Contract.arraySetEntry.external [objectPointer, objectPointer, objectPointer]
        objectPointer Clight.defaultCallingConvention
  | .usize =>
      .external Contract.arrayUsizeEntry.external [objectPointer]
        (ScalarClight.sizeType LP64ClightContext.context) Clight.defaultCallingConvention
  | .ugetBorrowed =>
      .external Contract.arrayUgetBorrowedEntry.external
        [objectPointer, ScalarClight.sizeType LP64ClightContext.context] objectPointer
        Clight.defaultCallingConvention
  | .uset =>
      .external Contract.arrayUsetEntry.external
        [objectPointer, ScalarClight.sizeType LP64ClightContext.context, objectPointer]
        objectPointer Clight.defaultCallingConvention
  | .getInternal =>
      .external Contract.arrayFgetEntry.external [objectPointer, objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .uget =>
      .external Contract.arrayUgetEntry.external
        [objectPointer, ScalarClight.sizeType LP64ClightContext.context] objectPointer
        Clight.defaultCallingConvention
  | .utf8Next | .internalNext =>
      .external Contract.stringUtf8NextEntry.external [objectPointer, objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .utf8Prev =>
      .external Contract.stringUtf8PrevEntry.external [objectPointer, objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .replicate =>
      .external Contract.arrayReplicateEntry.external [objectPointer, objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .utf8Byte | .internalByte =>
      .external Contract.stringGetByteEntry.external [objectPointer, objectPointer]
        ScalarClight.uint8Type Clight.defaultCallingConvention
  | .decodeChar =>
      .external Contract.stringDecodeCharEntry.external [objectPointer, objectPointer]
        ScalarClight.uint32Type Clight.defaultCallingConvention
  | .getBangBorrowed =>
      .external Contract.arrayGetBangBorrowedEntry.external
        [objectPointer, objectPointer, objectPointer] objectPointer Clight.defaultCallingConvention
  | .posNext =>
      .external Contract.stringNextFastEntry.external [objectPointer, objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .atEnd | .internalAtEnd =>
      .external Contract.stringAtEndEntry.external [objectPointer, objectPointer]
        ScalarClight.uint8Type Clight.defaultCallingConvention
  | .length | .internalLength =>
      .external Contract.stringLengthEntry.external [objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .rawNextFast =>
      .external Contract.stringNextFastEntry.external [objectPointer, objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .pop =>
      .external Contract.arrayPopEntry.external [objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .swap =>
      .external Contract.arraySwapEntry.external [objectPointer, objectPointer, objectPointer]
        objectPointer Clight.defaultCallingConvention
  | .rawGetFast =>
      .external Contract.stringDecodeCharEntry.external [objectPointer, objectPointer]
        ScalarClight.uint32Type Clight.defaultCallingConvention
  | .thunkGet =>
      .external Contract.thunkGetEntry.external [objectPointer] objectPointer
        Clight.defaultCallingConvention
  | .swapIfInBounds =>
      .external Contract.arraySwapIfInBoundsEntry.external
        [objectPointer, objectPointer, objectPointer] objectPointer Clight.defaultCallingConvention
  | .memcmp =>
      .external Contract.stringMemcmpEqEntry.external
        [objectPointer, objectPointer, objectPointer, objectPointer, objectPointer]
        ScalarClight.uint8Type Clight.defaultCallingConvention
  | .memcmpLt =>
      .external Contract.stringMemcmpLtEntry.external
        [objectPointer, objectPointer, objectPointer, objectPointer, objectPointer]
        ScalarClight.uint8Type Clight.defaultCallingConvention
  | .memcmpCompare =>
      .external Contract.stringMemcmpCompareEntry.external
        [objectPointer, objectPointer, objectPointer, objectPointer, objectPointer]
        ScalarClight.uint8Type Clight.defaultCallingConvention

/-- The parameter types of `callee op`. -/
def calleeParameters : ArrayOp → List Clight.CType
  | .mkEmpty | .emptyWithCapacity | .size | .utf8ByteSize | .usize | .length | .pop | .thunkGet
  | .internalLength =>
      [objectPointer]
  | .push | .decEq | .utf8Get | .getBorrowed | .getInternal | .utf8Next | .utf8Prev
  | .replicate | .utf8Byte | .decodeChar | .posNext | .atEnd | .rawNextFast | .rawGetFast
  | .internalGet | .internalNext | .internalAtEnd | .internalByte =>
      [objectPointer, objectPointer]
  | .extract | .rawExtract | .set | .getBangBorrowed | .swap | .swapIfInBounds
  | .internalExtract =>
      [objectPointer, objectPointer, objectPointer]
  | .ugetBorrowed | .uget => [objectPointer, ScalarClight.sizeType LP64ClightContext.context]
  | .uset => [objectPointer, ScalarClight.sizeType LP64ClightContext.context, objectPointer]
  | .memcmp | .memcmpLt | .memcmpCompare =>
      [objectPointer, objectPointer, objectPointer, objectPointer, objectPointer]

/-- The premises of `size_callRunAt` on `program` at `ids` and `boxIds`: `lean_array_size` at
`ids.size`, `lean_to_array` at `ids.toString` and `lean_box` at `ids.box` are the bodies of
`ArraySize.callReturnsFrom_getSize` (`CallTarget`s), and the composite environment places `m_size`
of `lean_array_object` at byte 8. -/
structure SizeReady (program : CheckedProgram) (ids : Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers) : Prop where
  /-- `lean_array_size` at `ids.size` is the callee of `lean_array_get_size`. -/
  sizeTarget : CallTarget program (getSizeFunction objectPointer ids) ids.size
    (sizeFunction objectPointer ids)
  /-- `lean_to_array` at `ids.toString` is the callee of `lean_array_size`. -/
  toArrayTarget : CallTarget program (sizeFunction objectPointer ids) ids.toString
    (toStringFunction objectPointer ids)
  /-- `lean_box` at `ids.box` is the callee of `lean_array_get_size`. -/
  boxTarget : CallTarget program (getSizeFunction objectPointer ids) ids.box
    (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds)
  /-- `m_size` of `lean_array_object` is at byte 8. -/
  sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
    ids.sizeMember = some (Offset.ofInt 8, .full)

/-- Every runtime extended by the calls of the contracts `entries` at `ghost`
(`ContractLayer.Call`) includes them, for every list of entries and every base runtime. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.includesOf_union
    (entries : List Contract.Entry) (base : Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf entries (externalUnion base (ContractLayer.Call entries ghost base))
      ghost := by
  constructor
  intro _ _ _ _ _ _ call
  cases call with
  | entry member external_eq trace_eq rule =>
      exact Or.inr (.entry member external_eq trace_eq rule)

/-- A runtime that includes the contracts of `entries` includes each of them alone. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.IncludesOf.one
    {entries : List Contract.Entry} {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf entries runtime ghost) (entry : Contract.Entry)
    (member : entry ∈ entries) : ContractLayer.IncludesOf [entry] runtime ghost :=
  includes.mono fun _ same => by rw [List.mem_singleton.mp same]; exact member

/-- **The call step of every operation of the table that keeps the state** (`keptOp`). In every
program, at every runtime that includes the contracts of `arrayEntries`, every source step of a
read `op` of the table on `values` with a result that satisfies `resultTyped` has a
`FundefCallRunAt good` of `callee op` on the values at the arguments that the C call passes
(`presentBy op.dropped values`), at every invariant `good` of the world that gives the array tie
(`arrays`) and, at the operations on strings, the string tie (`strings`): the reads return in the
same memory and the same world (`arrayReadExternal_callRunAt` (twice),
`StringCall.measureExternal_callRunAt` (twice), `StringCall.decEqExternal_callRunAt`,
`StringCall.stringReadExternal_callRunAt` (seven times), `getBorrowedExternal_callRunAt`,
`ugetBorrowedExternal_callRunAt`, `StringCall.stringPositionExternal_callRunAt` (twice),
`getBangBorrowedExternal_callRunAt`, `StringCall.memcmpExternal_callRunAt` (three times), one per
row). -/
theorem keptCallee_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost) (op : ArrayOp)
    (kept : keptOp op = true)
    (arrays : ∀ {allocation state memory}, good allocation state memory →
      ArrayTie allocation state memory)
    (strings : stringOp op = true → ∀ {allocation state memory}, good allocation state memory →
      StringCall.StringTie allocation state memory)
    {resultTyped : CertiLean.Runtime.Value → Prop} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step op values state finalState result)
    (typed : resultTyped result) :
    FundefCallRunAt good program runtime projectionIds (callee op) (calleeParameters op)
      resultTyped (presentBy op.dropped values) state finalState result := by
  have size := includes.one Contract.arraySizeEntry (by simp [arrayEntries])
  have bytes := includes.one Contract.stringUtf8ByteSizeEntry (by simp [arrayEntries])
  have decEq := includes.one Contract.stringDecEqEntry (by simp [arrayEntries])
  have get := includes.one Contract.stringUtf8GetEntry (by simp [arrayEntries])
  have getBorrowed := includes.one Contract.arrayGetBorrowedEntry (by simp [arrayEntries])
  have usize := includes.one Contract.arrayUsizeEntry (by simp [arrayEntries])
  have ugetBorrowed := includes.one Contract.arrayUgetBorrowedEntry (by simp [arrayEntries])
  have next := includes.one Contract.stringUtf8NextEntry (by simp [arrayEntries])
  have prev := includes.one Contract.stringUtf8PrevEntry (by simp [arrayEntries])
  have byte := includes.one Contract.stringGetByteEntry (by simp [arrayEntries])
  have decode := includes.one Contract.stringDecodeCharEntry (by simp [arrayEntries])
  have getBang := includes.one Contract.arrayGetBangBorrowedEntry (by simp [arrayEntries])
  have nextFast := includes.one Contract.stringNextFastEntry (by simp [arrayEntries])
  have ending := includes.one Contract.stringAtEndEntry (by simp [arrayEntries])
  have measured := includes.one Contract.stringLengthEntry (by simp [arrayEntries])
  have memcmpEq := includes.one Contract.stringMemcmpEqEntry (by simp [arrayEntries])
  have memcmpLt := includes.one Contract.stringMemcmpLtEntry (by simp [arrayEntries])
  have memcmpCompare := includes.one Contract.stringMemcmpCompareEntry (by simp [arrayEntries])
  have prefixed : ∀ n k, op.dropped = List.replicate n true ++ List.replicate k false →
      presentBy op.dropped values = values.drop n := fun n k mask =>
    mask ▸ presentBy_prefix n k values
  cases op with
  | size =>
      rw [prefixed 1 1 rfl]
      obtain ⟨_, a, o, n, c, elements, rfl, found, payload, small, rfl, rfl⟩ := step
      exact (arrayReadExternal_callRunAt arrays size rfl found payload _
        (fun _ _ fields => ⟨_, n, c, rfl, fields, small, rfl, rfl⟩)
        (fun _ => ⟨.tagged n (by rw [CertiLean.Runtime.smallNatBound_lean64]; exact small),
          trivial⟩) typed).fundefCallRunAt _ _
  | utf8ByteSize =>
      rw [prefixed 0 1 rfl]
      exact (StringCall.measureExternal_callRunAt (strings rfl) bytes
        (StringCall.byteSize_measureStep step) typed).fundefCallRunAt _ _
  | decEq =>
      rw [prefixed 0 2 rfl]
      exact (StringCall.decEqExternal_callRunAt (strings rfl) decEq step
        typed).fundefCallRunAt _ _
  | utf8Get | internalGet =>
      rw [prefixed 0 2 rfl]
      obtain ⟨_, _, _, _, _, _, _, _, rfl, found, payload, encoded, small, position, rfl, rfl⟩ :=
        step
      exact (StringCall.stringReadExternal_callRunAt (strings rfl) get found
        payload encoded small (Contract.stringUtf8GetRead_of_position position)
        (fun _ => ⟨.uint32 _, trivial⟩) typed).fundefCallRunAt _ _
  | getBorrowed =>
      exact (getBorrowedExternal_callRunAt arrays getBorrowed step typed).fundefCallRunAt _ _
  | usize =>
      rw [prefixed 1 1 rfl]
      obtain ⟨_, a, o, n, c, elements, rfl, found, payload, -, rfl, rfl⟩ := step
      exact (arrayReadExternal_callRunAt arrays usize rfl found payload _
        (fun _ _ fields => ⟨_, n, c, rfl, fields, rfl, rfl⟩) (fun _ => ⟨.usize _, trivial⟩)
        typed).fundefCallRunAt _ _
  | ugetBorrowed =>
      exact (ugetBorrowedExternal_callRunAt arrays ugetBorrowed step
        typed).fundefCallRunAt _ _
  | utf8Next | internalNext =>
      rw [prefixed 0 2 rfl]
      obtain ⟨_, _, _, _, _, _, _, _, rfl, found, payload, encoded, fits, valid, rfl, rfl⟩ := step
      exact (StringCall.stringPositionExternal_callRunAt (strings rfl) next found
        payload encoded (Contract.StringPosition.lt_of_next fits) fits valid
        typed).fundefCallRunAt _ _
  | utf8Prev =>
      rw [prefixed 0 2 rfl]
      obtain ⟨_, _, _, _, _, _, _, _, rfl, found, payload, encoded, small, valid, rfl, rfl⟩ := step
      exact (StringCall.stringPositionExternal_callRunAt (strings rfl) prev found
        payload encoded small (Contract.StringPosition.prev_lt small) valid
        typed).fundefCallRunAt _ _
  | utf8Byte | internalByte =>
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl, found, payload, encoded, small, before, rfl, rfl⟩ :=
        step
      exact (StringCall.stringReadExternal_callRunAt (strings rfl) byte found
        payload encoded small (Contract.stringByteRead_of_lt before) (fun _ => ⟨.uint8 _, trivial⟩)
        typed).fundefCallRunAt _ _
  | decodeChar =>
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl, found, payload, encoded, small, valid, rfl, rfl⟩ :=
        step
      exact (StringCall.stringReadExternal_callRunAt (strings rfl) decode found
        payload encoded small (Contract.stringCharRead_of_isSome valid)
        (fun _ => ⟨.uint32 _, trivial⟩) typed).fundefCallRunAt _ _
  | getBangBorrowed =>
      exact (getBangBorrowedExternal_callRunAt arrays getBang step typed).fundefCallRunAt _ _
  | posNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl, found, payload, encoded, pos, ne, rfl, fits, rfl,
        rfl⟩ := step
      have small : pos.offset.byteIdx < Source.Model.bound := by
        rw [String.Pos.byteIdx_offset_next] at fits
        omega
      exact (StringCall.stringReadExternal_callRunAt (strings rfl) nextFast found payload encoded
        small (Contract.stringNextFastRead_of_next pos ne fits)
        (fun _ => ⟨.tagged _ (by rw [CertiLean.Runtime.smallNatBound_lean64]; exact fits),
          trivial⟩) typed).fundefCallRunAt _ _
  | atEnd | internalAtEnd =>
      rw [prefixed 0 2 rfl]
      obtain ⟨_, _, _, _, _, _, _, _, rfl, found, payload, encoded, small, rfl, rfl⟩ := step
      exact (StringCall.stringReadExternal_callRunAt (strings rfl) ending found payload encoded
        small rfl (fun _ => ⟨.uint8 _, trivial⟩) typed).fundefCallRunAt _ _
  | length | internalLength =>
      rw [prefixed 0 1 rfl]
      exact (StringCall.measureExternal_callRunAt (strings rfl) measured
        (StringCall.length_measureStep step) typed).fundefCallRunAt _ _
  | rawNextFast =>
      obtain ⟨_, _, _, _, _, _, text, n, _, rfl, found, payload, encoded, valid, ne, fits, rfl,
        rfl⟩ := step
      exact (StringCall.stringReadExternal_callRunAt (strings rfl) nextFast found payload encoded
        (Nat.lt_trans (String.Pos.Raw.byteIdx_lt_byteIdx_next text ⟨n⟩) fits)
        (Contract.stringNextFastRead_of_next' valid ne fits)
        (fun _ => ⟨.tagged _ (by rw [CertiLean.Runtime.smallNatBound_lean64]; exact fits),
          trivial⟩) typed).fundefCallRunAt _ _
  | rawGetFast =>
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl, found, payload, encoded, small, valid, ne, rfl,
        rfl⟩ := step
      exact (StringCall.stringReadExternal_callRunAt (strings rfl) decode found
        payload encoded small (Contract.stringCharRead_of_get' valid ne)
        (fun _ => ⟨.uint32 _, trivial⟩) typed).fundefCallRunAt _ _
  | memcmp =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, found, payload, found',
        payload', encoded, encoded', smallLeft, smallRight, smallLength, left, right, rfl, rfl⟩ :=
        step
      exact (StringCall.memcmpExternal_callRunAt (strings rfl)
        (sourceCode := ArrayOp.memcmpCode .memcmp) (fun o => by cases o <;> rfl) memcmpEq found
        payload found' payload' encoded encoded' smallLeft smallRight smallLength left right
        typed).fundefCallRunAt _ _
  | memcmpLt =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, found, payload, found',
        payload', encoded, encoded', smallLeft, smallRight, smallLength, left, right, rfl, rfl⟩ :=
        step
      exact (StringCall.memcmpExternal_callRunAt (strings rfl)
        (sourceCode := ArrayOp.memcmpCode .memcmpLt) (fun o => by cases o <;> rfl) memcmpLt found
        payload found' payload' encoded encoded' smallLeft smallRight smallLength left right
        typed).fundefCallRunAt _ _
  | memcmpCompare =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, found, payload, found',
        payload', encoded, encoded', smallLeft, smallRight, smallLength, left, right, rfl, rfl⟩ :=
        step
      exact (StringCall.memcmpExternal_callRunAt (strings rfl)
        (sourceCode := ArrayOp.memcmpCode .memcmpCompare) (fun o => by cases o <;> rfl)
        memcmpCompare found payload found' payload' encoded encoded' smallLeft smallRight
        smallLength left right typed).fundefCallRunAt _ _
  | mkEmpty | emptyWithCapacity | push | extract | rawExtract | set
  | uset | getInternal | uget | replicate | pop | swap | thunkGet | swapIfInBounds
  | internalExtract =>
      exact absurd kept (by decide)

/-- **The call step of every operation of the table.** In every program, at every runtime that
includes the contracts of `arrayEntries`, every source step of every operation `op` of the table on
`values` with a result that satisfies `resultTyped` has a `FundefCallRunAt GatedCountedTie` of
`callee op` on the values at the arguments that the C call passes (`presentBy op.dropped values`),
at every premise `strings` that holds at the operations on strings (`used`) and every premise
`counts` that holds at the owned reads (`owned`): `keptCallee_callRunAt` at the reads (`keptOp`),
and `empty_callRunAt`, `push_callRunAt`, `extractExternal_callRunAt` (twice),
`setExternal_callRunAt`, `usetExternal_callRunAt`, `getOwnedExternal_callRunAt`,
`ugetOwnedExternal_callRunAt`, `replicate_callRunAt`, `popExternal_callRunAt`,
`swapExternal_callRunAt`, `ThunkCall.thunkGetExternal_callRunAt` and
`swapIfInBoundsExternal_callRunAt` at the other operations, one per row. -/
theorem callee_callRunAt [ObjectReading] {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {counts strings thunks : Prop} (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (op : ArrayOp) (used : stringOp op = true → strings) (thunked : op = .thunkGet → thunks)
    (owned : ownedOp op = true → counts)
    {resultTyped : CertiLean.Runtime.Value → Prop} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step op values state finalState result)
    (typed : resultTyped result) :
    FundefCallRunAt (GatedCountedTie counts strings thunks) program runtime projectionIds (callee op)
      (calleeParameters op) resultTyped (presentBy op.dropped values) state finalState result := by
  by_cases read : keptOp op = true
  · exact keptCallee_callRunAt includes op read (fun tie => tie.1.1)
      (fun string => fun tie => (tie.1.2 (used string)).1) step typed
  have empty := includes.one Contract.arrayEmptyEntry (by simp [arrayEntries])
  have push := includes.one Contract.arrayPushEntry (by simp [arrayEntries])
  have extract := includes.one Contract.stringExtractFastEntry (by simp [arrayEntries])
  have rawExtract := includes.one Contract.stringExtractRawEntry (by simp [arrayEntries])
  have set := includes.one Contract.arraySetEntry (by simp [arrayEntries])
  have uset := includes.one Contract.arrayUsetEntry (by simp [arrayEntries])
  have fget := includes.one Contract.arrayFgetEntry (by simp [arrayEntries])
  have uget := includes.one Contract.arrayUgetEntry (by simp [arrayEntries])
  have replicate := includes.one Contract.arrayReplicateEntry (by simp [arrayEntries])
  have pop := includes.one Contract.arrayPopEntry (by simp [arrayEntries])
  have swap := includes.one Contract.arraySwapEntry (by simp [arrayEntries])
  have thunk := includes.one Contract.thunkGetEntry (by simp [arrayEntries])
  have swapIf := includes.one Contract.arraySwapIfInBoundsEntry (by simp [arrayEntries])
  have prefixed : ∀ n k, op.dropped = List.replicate n true ++ List.replicate k false →
      presentBy op.dropped values = values.drop n := fun n k mask =>
    mask ▸ presentBy_prefix n k values
  cases op with
  | size | usize | utf8ByteSize | decEq | utf8Get | getBorrowed | ugetBorrowed
  | utf8Next | utf8Prev | utf8Byte | decodeChar | getBangBorrowed | posNext | atEnd | length
  | rawNextFast | rawGetFast | memcmp | memcmpLt | memcmpCompare | internalLength | internalGet
  | internalNext | internalAtEnd | internalByte =>
      exact absurd rfl read
  | mkEmpty =>
      rw [prefixed 1 1 rfl]
      obtain ⟨_, _, rfl, -⟩ := id step
      exact (empty_callRunAt empty (Or.inl rfl) step typed).fundefCallRunAt _ _
  | emptyWithCapacity =>
      rw [prefixed 1 1 rfl]
      obtain ⟨_, _, rfl, -⟩ := id step
      exact (empty_callRunAt empty (Or.inr rfl) step typed).fundefCallRunAt _ _
  | push =>
      rw [prefixed 1 2 rfl]
      obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := id step
      exact (push_callRunAt push step typed).fundefCallRunAt _ _
  | extract =>
      rw [prefixed 0 3 rfl]
      exact (extractExternal_callRunAt (used rfl) extract step typed).fundefCallRunAt _ _
  | rawExtract | internalExtract =>
      rw [prefixed 0 3 rfl]
      exact (extractExternal_callRunAt (used rfl) rawExtract step typed).fundefCallRunAt _ _
  | set =>
      exact (setExternal_callRunAt set step typed).fundefCallRunAt _ _
  | uset =>
      exact (usetExternal_callRunAt uset step typed).fundefCallRunAt _ _
  | getInternal =>
      obtain ⟨_, _, _, _, _, _, _, _, rfl, found, payload, below, got, -, increment⟩ := step
      obtain rfl : counts = True := eq_true (owned rfl)
      exact (getOwnedExternal_callRunAt fget found payload below got increment
        typed).fundefCallRunAt _ _
  | uget =>
      obtain ⟨_, _, _, _, _, _, _, _, rfl, found, payload, below, got, -, increment⟩ := step
      obtain rfl : counts = True := eq_true (owned rfl)
      exact (ugetOwnedExternal_callRunAt uget found payload below got increment
        typed).fundefCallRunAt _ _
  | replicate =>
      rw [prefixed 1 2 rfl]
      obtain ⟨_, _, _, _, rfl, -⟩ := id step
      obtain rfl : counts = True := eq_true (owned rfl)
      exact (replicate_callRunAt replicate step typed).fundefCallRunAt _ _
  | pop =>
      exact (popExternal_callRunAt pop step typed).fundefCallRunAt _ _
  | swap =>
      exact (swapExternal_callRunAt swap step typed).fundefCallRunAt _ _
  | thunkGet =>
      rw [prefixed 1 1 rfl]
      obtain ⟨_, _, _, _, rfl, found, payload, -, increment⟩ := step
      obtain rfl : counts = True := eq_true (owned rfl)
      exact (ThunkCall.thunkGetExternal_callRunAt thunk (used rfl) (thunked rfl) found payload
        increment typed).fundefCallRunAt _ _
  | swapIfInBounds =>
      exact (swapIfInBoundsExternal_callRunAt swapIf step typed).fundefCallRunAt _ _

/-- **A step of an operation of the table keeps the locals.** Every source step of every operation
`op` of the table reads every local of its final state as of its first state: the reads keep the
state, the allocating operations only allocate, and the owned reads only raise a count
(`CertiLean.Runtime.Increment.preserves_read`). -/
theorem _root_.CertiLean.Source.Model.ArrayOp.Step.reads {op : ArrayOp}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (step : ArrayOp.Step op values state finalState result) :
    ∀ fvarId, finalState.read fvarId = state.read fvarId := by
  cases op with
  | mkEmpty | emptyWithCapacity =>
      obtain ⟨_, _, _, _, allocated⟩ := step
      obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
      exact fun _ => rfl
  | push =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | size | utf8ByteSize | usize =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | decEq =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | utf8Get | utf8Next | utf8Prev | internalGet | internalNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | utf8Byte | decodeChar | internalByte =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | posNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | atEnd | internalAtEnd =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | length | internalLength =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | rawNextFast | rawGetFast =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | extract | rawExtract | internalExtract =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, allocated⟩ := step
      obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
      exact fun _ => rfl
  | getBorrowed | ugetBorrowed | getBangBorrowed =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact fun _ => rfl
  | set | uset =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | getInternal | uget =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, increment⟩ := step
      exact CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ increment
  | thunkGet =>
      obtain ⟨_, _, _, _, _, _, _, _, increment⟩ := step
      exact CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ increment
  | replicate =>
      obtain ⟨_, n, v, middle, _, _, _, _, allocated, increment⟩ := step
      obtain rfl : middle = (state.allocate
          (CertiLean.Source.Model.arrayObject n (List.replicate n v))).1 :=
        congrArg Prod.fst allocated
      exact fun x => (CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ increment x :)
  | pop =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | swap =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | swapIfInBounds =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, rfl⟩ | ⟨_, rfl⟩⟩ := step <;>
        exact fun _ => rfl
  | memcmp | memcmpLt | memcmpCompare =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, rfl, -⟩ := step
      exact fun _ => rfl

/-- **The calls of the table.** In every program, at every runtime that includes the contracts of
`arrayEntries`, every call of the name of an operation `op` at `Source.Model.prims` with the `Array`
calls keeps the local reads and, with a result that satisfies `resultTyped`, has a `FundefCallRunAt
(GatedCountedTie counts strings thunks)` (`strings` holds at the operations on strings, `thunks` at
`Thunk.get`, `counts` at the owned reads) of `callee op` on its values at the arguments that the
emitter passes to a standard extern (`presentBy op.dropped values`): `callee_callRunAt` and
`ArrayOp.Step.reads`. -/
theorem callee_calls [ObjectReading] {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {counts strings thunks : Prop} (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (op : ArrayOp) (used : stringOp op = true → strings) (thunked : op = .thunkGet → thunks)
    (owned : ownedOp op = true → counts)
    {resultTyped : CertiLean.Runtime.Value → Prop} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call : CertiLean.Source.Model.prims.withArrayCalls.call op.name values state finalState
      result)
    (typed : resultTyped result) :
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      FundefCallRunAt (GatedCountedTie counts strings thunks) program runtime projectionIds (callee op)
        (calleeParameters op) resultTyped (presentBy op.dropped values) state finalState
          result := by
  have step := (CertiLean.Source.Model.call_withArrayCalls_prims op).mp call
  exact ⟨step.reads, callee_callRunAt includes op used thunked owned step typed⟩

end CertiLean.Tactic.Certify.ArrayCall
