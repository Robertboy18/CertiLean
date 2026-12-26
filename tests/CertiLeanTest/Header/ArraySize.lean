/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.ArraySize
import CertiLean.Contract.Certify.ArrayCall
import CertiLean.Contract.Array.Push
import CertiLean.Base.Kernel
import CertiLeanTest.Header.Int64SintSmall
import CertiLean.Tactic.Axioms

/-!
# NON-VACUITY of `lean_array_get_size`

* `testProgram`: a checked program with a `lean_array_object` composite whose `m_size` sits at
  byte 8 (the header as one 64-bit word, then `m_size` and `m_capacity`), the bodies of
  `lean_to_array`, `lean_array_size`, the Clight1 `lean_box` of LP64 and `lean_array_get_size`;
  `sizeTarget`, `toArrayTarget`, `boxTarget` and `sizeOffset` are the program premises of
  `ArraySize.callReturnsFrom_getSize`.
* `getSize_returns`: from every memory, for every list of object words whose array fits, the
  model allocation of the array and the pushes of the list under the contract of
  `lean_array_push` give an array object at a valid block, and `lean_array_get_size` of
  `testProgram` returns the scalar object of the length there, at every runtime;
  `getSize_pair` is the instance `#[0, 1]` from `Memory.empty`, whose size is 2.
* `singleTied`: a state with one valid array object at address 0 and a memory with an array
  object (`ArrayBlock`) at a valid block are related by `AllocationStateRelation` with the array
  tied (`ArrayTie`) in the world `singleWorld` that maps address 0 to that block, as soon as the
  slots are related to the elements there.
* `pairTied`: the instance `#[0, 1]` with the memory of its literal: the premises of
  `ArrayCall.size_callRunAt` hold together; `pairSize_callRunAt` is its call step there.
* `roomTied`: the instance of the empty array of capacity 1 with the memory of the allocation
  model: the premises of `ArrayCall.push_callRunAt` hold together; `roomPush_callRunAt` is its
  call step there, at the runtime extended by the contract of `lean_array_push`;
  `roomEmpty_callRunAt` is the call step of `Array.mkEmpty` there, which allocates a second array
  at the runtime extended by the contract of `lean_mk_empty_array_with_capacity`;
  `roomTable_callRunAt` is that call step again from the table, at the runtime extended by both
  contracts, and `roomCalls` the same from the call of `Array.mkEmpty` at the source model, on
  the values without the erased type argument.
* `sizeReady`, `testDefines`: `testProgram` meets the premises of `size_callRunAt` as one
  `SizeReady`, and the premise `defines` of `RouteTie.arrayCallsRefineAt`.
-/

namespace CertiLeanTest.Header.ArraySize

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.StringSizeClight (Identifiers sizeFunction toStringFunction)
open CertiLean.EmitC.ArraySizeClight
open CertiLean.Source.Claim (arrayRep valueRep arrayDataOffset)
open CertiLean.Tactic.Header.ArraySize
open CertiLean.Tactic.Certify.ArrayCall (ArrayBlock ArrayTie GatedCountedTie RouteTie size_callRunAt
  push_callRunAt empty_callRunAt arrayEntries callee calleeParameters SizeReady callee_callRunAt
  callee_calls)
open CertiLeanTest.Header.Int64SintSmall (boxIds)

/-- The LP64 `lean_object *`. -/
abbrev objectPointer : Clight.CType :=
  InitializationHeaderClight.objectPointerType LP64ClightContext.context

/-- The identifiers of the three functions and their variables: `lean_box` at the identifier of
the Clight1 `lean_box` of `boxIds`, the others `1` to `9` without `4`. -/
abbrev ids : Identifiers where
  toString := .one
  size := .bit0 .one
  box := boxIds.box
  stringObject := .bit1 .one
  sizeMember := .bit1 (.bit0 .one)
  object := .bit0 (.bit1 .one)
  string := .bit1 (.bit1 .one)
  firstTemporary := .bit0 (.bit0 (.bit0 .one))
  secondTemporary := .bit1 (.bit0 (.bit0 .one))

/-- The identifier of `lean_array_get_size`, `10`. -/
abbrev getSizeId : Clight.Ident := .bit0 (.bit1 (.bit0 .one))

/-- The other members of the array composite: the header word and `m_capacity`, `11` and
`12`. -/
abbrev headerMember : Clight.Ident := .bit1 (.bit1 (.bit0 .one))
@[inherit_doc headerMember] abbrev capacityMember : Clight.Ident := .bit0 (.bit0 (.bit1 .one))

/-- The composite `lean_array_object` of the test: the 8 header bytes as one 64-bit word, then
`m_size` and `m_capacity`, each a 64-bit word. -/
def arrayComposite : Clight.CompositeDefinition where
  name := ids.stringObject
  kind := .struct
  members := [.plain headerMember ScalarClight.uint64Type,
    .plain ids.sizeMember ScalarClight.uint64Type, .plain capacityMember ScalarClight.uint64Type]
  attr := Clight.noAttr

/-- The program input of `lean_to_array`, `lean_array_size`, the Clight1 `lean_box` of LP64 and
`lean_array_get_size`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := [arrayComposite]
  definitions :=
    [(ids.toString, .function (.internal (toStringFunction objectPointer ids))),
      (ids.size, .function (.internal (sizeFunction objectPointer ids))),
      (ids.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))),
      (getSizeId, .function (.internal (getSizeFunction objectPointer ids)))]
  publicNames := []
  main := getSizeId

/-- The checked program of `testInput`, with its composite environment. -/
def testProgram : CheckedProgram where
  input := testInput
  composites :=
    (buildCompositeEnvironment testInput.compositeTypes).toOption.getD CompositeEnvironment.empty
  compositeCheck := by kernel_rfl

/-- The definition names of `testProgram` are distinct. -/
theorem namesNodup : (testProgram.input.definitions.map Prod.fst).Nodup := by
  decide

/-- The call target of `lean_array_size` in `lean_array_get_size`. -/
theorem sizeTarget :
    CallTarget testProgram (getSizeFunction objectPointer ids) ids.size
      (sizeFunction objectPointer ids) :=
  ⟨namesNodup, .tail _ (.head _), by decide⟩

/-- The call target of `lean_to_array` in `lean_array_size`. -/
theorem toArrayTarget :
    CallTarget testProgram (sizeFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids) :=
  ⟨namesNodup, .head _, by decide⟩

/-- The call target of `lean_box` in `lean_array_get_size`. -/
theorem boxTarget :
    CallTarget testProgram (getSizeFunction objectPointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds) :=
  ⟨namesNodup, .tail _ (.tail _ (.head _)), by decide⟩

/-- `m_size` sits at byte 8 of the composite of `testProgram`. -/
theorem sizeOffset :
    FieldLayout.structFieldOffset testProgram.composites ids.stringObject ids.sizeMember =
      some (Offset.ofInt 8, .full) := by
  decide +kernel

/-- **The satisfiability instance of `callReturnsFrom_getSize_small`.** From every memory, for
every list `ys` of object words whose array object fits in memory, the model allocation of
`lean_mk_empty_array_with_capacity ys.length` and the pushes of `ys` under the contract of
`lean_array_push` give an array object that represents `ys` at the offset 0 of the valid block
`memory.nextBlock`, and there `lean_array_get_size` of `testProgram` returns the scalar object of
`ys.length`, at every runtime. -/
theorem getSize_returns (runtime : Runtime.Interface) (memory : Memory.State) (ys : List Value)
    (fits : arrayDataOffset + 8 * ys.length < UInt64.size)
    (canonical : ∀ y ∈ ys,
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) y) :
    ∃ (allocated arrayMemory finalMemory : Memory.State),
      CertiLean.Source.Claim.arrayAllocationMemory memory ys.length = some allocated ∧
      Contract.ArrayPushes (.pointer memory.nextBlock Offset.zero) ys allocated arrayMemory ∧
      (arrayRep valueRep).holds arrayMemory ys (.pointer memory.nextBlock Offset.zero) ∧
      arrayMemory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom testProgram runtime (getSizeFunction objectPointer ids)
        [.pointer memory.nextBlock Offset.zero] arrayMemory finalMemory
        (.long (taggedWord ys.length)) ∧
      ∀ (ghost : MpzGhost) (later : Memory.State),
        ghost.natOf later (.long (taggedWord ys.length)) = some ys.length := by
  obtain ⟨allocated, arrayMemory, equation, pushes, holds, valid, -⟩ :=
    Contract.arrayLiteral_exists memory ys fits canonical
  have small : ys.length < CertiLean.Source.Model.bound := by
    have bound : CertiLean.Source.Model.bound = 2 ^ 63 := rfl
    simp only [arrayDataOffset, UInt64.size] at fits
    omega
  obtain ⟨finalMemory, preservation, run, scalar⟩ :=
    callReturnsFrom_getSize_small ids boxIds sizeTarget toArrayTarget boxTarget sizeOffset valid
      holds small
  exact ⟨allocated, arrayMemory, finalMemory, equation, pushes, holds, preservation, run, scalar⟩

/-- The instance `#[0, 1]` from `Memory.empty`: `lean_array_get_size` returns `lean_box(2)`. -/
theorem getSize_pair (runtime : Runtime.Interface) :
    ∃ (arrayMemory finalMemory : Memory.State),
      (arrayRep valueRep).holds arrayMemory [.long 1, .long 3]
        (.pointer Memory.empty.nextBlock Offset.zero) ∧
      CallReturnsFrom testProgram runtime (getSizeFunction objectPointer ids)
        [.pointer Memory.empty.nextBlock Offset.zero] arrayMemory finalMemory
        (.long (taggedWord 2)) := by
  obtain ⟨-, arrayMemory, finalMemory, -, -, holds, -, run, -⟩ :=
    getSize_returns runtime Memory.empty [.long 1, .long 3] (by decide)
      fun y mem => by simp at mem; rcases mem with rfl | rfl <;> trivial
  exact ⟨arrayMemory, finalMemory, holds, run⟩

/-- The source state with `object` at address 0 and nothing else. -/
def single (object : CertiLean.Runtime.HeapObject) : CertiLean.Runtime.State :=
  (CertiLean.Runtime.State.empty.allocate object).1

/-- The heap of `single object` holds `object` at address 0 and nothing else. -/
theorem single_heap (object : CertiLean.Runtime.HeapObject)
    (address : CertiLean.Runtime.Address) :
    (single object).heap address = if address = 0 then some object else none := by
  simp [single, CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert,
    CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty]

/-- The world of one source address, 0, at the valid block `block` of `memory`. -/
def singleWorld (memory : Memory.State) (block : Block) (valid : memory.validBlock block) :
    BlockAllocation where
  sourceNext := 1
  targetNext := memory.nextBlock
  digits := .witness
  embedding :=
    { toBlock := fun _ => block
      maps_below := fun _ => valid
      injective_below := fun {left right} (l : left < 1) (r : right < 1) _ =>
        (Nat.lt_one_iff.mp l).trans (Nat.lt_one_iff.mp r).symm }

/-- **One object related.** For every projection naming, the state `single object` of a valid object
that is not a constructor is related to every memory with a valid block `block` in `singleWorld`, by
`AllocationStateRelation` with no reserved block: the relation reads the constructors only. -/
theorem singleRelated (projectionIds : ProjectionHeaderClight.Identifiers)
    {object : CertiLean.Runtime.HeapObject}
    (objectValid : object.Valid CertiLean.RuntimeLimits.lean64)
    (plain : ∀ fields usizes bytes, object.payload ≠ .constructor fields usizes bytes)
    {memory : Memory.State} {block : Block} (valid : memory.validBlock block) :
    AllocationStateRelation projectionIds (fun _ => False) (singleWorld memory block valid)
      (single object) memory := by
  have lookup : ∀ {address found}, (single object).heap address = some found →
      address = 0 ∧ found = object := by
    intro address found here
    rw [single_heap] at here
    split at here
    · exact ⟨by assumption, (Option.some.inj here).symm⟩
    · cases here
  refine
    { sourceNext_eq := rfl, targetNext_eq := rfl, sourceWellFormed := ?_,
      avoidsReserved := fun _ _ reserved => reserved, constructors := ?_ }
  · refine ⟨fun address found here => ?_, fun address found here => ?_⟩
    · obtain ⟨rfl, -⟩ := lookup here
      exact Nat.zero_lt_one
    · obtain ⟨-, rfl⟩ := lookup here
      exact objectValid
  · intro address found fields usizes bytes here payload
    obtain ⟨-, rfl⟩ := lookup here
    exact absurd payload (plain fields usizes bytes)

/-- **One array object tied.** For every projection naming, the state `single object` of a valid
array object of size `size`, capacity `capacity` and elements `elements` is related to every
memory with an array object (`ArrayBlock`) of its count, size and capacity at a valid block
`block`, whose slots are related to `elements` in `singleWorld`, by `AllocationStateRelation`
with no reserved block, with the array tied (`ArrayTie`). -/
theorem singleTied (projectionIds : ProjectionHeaderClight.Identifiers)
    {object : CertiLean.Runtime.HeapObject}
    (objectValid : object.Valid CertiLean.RuntimeLimits.lean64) {size capacity : Nat}
    {elements : List CertiLean.Runtime.Value}
    (payload : object.payload = .array size capacity elements) {memory : Memory.State}
    {block : Block} (valid : memory.validBlock block) {values : List Value}
    (array : ArrayBlock memory block object.header.references size capacity values)
    (related : ∀ i (he : i < elements.length) (hv : i < values.length),
      (singleWorld memory block valid).ValueRelation elements[i] values[i]) :
    AllocationStateRelation projectionIds (fun _ => False) (singleWorld memory block valid)
        (single object) memory ∧
      ArrayTie (singleWorld memory block valid) (single object) memory := by
  refine ⟨singleRelated projectionIds objectValid (by simp [payload]) valid, ?_⟩
  intro address found size' capacity' elements' here payload'
  rw [single_heap] at here
  split at here
  · subst address
    cases here
    rw [payload] at payload'
    cases payload'
    exact ⟨values, array, related⟩
  · cases here

/-- The source object of `#[0, 1]`: `arrayObject 2 [.tagged 0, .tagged 1]`. -/
abbrev pairObject : CertiLean.Runtime.HeapObject :=
  CertiLean.Source.Model.arrayObject 2 [.tagged 0, .tagged 1]

/-- **The premises of `size_callRunAt` together.** For every projection naming, the memory of
the literal `#[0, 1]` from `Memory.empty` and `single pairObject` are related with the array
tied, in a world that maps address 0 to the block of the literal. -/
theorem pairTied (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      allocation.embedding 0 = Memory.empty.nextBlock ∧
      AllocationStateRelation projectionIds (fun _ => False) allocation (single pairObject)
        memory ∧
      ArrayTie allocation (single pairObject) memory := by
  obtain ⟨-, memory, -, -, holds, valid, fields, exclusive, writable⟩ :=
    Contract.arrayLiteral_exists Memory.empty [.long (taggedWord 0), .long (taggedWord 1)]
      (by decide) fun y mem => by simp at mem; rcases mem with rfl | rfl <;> trivial
  refine ⟨singleWorld memory _ valid, memory, rfl, singleTied projectionIds
    (CertiLean.Source.Model.ArrayOp.arrayObject_valid (by decide) fun value mem => by
      simp at mem; rcases mem with rfl | rfl <;> trivial)
    rfl valid (ArrayBlock.of_rep holds fields writable exclusive) fun i he hv => ?_⟩
  match i, he with
  | 0, _ => exact ⟨.tagged 0 (by decide), trivial⟩
  | 1, _ => exact ⟨.tagged 1 (by decide), trivial⟩

/-- **The call step of `Array.size` on `#[0, 1]`.** The source step of `ArrayOp.size` on the
array of `single pairObject` returns the tagged 2, and `lean_array_get_size` of `testProgram` has
the `ClightCallRunAt ArrayTie` of that step, at every runtime and projection naming. -/
theorem pairSize_callRunAt (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CertiLean.Source.Model.ArrayOp.Step .size [.tagged 0, .heap 0] (single pairObject)
        (single pairObject) (.tagged 2) ∧
      ClightCallRunAt ArrayTie testProgram runtime projectionIds
        (getSizeFunction objectPointer ids) (fun _ => True) [.heap 0] (single pairObject)
        (single pairObject) (.tagged 2) := by
  have step : CertiLean.Source.Model.ArrayOp.Step .size [.tagged 0, .heap 0]
      (single pairObject) (single pairObject) (.tagged 2) :=
    ⟨.tagged 0, 0, pairObject, 2, 2, [.tagged 0, .tagged 1], rfl, by rw [single_heap]; rfl, rfl,
      by decide, rfl, rfl⟩
  exact ⟨step, size_callRunAt ids boxIds sizeTarget toArrayTarget boxTarget sizeOffset step
    trivial⟩

/-- The source object of the empty array of capacity 1: `arrayObject 1 []`. -/
abbrev roomObject : CertiLean.Runtime.HeapObject := CertiLean.Source.Model.arrayObject 1 []

/-- **The premises of `push_callRunAt` together.** For every projection naming, the memory of the
allocation model of capacity 1 from `Memory.empty` and `single roomObject` are related with the
array tied, in a world that maps address 0 to the new block. -/
theorem roomTied (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      allocation.embedding 0 = Memory.empty.nextBlock ∧
      AllocationStateRelation projectionIds (fun _ => False) allocation (single roomObject)
        memory ∧
      ArrayTie allocation (single roomObject) memory := by
  obtain ⟨memory, -, fields, exclusive, writable, valid⟩ :=
    CertiLean.Source.Claim.arrayAllocationMemory_exists Memory.empty (capacity := 1) (by decide)
  exact ⟨singleWorld memory _ valid, memory, rfl, singleTied projectionIds
    (CertiLean.Source.Model.ArrayOp.arrayObject_valid (by decide) fun _ mem => by simp at mem)
    rfl valid (ArrayBlock.of_rep (CertiLean.Source.Claim.arrayRep_nil valueRep fields) fields
      writable exclusive) fun _ he _ => absurd he (Nat.not_lt_zero _)⟩

/-- **The call step of `Array.push` on the empty array of capacity 1.** The source step of
`ArrayOp.push` of the tagged 7 on the array of `single roomObject` returns the array, now `#[7]`,
and `lean_array_push` has the `ExternalCallRunAt RouteTie` of that step at every runtime extended
by its contract, for every ghost, projection naming and list of parameter types. -/
theorem roomPush_callRunAt (base : Runtime.Interface) (ghost : MpzGhost)
    (projectionIds : ProjectionHeaderClight.Identifiers) (parameterTypes : List Clight.CType) :
    CertiLean.Source.Model.ArrayOp.Step .push [.tagged 0, .heap 0, .tagged 7] (single roomObject)
        ((single roomObject).replaceObject 0
          { roomObject with payload := .array 1 1 [.tagged 7] }) (.heap 0) ∧
      ExternalCallRunAt (RouteTie False) testProgram
        (externalUnion base (ContractLayer.Call [Contract.arrayPushEntry] ghost base))
        projectionIds Contract.arrayPushEntry.external parameterTypes (fun _ => True)
        [.heap 0, .tagged 7] (single roomObject)
        ((single roomObject).replaceObject 0
          { roomObject with payload := .array 1 1 [.tagged 7] }) (.heap 0) := by
  have step : CertiLean.Source.Model.ArrayOp.Step .push [.tagged 0, .heap 0, .tagged 7]
      (single roomObject)
      ((single roomObject).replaceObject 0
        { roomObject with payload := .array 1 1 [.tagged 7] }) (.heap 0) :=
    ⟨.tagged 0, 0, roomObject, .tagged 7, 0, 1, [], rfl, by rw [single_heap]; rfl, rfl, rfl,
      by decide, trivial, rfl, rfl⟩
  refine ⟨step, ?_⟩
  rw [RouteTie.eq_gated, ← GatedCountedTie.of_false]
  exact push_callRunAt (Contract.includesOf_arrayPush base ghost) step trivial

/-- **The call step of `Array.mkEmpty` from the heap of `single roomObject`.** The source step of
`ArrayOp.mkEmpty` of the tagged capacity 1 allocates a second empty array of capacity 1 at address
1, and `lean_mk_empty_array_with_capacity` has the `ExternalCallRunAt RouteTie` of that step at
every runtime extended by its contract, for every ghost, projection naming and list of parameter
types. -/
theorem roomEmpty_callRunAt (base : Runtime.Interface) (ghost : MpzGhost)
    (projectionIds : ProjectionHeaderClight.Identifiers) (parameterTypes : List Clight.CType) :
    CertiLean.Source.Model.ArrayOp.Step .mkEmpty [.tagged 0, .tagged 1] (single roomObject)
        ((single roomObject).allocate roomObject).1 (.heap 1) ∧
      ExternalCallRunAt (RouteTie False) testProgram
        (externalUnion base (ContractLayer.Call [Contract.arrayEmptyEntry] ghost base))
        projectionIds Contract.arrayEmptyEntry.external parameterTypes (fun _ => True)
        [.tagged 1] (single roomObject) ((single roomObject).allocate roomObject).1 (.heap 1) := by
  have step : CertiLean.Source.Model.ArrayOp.Step .mkEmpty [.tagged 0, .tagged 1]
      (single roomObject) ((single roomObject).allocate roomObject).1 (.heap 1) :=
    ⟨.tagged 0, 1, rfl, by unfold CertiLean.Source.Model.CapacityFits; omega, rfl⟩
  refine ⟨step, ?_⟩
  rw [RouteTie.eq_gated, ← GatedCountedTie.of_false]
  exact empty_callRunAt (Contract.includesOf_arrayEmpty base ghost) (Or.inl rfl) step trivial

/-- **The table at `Array.mkEmpty`.** At the runtime extended by the contracts of
`arrayEntries`, the row of `Array.mkEmpty` of the table gives the `FundefCallRunAt RouteTie` of
`callee .mkEmpty` for the source step of `roomEmpty_callRunAt`, for every ghost and projection
naming. -/
theorem roomTable_callRunAt (base : Runtime.Interface) (ghost : MpzGhost)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    FundefCallRunAt (RouteTie False) testProgram
      (externalUnion base (ContractLayer.Call arrayEntries ghost base)) projectionIds
      (callee .mkEmpty) (calleeParameters .mkEmpty) (fun _ => True) [.tagged 1]
      (single roomObject) ((single roomObject).allocate roomObject).1 (.heap 1) := by
  rw [RouteTie.eq_gated, ← GatedCountedTie.of_false]
  exact callee_callRunAt (ContractLayer.includesOf_union arrayEntries base ghost) .mkEmpty
    (by decide) (fun _ => trivial) (by decide) (roomEmpty_callRunAt base ghost projectionIds []).1 trivial

/-- **The calls of the table at `Array.mkEmpty`.** The call of `Array.mkEmpty` on the erased type
argument and the tagged 1 at the source model with the `Array` calls keeps the local reads and
gives the `FundefCallRunAt RouteTie` of `callee .mkEmpty` on the tagged 1 alone, at the
runtime extended by the contracts of `arrayEntries`, for every ghost and projection naming. -/
theorem roomCalls (base : Runtime.Interface) (ghost : MpzGhost)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    (∀ fvarId, ((single roomObject).allocate roomObject).1.read fvarId =
        (single roomObject).read fvarId) ∧
      FundefCallRunAt (RouteTie False) testProgram
        (externalUnion base (ContractLayer.Call arrayEntries ghost base)) projectionIds
        (callee .mkEmpty) (calleeParameters .mkEmpty) (fun _ => True)
        [CertiLean.Runtime.Value.tagged 0, .tagged 1].tail (single roomObject)
        ((single roomObject).allocate roomObject).1 (.heap 1) := by
  rw [RouteTie.eq_gated, ← GatedCountedTie.of_false]
  exact callee_calls (ContractLayer.includesOf_union arrayEntries base ghost) .mkEmpty
    (by decide) (fun _ => trivial) (by decide) ((CertiLean.Source.Model.call_withArrayCalls_prims .mkEmpty).mpr
      (roomEmpty_callRunAt base ghost projectionIds []).1) trivial

/-- `testProgram` meets the premises of `size_callRunAt` at `ids` and `boxIds` (`SizeReady`). -/
theorem sizeReady : SizeReady testProgram ids boxIds :=
  ⟨sizeTarget, toArrayTarget, boxTarget, sizeOffset⟩

/-- `testProgram` meets the premise `defines` of `RouteTie.arrayCallsRefineAt`: no definition of
it is at the LP64 identifier of the C name of an operation of the table. -/
theorem testDefines (op : CertiLean.Source.Model.ArrayOp) (identifier : Clight.Ident)
    (fundef : Clight.Fundef)
    (resolved : LP64ClightContext.context.identifier op.symbol = some identifier)
    (member : (identifier, .function fundef) ∈ testProgram.input.definitions) :
    fundef = callee op := by
  have distinct : ∀ entry ∈ testProgram.input.definitions,
      ∀ op ∈ CertiLean.Source.Model.ArrayOp.all,
        LP64ClightContext.context.identifier op.symbol ≠ some entry.1 := by
    decide +kernel
  exact absurd resolved
    (distinct _ member op (CertiLean.Source.Model.ArrayOp.mem_all op))

/-- info: #assert_axioms: checked 28, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sizeOffset getSize_returns getSize_pair callReturnsFrom_getSize
  callReturnsFrom_getSize_small CertiLean.Tactic.Header.StringSize.callReturnsFrom_sizeWord
  Contract.arrayLiteral_exists single_heap singleTied pairTied pairSize_callRunAt roomTied
  roomPush_callRunAt roomEmpty_callRunAt size_callRunAt push_callRunAt empty_callRunAt
  Contract.arrayEmpty_model CertiLean.Tactic.Certify.ArrayCall.ArrayTieAt.preserveTarget
  CertiLean.Tactic.Certify.ArrayCall.ArrayBlock.of_rep
  CertiLean.Tactic.Certify.ArrayCall.RouteTie.write_of_assign roomTable_callRunAt
  callee_callRunAt roomCalls callee_calls sizeReady testDefines
  CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.includesOf_union

end CertiLeanTest.Header.ArraySize
