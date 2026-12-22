/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Call.External
import CertiLean.Simulation.Concrete.Data.LetCall
import CertiLean.Source.Claim.ArrayCall
import CertiLean.Source.Claim.ArrayRep
import CertiLean.Source.Claim.StringData
import CertiLean.Tactic.Certify.StringCall
import CertiLean.Tactic.Certify.ThunkTie

/-!
# The tie of the array objects of the source heap to memory

The block-world relation `AllocationStateRelation` ties the constructor objects of the source
heap to memory and says nothing of its array objects. `ArrayTie` is the tie of the array objects:
every array object of the heap is, at the block of its address, an array object of memory
(`ArrayBlock`) with its size and capacity, writable, with `m_rc = 1` when its count is the
single-threaded 1, whose slots hold values related to its elements. It is the invariant `good` of
`ClightCallRunAt` and `ExternalCallRunAt` at the calls of the `Array` externs.

* `ArrayBlock.ofAgreesAt`, `ArrayBlock.rep`, `ArrayBlock.of_rep`: an array object of a block is
  one of every memory that agrees at the block; it represents its slots by `arrayRep valueRep`;
  a represented array with its fields, writable and with `m_rc = 1`, is one.
* `ArrayTieAt count`: the array tie with the count `count object` of each array object;
  `ArrayTie` is it at the count of each header. At every count: `ArrayTieAt.preserveTarget`: the
  tie survives every memory that preserves the existing blocks, in every world that extends the
  caller's, for the same source heap; `ArrayTieAt.write`: the write of a source local with the
  assignment of a local block; `ArrayTieAt.freeList`: the release of the local blocks at a return;
  `ArrayTieAt.allocateConstructor`: the allocation of a constructor object; `ArrayTieAt.heap`: it
  reads the source state only through its heap.
* `GatedRouteTieAt count strings thunks`: the array tie at `count`, the string tie
  (`StringCall.StringTie`) under `strings` and the thunk tie (`ThunkCall.ThunkTie`) under
  `strings` and `thunks`, together; `GatedRouteTie`: **the tie of the array route**, it at the
  count of each header; `GatedRouteTieAt.of_not_thunk`: at a false `thunks` it is the tie without
  the thunk tie; `ThunksDefined`: the program defines `lean_thunk_get_own`, the premise `thunks`
  of the claims; `RouteTieAt`, `RouteTie`: the ties with the thunk tie under `strings` alone, the
  instances at `thunks := True` (`RouteTieAt.eq_gated`, `RouteTie.eq_gated`);
  `GatedRouteTie.write_of_assign`: it survives the store of a call's result into the destination
  local of its `let` (the premise `storeKeeps` of
  `LocatedRecursiveWith.fundefCallLetAt_of_lowering`).
* `GatedRouteTieAt.replaceObject`: the tie at every count survives the replacement of a heap
  object in a memory that agrees at every other block, the replacement an array, string or forced
  thunk object of that memory there;
  `GatedRouteTie.increment`: an increment of a heap object with its count write (`IncrementMemory`),
  its count live if it is an array. An increment that leaves a single-threaded 1 is an increment
  by 0 of the single-threaded 1 (`RefCount.increment_eq_singleThreaded_one`), whose count write
  stores the word it reads (`RcModel.incRefN_zero_right`); `ArrayBlock.count`: an array object
  of a block survives every memory that reads the same words from byte 4 of the block on and
  grants the same writes, with every count whose single-threaded 1 that memory reads at byte 0.
* `GatedCountedTie`: the tie of the array route and, under a premise `counts`, the counts of every
  heap object at headroom 0 (`CountsReady 0`); at `counts := False` it is the tie of the array
  route (`GatedCountedTie.of_false`); `CountedTie` is it with the thunk tie under `strings`
  (`CountedTie.eq_gated`). `CountsReady.replaceObject_kept`: the counts survive the replacement of
  an object by one with the same count at a memory that keeps the `m_rc` word of its block and
  agrees at every other block; `arrayAllocationMemory_countWritable`: the `m_rc` field of a fresh
  array is writable (`Source.Claim.stringAllocationMemory_countWritable` for a fresh string).
## Scope

Every statement holds for every checked program, every runtime interface and every array of the heap
tied by `ArrayTie`, the string statements for every string of the heap tied by
`StringCall.StringTie`. The call steps of the `Array` externs over these ties are in
`CertiLean.Tactic.Certify.ArrayCall`.
-/

namespace CertiLean.Runtime

/-- An increment of a live count that leaves the single-threaded 1 is an increment by 0 of the
single-threaded 1. -/
theorem RefCount.increment_eq_singleThreaded_one {references : RefCount} {count : Nat}
    (live : references.Live) (one : references.increment count = .singleThreaded 1) :
    references = .singleThreaded 1 ∧ count = 0 := by
  cases references with
  | uncounted => cases one
  | stuck => cases one
  | singleThreaded current =>
      simp only [RefCount.increment] at one
      split at one
      · injection one with sum
        simp only [RefCount.Live] at live
        exact ⟨by rw [show current = 1 by omega], by omega⟩
      · cases one
  | multiThreaded current =>
      simp only [RefCount.increment] at one
      split at one <;> cases one

/-- A count that is counted after an increment was counted before it. -/
theorem RefCount.counted_of_increment {references : RefCount} {count : Nat}
    (counted : references.increment count ≠ .uncounted) : references ≠ .uncounted :=
  fun none => counted (by rw [none]; rfl)

/-- An increment by 0 (`lean_inc_ref_n(o, 0)`) leaves every count word. -/
theorem RcModel.incRefN_zero_right (rc : Int32) : RcModel.incRefN rc 0 = rc := by
  rw [RcModel.incRefN_of_le (by rw [USize.le_iff_toNat_le, RcModel.toNat_LEAN_RC_INC_MAX]; simp)]
  split
  · simp
  · split <;> simp

end CertiLean.Runtime

namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Source.Claim (ArrayFields ArraySlots ArrayWritable arrayRep valueRep
  arrayDataOffset arrayAllocationMemory_exists)
open CertiLean.Source.Model (ArrayOp)

section

variable [ObjectReading]

/-- The array object at offset 0 of `block` of `memory` for a source object with the count
`references`, of size `size` and capacity `capacity`, whose slots hold `values`: its fields
(`ArrayFields`), its `values.length = size` slots (`ArraySlots`), its writable size word and slots
(`ArrayWritable`), unless the object has no count and such objects may be read-only
(`ObjectReading`), and `m_rc = 1` (the `int32` at offset 0) when the count is the
single-threaded 1. -/
def ArrayBlock (memory : Memory.State) (block : Block)
    (references : CertiLean.Runtime.RefCount) (size capacity : Nat) (values : List Value) :
    Prop :=
  ArrayFields memory block size capacity ∧ values.length = size ∧ ArraySlots memory block values ∧
    ((ObjectReading.readOnly → references ≠ .uncounted) → ArrayWritable memory block capacity) ∧
    (references = .singleThreaded 1 → memory.load .int32 block 0 = some (.int Word32.one))

namespace ArrayBlock

variable {memory later : Memory.State} {block : Block} {references : CertiLean.Runtime.RefCount}
  {size capacity : Nat} {values : List Value}

/-- An array object of a block is one of every memory that agrees with `memory` at the block. -/
theorem ofAgreesAt (array : ArrayBlock memory block references size capacity values)
    (agreement : memory.AgreesAt later block) :
    ArrayBlock later block references size capacity values := by
  obtain ⟨⟨⟨carrier, header⟩, sized, held, le, fits⟩, length, slots, writable, exclusive⟩ := array
  refine ⟨⟨⟨carrier, ?_⟩, ?_, ?_, le, fits⟩, length, fun i h => ?_,
    fun counted => ⟨?_, fun i h => ?_⟩, fun one => ?_⟩
  · rw [← agreement.load]; exact header
  · rw [← agreement.load]; exact sized
  · rw [← agreement.load]; exact held
  · rw [← agreement.load]; exact slots i h
  · rw [← agreement.validAccess]; exact (writable counted).1
  · rw [← agreement.validAccess]; exact (writable counted).2 i h
  · rw [← agreement.load]; exact exclusive one

/-- An array object of a block holding `values` represents `values` by `arrayRep valueRep`. -/
theorem rep (array : ArrayBlock memory block references size capacity values) :
    (arrayRep valueRep).holds memory values (.pointer block Offset.zero) := by
  obtain ⟨fields, length, slots, -, -⟩ := array
  exact ⟨block, capacity, values, rfl, length ▸ fields, rfl, slots, fun _ _ _ => rfl⟩

/-- An array that represents `values` by `arrayRep valueRep`, with the fields of capacity
`capacity`, writable, with `m_rc = 1`, is an array object of its block for every count. -/
theorem of_rep (holds : (arrayRep valueRep).holds memory values (.pointer block Offset.zero))
    (fields : ArrayFields memory block values.length capacity)
    (writable : ArrayWritable memory block capacity)
    (exclusive : memory.load .int32 block 0 = some (.int Word32.one)) :
    ArrayBlock memory block references values.length capacity values := by
  obtain ⟨block', -, elements, same, -, length, slots, all⟩ := holds
  obtain rfl : block = block' := by simpa using same
  obtain rfl : elements = values := List.ext_getElem length fun i he hv => all i hv he
  exact ⟨fields, rfl, slots, fun _ => writable, fun _ => exclusive⟩

end ArrayBlock

/-- **The array tie at the counts `count`.** Every array object `object` of the source heap of
`state`, of size `size`, capacity `capacity` and elements `elements`, is an array object of `memory`
(`ArrayBlock`) at the block of its address in the world `allocation`, with the count
`count object`, its size and its capacity, whose slots hold values related to `elements` in that
world. At the count of each header it is the array tie (`ArrayTie`); at a count other than the
single-threaded 1 it reads no `m_rc` word. -/
def ArrayTieAt (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State) :
    Prop :=
  ∀ address object size capacity elements, state.heap address = some object →
    object.payload = .array size capacity elements →
    ∃ values : List Value,
      ArrayBlock memory (allocation.embedding address) (count object) size capacity values ∧
      ∀ i (he : i < elements.length) (hv : i < values.length),
        allocation.ValueRelation elements[i] values[i]

/-- **The array tie.** Every array object of the source heap of `state`, of size `size`, capacity
`capacity` and elements `elements`, is an array object of `memory` (`ArrayBlock`) at the block of
its address in the world `allocation`, with its count, size and capacity, whose slots hold values
related to `elements` in that world: `ArrayTieAt` at the count of each header. -/
def ArrayTie (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ArrayTieAt (·.header.references) allocation state memory

/-- The array tie at every count (`ArrayTieAt count`) of a heap related to `memory` survives
every memory `later` that preserves the existing blocks of `memory`, in every world that extends
`allocation`. -/
theorem ArrayTieAt.preserveTarget
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tie : ArrayTieAt count allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation) :
    ArrayTieAt count laterAllocation state later := by
  intro address object size capacity elements found payload
  obtain ⟨values, array, related⟩ := tie address object size capacity elements found payload
  have block : laterAllocation.embedding address = allocation.embedding address :=
    extension.toBlock_eq (relation.heapAddressBelow found)
  refine ⟨values, ?_, fun i he hv => (related i he hv).transport extension⟩
  rw [block]
  exact array.ofAgreesAt (preservation.agrees _ (relation.heapBlockValid found))

/-- The array tie at every count (`ArrayTieAt count`) survives the write of a source local with
the assignment of a local block of the generated function: `write` changes a local of the source
state, not its heap, and the block of an allocated source address is not a local block
(`AllocationStateRelation.heapBlock_not_reserved` after the assignment), so the assignment keeps
it (`Memory.assignLocation_agreesAt_of_ne`). -/
theorem ArrayTieAt.write
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    {ids : ProjectionHeaderClight.Identifiers}
    {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value} {identifier : Clight.Ident}
    {block : Block} {localType assignedType : Clight.CType} {offset : Offset}
    {bitfield : Bitfield} {assigned : Value}
    (tie : ArrayTieAt count allocation state memory)
    (laterRelation :
      GeneratedFunctionStateRelation ids composites locals allocation (state.write fvarId value)
        laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield assigned =
        some laterMemory) :
    ArrayTieAt count allocation (state.write fvarId value) laterMemory := by
  intro address object size capacity elements finalLookup payload
  have found := finalLookup
  rw [CertiLean.Runtime.State.write_heap] at found
  obtain ⟨values, array, related⟩ := tie address object size capacity elements found payload
  have different : allocation.embedding address ≠ block := fun equal =>
    laterRelation.runtime.heapBlock_not_reserved finalLookup
      (by rw [equal]; exact laterRelation.localBlock lookup)
  exact ⟨values, array.ofAgreesAt (Memory.assignLocation_agreesAt_of_ne different assignment),
    related⟩

/-- The array tie at every count (`ArrayTieAt count`) reads the source state only through its
heap. -/
theorem ArrayTieAt.heap
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    {allocation : BlockAllocation} {state later : CertiLean.Runtime.State}
    {memory : Memory.State} (tie : ArrayTieAt count allocation state memory)
    (same : later.heap = state.heap) : ArrayTieAt count allocation later memory :=
  fun address object size capacity elements found =>
    tie address object size capacity elements (same ▸ found)

/-- The array tie at every count (`ArrayTieAt count`) survives the release of blocks of `reserved`
(`Memory.State.freeList`) at a source heap related to the released memory, whose world avoids
`reserved` (`Memory.State.freeList_agreesAt_of_blocks_ne`): the release of the local blocks of a
generated function at its return. -/
theorem ArrayTieAt.freeList
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory freed : Memory.State} {ranges : List (Block × Int × Int)}
    (tie : ArrayTieAt count allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    ArrayTieAt count allocation state freed := by
  intro address object size capacity elements found payload
  obtain ⟨values, array, related⟩ := tie address object size capacity elements found payload
  exact ⟨values, array.ofAgreesAt (memory.freeList_agreesAt_of_blocks_ne
    (fun range member equal => relation.avoidsReserved address (relation.heapAddressBelow found)
      (by rw [equal]; exact freedReserved range member)) freedEquation), related⟩

/-- The array tie at every count (`ArrayTieAt count`) survives the allocation of a constructor
object and the write of a source local, at every later world and every memory that keeps the
block of each allocated source address (`agrees`): the new object at `state.next` holds a
constructor payload, which is no array, and every older array keeps its block
(`BlockAllocation.Extends.toBlock_eq`), its memory (`ArrayBlock.ofAgreesAt`) and its related slots
(`ValueRelation.transport`). -/
theorem ArrayTieAt.allocateConstructor
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List CertiLean.Runtime.Value}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value}
    (tie : ArrayTieAt count allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (agrees :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.AgreesAt laterMemory (allocation.embedding address)) :
    ArrayTieAt count laterAllocation ((state.allocateConstructor info fields).1.write fvarId value)
      laterMemory := by
  intro address object size capacity elements found payload
  by_cases fresh : address = state.next
  · subst fresh
    have allocated :
        (state.allocateConstructor info fields).1.heap state.next = some object := found
    rw [CertiLean.Runtime.State.allocateConstructor_lookup] at allocated
    cases allocated
    simp [CertiLean.Runtime.HeapObject.initialConstructor] at payload
  · have old : state.heap address = some object :=
      (CertiLean.Runtime.State.allocate_preserves_lookup state
        (CertiLean.Runtime.HeapObject.initialConstructor info fields) address
        fresh).symm.trans found
    obtain ⟨values, array, related⟩ := tie address object size capacity elements old payload
    refine ⟨values, ?_, fun i he hv => (related i he hv).transport extension⟩
    rw [extension.toBlock_eq (relation.heapAddressBelow old)]
    exact array.ofAgreesAt (agrees old)

end

/-- The operations of the table on strings, whose calls read the string tie
(`StringCall.StringTie`): `String.utf8ByteSize`, `String.decEq`, `String.Pos.Raw.get`,
`String.extract`, `String.Pos.Raw.extract`, `String.Pos.Raw.next`, `String.Pos.Raw.prev`,
`String.getUTF8Byte`, `String.decodeChar`, `String.Pos.next`, `String.Pos.Raw.atEnd`,
`String.length`, `String.Pos.Raw.next'`, `String.Pos.Raw.get'`, the comparisons of string
slices (`memcmpStr`, `memcmpStrLt`, `memcmpStrCompare`) and the aliases `String.Internal.*`, and
`Thunk.get`, whose call reads the thunk tie (`ThunkTie`) under this premise and `ThunksDefined`. -/
def stringOp : ArrayOp → Bool
  | .utf8ByteSize | .decEq | .utf8Get | .extract | .rawExtract | .utf8Next | .utf8Prev
  | .utf8Byte | .decodeChar | .posNext | .atEnd | .length | .rawNextFast | .rawGetFast
  | .memcmp | .memcmpLt | .memcmpCompare | .internalLength | .internalGet | .internalNext
  | .internalAtEnd | .internalByte | .internalExtract | .thunkGet => true
  | _ => false

/-- The program defines a C function at the identifier of the C name of a string operation of
the table (`stringOp`): the premise under which the tie of the array route includes the string
tie. -/
def StringsDefined (program : CheckedProgram) : Prop :=
  ∃ op, stringOp op = true ∧ ∃ identifier fundef,
    LP64ClightContext.context.identifier op.symbol = some identifier ∧
      (identifier, .function fundef) ∈ program.input.definitions

/-- The program defines a C function at the identifier of `lean_thunk_get_own`, the C function of
`Thunk.get`, which reads the value word of a forced thunk: the premise `thunks` under which the
tie of the array route includes the thunk tie (`ThunkCall.ThunkTie`). A program that defines no
such function has the tie without it (`GatedRouteTieAt.of_not_thunk`), whatever string operations
it defines. -/
def ThunksDefined (program : CheckedProgram) : Prop :=
  ∃ identifier fundef,
    LP64ClightContext.context.identifier "lean_thunk_get_own" = some identifier ∧
      (identifier, .function fundef) ∈ program.input.definitions

/-- A program that defines `lean_thunk_get_own` defines the C function of an operation on strings
of the table (`Thunk.get`, `stringOp`). -/
theorem ThunksDefined.strings {program : CheckedProgram} :
    ThunksDefined program → StringsDefined program
  | ⟨identifier, fundef, named, member⟩ => ⟨.thunkGet, rfl, identifier, fundef, named, member⟩

/-- The operations of the table whose calls write the count word of an element and so read the
counts: `Array.getInternal` and `Array.uget`, which return their element with one more reference,
and `Array.replicate`, which gives its element `n - 1` more references. -/
def ownedOp : ArrayOp → Bool
  | .getInternal | .uget | .replicate | .thunkGet => true
  | _ => false

/-- The program defines a C function at the identifier of the C name of an owned operation of the
table (`ownedOp`): the premise under which the calls of the table need the counts. -/
def OwnedDefined (program : CheckedProgram) : Prop :=
  ∃ op, ownedOp op = true ∧ ∃ identifier fundef,
    LP64ClightContext.context.identifier op.symbol = some identifier ∧
      (identifier, .function fundef) ∈ program.input.definitions

/-- The test of the definitions of the program for a C function at the identifier of the C name of
an operation `op` of the table with `ops op = true` (`definesOps_iff`), which the kernel evaluates
on a concrete program; `StringsDefined` is the case `ops := stringOp`. -/
def definesOps (ops : ArrayOp → Bool) (program : CheckedProgram) : Bool :=
  program.input.definitions.any fun entry => ArrayOp.all.any fun op =>
    ops op && (match entry.2 with | .function _ => true | _ => false) &&
      decide (LP64ClightContext.context.identifier op.symbol = some entry.1)

/-- `definesOps ops` decides whether the program defines a C function at the identifier of the C
name of an operation `op` with `ops op = true` (`StringsDefined` at `ops := stringOp`). -/
theorem definesOps_iff {ops : ArrayOp → Bool} {program : CheckedProgram} :
    (∃ op, ops op = true ∧ ∃ identifier fundef,
      LP64ClightContext.context.identifier op.symbol = some identifier ∧
        (identifier, .function fundef) ∈ program.input.definitions) ↔
      definesOps ops program = true := by
  simp only [definesOps, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨op, selected, identifier, fundef, named, member⟩
    exact ⟨_, member, op, ArrayOp.mem_all op, ⟨selected, rfl⟩, named⟩
  · rintro ⟨⟨identifier, definition⟩, member, op, -, ⟨selected, function⟩, named⟩
    cases definition with
    | function fundef => exact ⟨op, selected, identifier, fundef, named, member⟩
    | _ => cases function

/-- A program whose definitions `definesOps ownedOp` rejects defines no owned read. -/
theorem not_ownedDefined {program : CheckedProgram}
    (none : definesOps ownedOp program = false) : ¬ OwnedDefined program :=
  fun defined => Bool.false_ne_true (none.symm.trans (definesOps_iff.mp defined))

/-- The operations of the table whose calls keep the state and the memory, the reads: `Array.size`,
`Array.usize`, `String.utf8ByteSize`, `String.decEq`, `String.Pos.Raw.get`,
`Array.getInternalBorrowed`, `Array.ugetBorrowed`, `String.Pos.Raw.next`, `String.Pos.Raw.prev`,
`String.getUTF8Byte`, `String.decodeChar`, `Array.get!InternalBorrowed`, `String.Pos.next`,
`String.Pos.Raw.atEnd`, `String.length`, `String.Pos.Raw.next'`, `String.Pos.Raw.get'`, the
comparisons of string slices and the aliases `String.Internal.*` of reads. Their calls refine at
every invariant of the world that gives the array tie and, for the operations on strings, the
string tie (`keptCallee_callRunAt`). -/
def keptOp : ArrayOp → Bool
  | .size | .usize | .utf8ByteSize | .decEq | .utf8Get | .getBorrowed | .ugetBorrowed | .utf8Next
  | .utf8Prev | .utf8Byte | .decodeChar | .getBangBorrowed | .posNext | .atEnd | .length
  | .rawNextFast | .rawGetFast | .memcmp | .memcmpLt | .memcmpCompare | .internalLength
  | .internalGet | .internalNext | .internalAtEnd | .internalByte => true
  | _ => false

section

variable [ObjectReading]

/-- **The tie of the array route at the counts `count`.** The array tie at `count`
(`ArrayTieAt count`), the string tie (`StringCall.StringTie`) when `strings` holds and the thunk
tie (`ThunkCall.ThunkTie`) when `strings` and `thunks` hold: every array object of the source heap
of `state` and, when `strings` holds, every string object is tied to `memory` in the world
`allocation`, and, when `thunks` holds too, every forced thunk object. At `thunks := False` it is
the tie without the thunk tie (`GatedRouteTieAt.of_not_thunk`). -/
def GatedRouteTieAt (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount)
    (strings thunks : Prop) (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ArrayTieAt count allocation state memory ∧
    (strings → StringCall.StringTie allocation state memory ∧
      (thunks → ThunkCall.ThunkTie allocation state memory))

/-- **Without the call of `Thunk.get` the thunk tie is no part of the tie.** At a false `thunks`
the tie of the array route at `count` is the array tie at `count` and, when `strings` holds, the
string tie: no forced thunk object of the source heap is constrained. -/
theorem GatedRouteTieAt.of_not_thunk
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    {strings thunks : Prop} (absent : ¬ thunks) :
    GatedRouteTieAt count strings thunks = fun allocation state memory =>
      ArrayTieAt count allocation state memory ∧
        (strings → StringCall.StringTie allocation state memory) := by
  funext allocation state memory
  simp [GatedRouteTieAt, absent]

/-- **The tie of the array route.** The array tie, the string tie (`StringCall.StringTie`) when
`strings` holds and the thunk tie (`ThunkCall.ThunkTie`) when `thunks` holds too:
`GatedRouteTieAt` at the count of each header. It is the invariant `good` of the calls of the
table at `strings := StringsDefined program` and `thunks := ThunksDefined program`, so the string
tie is a premise only in a program that defines the C function of a string or thunk operation,
without one it is the array tie alone (`GatedRouteTie.of_not`), and the thunk tie only in a
program that defines `lean_thunk_get_own` (`GatedRouteTieAt.of_not_thunk`). -/
def GatedRouteTie (strings thunks : Prop) (allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (memory : Memory.State) : Prop :=
  GatedRouteTieAt (·.header.references) strings thunks allocation state memory

/-- **Without strings the tie of the array route is the array tie.** -/
theorem GatedRouteTie.of_not {strings thunks : Prop} (absent : ¬ strings) :
    GatedRouteTie strings thunks = ArrayTie := by
  funext allocation state memory
  simp [GatedRouteTie, GatedRouteTieAt, ArrayTie, absent]

/-- **The tie of the array route at the counts `count`, with the thunk tie under `strings`.**
The array tie at `count` (`ArrayTieAt count`), and the string and thunk ties
(`StringCall.StringTie`, `ThunkCall.ThunkTie`) when `strings` holds: every array object of the
source heap of `state` and, when `strings` holds, every string object and every forced thunk
object is tied to `memory` in the world `allocation`. It is `GatedRouteTieAt count strings True`
(`RouteTieAt.eq_gated`). -/
def RouteTieAt (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount)
    (strings : Prop) (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ArrayTieAt count allocation state memory ∧
    (strings → StringCall.StringTie allocation state memory ∧
      ThunkCall.ThunkTie allocation state memory)

/-- `RouteTieAt count strings` is the tie `GatedRouteTieAt` at `thunks := True`. -/
theorem RouteTieAt.eq_gated
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount} {strings : Prop} :
    RouteTieAt count strings = GatedRouteTieAt count strings True := by
  funext allocation state memory
  simp [RouteTieAt, GatedRouteTieAt]

/-- **The tie of the array route with the thunk tie under `strings`.** The array tie, and the
string and thunk ties (`StringCall.StringTie`, `ThunkCall.ThunkTie`) when `strings` holds:
`RouteTieAt` at the count of each header, the tie `GatedRouteTie strings True`
(`RouteTie.eq_gated`). -/
def RouteTie (strings : Prop) (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  RouteTieAt (·.header.references) strings allocation state memory

/-- `RouteTie strings` is the tie `GatedRouteTie` at `thunks := True`. -/
theorem RouteTie.eq_gated {strings : Prop} : RouteTie strings = GatedRouteTie strings True := by
  funext allocation state memory
  simp [RouteTie, GatedRouteTie, RouteTieAt, GatedRouteTieAt]

/-- `GatedRouteTie strings strings` is `RouteTie strings`: with the thunk tie under the premise of
the string tie the two ties agree. -/
theorem GatedRouteTie.self_eq {strings : Prop} :
    GatedRouteTie strings strings = RouteTie strings := by
  funext allocation state memory
  simp only [GatedRouteTie, GatedRouteTieAt, RouteTie, RouteTieAt]
  exact propext ⟨fun ⟨a, s⟩ => ⟨a, fun h => ⟨(s h).1, (s h).2 h⟩⟩,
    fun ⟨a, s⟩ => ⟨a, fun h => ⟨(s h).1, fun _ => (s h).2⟩⟩⟩

/-- **Without strings the tie of the array route is the array tie** (`GatedRouteTie.of_not`). -/
theorem RouteTie.of_not {strings : Prop} (absent : ¬ strings) : RouteTie strings = ArrayTie :=
  RouteTie.eq_gated.trans (GatedRouteTie.of_not absent)

/-- An array object of a block is one of every memory `later` that reads the words of `memory`
from byte 4 of the block on (`kept`) and grants the writes `memory` grants at the block
(`writable`), with every count `references'` that is uncounted when `references` is, if uncounted
arrays may be read-only (`counted`), and whose single-threaded 1 `later` reads at byte 0
(`exclusive`). -/
theorem ArrayBlock.count {memory later : Memory.State} {block : Block}
    {references references' : CertiLean.Runtime.RefCount} {size capacity : Nat}
    {values : List Value} (array : ArrayBlock memory block references size capacity values)
    (kept :
      ∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
        later.load chunk block offset = memory.load chunk block offset)
    (writable :
      ∀ (chunk : Clight.MemoryChunk) (offset : Int),
        later.validAccess chunk block offset .writable =
          memory.validAccess chunk block offset .writable)
    (counted : ObjectReading.readOnly → references' ≠ .uncounted → references ≠ .uncounted)
    (exclusive :
      references' = .singleThreaded 1 → later.load .int32 block 0 = some (.int Word32.one)) :
    ArrayBlock later block references' size capacity values := by
  obtain ⟨⟨⟨carrier, header⟩, sized, held, le, fits⟩, length, slots, held', -⟩ := array
  refine ⟨⟨⟨carrier, ?_⟩, ?_, ?_, le, fits⟩, length, fun i h => ?_,
    fun some => ⟨?_, fun i h => ?_⟩, exclusive⟩
  · rw [kept _ _ (by decide)]; exact header
  · rw [kept _ _ (by decide)]; exact sized
  · rw [kept _ _ (by decide)]; exact held
  · rw [kept _ _ (by simp only [arrayDataOffset]; omega)]; exact slots i h
  · rw [writable]; exact (held' fun may => counted may (some may)).1
  · rw [writable]; exact (held' fun may => counted may (some may)).2 i h

/-- **The tie of the array route at every count survives the replacement of a heap object.** At
a source heap related to `memory`, the replacement of the object `o` at `a` by `replacement` keeps
the tie at the counts `count` (`RouteTieAt count`, the tie of the array route `RouteTie` at the
count of each header) in every memory `later` that agrees with `memory` at every block other than
that of `a` (`agree`), when `replacement`, if it is an array, is an array object of `later` at
the block of `a` at the count `count replacement` with slots related to its elements (`array`),
and, if it is a string, is a string object of `later` there under `strings` (`string`), and, if
it is a forced thunk, holds a word related to its value at offset 8 of that block of `later` under
`strings` (`thunk`): every other object keeps its block, apart from that of `a` by the injectivity
of the world below `next`. -/
theorem GatedRouteTieAt.replaceObject
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    {strings thunks : Prop} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o replacement : CertiLean.Runtime.HeapObject}
    (tied : GatedRouteTieAt count strings thunks allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block)
    (array :
      ∀ size capacity elements, replacement.payload = .array size capacity elements →
        ∃ values : List Value,
          ArrayBlock later (allocation.embedding a) (count replacement) size capacity values ∧
          ∀ i (he : i < elements.length) (hv : i < values.length),
            allocation.ValueRelation elements[i] values[i])
    (string :
      strings → ∀ size capacity length bytes,
        replacement.payload = .string size capacity length bytes →
          ∃ text : String, CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
            ObjectReading.strings.holds later text
              (.pointer (allocation.embedding a) Offset.zero))
    (thunk :
      strings → thunks → ∀ value closure, replacement.payload = .thunk (some value) closure →
        ∃ word, later.load .int64 (allocation.embedding a) 8 = some word ∧
          allocation.ValueRelation value word) :
    GatedRouteTieAt count strings thunks allocation (state.replaceObject a replacement) later := by
  have old : ∀ ⦃address : CertiLean.Runtime.Address⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
      (state.replaceObject a replacement).heap address = some object → address ≠ a →
        state.heap address = some object ∧
          memory.AgreesAt later (allocation.embedding address) := by
    intro address object found' here
    have before : state.heap address = some object := by
      dsimp only [CertiLean.Runtime.State.replaceObject] at found'
      rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ here] at found'
    exact ⟨before, agree _ fun same => here (allocation.embedding.injective_below
      (relation.heapAddressBelow before) (relation.heapAddressBelow found) same)⟩
  have self : ∀ ⦃object : CertiLean.Runtime.HeapObject⦄,
      (state.replaceObject a replacement).heap a = some object → object = replacement := by
    intro object found'
    dsimp only [CertiLean.Runtime.State.replaceObject] at found'
    rw [CertiLean.Runtime.Heap.insert_self] at found'
    exact (Option.some.inj found').symm
  obtain ⟨arrays, strs⟩ := tied
  refine ⟨fun address object size capacity elements found' payload => ?_,
    fun holds => ⟨(strs holds).1.replace relation found agree (string holds),
      fun thunked => ((strs holds).2 thunked).replace relation found agree (thunk holds thunked)⟩⟩
  · by_cases here : address = a
    · subst here
      cases self found'
      exact array size capacity elements payload
    · obtain ⟨before, agrees⟩ := old found' here
      obtain ⟨values, block, related⟩ := arrays address object size capacity elements before payload
      exact ⟨values, block.ofAgreesAt agrees, related⟩

/-- **The tie of the array route survives an increment** (`lean_inc_ref_n`) of a heap object `o`
at `a` whose count is live if it is an array (`live`): the count write `IncrementMemory` at the
block of `a` keeps every word from byte 4 on, every write and every other block, and when the
increment leaves the single-threaded 1 the count was that 1, the amount 0
(`RefCount.increment_eq_singleThreaded_one`) and the word written the word read
(`RcModel.incRefN_zero_right`); a string object is one of the memory after the write
(`stringRep_holds_store_count`), and so is the word at offset 8 of a forced thunk. -/
theorem GatedRouteTie.increment {strings thunks : Prop} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {n : USize}
    (tied : GatedRouteTie strings thunks allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (live :
      ∀ size capacity elements, o.payload = .array size capacity elements →
        o.header.references.Live)
    (effect : RefCountRuntimeLayer.IncrementMemory memory (allocation.embedding a) n later) :
    GatedRouteTie strings thunks allocation
      (state.replaceObject a (o.withReferences (o.header.references.increment n.toNat))) later := by
  obtain ⟨rc, counted, effect⟩ := effect
  have kept : ∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
      later.load chunk (allocation.embedding a) offset =
        memory.load chunk (allocation.embedding a) offset := by
    intro chunk offset far
    rcases effect with stored | ⟨-, rfl⟩
    · exact Memory.State.load_store_other_same_block stored
        (Or.inl (by simp [Memory.chunkSize]; omega))
    · rfl
  have writable : ∀ (chunk : Clight.MemoryChunk) (offset : Int),
      later.validAccess chunk (allocation.embedding a) offset .writable =
        memory.validAccess chunk (allocation.embedding a) offset .writable := by
    intro chunk offset
    rcases effect with stored | ⟨-, rfl⟩
    · exact Memory.State.validAccess_store stored _ _ _ _
    · rfl
  have one : o.header.references.Live →
      (o.header.references = .singleThreaded 1 →
        memory.load .int32 (allocation.embedding a) 0 = some (.int Word32.one)) →
      o.header.references.increment n.toNat = .singleThreaded 1 →
        later.load .int32 (allocation.embedding a) 0 = some (.int Word32.one) := by
    intro live exclusive incremented
    obtain ⟨single, zero⟩ :=
      CertiLean.Runtime.RefCount.increment_eq_singleThreaded_one live incremented
    have read := exclusive single
    obtain rfl : n = 0 := USize.toNat_inj.mp (by simp [zero])
    rcases effect with stored | ⟨-, rfl⟩
    · rw [CertiLean.Runtime.RcModel.incRefN_zero_right] at stored
      exact ((DecRef.CountAt.of_store (offset := Offset.zero) stored).trans counted.symm).trans read
    · exact read
  refine tied.replaceObject relation found (fun block different => ?_)
    (fun size capacity elements payload => ?_) (fun holds size capacity length bytes payload => ?_)
    (fun holds thunked value closure payload => ?_)
  · rcases effect with stored | ⟨-, rfl⟩
    · exact Memory.State.store_agreesAt_of_ne different stored
    · exact Memory.State.AgreesAt.refl _ _
  · obtain ⟨values, block, related⟩ := tied.1 a o size capacity elements found payload
    exact ⟨values, block.count kept writable
      (fun _ => CertiLean.Runtime.RefCount.counted_of_increment)
      (one (live size capacity elements payload) block.2.2.2.2), related⟩
  · obtain ⟨text, encoded, held⟩ := (tied.2 holds).1 a o size capacity length bytes found payload
    refine ⟨text, encoded, ?_⟩
    rcases effect with stored | ⟨-, rfl⟩
    · exact CertiLean.Source.Claim.stringRep_holds_store_count stored held
    · exact held
  · obtain ⟨word, loaded, related⟩ := (tied.2 holds).2 thunked a o value closure found payload
    exact ⟨word, (kept .int64 8 (by omega)).trans loaded, related⟩

/-- **The tie of the array route survives an increment** (`lean_inc_ref_n`) of a heap object `o`
at `a` whose count is live if it is an array (`live`), with the thunk tie under `strings`:
`GatedRouteTie.increment` at `thunks := True` (`RouteTie.eq_gated`). -/
theorem RouteTie.increment {strings : Prop} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {n : USize}
    (tied : RouteTie strings allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (live :
      ∀ size capacity elements, o.payload = .array size capacity elements →
        o.header.references.Live)
    (effect : RefCountRuntimeLayer.IncrementMemory memory (allocation.embedding a) n later) :
    RouteTie strings allocation
      (state.replaceObject a (o.withReferences (o.header.references.increment n.toNat))) later := by
  rw [RouteTie.eq_gated] at tied ⊢
  exact tied.increment relation found live effect

/-- **The tie of the array route under the counts.** The tie of the array route at `strings` and
`thunks` and, when `counts` holds, the counts of every heap object at headroom 0 (`CountsReady 0`:
the `m_rc` word of its block encodes its count and is writable). It is the invariant `good` of the
calls of the table: at `counts := False` the tie of the array route (`GatedCountedTie.of_false`),
at `counts := True` the tie beside the counts of the counted simulation. -/
def GatedCountedTie (counts strings thunks : Prop) (allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (memory : Memory.State) : Prop :=
  GatedRouteTie strings thunks allocation state memory ∧
    (counts → CountsReady 0 allocation state memory)

/-- **Without the counts the tie is the tie of the array route** (`GatedCountedTie`). -/
theorem GatedCountedTie.of_false (strings : Prop) {thunks : Prop} :
    GatedCountedTie False strings thunks = GatedRouteTie strings thunks := by
  funext allocation state memory
  simp [GatedCountedTie]

/-- **The tie of the array route under the counts.** The tie of the array route at `strings`
and, when `counts` holds, the counts of every heap object at headroom 0 (`CountsReady 0`: the
`m_rc` word of its block encodes its count and is writable). It is the invariant `good` of the
calls of the table: at `counts := False` the tie of the array route (`CountedTie.of_false`), at
`counts := True` the tie beside the counts of the counted simulation. It is
`GatedCountedTie counts strings True` (`CountedTie.eq_gated`). -/
def CountedTie (counts strings : Prop) (allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (memory : Memory.State) : Prop :=
  RouteTie strings allocation state memory ∧ (counts → CountsReady 0 allocation state memory)

/-- **Without the counts the tie is the tie of the array route.** -/
theorem CountedTie.of_false (strings : Prop) : CountedTie False strings = RouteTie strings := by
  funext allocation state memory
  simp [CountedTie]

/-- `CountedTie counts strings` is the tie `GatedCountedTie` at `thunks := True`. -/
theorem CountedTie.eq_gated {counts strings : Prop} :
    CountedTie counts strings = GatedCountedTie counts strings True := by
  funext allocation state memory
  simp only [CountedTie, GatedCountedTie, RouteTie.eq_gated]

end

/-- `CountsReady` after replacing the heap object at `a` by one with the same count, at a memory
`later` that keeps the `int32` at offset 0 of the block of `a` and its writable 32-bit access
there, and agrees with `memory` at every other block (the stores of `lean_array_push` and
`lean_array_fset` into their array): the replaced object keeps its count word, room and writable
`m_rc` field, and every other object keeps them at its block, apart from that of `a` by the
injectivity of the world below `next`. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.replaceObject_kept
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {headroom : Nat}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o replacement : CertiLean.Runtime.HeapObject}
    (counts : CountsReady headroom allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (references : replacement.header.references = o.header.references)
    (kept : later.load .int32 (allocation.embedding a) 0 =
      memory.load .int32 (allocation.embedding a) 0)
    (access : later.validAccess .int32 (allocation.embedding a) 0 .writable =
      memory.validAccess .int32 (allocation.embedding a) 0 .writable)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block) :
    CountsReady headroom allocation (state.replaceObject a replacement) later := by
  intro address object lookup
  by_cases here : address = a
  · subst here
    dsimp only [CertiLean.Runtime.State.replaceObject] at lookup
    rw [CertiLean.Runtime.Heap.insert_self] at lookup
    cases lookup
    obtain ⟨⟨rc, read, encodes⟩, fits, writable⟩ := counts address o found
    refine ⟨⟨rc, ?_, by rw [references]; exact encodes⟩, by rw [references]; exact fits,
      fun counted => by rw [access]; exact writable (by rw [← references]; exact counted)⟩
    unfold DecRef.CountAt at read ⊢
    exact kept.trans read
  · have old : state.heap address = some object := by
      dsimp only [CertiLean.Runtime.State.replaceObject] at lookup
      rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ here] at lookup
    obtain ⟨⟨rc, read, encodes⟩, fits, writable⟩ := counts address object old
    have agreement := agree _ fun same => here (allocation.embedding.injective_below
      (relation.heapAddressBelow old) (relation.heapAddressBelow found) same)
    refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
    · unfold DecRef.CountAt at read ⊢
      rw [← agreement.load]
      exact read
    · rw [← agreement.validAccess .int32 0 .writable]
      exact writable

/-- The `m_rc` field of the fresh array of `arrayAllocationMemory` is a writable 32-bit location:
its store succeeds, and the later stores keep every access permission. -/
theorem arrayAllocationMemory_countWritable {memory finalMemory : Memory.State} {capacity : Nat}
    (allocated : CertiLean.Source.Claim.arrayAllocationMemory memory capacity =
      some finalMemory) :
    finalMemory.validAccess .int32 memory.nextBlock 0 .writable = true := by
  simp only [CertiLean.Source.Claim.arrayAllocationMemory, Option.bind_eq_some_iff] at allocated
  obtain ⟨_, -, counted, countedStore, headed, headedStore, sized, sizedStore, capacityStore⟩ :=
    allocated
  rw [Memory.State.validAccess_store capacityStore, Memory.State.validAccess_store sizedStore,
    Memory.State.validAccess_store headedStore, Memory.State.validAccess_store countedStore]
  exact Memory.State.validAccess_of_store countedStore

section

variable [ObjectReading]

/-- The tie survives the store of a call's result into the destination local of its `let`
(`LetCallOutcome`): `ArrayTieAt.write`, `StringCall.StringTie.write` and
`ThunkCall.ThunkTie.write` at the outcome's assignment. -/
theorem GatedRouteTie.write_of_assign {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {sourceState evaluatedState : CertiLean.Runtime.State}
    {initialMemory : Memory.State} {directContext : Direct.Context}
    {loweringState : ToClight.State} {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {destination :
      Simulation.LetLocal directContext LP64ClightContext.context loweringState declaration}
    {sourceResult : CertiLean.Runtime.Value}
    (outcome : LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
      evaluatedState initialMemory destination sourceResult)
    {strings thunks : Prop}
    (tie : GatedRouteTie strings thunks outcome.laterAllocation evaluatedState outcome.callMemory) :
    GatedRouteTie strings thunks outcome.laterAllocation
      (evaluatedState.write declaration.fvarId sourceResult) outcome.finalMemory :=
  ⟨tie.1.write outcome.finalRelation outcome.destinationLookup outcome.assignment,
    fun used => ⟨(tie.2 used).1.write outcome.finalRelation outcome.destinationLookup
      outcome.assignment, fun thunked => ((tie.2 used).2 thunked).write outcome.finalRelation
      outcome.destinationLookup outcome.assignment⟩⟩

/-- `GatedRouteTie.write_of_assign` at `thunks := True` (`RouteTie.eq_gated`). -/
theorem RouteTie.write_of_assign {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {sourceState evaluatedState : CertiLean.Runtime.State}
    {initialMemory : Memory.State} {directContext : Direct.Context}
    {loweringState : ToClight.State} {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {destination :
      Simulation.LetLocal directContext LP64ClightContext.context loweringState declaration}
    {sourceResult : CertiLean.Runtime.Value}
    (outcome : LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
      evaluatedState initialMemory destination sourceResult)
    {strings : Prop}
    (tie : RouteTie strings outcome.laterAllocation evaluatedState outcome.callMemory) :
    RouteTie strings outcome.laterAllocation (evaluatedState.write declaration.fvarId sourceResult)
      outcome.finalMemory := by
  rw [RouteTie.eq_gated] at tie ⊢
  exact GatedRouteTie.write_of_assign outcome tie

end

end CertiLean.Tactic.Certify.ArrayCall
