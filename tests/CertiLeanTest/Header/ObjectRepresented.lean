/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Closing.ArrayArguments
import CertiLeanTest.Header.ArraySize

/-!
# NON-VACUITY of the assumption on the objects that the arguments reach

The claims of the array route under an assumption (`EndToEnd.ArgumentsArrayRuns`) ask that every
object that the arguments reach is the C object of `lean.h` of its source object
(`EndToEnd.ArgumentObjectsRepresented`).

* `string_represented`: the assumption can be met at a string: for every text whose object fits in
  memory, the memory of `lean_mk_string_unchecked` on its literal and the state with that string at
  address 0 are related, and the argument `.heap 0` represents it; `lean_represented` is the closed
  instance at `"Lean"`. `array_represented` is the instance at the empty array of capacity 1 and
  `forcedThunk_represented` the one at a forced thunk.
* `arrayOfString_represented`: the assumption can be met at an array argument whose element is a
  string, every object with the count 1.
* `thunk_represented_iff`: of a thunk that is not forced the assumption asks the count alone.
* `not_represented`: no object is represented in the empty memory, so the assumption says something
  of the memory.
-/

namespace CertiLeanTest.Header.ObjectRepresented

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Runtime (HeapObject)
open CertiLeanTest.Header.ArraySize

-- The reading of the assumption: `static const` arrays and strings with any `m_cs_sz`.
attribute [local instance] CertiLean.ObjectReading.constant

/-- The one object of `single object` represented in memory gives the assumption at the argument
`.heap 0`. -/
theorem represented_single {object : HeapObject} {allocation : BlockAllocation}
    {memory : Memory.State} (represented : ObjectRepresented allocation memory 0 object) :
    ArgumentObjectsRepresented allocation memory
      (single object) [.heap 0] := by
  intro address found _ here
  rw [single_heap] at here
  split at here
  · subst address
    cases here
    exact represented
  · cases here

/-- **The assumption at a string.** For every projection naming and every text whose string object
fits in memory, there are a world and a memory related to the state that holds the string at address
0, in which the argument `.heap 0` represents it. -/
theorem string_represented (projectionIds : ProjectionHeaderClight.Identifiers) (text : String)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      AllocationStateRelation projectionIds (fun _ => False) allocation
          (single (.initialString text)) memory ∧
        ArgumentObjectsRepresented allocation memory
          (single (.initialString text)) [.heap 0] := by
  obtain ⟨literal, argumentMemory, -⟩ :=
    CertiLean.Source.Claim.exists_literalStringArgumentMemory Memory.empty text
  obtain ⟨_, memory, -, allocated, holds, block, same, -, valid, -⟩ :=
    CertiLean.Source.Claim.stringAllocationMemory_fresh argumentMemory fits
  cases same
  refine ⟨singleWorld memory _ valid, memory,
    singleRelated projectionIds (HeapObject.initialString_valid text)
      (fun _ _ _ equal => nomatch equal) valid,
    represented_single ⟨⟨⟨1, ?_, by decide, by decide⟩, fun _ => ?_⟩, text, rfl,
      CertiLean.Source.Claim.stringRep_object holds⟩⟩
  · exact (stringAllocationMemory_headerReads allocated).1
  · exact CertiLean.Source.Claim.stringAllocationMemory_countWritable allocated

/-- The closed instance at the string `"Lean"`. -/
theorem lean_represented (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      AllocationStateRelation projectionIds (fun _ => False) allocation
          (single (.initialString "Lean")) memory ∧
        ArgumentObjectsRepresented allocation memory
          (single (.initialString "Lean")) [.heap 0] :=
  string_represented projectionIds "Lean" (by decide)

/-- **The assumption at an array**: the empty array of capacity 1. -/
theorem array_represented (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      AllocationStateRelation projectionIds (fun _ => False) allocation (single roomObject)
          memory ∧
        ArgumentObjectsRepresented allocation memory
          (single roomObject) [.heap 0] := by
  obtain ⟨memory, allocated, fields, exclusive, writable, valid⟩ :=
    CertiLean.Source.Claim.arrayAllocationMemory_exists Memory.empty (capacity := 1) (by decide)
  have block := CertiLean.Tactic.Certify.ArrayCall.ArrayBlock.of_rep
    (references := roomObject.header.references)
    (CertiLean.Source.Claim.arrayRep_nil CertiLean.Source.Claim.valueRep fields) fields writable
    exclusive
  exact ⟨singleWorld memory _ valid, memory,
    singleRelated projectionIds
      (CertiLean.Source.Model.ArrayOp.arrayObject_valid (by decide) fun _ mem => by simp at mem)
      (fun _ _ _ equal => nomatch equal) valid,
    represented_single ⟨⟨⟨1, exclusive, by decide, by decide⟩, fun _ =>
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayAllocationMemory_countWritable allocated⟩, [], block,
      fun _ he _ => absurd he (Nat.not_lt_zero _)⟩⟩

/-- The state with the string `text` at address 0 and the array `#[text]` at address 1, whose
element is the string. Each has the count 1. -/
def pairState (text : String) : CertiLean.Runtime.State :=
  ((single (.initialString text)).allocate
    (CertiLean.Source.Model.arrayObject 1 [.heap 0])).1

/-- The objects of `pairState text`. -/
theorem pairState_heap {text : String} {address : CertiLean.Runtime.Address} {object : HeapObject}
    (found : (pairState text).heap address = some object) :
    address = 0 ∧ object = .initialString text ∨
      address = 1 ∧ object = CertiLean.Source.Model.arrayObject 1 [.heap 0] := by
  have heap : (pairState text).heap address = if address = 1 then
      some (CertiLean.Source.Model.arrayObject 1 [.heap 0])
    else (single (.initialString text)).heap address := by
    simp [pairState, single, CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert,
      CertiLean.Runtime.State.empty]
  rw [heap] at found
  split at found
  · cases found
    exact .inr ⟨by assumption, rfl⟩
  · rw [single_heap] at found
    split at found
    · cases found
      exact .inl ⟨by assumption, rfl⟩
    · cases found

/-- **The assumption at an array of strings.** For every projection naming and every text whose
string object fits in memory, there are a world and a memory related to `pairState text`, in which
the array argument `.heap 1` is represented with the string that it holds, both with the count 1;
the C argument is a pointer. -/
theorem arrayOfString_represented (projectionIds : ProjectionHeaderClight.Identifiers)
    (text : String) (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      AllocationStateRelation projectionIds (fun _ => False) allocation (pairState text) memory ∧
        ArgumentObjectsRepresented allocation memory
          (pairState text) [.heap 1] ∧
        allocation.ArgumentsRelation [.heap 1]
          [.pointer (allocation.embedding 1) Offset.zero] := by
  obtain ⟨literal, argumentMemory, -⟩ :=
    CertiLean.Source.Claim.exists_literalStringArgumentMemory Memory.empty text
  obtain ⟨_, first, -, allocated, holds, block, same, -, valid, -⟩ :=
    CertiLean.Source.Claim.stringAllocationMemory_fresh argumentMemory fits
  cases same
  obtain ⟨empty, memory, emptied, pushes, rep, arrayValid, fields, exclusive, writable⟩ :=
    Contract.arrayLiteral_exists first [.pointer literal.nextBlock Offset.zero]
      (by simp only [List.length_singleton]; decide)
      fun y mem => by simp at mem; subst mem; trivial
  have preserved : first.PreservesExistingBlocks memory :=
    Contract.ArrayPushes.preservesExistingBlocks (by simp [Memory.State.validBlock]) pushes
      (Contract.arrayAllocationMemory_preservesExistingBlocks emptied)
  have stringValid := preserved.validBlock valid
  have different : literal.nextBlock ≠ first.nextBlock :=
    first.validBlock_ne_nextBlock _ valid
  let allocation : BlockAllocation :=
    { sourceNext := 2
      targetNext := memory.nextBlock
      digits := .witness
      embedding :=
        { toBlock := fun address => if address = 0 then literal.nextBlock else first.nextBlock
          maps_below := fun {address} _ => by
            by_cases zero : address = 0
            · simp only [zero, ite_true]
              exact stringValid
            · simp only [zero, ite_false]
              exact arrayValid
          injective_below := fun {left right} (l : left < 2) (r : right < 2) equal => by
            by_cases zero : left = 0 <;> by_cases zero' : right = 0
            · exact zero.trans zero'.symm
            · simp only [zero, zero', ite_true, ite_false] at equal
              exact absurd equal different
            · simp only [zero, zero', ite_true, ite_false] at equal
              exact absurd equal.symm different
            · exact (Nat.le_antisymm (Nat.le_of_lt_succ l) (Nat.pos_of_ne_zero zero)).trans
                (Nat.le_antisymm (Nat.le_of_lt_succ r) (Nat.pos_of_ne_zero zero')).symm } }
  refine ⟨allocation, memory,
    { sourceNext_eq := rfl, targetNext_eq := rfl
      sourceWellFormed :=
        { heapBelowNext := fun address object found => ?_
          validObjects := fun address object found => ?_ }
      avoidsReserved := fun _ _ reserved => reserved
      constructors := fun address object _ _ _ found payload => ?_ },
    fun address object _ found => ?_, ?_⟩
  · rcases pairState_heap found with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Nat.zero_lt_two
    · exact Nat.one_lt_two
  · rcases pairState_heap found with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact HeapObject.initialString_valid text
    · exact CertiLean.Source.Model.ArrayOp.arrayObject_valid (by decide) fun value mem => by
        simp at mem; subst mem; trivial
  · rcases pairState_heap found with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases payload
  · rcases pairState_heap found with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have agreement := preserved.2 _ valid
      refine ⟨⟨⟨1, ?_, by decide, by decide⟩, fun _ => ?_⟩, text, rfl,
        CertiLean.Tactic.Header.StringSize.stringRep_holds_preserved preserved valid
          (CertiLean.Source.Claim.stringRep_object holds)⟩
      · exact (agreement.load .int32 0).symm.trans (stringAllocationMemory_headerReads allocated).1
      · exact (agreement.validAccess .int32 0 .writable).symm.trans
          (CertiLean.Source.Claim.stringAllocationMemory_countWritable allocated)
    · refine ⟨⟨⟨1, exclusive, by decide, by decide⟩, fun _ => ?_⟩,
        [.pointer literal.nextBlock Offset.zero],
        CertiLean.Tactic.Certify.ArrayCall.ArrayBlock.of_rep rep fields writable exclusive,
        fun i he hv => ?_⟩
      · exact (Contract.ArrayPushes.validAccess pushes _ _ _ _).trans
          (CertiLean.CompCert.V318.Concrete.Runtime.Contract.arrayAllocationMemory_countWritable emptied)
      · match i, he with
        | 0, _ => exact ⟨.heap 0, Nat.zero_lt_two⟩
  · exact .cons ⟨.heap 1, Nat.one_lt_two⟩ .nil

/-- A forced thunk of the value 0: the object of `Thunk.pure 0`, of count 1. -/
def forcedThunk : HeapObject where
  header := {
    references := .singleThreaded 1
    tag := CertiLean.Runtime.SpecialTag.thunk.encode
    other := 0 }
  payload := .thunk (some (.tagged 0)) none

/-- **The assumption at a forced thunk**: a block of 24 bytes, the size of `lean_thunk_object`, with
the count 1 at offset 0 and `lean_box(0)` in the field `m_value` at offset 8. -/
theorem forcedThunk_represented (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      AllocationStateRelation projectionIds (fun _ => False) allocation (single forcedThunk)
          memory ∧
        ArgumentObjectsRepresented allocation memory
          (single forcedThunk) [.heap 0] := by
  have access : ∀ (chunk : Clight.MemoryChunk) (offset : Int), 0 ≤ offset →
      offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24 → Memory.aligned chunk offset = true →
      (Memory.empty.allocate 0 24).1.validAccess chunk Memory.empty.nextBlock offset .writable =
        true :=
    fun chunk offset => Memory.empty.allocate_validAccess 0 24 chunk offset .writable
  obtain ⟨counted, countStore⟩ := Memory.State.store_exists_of_validAccess
    (Memory.empty.allocate 0 24).1 .int32 Memory.empty.nextBlock 0 (.int Word32.one)
    (access _ _ (by decide) (by decide) (by decide))
  obtain ⟨memory, valueStore⟩ := Memory.State.store_exists_of_validAccess
    counted .int64 Memory.empty.nextBlock 8 (.long 1)
    ((Memory.State.validAccess_store countStore _ _ _ _).trans
      (access _ _ (by decide) (by decide) (by decide)))
  have valid : memory.validBlock Memory.empty.nextBlock := by
    show _ < _
    rw [Memory.State.nextBlock_store valueStore, Memory.State.nextBlock_store countStore]
    decide
  have count : memory.load .int32 Memory.empty.nextBlock 0 = some (.int Word32.one) := by
    rw [Memory.State.load_store_other_same_block valueStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_same countStore]
    decide
  have value : memory.load .int64 Memory.empty.nextBlock 8 = some (.long 1) := by
    rw [Memory.State.load_store_same valueStore]
    decide
  refine ⟨singleWorld memory _ valid, memory,
    singleRelated projectionIds (by
      simp only [HeapObject.Valid, forcedThunk, CertiLean.Runtime.RefCount.Live]
      exact ⟨by decide, trivial, trivial, trivial, trivial⟩)
      (by simp [forcedThunk]) valid,
    represented_single ⟨⟨⟨1, count, by decide, by decide⟩, fun _ => ?_⟩, .long 1, value,
      .tagged 0 (by decide), trivial⟩⟩
  rw [Memory.State.validAccess_store valueStore, Memory.State.validAccess_store countStore]
  exact access _ _ (by decide) (by decide) (by decide)

/-- Of a thunk that is not forced only the count is asked: nothing says that a thunk is forced. -/
theorem thunk_represented_iff {allocation : BlockAllocation} {memory : Memory.State}
    {address : CertiLean.Runtime.Address} {object : HeapObject}
    {closure : Option CertiLean.Runtime.Value} (payload : object.payload = .thunk none closure) :
    ObjectRepresented allocation memory address object ↔
      (∃ rc : Int32, DecRef.CountAt memory (allocation.embedding address) Offset.zero rc ∧
          object.header.references.Encodes rc) ∧
        (object.header.references ≠ .uncounted →
          memory.validAccess .int32 (allocation.embedding address) 0 .writable = true) := by
  simp [ObjectRepresented, payload]

/-- In the empty memory no object is represented. -/
theorem not_represented {allocation : BlockAllocation} {address : CertiLean.Runtime.Address}
    {object : HeapObject} : ¬ ObjectRepresented allocation Memory.empty address object := by
  rintro ⟨⟨⟨rc, read, -⟩, -⟩, -⟩
  have loaded : Memory.empty.load .int32 (allocation.embedding address) 0 =
    some (.int rc.toUInt32) := read
  simp [Memory.State.load, Memory.State.validAccess, Memory.State.rangePermission,
    Memory.State.hasPermission, Memory.State.permissionAt, Memory.allOffsets, Memory.chunkSize,
    Memory.empty] at loaded

/-- info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms string_represented lean_represented array_represented arrayOfString_represented
  forcedThunk_represented thunk_represented_iff not_represented

end CertiLeanTest.Header.ObjectRepresented
