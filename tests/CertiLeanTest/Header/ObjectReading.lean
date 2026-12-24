/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Certify.ReadTie
import CertiLean.Tactic.Axioms

/-!
# The two readings of the ties of the array route

A statement that names no reading is at `ObjectReading.strict`. The first group of examples writes
its ties out: every array is writable, at every count, and every string has `m_cs_sz = 0`. The
theorems after it show that `ObjectReading.constant` holds of more objects: of an array in read-only
memory (`readOnly_block`) and of a string with `m_cs_sz = 1` (`compacted_string`), of which the
strict reading is false.
-/

namespace CertiLeanTest.Header.ObjectReading

open CertiLean CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Certify.ArrayCall

/-- An array object is writable at every count, `.uncounted` included. -/
example {memory : Memory.State} {block : Block} {references : CertiLean.Runtime.RefCount}
    {size capacity : Nat} {values : List Value} :
    ArrayBlock memory block references size capacity values ↔
      ArrayFields memory block size capacity ∧ values.length = size ∧
        ArraySlots memory block values ∧ ArrayWritable memory block capacity ∧
        (references = .singleThreaded 1 →
          memory.load .int32 block 0 = some (.int Word32.one)) :=
  ⟨fun ⟨fields, length, slots, writable, one⟩ => ⟨fields, length, slots, writable False.elim, one⟩,
    fun ⟨fields, length, slots, writable, one⟩ => ⟨fields, length, slots, fun _ => writable, one⟩⟩

/-- Every string object of the heap has the header word of a fresh string. -/
example : @StringCall.StringTie .strict = fun allocation state memory =>
    ∀ address object size capacity length bytes, state.heap address = some object →
      object.payload = .string size capacity length bytes →
      ∃ text : String, CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
        stringRep.holds memory text (.pointer (allocation.embedding address) Offset.zero) := rfl

/-- The read tie is the tie at the count `.uncounted`, so its arrays are writable. -/
example (strings : Prop) :
    ReadTie strings = @RouteTieAt .strict (fun _ => .uncounted) strings := rfl

/-- The count of an array object changes to every other one, `.uncounted` included, with no
condition on the old count. -/
example {memory later : Memory.State} {block : Block}
    {references references' : CertiLean.Runtime.RefCount} {size capacity : Nat}
    {values : List Value} (array : ArrayBlock memory block references size capacity values)
    (kept :
      ∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
        later.load chunk block offset = memory.load chunk block offset)
    (writable :
      ∀ (chunk : Clight.MemoryChunk) (offset : Int),
        later.validAccess chunk block offset .writable =
          memory.validAccess chunk block offset .writable)
    (exclusive :
      references' = .singleThreaded 1 → later.load .int32 block 0 = some (.int Word32.one)) :
    ArrayBlock later block references' size capacity values :=
  array.count kept writable False.elim exclusive

/-- The step of a position operation asks the call of the runtime only at the string objects with
the header word of a fresh string. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {external : Clight.ExternalFunction} {parameterTypes : List Clight.CType}
    {state : CertiLean.Runtime.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {size capacity length n : Nat} {text : String}
    {result : CertiLean.Runtime.Value} (found : state.heap a = some o)
    (payload : o.payload =
      .string size capacity length (CertiLean.Runtime.stringRuntimeBytes text))
    (call : ∀ memory x, stringRep.holds memory text x → ∃ trace resultValue,
      runtime.externalCall external [x, .long (taggedWord n)] memory trace resultValue memory ∧
        ∀ allocation : BlockAllocation, allocation.ValueRelation result resultValue) :
    ExternalCallRunAt StringCall.StringTie program runtime projectionIds external parameterTypes
      (fun _ => True) [.heap a, .tagged n] state state result :=
  StringCall.positionExternal_callRunAt id found payload rfl call trivial

/-- The empty array as a `static const` object of generated C: 24 bytes with the count 0, the array
header, the size 0 and the capacity 0, whose permission is then restricted to `readable`. -/
def readOnlyMemory : Option Memory.State := do
  let memory := (Memory.empty.allocate 0 24).1
  let memory ← memory.store .int32 Memory.empty.nextBlock 0 (.int 0)
  let memory ← memory.store .int32 Memory.empty.nextBlock 4
    (.int (setHeaderTagOther 0 LeanHeader.constants.arrayTag 0))
  let memory ← memory.store .int64 Memory.empty.nextBlock 8 (.long 0)
  let memory ← memory.store .int64 Memory.empty.nextBlock 16 (.long 0)
  memory.dropPermission Memory.empty.nextBlock 0 24 .readable

theorem readOnlyMemory_isSome : readOnlyMemory.isSome = true := by decide +kernel

/-- **An array in read-only memory** without a count is an array object in the reading `constant`,
and in no other: the strict reading asks for a writable size word. -/
theorem readOnly_block : ∃ memory, readOnlyMemory = some memory ∧
    @ArrayBlock .constant memory Memory.empty.nextBlock .uncounted 0 0 [] ∧
    ¬ ArrayBlock memory Memory.empty.nextBlock .uncounted 0 0 [] := by
  refine ⟨readOnlyMemory.get readOnlyMemory_isSome, (Option.some_get _).symm,
    ⟨⟨⟨0, ?_⟩, ?_, ?_, ?_, ?_⟩, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun counted => absurd rfl (counted trivial), fun one => nomatch one⟩, fun block => ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide
  · decide
  · exact absurd (block.2.2.2.1 False.elim).1 (by decide +kernel)

/-- **A string with `m_cs_sz = 1`**, as one in a compacted region: for every text whose object fits
in memory there is a memory in which it is a string object in the reading `constant`, the domain of
the contracts that read strings, and not one in the strict reading. -/
theorem compacted_string (text : String)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ (memory : Memory.State) (block : Block),
      ObjectReading.constant.strings.holds memory text (.pointer block Offset.zero) ∧
        ¬ ObjectReading.strict.strings.holds memory text (.pointer block Offset.zero) := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory Memory.empty text
  obtain ⟨_, memory, -, allocated, holds, block, same, -, -, -⟩ :=
    stringAllocationMemory_fresh argumentMemory fits
  cases same
  have writable : memory.validAccess .int32 literal.nextBlock 4 .writable = true := by
    obtain ⟨-, _, _, _, _, _, _, _, _, -, -, headed, sized, capacity, length, -, copied,
      terminator⟩ := stringAllocationMemory_stores allocated
    rw [Memory.State.validAccess_store terminator, Memory.State.validAccess_storeBytes copied,
      Memory.State.validAccess_store length, Memory.State.validAccess_store capacity,
      Memory.State.validAccess_store sized, Memory.State.validAccess_store headed]
    exact Memory.State.validAccess_of_store headed
  let word := setHeaderTagOther 1 LeanHeader.constants.stringTag 0
  obtain ⟨later, store⟩ := Memory.State.store_exists_of_validAccess memory .int32
    literal.nextBlock 4 (.int word) writable
  have read : later.load .int32 literal.nextBlock 4 = some (.int word) := by
    rw [Memory.State.load_store_same store]
    decide +kernel
  have load : ∀ (chunk : Clight.MemoryChunk) (offset : Int), 8 ≤ offset →
      later.load chunk literal.nextBlock offset = memory.load chunk literal.nextBlock offset :=
    fun chunk offset far => Memory.State.load_store_other_same_block store
      (Or.inl (by simp [Memory.chunkSize]; omega))
  refine ⟨later, literal.nextBlock, ?_, fun ⟨_, same, _, header, _⟩ => ?_⟩
  · obtain ⟨_, same, fits, -, size, ⟨capacity, capacityRead, capacityFit⟩, length, data,
      terminator⟩ := holds
    cases same
    refine ⟨_, rfl, fits, ⟨word, ⟨1, rfl⟩, read⟩, ?_, ⟨capacity, ?_, capacityFit⟩, ?_, ?_, ?_⟩
    · rw [load _ _ (by decide)]; exact size
    · rw [load _ _ (by decide)]; exact capacityRead
    · rw [load _ _ (by decide)]; exact length
    · rw [Memory.State.loadBytes_store_of_ge store
        (by simp [Memory.chunkSize, stringDataOffset])]; exact data
    · rw [load _ _ (by simp [stringDataOffset]; omega)]; exact terminator
  · cases same
    rw [read] at header
    exact absurd header (by decide +kernel)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms readOnly_block compacted_string

end CertiLeanTest.Header.ObjectReading
