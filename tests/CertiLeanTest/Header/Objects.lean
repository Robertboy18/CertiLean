/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Certify.ReadTie
import CertiLean.Tactic.Axioms
import CertiLean.Contract.Rows.ObjectSize
import CertiLeanTest.Header.ArraySize
import CertiLean.Contract.Rows.Unbox

section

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

end

section

/-!
# NON-VACUITY of the size body on every object with `m_size` at byte 8

The program of `CertiLeanTest.Header.ArraySize` holds the body `ArraySizeClight.getSizeFunction`
with its callees and a composite whose `m_size` sits at byte 8; at the identifiers of
`lean_sarray_size`, `lean_to_sarray` and `lean_sarray_object` the same program is the one of
`lean_byte_array_size`, so its `CallTarget`s and `sizeOffset` are the program premises of
`ObjectSize.callReturnsFrom_getSizeWord` and `ObjectSize.callReturnsFrom_byteArraySize`.

* `emptyBytes_holds`: from every memory, the model allocation of an object of capacity 0 gives a
  byte array object of `[]` (`byteArrayRep`) at the valid block `memory.nextBlock`.
* `emptyBytes_size`: there `lean_byte_array_size` returns `lean_box(0)`, at every runtime.
* `pairWord_size`: on the array `#[1, 3]` built from `Memory.empty` the size word is 2, and the
  body returns `lean_box(2)` by `callReturnsFrom_getSizeWord`.
* `symbol_eq`: the symbol of `lean_byte_array_size` is the C name of the contract entry of
  `ByteArray.size`.

These are examples of the theorems, which hold for every program and every object.
-/

namespace CertiLeanTest.Header.ObjectSize

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline (CallReturnsFrom)
open CertiLean.EmitC.ArraySizeClight (getSizeFunction)
open CertiLean.Source.Claim (arrayRep valueRep byteArrayRep arrayAllocationMemory_exists)
open CertiLean.Tactic.Header.ObjectSize
open CertiLeanTest.Header.ArraySize (objectPointer ids testProgram sizeTarget toArrayTarget
  boxTarget sizeOffset)
open CertiLeanTest.Header.Int64SintSmall (boxIds)

/-- From every memory, the model allocation of an object of capacity 0 leaves a byte array
object of `[]` at offset 0 of the valid block `memory.nextBlock`. -/
theorem emptyBytes_holds (memory : Memory.State) :
    ∃ allocated, allocated.validBlock memory.nextBlock ∧
      byteArrayRep.holds allocated [] (.pointer memory.nextBlock Offset.zero) := by
  obtain ⟨allocated, -, ⟨-, sizeWord, -⟩, -, -, valid⟩ :=
    arrayAllocationMemory_exists memory (capacity := 0) (by decide)
  exact ⟨allocated, valid, memory.nextBlock, rfl, by decide, sizeWord,
    fun _ _ found => by simp at found⟩

/-- **`lean_byte_array_size` on the empty byte array.** From every memory, at every runtime, the
body of `lean_byte_array_size` in `testProgram` returns `lean_box(0)` on the empty byte array of
`emptyBytes_holds`. -/
theorem emptyBytes_size (runtime : Runtime.Interface) (memory : Memory.State) :
    ∃ allocated finalMemory, byteArrayRep.holds allocated [] (.pointer memory.nextBlock Offset.zero) ∧
      CallReturnsFrom testProgram runtime (getSizeFunction objectPointer ids)
        [.pointer memory.nextBlock Offset.zero] allocated finalMemory (.long (taggedWord 0)) := by
  obtain ⟨allocated, valid, holds⟩ := emptyBytes_holds memory
  obtain ⟨finalMemory, -, run⟩ :=
    callReturnsFrom_byteArraySize ids boxIds sizeTarget toArrayTarget boxTarget sizeOffset valid holds
  exact ⟨allocated, finalMemory, holds, run⟩

/-- **The size word of `#[1, 3]`.** On the array `#[1, 3]` that the model allocation and the
pushes under the contract of `lean_array_push` build from `Memory.empty`
(`Contract.arrayLiteral_exists`), a valid block whose word at byte 8 is 2,
`callReturnsFrom_getSizeWord` gives `lean_box(2)`. -/
theorem pairWord_size (runtime : Runtime.Interface) :
    ∃ (arrayMemory finalMemory : Memory.State),
      arrayMemory.load .int64 Memory.empty.nextBlock 8 = some (.long (UInt64.ofNat 2)) ∧
      CallReturnsFrom testProgram runtime (getSizeFunction objectPointer ids)
        [.pointer Memory.empty.nextBlock Offset.zero] arrayMemory finalMemory
        (.long (taggedWord 2)) := by
  obtain ⟨-, arrayMemory, -, -, -, valid, ⟨-, sizeWord, -⟩, -⟩ :=
    Contract.arrayLiteral_exists Memory.empty [.long 1, .long 3] (by decide)
      fun y mem => by simp at mem; rcases mem with rfl | rfl <;> trivial
  obtain ⟨finalMemory, -, run⟩ := callReturnsFrom_getSizeWord ids boxIds sizeTarget toArrayTarget
    boxTarget sizeOffset valid sizeWord (by decide)
  exact ⟨arrayMemory, finalMemory, sizeWord, run⟩

/-- The symbol of `lean_byte_array_size` is the C name of the contract entry of `ByteArray.size`. -/
theorem symbol_eq :
    CertiLean.EmitC.ByteArraySizeClight.symbol = Contract.byteArraySizeEntry.spec.name := rfl

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms emptyBytes_holds emptyBytes_size pairWord_size symbol_eq callReturnsFrom_getSizeWord
  callReturnsFrom_byteArraySize

end CertiLeanTest.Header.ObjectSize

end

section

/-!
# Tests for `lean_unbox`

* Every theorem of `Tactic.Header.Unbox` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* `lean_unbox` (`computes_unbox`, not a header row) on the word `7` has an execution returning `3`,
  at every identifiers.
* At the generated-main identifiers `Laws.GeneratedMain.Clight1Execution.ids`, on the tagged word
  `taggedWord payload` of every payload below `2 ^ 63` it has an execution returning
  `UInt64.ofNat payload` (the word of `Represented.ObjectTag.unboxTagged`), and on the tagged word
  `taggedWord n.toNat` that `lean_box` has an execution returning at a word `n` below `2 ^ 63`
  (`Bool.computes_box`) one returning `n`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.Unbox

#assert_axioms prefix CertiLean.Tactic.Header.Unbox

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example (ids : InlineHeaderClight.Identifiers) :
    Computes program runtime (Clight1Header.unboxFunction ids) [.long 7] (.long 3) :=
  computes_unbox ids 7

example {payload : Nat} (fits : payload < 2 ^ 63) :
    Computes program runtime (Clight1Header.unboxFunction Laws.GeneratedMain.Clight1Execution.ids)
      [.long (Concrete.Runtime.taggedWord payload)] (.long (UInt64.ofNat payload)) := by
  have shifted : Concrete.Runtime.taggedWord payload >>> 1 = UInt64.ofNat payload := by
    apply UInt64.toNat.inj
    simp [Concrete.Runtime.taggedWord, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    omega
  exact shifted ▸ computes_unbox _ _

example (n : UInt64) (small : n.toNat < 2 ^ 63) :
    Computes program runtime (Clight1Header.unboxFunction Laws.GeneratedMain.Clight1Execution.ids)
      [.long (Concrete.Runtime.taggedWord n.toNat)] (.long n) := by
  have shifted : Concrete.Runtime.taggedWord n.toNat >>> 1 = n := by
    apply UInt64.toNat.inj
    simp [Concrete.Runtime.taggedWord, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have computes := computes_unbox (program := program) (runtime := runtime)
    Laws.GeneratedMain.Clight1Execution.ids (Concrete.Runtime.taggedWord n.toNat)
  rwa [shifted] at computes

end
