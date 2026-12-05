/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Layers.StringAllocation
import LeanCodegen.Source.Claim.Fresh

/-!
# `lean_mk_string_unchecked` on a generated literal

Goals of the toolchain corpus that build a string call `lean_mk_string_unchecked` on a generated
literal. The memory effect is the model `stringAllocationMemory` (an allocation by
`Memory.State.malloc`, which always succeeds; that the machine code refines the model is not
proved, see `LeanCodegen/Runtime/Concrete/String.lean`).

* `exists_literalMemory`: from every memory, a fresh block of 3 bytes that receives the bytes of
  the generated literal `"hi"` (`Global.generatedStringBytes "hi"`) gives a memory in which
  `.pointer memory.nextBlock Offset.zero` is the literal (`LiteralStringArgumentMemory`), the
  instance `"hi"` of `Source.Claim.exists_literalStringArgumentMemory`.
* `literal_hi`: in that memory, `lean_mk_string_unchecked("hi", 2, 2)` returns
  (`exists_stringAllocationMemory_of_literal`) a fresh string with `m_rc = 1`, the header word
  `0xf9000000`, `m_size = m_capacity = 3`, `m_length = 2`, the bytes 104 and 105 and the byte 0
  after them, and the call is one of `StringRuntimeLayer.extend base` for every runtime interface
  `base` (`StringRuntimeLayer.string_external_of_stringAllocationMemory`).
* three `example`s: the member offsets of `stringAllocationMemory` are those of the pinned
  `lean.h` (`LeanHeader.constants`), the 8-byte header store writes the cells of `m_rc = 1` and of
  `stringHeaderWord`, and the tag byte of `stringHeaderWord` is `LeanString`;
* one `example` on a source that is not readable before the call: from `Memory.empty`, with the
  fresh block `Memory.empty.nextBlock` as the source, `stringAllocationMemory` still returns a
  memory, so the model describes the call only for a source readable before it (the premises of
  `exists_stringAllocationMemory`).
-/

namespace LeanCodegen.Tactic.DecideTests.StringAllocation

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

/-- The offsets of `m_size`, `m_capacity`, `m_length` and `m_data` in
`stringAllocationMemory` are those of the pinned `lean.h` (`LeanHeader.constants`). -/
example :
    ("lean_string_object", "m_size", 8) ∈ LeanHeader.constants.objectMemberOffsets ∧
    ("lean_string_object", "m_capacity", 16) ∈ LeanHeader.constants.objectMemberOffsets ∧
    ("lean_string_object", "m_length", 24) ∈ LeanHeader.constants.objectMemberOffsets ∧
    ("lean_string_object", "m_data", stringDataOffset) ∈
      LeanHeader.constants.objectMemberOffsets := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The 8-byte store of `0xf900000000000001` at offset 0 writes the cells of `m_rc = 1`
followed by those of `stringHeaderWord`. -/
example :
    Memory.encode .int64 (.long 0xf900000000000001) =
      Memory.encode .int32 (.int Word32.one) ++ Memory.encode .int32 (.int stringHeaderWord) := by
  decide

/-- The tag byte of `stringHeaderWord` is `LeanString`. -/
example :
    Memory.extractBitfield .i32 .unsigned 24 8 stringHeaderWord =
      UInt32.ofNat LeanHeader.constants.stringTag :=
  extractBitfield_setHeaderTagOther _ LeanHeader.constants.stringTag 0 (by decide)

/-- From every memory, a fresh block of 3 bytes that receives the bytes of the generated literal
`"hi"` gives a memory in which `.pointer memory.nextBlock Offset.zero` is that literal. -/
theorem exists_literalMemory (memory : Memory.State) :
    ∃ literal,
      LiteralStringArgumentMemory literal (.pointer memory.nextBlock Offset.zero) "hi" ∧
        literal.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock :=
  Source.Claim.exists_literalStringArgumentMemory memory "hi"

/-- In the memory of `exists_literalMemory`, `lean_mk_string_unchecked("hi", 2, 2)` returns a
fresh string with `m_rc = 1`, the header word `0xf9000000`, `m_size = m_capacity = 3`,
`m_length = 2`, the bytes 104 and 105 and the byte 0 after them, and the call is one of
`StringRuntimeLayer.extend base`. -/
theorem literal_hi (base : Runtime.Interface) (memory : Memory.State) :
    ∃ literal finalMemory,
      LiteralStringArgumentMemory literal (.pointer memory.nextBlock Offset.zero) "hi" ∧
      stringAllocationMemory literal memory.nextBlock 0 2 2 = some finalMemory ∧
      finalMemory.load .int32 literal.nextBlock 0 = some (.int Word32.one) ∧
      finalMemory.load .int32 literal.nextBlock 4 = some (.int 0xf9000000) ∧
      finalMemory.load .int64 literal.nextBlock 8 = some (.long 3) ∧
      finalMemory.load .int64 literal.nextBlock 16 = some (.long 3) ∧
      finalMemory.load .int64 literal.nextBlock 24 = some (.long 2) ∧
      finalMemory.loadBytes literal.nextBlock 32 2 = some (Memory.injectBytes [104, 105]) ∧
      finalMemory.load .int8Unsigned literal.nextBlock 34 = some (.int 0) ∧
      (StringRuntimeLayer.extend base).externalCall
        (LiteralCallExecution.stringExternal LP64ClightContext.context)
        [.pointer memory.nextBlock Offset.zero, .long 2, .long 2] literal base.emptyTrace
        (.pointer literal.nextBlock Offset.zero) finalMemory := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalMemory memory
  obtain ⟨block, finalMemory, pointer_eq, allocated, data⟩ :=
    exists_stringAllocationMemory_of_literal argumentMemory (by decide)
  simp only [Value.pointer.injEq, and_true] at pointer_eq
  subst block
  have byteCount : "hi".utf8ByteSize = 2 := by decide
  have characterCount : "hi".length = 2 := by decide
  have bytes : "hi".toUTF8.data.toList = [104, 105] := by decide
  rw [byteCount, characterCount] at allocated
  rw [byteCount, bytes] at data
  obtain ⟨counted, headed, sized, capacity, lengthRead⟩ :=
    stringAllocationMemory_headerReads allocated
  rw [stringHeaderWord_eq] at headed
  exact ⟨literal, finalMemory, argumentMemory, allocated, counted, headed, sized, capacity,
    lengthRead, data, stringAllocationMemory_terminatorRead allocated,
    StringRuntimeLayer.string_external_of_stringAllocationMemory argumentMemory
      ⟨by rw [byteCount]; rfl, by rw [characterCount]; rfl⟩ allocated⟩

/-- The model reads the source after the allocation and the header stores: from `Memory.empty`,
the 1-byte source at offset 0 of `Memory.empty.nextBlock` is not readable, yet
`stringAllocationMemory` returns a memory, whose `m_data` is a cell of the fresh block's `m_rc`.
The theorems about the copied bytes therefore assume a source block that is valid before the
call. -/
example :
    Memory.empty.loadBytes Memory.empty.nextBlock 0 1 = none ∧
      (stringAllocationMemory Memory.empty Memory.empty.nextBlock 0 1 0).isSome = true := by
  decide +kernel

/--
info: 'LeanCodegen.Tactic.DecideTests.StringAllocation.literal_hi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms literal_hi

end LeanCodegen.Tactic.DecideTests.StringAllocation
