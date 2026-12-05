/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Concrete.String
import LeanCodegen.Simulation.Concrete.Layers

/-!
# `lean_mk_string_unchecked` on a generated literal

* `exists_stringAllocationMemory_of_literal`: on a generated string literal `text`
  (`LiteralStringArgumentMemory`, a source block that is valid before the call) whose size fits
  in 64 bits, the model `stringAllocationMemory` of `lean_mk_string_unchecked` returns, and
  `m_data` of the fresh string holds the UTF-8 bytes of `text`;
* `StringRuntimeLayer.string_external_of_stringAllocationMemory`: that model memory effect is a
  call of the string runtime layer (`StringRuntimeLayer.extend`), through
  `stringAllocationMemory_objectAllocationMemory`.

Both are statements about the model in CompCert's memory model. Its allocation is
`Memory.State.malloc`, which always succeeds, so a successful `mi_malloc` is assumed, and that
the machine code of `lean_mk_string_unchecked` refines `stringAllocationMemory` is an open
obligation (the module documentation of `LeanCodegen/Runtime/Concrete/String.lean`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- The model `stringAllocationMemory` of `lean_mk_string_unchecked` returns on a generated
string literal `text` (`LiteralStringArgumentMemory`: a valid source block that holds the bytes
of `text`) whose UTF-8 size fits, and `m_data` of the fresh string holds the UTF-8 bytes of
`text`. -/
theorem exists_stringAllocationMemory_of_literal {memory : Memory.State} {pointerValue : Value}
    {text : String} (argumentMemory : LiteralStringArgumentMemory memory pointerValue text)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ block finalMemory, pointerValue = .pointer block Offset.zero ∧
      stringAllocationMemory memory block 0 text.utf8ByteSize text.length = some finalMemory ∧
      finalMemory.loadBytes memory.nextBlock (stringDataOffset : Int) (text.utf8ByteSize : Int) =
        some (Memory.injectBytes text.toUTF8.data.toList) := by
  obtain ⟨block, pointer_eq, valid, readback⟩ := argumentMemory
  have byteCount : text.toUTF8.data.toList.length = text.utf8ByteSize := rfl
  have readable :
      memory.loadBytes block 0 (text.utf8ByteSize : Int) =
        some (Memory.injectBytes text.toUTF8.data.toList) := by
    unfold Global.GeneratedStringReadback Global.BytesReadback Global.generatedStringBytes
      at readback
    rw [List.length_append, List.length_singleton, byteCount, Int.ofNat_eq_natCast] at readback
    rw [Memory.State.loadBytes_of_loadBytes_add readback, ← byteCount]
    simp [Memory.injectBytes]
  obtain ⟨finalMemory, allocated⟩ := exists_stringAllocationMemory fits valid readable text.length
  refine ⟨block, finalMemory, pointer_eq, allocated, ?_⟩
  rw [stringAllocationMemory_dataRead allocated valid, readable]

/-- On a generated string literal `text`, the model memory effect of `lean_mk_string_unchecked`
(`stringAllocationMemory`, with an allocation by `Memory.State.malloc`, which always succeeds)
is a call of the string runtime layer (`StringRuntimeLayer.extend`). This places the model in the
relation of the layer; it does not prove that the machine code has this effect. -/
theorem StringRuntimeLayer.string_external_of_stringAllocationMemory {base : Runtime.Interface}
    {memory finalMemory : Memory.State} {block : Block} {byteValue lengthValue : Value}
    {text : String}
    (argumentMemory :
      LiteralStringArgumentMemory memory (.pointer block Offset.zero) text)
    (argumentValues : StringArgumentValues text byteValue lengthValue)
    (allocated :
      stringAllocationMemory memory block 0 text.utf8ByteSize text.length = some finalMemory) :
    (StringRuntimeLayer.extend base).externalCall
      (LiteralCallExecution.stringExternal LP64ClightContext.context)
      [.pointer block Offset.zero, byteValue, lengthValue] memory base.emptyTrace
      (.pointer memory.nextBlock Offset.zero) finalMemory :=
  StringRuntimeLayer.string_external argumentMemory argumentValues
    (stringAllocationMemory_objectAllocationMemory allocated)

end LeanCodegen.CompCert.V318.Concrete.Runtime

