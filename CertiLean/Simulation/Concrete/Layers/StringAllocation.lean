/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Concrete.String
public import CertiLean.Simulation.Concrete.Layers

/-!
# `lean_mk_string_unchecked` on a generated literal

* `exists_stringAllocationMemory_of_literal`: on a generated string literal `text`
  (`LiteralStringArgumentMemory`, a source block that is valid before the call) whose size fits
  in 64 bits, the model `stringAllocationMemory` of `lean_mk_string_unchecked` returns, and
  `m_data` of the fresh string holds the UTF-8 bytes of `text`;
* `StringRuntimeLayer.Call`: the calls of `lean_mk_string_unchecked` with this memory effect. From
  a memory and arguments there is at most one, so a runtime with these calls (`Runtime.Includes`)
  needs one result for each. `StringRuntimeLayer.extend` adds them to a runtime.
* `Runtime.Includes.string`: a runtime with these calls has one on each generated literal.

These are statements about the model in CompCert's memory model. Its allocation is
`Memory.State.malloc`, which always succeeds, so a successful `mi_malloc` is assumed, and that
the machine code of `lean_mk_string_unchecked` refines `stringAllocationMemory` is an open
obligation (the module documentation of `CertiLean/Runtime/Concrete/String.lean`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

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

namespace StringRuntimeLayer

/-- Compatibility boundary for adding ownership of the string constructor. -/
structure Layer (base : Runtime.Interface) : Prop where
  baseExcluded :
    ∀ {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value},
      RuntimeRefinement.NamedExternal LP64ClightContext.context
          LiteralHeaderClight.mkStringUncheckedName external →
        ¬ base.externalCall external arguments memory trace result finalMemory

/-- The calls of `lean_mk_string_unchecked` on a generated literal `text`: the call returns
`.pointer memory.nextBlock Offset.zero` with the memory of the model `stringAllocationMemory`. -/
inductive Call (base : Runtime.Interface) :
    Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value → Memory.State →
      Prop
  | string {memory finalMemory : Memory.State} {block : Block} {byteValue lengthValue : Value}
      {text : String}
      (argumentMemory : LiteralStringArgumentMemory memory (.pointer block Offset.zero) text)
      (argumentValues : StringArgumentValues text byteValue lengthValue)
      (transition :
        stringAllocationMemory memory block 0 text.utf8ByteSize text.length = some finalMemory) :
      Call base (LiteralCallExecution.stringExternal LP64ClightContext.context)
        [.pointer block Offset.zero, byteValue, lengthValue] memory base.emptyTrace
        (.pointer memory.nextBlock Offset.zero) finalMemory

/-- Extend a runtime interface with these calls. -/
def extend (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (Call base)

/-- `Call` reads only the trace type and the empty trace of the runtime. -/
theorem transported : Transported Call := by
  intro runtime added external arguments memory trace result finalMemory call
  cases call with
  | string argumentMemory argumentValues transition =>
    exact .string argumentMemory argumentValues transition

/-- `extend base` has these calls. -/
theorem includes (base : Runtime.Interface) : Runtime.Includes Call (extend base) :=
  includes_externalUnion transported base

end StringRuntimeLayer

/-- **A runtime with the calls of `lean_mk_string_unchecked` has one on each generated literal**
whose size fits in 64 bits. It returns the next block, and only this block is new. -/
theorem Includes.string {runtime : Runtime.Interface}
    (includes : Runtime.Includes StringRuntimeLayer.Call runtime) {memory : Memory.State}
    {pointerValue byteValue lengthValue : Value} {text : String}
    (argumentMemory : LiteralStringArgumentMemory memory pointerValue text)
    (argumentValues : StringArgumentValues text byteValue lengthValue)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ finalMemory, ObjectAllocationMemory memory finalMemory ∧
      runtime.externalCall (LiteralCallExecution.stringExternal LP64ClightContext.context)
        [pointerValue, byteValue, lengthValue] memory runtime.emptyTrace
        (.pointer memory.nextBlock Offset.zero) finalMemory := by
  obtain ⟨block, finalMemory, rfl, allocated, -⟩ :=
    exists_stringAllocationMemory_of_literal argumentMemory fits
  exact ⟨finalMemory, stringAllocationMemory_objectAllocationMemory allocated,
    includes.call (.string argumentMemory argumentValues allocated)⟩

end CertiLean.CompCert.V318.Concrete.Runtime

