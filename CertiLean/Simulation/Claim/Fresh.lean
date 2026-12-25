/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Claim.Represent
import CertiLean.Simulation.Concrete.Layers.StringAllocation

/-!
# Results that are fresh heap objects

A result relation for a call whose result is an object made by the call. It is parameterized by
the layout of the object, a representation `M : MemRep B`:

* `MemRep.Fresh M memory finalMemory b v`: in the final memory `finalMemory` of a call from
  `memory`, the returned value `v` represents `b` by `M`, and `v` points to offset 0 of a block
  that is not valid in `memory` and is valid in `finalMemory` (made by the call) whose `m_rc`
  (the `int32` at offset 0) reads a nonzero count (a live object);
* `MemRep.Fresh.readable`: offset 0 of the block of a fresh result has the current permission
  `readable`; `MemRep.Fresh.not_free`: so storage that a `free` of a range containing offset 0
  released is never a fresh result, and `MemRep.Fresh.not_mallocFree`: nor is storage that
  `Memory.State.mallocFree` (the `free` of the release path of the runtime model) released from a
  block with a positive size word;
* `MemRep.freshOutputs M`: the outputs of `clightMemorySystem` given by `MemRep.Fresh M` from the
  memory of the call. They do not depend on the continuation of the call, so they are outputs of
  the existing total correctness routes such as `totalCorrect_of_externalCallsClosed_memory` (its premise
  `continuation` holds by `id`).

The first layout is that of a string object (`stringRep`, the LP64 layout of
`lean_string_object` as written by `lean_mk_string_unchecked`: the header word
`stringHeaderWord` at 4, `m_size = byteCount + 1` at 8, a capacity of at least `m_size` at 16,
`m_length` at 24, the UTF-8 bytes from 32 and the byte 0 after them), with:

* `stringAllocationMemory_fresh`: on every generated string literal `text` whose size fits in 64
  bits, in every memory, the model `stringAllocationMemory` of `lean_mk_string_unchecked`
  returns a memory in which `.pointer memory.nextBlock Offset.zero` is a fresh string `text`;
* `exists_literalStringArgumentMemory`: from every memory, one fresh block that receives the
  bytes of the generated literal `text` gives a memory in which `text` is a generated literal
  (`LiteralStringArgumentMemory`); with `stringAllocationMemory_fresh` this gives
  `exists_stringFresh`, a fresh string `text` for every `text` that fits, from every memory (the
  satisfiability of `MemRep.Fresh stringRep`);
* `stringAllocationMemory_sizeWord`: the model leaves the size word of its `malloc` block at
  `-8`, so `stringAllocationMemory_mallocFree`: after `Memory.State.mallocFree` of the string's
  block (its release by the runtime model) the string is not a fresh result, for every layout.

The string model layer (namespace `Runtime.StringModelRuntimeLayer`):

* `StringModelRuntimeLayer.Call` and `StringModelRuntimeLayer.extend`: a runtime layer whose
  `lean_mk_string_unchecked` call on a generated literal has the effect of the model
  `stringAllocationMemory`; `StringModelRuntimeLayer.Call.stringLayer`: each of its calls is a
  call of `StringRuntimeLayer`;
* `StringModelRuntimeLayer.fresh_of_externalCall`, the call-site lemma: over a base interface
  without a `lean_mk_string_unchecked` call (`StringRuntimeLayer.Layer`), every call of
  `lean_mk_string_unchecked` in `StringModelRuntimeLayer.extend base` returns a fresh string
  (`MemRep.Fresh stringRep`), for every literal and every memory.

These cover all string literals (every `text`, every memory), in the model
`stringAllocationMemory` (an allocation by `Memory.State.malloc`, which always succeeds; that the
machine code of `lean_mk_string_unchecked` refines the model is not proved, see
`CertiLean/Runtime/Concrete/String.lean`). No route takes them yet: the string runtime layer on
the routes (`StringRuntimeLayer`) constrains a string call only by `ObjectAllocationMemory`, not
by `stringAllocationMemory`, so a route can derive no fact about the contents of a string it
made. The one step over `StringModelRuntimeLayer` is the owned-call step
`CallsReturnOwned.stringLiteral` (`CertiLean/Simulation/Header/Inline/CallSiteString.lean`); no
route or claim runs over `StringModelRuntimeLayer` yet (a claim that does assumes that
`lean_mk_string_unchecked` has the effect of the model). Proof scope: none by itself; a result
relation for total correctness routes.
-/

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The value `v` in the final memory `finalMemory` of a call from `memory` is a fresh object
that represents `b` by `M`: `v` represents `b` in `finalMemory` and points to offset 0 of a block
that is not valid in `memory`, is valid in `finalMemory` and whose `m_rc` reads a nonzero
count. -/
def MemRep.Fresh {B : Type} (M : MemRep B) (memory finalMemory : Memory.State) (b : B)
    (v : Concrete.Value) : Prop :=
  M.holds finalMemory b v ∧ ∃ block, v = .pointer block Offset.zero ∧
    ¬ memory.validBlock block ∧ finalMemory.validBlock block ∧
    ∃ count, count ≠ 0 ∧ finalMemory.load .int32 block 0 = some (.int count)

/-- Offset 0 of the block of a fresh result has the current permission `readable`. -/
theorem MemRep.Fresh.readable {B : Type} {M : MemRep B} {memory finalMemory : Memory.State}
    {b : B} {block : Block} (fresh : M.Fresh memory finalMemory b (.pointer block Offset.zero)) :
    finalMemory.hasPermission .current block 0 .readable = true := by
  obtain ⟨-, block', same, -, -, count, -, read⟩ := fresh
  simp only [Value.pointer.injEq, and_true] at same
  subst block'
  unfold Memory.State.load at read
  split at read
  · rename_i access
    simp only [Memory.State.validAccess, Memory.State.rangePermission, Memory.chunkSize,
      Bool.and_eq_true] at access
    simp [Memory.allOffsets] at access
    exact access.1.1
  · cases read

/-- **Freed storage is never a fresh result**: after a `free` of a range of `block` that contains
offset 0, the pointer to offset 0 of `block` is not a fresh object in the memory after it. -/
theorem MemRep.Fresh.not_free {B : Type} {M : MemRep B} {memory freed finalMemory : Memory.State}
    {b : B} {block : Block} {low high : Int} (free : freed.free block low high = some finalMemory)
    (low_le : low ≤ 0) (lt_high : 0 < high) :
    ¬ M.Fresh memory finalMemory b (.pointer block Offset.zero) := by
  intro fresh
  have readable := fresh.readable
  unfold Memory.State.free at free
  split at free
  · cases free
    simp [Memory.State.hasPermission, Memory.State.permissionAt, Memory.clearRange, low_le,
      lt_high] at readable
  · cases free

/-- **A released object is never a fresh result**: after `Memory.State.mallocFree` of `block`
whose size word at `-8` is positive (the release path of the runtime model), the pointer to
offset 0 of `block` is not a fresh object in the memory after it. -/
theorem MemRep.Fresh.not_mallocFree {B : Type} {M : MemRep B}
    {memory freed finalMemory : Memory.State} {b : B} {block : Block} {size : UInt64}
    (word : freed.load .int64 block (-8) = some (.long size)) (positive : 0 < size.toNat)
    (free : freed.mallocFree block = some finalMemory) :
    ¬ M.Fresh memory finalMemory b (.pointer block Offset.zero) :=
  not_free (by rwa [Memory.State.mallocFree_eq_free word] at free) (by decide)
    (by simpa only [Int.ofNat_eq_natCast, Int.natCast_pos] using positive)

/-- The outputs of `clightMemorySystem` given by `MemRep.Fresh M`: the returned value is a fresh
object in the final memory, made by the call from the memory of the call, that represents the
result. -/
def MemRep.freshOutputs {B : Type} (M : MemRep B) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) :
    Outputs (ClightCall program runtime) B (Concrete.Value × Memory.State) where
  Rep x b y := M.Fresh x.memory y.2 b y.1
  distinguishes _ b b' y h h' := M.functional y.2 b b' y.1 h.1 h'.1

/-- The string `text` as a string object in memory whose header word at 4 satisfies `header`: the
layout of `stringRep`, which is this representation at the one header word `stringHeaderWord`
(`stringRep_iff`). -/
def stringRepAt (header : UInt32 → Prop) : MemRep String where
  holds memory text v := ∃ block, v = .pointer block Offset.zero ∧
    stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size ∧
    (∃ word, header word ∧ memory.load .int32 block 4 = some (.int word)) ∧
    memory.load .int64 block 8 = some (.long (UInt64.ofNat (text.utf8ByteSize + 1))) ∧
    (∃ capacity : UInt64, memory.load .int64 block 16 = some (.long capacity) ∧
      text.utf8ByteSize + 1 ≤ capacity.toNat) ∧
    memory.load .int64 block 24 = some (.long (UInt64.ofNat text.length)) ∧
    memory.loadBytes block (stringDataOffset : Int) (text.utf8ByteSize : Int) =
      some (Memory.injectBytes text.toUTF8.data.toList) ∧
    memory.load .int8Unsigned block ((stringDataOffset + text.utf8ByteSize : Nat) : Int) =
      some (.int 0)
  functional := by
    rintro memory text text' v ⟨block, rfl, fits, -, size, -, -, data, -⟩
      ⟨block', same, fits', -, size', -, -, data', -⟩
    simp only [Value.pointer.injEq, and_true] at same
    subst block'
    rw [size] at size'
    simp only [Option.some.injEq, Value.long.injEq] at size'
    have sizes : text'.utf8ByteSize = text.utf8ByteSize := by
      have := congrArg UInt64.toNat size'
      unfold stringDataOffset at fits fits'
      rw [UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)] at this
      omega
    rw [sizes, data, Option.some.injEq, Memory.injectBytes, Memory.injectBytes,
      List.map_inj_right (fun _ _ equal => Memory.MemValue.byte.inj equal), Array.toList_inj]
      at data'
    exact String.toByteArray_inj.mp (by simpa using ByteArray.ext data')

/-- The string `text` as a string object in memory (the LP64 layout of `lean_string_object`, as
`lean_mk_string_unchecked` writes it): a pointer to offset 0 of a block whose header word at 4 is
`stringHeaderWord`, whose `m_size` at 8 is the UTF-8 size of `text` plus 1, whose capacity at 16
is at least `m_size`, whose `m_length` at 24 is the length of `text`, whose bytes from 32 are the
UTF-8 bytes of `text` and whose byte after them is 0; the size of `text` fits in 64 bits. -/
def stringRep : MemRep String where
  holds memory text v := ∃ block, v = .pointer block Offset.zero ∧
    stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size ∧
    memory.load .int32 block 4 = some (.int stringHeaderWord) ∧
    memory.load .int64 block 8 = some (.long (UInt64.ofNat (text.utf8ByteSize + 1))) ∧
    (∃ capacity : UInt64, memory.load .int64 block 16 = some (.long capacity) ∧
      text.utf8ByteSize + 1 ≤ capacity.toNat) ∧
    memory.load .int64 block 24 = some (.long (UInt64.ofNat text.length)) ∧
    memory.loadBytes block (stringDataOffset : Int) (text.utf8ByteSize : Int) =
      some (Memory.injectBytes text.toUTF8.data.toList) ∧
    memory.load .int8Unsigned block ((stringDataOffset + text.utf8ByteSize : Nat) : Int) =
      some (.int 0)
  functional := fun memory text text' v ⟨b, same, fits, read, rest⟩ ⟨b', same', fits', read',
    rest'⟩ =>
    (stringRepAt (· = stringHeaderWord)).functional memory text text' v
      ⟨b, same, fits, ⟨_, rfl, read⟩, rest⟩ ⟨b', same', fits', ⟨_, rfl, read'⟩, rest'⟩

/-- `stringRep` is `stringRepAt` at the header word of a fresh string. -/
theorem stringRep_iff {memory : Memory.State} {text : String} {v : Concrete.Value} :
    stringRep.holds memory text v ↔
      (stringRepAt (· = stringHeaderWord)).holds memory text v :=
  ⟨fun ⟨b, same, fits, read, rest⟩ => ⟨b, same, fits, ⟨_, rfl, read⟩, rest⟩,
    fun ⟨b, same, fits, ⟨_, word, read⟩, rest⟩ => ⟨b, same, fits, word ▸ read, rest⟩⟩

/-- The string `text` as a string object with any `m_cs_sz`: the header word at 4 has
`m_other = 0` and `m_tag = LeanString`. A string that `lean_mk_string_unchecked` made and a
`static const` string of generated C have `m_cs_sz = 0` (`stringRep`); a string in a compacted
region (an `.olean` file) has `m_cs_sz = 1`
(`lean_set_non_heap_header_for_big`, `lean.h:843`). No function of the runtime that reads a string
reads the field. -/
def stringObjectRep : MemRep String :=
  stringRepAt fun word =>
    ∃ carrier, word = setHeaderTagOther carrier LeanHeader.constants.stringTag 0

/-- A string object with `m_cs_sz = 0` is a string object. -/
theorem stringRep_object {memory : Memory.State} {text : String} {v : Concrete.Value}
    (holds : stringRep.holds memory text v) : stringObjectRep.holds memory text v :=
  let ⟨b, same, fits, read, rest⟩ := holds
  ⟨b, same, fits, ⟨_, ⟨_, rfl⟩, read⟩, rest⟩

/-- A string object of a block is one of every memory `later` with the same loads from byte 4 of
the block on (`load`) and the same UTF-8 bytes (`bytes`). -/
theorem stringRepAt_transfer {header : UInt32 → Prop} {memory later : Memory.State} {block : Block}
    {text : String}
    (load : ∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
      later.load chunk block offset = memory.load chunk block offset)
    (bytes : later.loadBytes block (stringDataOffset : Int) (text.utf8ByteSize : Int) =
      memory.loadBytes block (stringDataOffset : Int) (text.utf8ByteSize : Int))
    (holds : (stringRepAt header).holds memory text (.pointer block Offset.zero)) :
    (stringRepAt header).holds later text (.pointer block Offset.zero) := by
  obtain ⟨_, same, fits, ⟨word, isHeader, read⟩, size, ⟨capacity, capacityRead, capacityFit⟩,
    length, data, terminator⟩ := holds
  cases same
  refine ⟨block, rfl, fits, ⟨word, isHeader, ?_⟩, ?_, ⟨capacity, ?_, capacityFit⟩, ?_, ?_, ?_⟩
  · rw [load _ _ (by decide)]; exact read
  · rw [load _ _ (by decide)]; exact size
  · rw [load _ _ (by decide)]; exact capacityRead
  · rw [load _ _ (by decide)]; exact length
  · rw [bytes]; exact data
  · rw [load _ _ (by simp [stringDataOffset]; omega)]; exact terminator

/-- **A fresh string from every generated literal.** On a generated string literal `text`
(`LiteralStringArgumentMemory`) whose size fits in 64 bits, the model `stringAllocationMemory` of
`lean_mk_string_unchecked` returns a memory in which `.pointer memory.nextBlock Offset.zero` is a
fresh string `text` (`MemRep.Fresh stringRep`). -/
theorem stringAllocationMemory_fresh {memory : Memory.State} {pointerValue : Value}
    {text : String} (argumentMemory : LiteralStringArgumentMemory memory pointerValue text)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ block finalMemory, pointerValue = .pointer block Offset.zero ∧
      stringAllocationMemory memory block 0 text.utf8ByteSize text.length = some finalMemory ∧
      stringRep.Fresh memory finalMemory text (.pointer memory.nextBlock Offset.zero) := by
  obtain ⟨block, finalMemory, pointer_eq, allocated, data⟩ :=
    exists_stringAllocationMemory_of_literal argumentMemory fits
  obtain ⟨counted, headed, sized, capacity, lengthRead⟩ :=
    stringAllocationMemory_headerReads allocated
  have bound : text.utf8ByteSize + 1 ≤ (UInt64.ofNat (text.utf8ByteSize + 1)).toNat := by
    unfold stringDataOffset at fits
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]
    exact Nat.le_refl _
  exact ⟨block, finalMemory, pointer_eq, allocated,
    ⟨memory.nextBlock, rfl, fits, headed, sized, ⟨_, capacity, bound⟩, lengthRead, data,
      stringAllocationMemory_terminatorRead allocated⟩,
    memory.nextBlock, rfl, by simp [Memory.State.validBlock],
    (stringAllocationMemory_objectAllocationMemory allocated).freshBlockValid, Word32.one,
    by decide, counted⟩

/-- The model `stringAllocationMemory` of `lean_mk_string_unchecked` leaves the size word of its
`malloc` block, `stringAllocationBytes byteCount`, at offset `-8`: its stores write from offset
0 on. -/
theorem stringAllocationMemory_sizeWord {memory finalMemory : Memory.State} {source : Block}
    {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory) :
    finalMemory.load .int64 memory.nextBlock (-8) =
      some (.long (Offset.ofInt (stringAllocationBytes byteCount))) := by
  obtain ⟨_, blockMemory, counted, headed, sized, capacityStored, lengthStored, cells, copied,
    mallocEquation, countedStore, headedStore, sizedStore, capacityStore, lengthStore, _,
    copyStore, terminatorStore⟩ := stringAllocationMemory_stores allocated
  rw [Memory.State.load_store_other_same_block terminatorStore
      (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega),
    Memory.State.load_storeBytes_of_le copyStore (by simp [Memory.chunkSize, stringDataOffset]),
    Memory.State.load_store_other_same_block lengthStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block capacityStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block sizedStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block headedStore (by simp [Memory.chunkSize]),
    Memory.State.load_store_other_same_block countedStore (by simp [Memory.chunkSize]),
    Memory.State.load_malloc mallocEquation]

/-- **A released string is never a fresh result**: after the model `stringAllocationMemory` of
`lean_mk_string_unchecked` and `Memory.State.mallocFree` of the block it made (the release of the
string by the runtime model), the pointer to that block is not a fresh object, for every layout
`M`. -/
theorem stringAllocationMemory_mallocFree {B : Type} {M : MemRep B}
    {start memory finalMemory released : Memory.State} {source : Block} {sourceOffset : Int}
    {byteCount length : Nat} {b : B}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory)
    (free : finalMemory.mallocFree memory.nextBlock = some released) :
    ¬ M.Fresh start released b (.pointer memory.nextBlock Offset.zero) := by
  have fits := (stringAllocationMemory_stores allocated).1
  have modulus : UInt64.size = 2 ^ 64 := rfl
  have positive : (0 : Int) < stringAllocationBytes byteCount := by
    unfold stringAllocationBytes
    omega
  have size := Offset.intOfNat_toNat_ofInt (value := stringAllocationBytes byteCount)
    (Int.le_of_lt positive) (by unfold stringAllocationBytes; omega)
  refine MemRep.Fresh.not_mallocFree (stringAllocationMemory_sizeWord allocated) ?_ free
  rw [Int.ofNat_eq_natCast] at size
  omega

/-- From every memory, one fresh block that receives the bytes of the generated literal `text`
(`Global.generatedStringBytes text`) gives a memory, with one more block, in which
`.pointer memory.nextBlock Offset.zero` is that literal. -/
theorem exists_literalStringArgumentMemory (memory : Memory.State) (text : String) :
    ∃ literal,
      LiteralStringArgumentMemory literal (.pointer memory.nextBlock Offset.zero) text ∧
        literal.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock := by
  obtain ⟨literal, stored⟩ :=
    Memory.State.storeBytes_exists_of_rangePermission
      (memory.allocate 0 (Global.generatedStringBytes text).length).1 memory.nextBlock 0
      (Memory.injectBytes (Global.generatedStringBytes text))
      (by simpa [Memory.injectBytes] using
        memory.allocate_rangePermission 0 (Global.generatedStringBytes text).length .writable)
  refine ⟨literal, ⟨memory.nextBlock, rfl, ?_, ?_⟩, ?_⟩
  · have valid := memory.allocate_validBlock_new 0 (Global.generatedStringBytes text).length
    unfold Memory.State.validBlock at valid ⊢
    rw [Memory.State.nextBlock_storeBytes stored]
    exact valid
  · have readback := Memory.State.loadBytes_storeBytes_same stored
    unfold Global.GeneratedStringReadback Global.BytesReadback
    simpa [Memory.injectBytes, Int.ofNat_eq_natCast] using readback
  · rw [Memory.State.nextBlock_storeBytes stored]
    rfl

/-- **Fresh strings exist** (the satisfiability of `MemRep.Fresh stringRep`): for every string
`text` whose size fits in 64 bits and every memory `memory`, the memory of
`exists_literalStringArgumentMemory` and the memory after `stringAllocationMemory` on it hold a
fresh string `text`. The conclusion does not name `memory`, the allocation equation or the
literal's block: the theorem shows only that `stringRep.Fresh` holds of some pair of memories. A
route step uses `stringAllocationMemory_fresh`, which keeps the allocation equation from the
calling memory (as `CallsReturnOwned.stringLiteral` does). -/
theorem exists_stringFresh (memory : Memory.State) (text : String)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ literal finalMemory,
      stringRep.Fresh literal finalMemory text (.pointer literal.nextBlock Offset.zero) := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory text
  obtain ⟨-, finalMemory, -, -, fresh⟩ := stringAllocationMemory_fresh argumentMemory fits
  exact ⟨literal, finalMemory, fresh⟩

end CertiLean.Source.Claim

namespace CertiLean.CompCert.V318.Concrete.Runtime.StringModelRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim

/-- The model calls of `lean_mk_string_unchecked` on a generated literal `text`: the call returns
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

/-- Extend a runtime interface with the string model calls. -/
def extend (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (Call base)

/-- Every model string call is a call of the string runtime layer (`StringRuntimeLayer.Call`). -/
theorem Call.stringLayer {base : Runtime.Interface} {external : Clight.ExternalFunction}
    {arguments : List Value} {memory finalMemory : Memory.State} {trace : base.Trace}
    {result : Value} (call : Call base external arguments memory trace result finalMemory) :
    StringRuntimeLayer.Call base external arguments memory trace result finalMemory := by
  cases call with
  | string argumentMemory argumentValues transition =>
    exact .string argumentMemory argumentValues rfl rfl rfl rfl
      (stringAllocationMemory_objectAllocationMemory transition)

/-- **The call-site lemma of `lean_mk_string_unchecked`.** Over a base interface without a
`lean_mk_string_unchecked` call (`StringRuntimeLayer.Layer`), every call of
`lean_mk_string_unchecked` in `extend base` returns a fresh string (`MemRep.Fresh stringRep`). -/
theorem fresh_of_externalCall {base : Runtime.Interface} (layer : StringRuntimeLayer.Layer base)
    {arguments : List Value} {memory finalMemory : Memory.State} {trace : base.Trace}
    {result : Value}
    (call : (extend base).externalCall
      (LiteralCallExecution.stringExternal LP64ClightContext.context) arguments memory trace
      result finalMemory) :
    ∃ text, stringRep.Fresh memory finalMemory text result := by
  rcases call with baseCall | call
  · exact absurd baseCall (layer.baseExcluded ⟨_, rfl⟩)
  · cases call with
    | string argumentMemory argumentValues transition =>
      obtain ⟨block, finalMemory', pointer_eq, allocated, fresh⟩ :=
        stringAllocationMemory_fresh argumentMemory (stringAllocationMemory_stores transition).1
      cases pointer_eq
      rw [transition] at allocated
      cases allocated
      exact ⟨_, fresh⟩

end CertiLean.CompCert.V318.Concrete.Runtime.StringModelRuntimeLayer
