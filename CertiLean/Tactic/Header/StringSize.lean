/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.StringSizeDefinitions
import CertiLean.Runtime.Header.Inline.CallSiteOwned
import CertiLean.Source.Claim.Fresh
import CertiLean.Runtime.Contract
import CertiLean.Tactic.Header.Bool

/-!
# The execution of `lean_string_utf8_byte_size` on every string object

`StringSizeClight.byteSizeFunction` is the Clight body of `lean_string_utf8_byte_size`,
transcribed from `lean.h` together with its two callees `lean_string_size` and `lean_to_string`.
This module runs it on a string object in the memory form `stringRep` (the header word, the size
word, the capacity word, the length word, the bytes and the terminator) and proves the returned
value.

* `computes_toString`: the pointer cast returns its argument, in every memory.
* `evalExpr_sizeRead`: the `m_size` read loads the 64-bit word at offset 8 of the object, given
  the layout fact that `m_size` sits at byte 8 of `lean_string_object`.
* `callReturnsFrom_sizeWord`: the size read returns the word at byte 8 of every object, the
  body of `lean_string_size` and of `lean_array_size`; `callReturnsFrom_size`: `lean_string_size`
  returns the size word, `s.utf8ByteSize + 1`.
* `callReturnsFrom_byteSize`: `lean_string_utf8_byte_size` returns `taggedWord s.utf8ByteSize`,
  that is `lean_box(lean_string_size(s) - 1)`, and preserves every existing block.
* `callReturnsFrom_byteSize_small`: below `2^63` the returned word is the scalar object of
  `s.utf8ByteSize` for every `MpzGhost` reading.

## Scope

The theorems hold for every checked program whose global environment resolves the three calls
to these bodies and whose `lean_string_object` layout puts `m_size` at byte 8, and for every
string `s` whose object sits at offset 0 of a valid block. The memory form only bounds
`32 + (s.utf8ByteSize + 1) < 2^64`, so the size word never wraps and the subtraction gives the
byte size exactly. The box step then computes `2 * s.utf8ByteSize + 1` modulo `2^64`, which is
what C's `size_t` arithmetic in `lean_box` computes for every size; this word is the Lean scalar
object of the size only below `2^63`, hence the extra premise of the last corollary.

## Not covered

The extern is not linked to a Lean source primitive here: the source model has no string
primitive and the state relation does not tie string values to `stringRep` memory, so neither a
header row nor a certified call site uses these theorems yet.
-/

namespace CertiLean.Tactic.Header.StringSize

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime (MpzGhost)
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.StringSizeClight
open CertiLean.Source.Claim (stringRep)

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The LP64 `lean_object *`. -/
local notation "objectPointer" =>
  InitializationHeaderClight.objectPointerType LP64ClightContext.context

/-- **A string object under a block-preserving memory change.** A string object at a valid block
stays one in every later memory that preserves the blocks of the earlier one: its words, bytes
and terminator are loads from that block. -/
theorem stringRep_holds_preserved {memory later : Memory.State}
    (preservation : memory.PreservesExistingBlocks later) {block : Block}
    (valid : memory.validBlock block) {text : String}
    (holds : stringRep.holds memory text (.pointer block Offset.zero)) :
    stringRep.holds later text (.pointer block Offset.zero) := by
  obtain ⟨block', same, fits, header, size, ⟨capacity, capacityRead, capacityFit⟩, length, data,
    terminator⟩ := holds
  simp only [Value.pointer.injEq, and_true] at same
  subst same
  refine ⟨block, rfl, fits, ?_, ?_, ⟨capacity, ?_, capacityFit⟩, ?_, ?_, ?_⟩
  · rw [← preservation.load valid]; exact header
  · rw [← preservation.load valid]; exact size
  · rw [← preservation.load valid]; exact capacityRead
  · rw [← preservation.load valid]; exact length
  · rw [← preservation.loadBytes valid]; exact data
  · rw [← preservation.load valid]; exact terminator

/-- `Program.declarationTypeBEq` compares the LP64 `lean_object *` with itself. -/
theorem objectPointer_declarationTypeBEq :
    Program.declarationTypeBEq objectPointer objectPointer = true := by
  show Program.declarationTypeBEq
    (.pointer (.struct (LP64ClightContext.sourceIdentifier "lean_object") Clight.noAttr)
      Clight.noAttr)
    (.pointer (.struct (LP64ClightContext.sourceIdentifier "lean_object") Clight.noAttr)
      Clight.noAttr) = true
  simp [Program.declarationTypeBEq]

/-- **`lean_to_string`.** In every program, the Clight1 `lean_to_string`
(`StringSizeClight.toStringFunction`, lean.h:776) returns every pointer it is given: the cast
from `lean_object *` to `lean_string_object *` keeps a pointer. -/
theorem computes_toString (ids : Identifiers) (block : Block) (offset : Offset) :
    Computes program runtime (toStringFunction objectPointer ids) [.pointer block offset]
      (.pointer block offset) := by
  have read : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.object, objectPointer)] [.pointer block offset] ids.object objectPointer =
        some (.pointer block offset) :=
    declaredParameterValue?_cons_self [] [] objectPointer_declarationTypeBEq
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? [(ids.object, objectPointer)] [.pointer block offset])
    (by simp [toStringFunction])
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  refine .tail fun memory => ?_
  simp only [toStringFunction, NatToIntClight.returnArgument, Clight.Statement.makeSeq,
    Clight.Statement.makeSeqFrom, execStmt?, evalExpr?, read]
  rfl

/-- The read `_t'1->m_size` of `lean_string_size`, in a memory where `_t'1` holds a pointer to a
block whose `m_size` word at 8 is `size`, at a composite environment that places `m_size` of
`lean_string_object` at 8. -/
theorem evalExpr_sizeRead (ids : Identifiers)
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full))
    {locals : LocalEnvironment (clightModel program runtime)}
    {temps : TempEnvironment (clightModel program runtime)} {memory : Memory.State}
    {block : Block} {size : UInt64}
    (temporary : temps ids.firstTemporary = some (.pointer block Offset.zero))
    (sizeLoad : memory.load .int64 block 8 = some (.long size)) :
    EvalExpr (clightModel program runtime) locals temps memory (sizeRead ids) (.long size) := by
  have pointerEvaluation : EvalExpr (clightModel program runtime) locals temps memory
      (.tempVariable ids.firstTemporary (stringPointerType ids)) (.pointer block Offset.zero) :=
    .temp temporary
  have structEvaluation : EvalExpr (clightModel program runtime) locals temps memory
      (.dereference (.tempVariable ids.firstTemporary (stringPointerType ids)) (stringType ids))
      (.pointer block Offset.zero) :=
    .lvalue (.dereference pointerEvaluation) rfl
  refine .lvalue (.structField structEvaluation rfl sizeOffset) ?_
  show Memory.dereferenceLocation uint64Type memory block (Offset.zero + Offset.ofInt 8) .full =
    some (.long size)
  simp only [Memory.dereferenceLocation, accessMode, uint64Type, Memory.State.loadPointer_eq]
  exact sizeLoad

/-- **The size read on every object.** In every program whose cast function at `ids.toString` is
`StringSizeClight.toStringFunction` (`CallTarget`) and whose composite environment places the
member `ids.sizeMember` of the structure `ids.stringObject` at byte 8 (`sizeOffset`), the call of
`StringSizeClight.sizeFunction` on a pointer to offset 0 of a valid block whose 64-bit word at 8
is `size` returns `size`, in a memory that preserves the blocks of the calling memory. With the
string identifiers this is `lean_string_size` (lean.h:1454), with the array identifiers
`lean_array_size` (lean.h:1040). -/
theorem callReturnsFrom_sizeWord (ids : Identifiers)
    (toStringTarget : CallTarget program (sizeFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids))
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full))
    {memory : Memory.State} {block : Block} (valid : memory.validBlock block) {size : UInt64}
    (sizeWord : memory.load .int64 block 8 = some (.long size)) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (sizeFunction objectPointer ids)
        [.pointer block Offset.zero] memory finalMemory (.long size) := by
  have byValue : ∀ parameter ∈ (sizeFunction objectPointer ids).parameters,
      ClightSemantics.ByValueType parameter.2 :=
    fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    functionEntry_nonempty program runtime (sizeFunction objectPointer ids)
      [.pointer block Offset.zero] memory (by simp [sizeFunction]) byValue rfl
  have read : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.object, objectPointer)] [.pointer block Offset.zero] ids.object objectPointer =
        some (.pointer block Offset.zero) :=
    declaredParameterValue?_cons_self [] [] objectPointer_declarationTypeBEq
  have frame := FrameMemory.ofFunctionEntry
    (var := declaredParameterValue? [(ids.object, objectPointer)] [.pointer block Offset.zero])
    entry byValue ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue?
  obtain ⟨callMemory, callPreservation, run⟩ :=
    (computes_toString (program := program) (runtime := runtime) ids block Offset.zero)
      |>.callReturnsFrom bodyMemory
  have callFrame := frame.preserved callPreservation
  obtain ⟨finalMemory, free⟩ :=
    callFrame.allocated.freeLocalsExists ((functionEntryLocalBlocksInjective program runtime) entry)
  refine ⟨finalMemory,
    callFrame.preserves.freeList (Memory.functionEntry_blocksOfLocalsFresh program runtime entry)
      free, fun continuation => ?_⟩
  have sizeLoad : callMemory.load .int64 block 8 = some (.long size) := by
    rw [← callFrame.preserves.load valid]
    exact sizeWord
  have laws := (globalEnvironmentAtEveryMemory program runtime).atMemory bodyMemory
  have resolution := laws.functionDefinitionResolution toStringTarget.namesNodup ids.toString
    (.internal (toStringFunction objectPointer ids)) toStringTarget.member
  have hlocal : locals ids.toString = none :=
    ClightSemantics.FunctionEntry1.localAbsent entry toStringTarget.absent
  have arguments := evalArgs?_sound (frame.evalVar temps)
    (args := [.variable ids.object objectPointer])
    (types := [objectPointer]) (vs := [.pointer block Offset.zero]) (by
      simp only [evalArgs?, evalExpr?, read]
      rfl)
  obtain ⟨traces, steps⟩ := run (.call (some ids.firstTemporary)
    (sizeFunction objectPointer ids) locals temps
    (.sequence (.return (some (sizeRead ids))) continuation))
  exact ⟨_, Steps.internal_function _ _ _ _ _ _ _ _ _ entry <|
    .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.call rfl
      (.lvalue (.global hlocal resolution.symbol)
        (laws.fundefDereference (.internal (toStringFunction objectPointer ids))
          resolution.block))
      arguments ((laws.findFunctionAtZero _).trans resolution.functionPointer) rfl) <|
    (steps.trans (.single .returnState)).trans <|
    .cons .skipSequence <|
    .single (.returnSome (evalExpr_sizeRead ids sizeOffset (by simp [setOptionalTemp,
      TempEnvironment.set]) sizeLoad) rfl free)⟩

/-- **`lean_string_size` on a string object.** In every program whose `lean_to_string` at
`ids.toString` is `StringSizeClight.toStringFunction` (`CallTarget`) and whose composite
environment places `m_size` of `lean_string_object` at byte 8 (`sizeOffset`, the LP64 layout),
the call of the Clight1 `lean_string_size` (`StringSizeClight.sizeFunction`, lean.h:1454) on a
string object `text` at a valid block returns its `m_size` word, the UTF-8 size of `text` plus 1
(`stringRep`), in a memory that preserves the blocks of the calling memory. -/
theorem callReturnsFrom_size (ids : Identifiers)
    (toStringTarget : CallTarget program (sizeFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids))
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full))
    {memory : Memory.State} {block : Block} (valid : memory.validBlock block) {text : String}
    (holds : stringRep.holds memory text (.pointer block Offset.zero)) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (sizeFunction objectPointer ids)
        [.pointer block Offset.zero] memory finalMemory
        (.long (UInt64.ofNat (text.utf8ByteSize + 1))) :=
  let ⟨_, same, _, _, sizeWord, _⟩ := holds
  callReturnsFrom_sizeWord ids toStringTarget sizeOffset valid
    (by simpa [(Value.pointer.inj same).1] using sizeWord)

/-- **`lean_string_utf8_byte_size` on every string object.** In every program whose
`lean_string_size` at `ids.size` is `StringSizeClight.sizeFunction`, whose `lean_to_string` at
`ids.toString` is `StringSizeClight.toStringFunction` and whose `lean_box` at `ids.box` is the
Clight1 `lean_box` of LP64 (`CallTarget`s), and whose composite environment places `m_size` of
`lean_string_object` at byte 8 (`sizeOffset`), the call of the Clight1
`lean_string_utf8_byte_size` (`StringSizeClight.byteSizeFunction`, lean.h:1559) on a string
object `text` at a valid block (`stringRep`) returns `lean_box(text.utf8ByteSize)`, the word
`taggedWord text.utf8ByteSize`, in a memory that preserves the blocks of the calling memory.
The `m_size` word is `text.utf8ByteSize + 1` and below `2 ^ 64` (`stringRep`), so the
subtraction does not wrap. The theorem holds for every string object: `taggedWord n` is the word
`2 * n + 1` modulo `2 ^ 64`, as `lean_box` computes it in `size_t`; it is the scalar object of
`n` only below `2 ^ 63` (`callReturnsFrom_byteSize_small`). -/
theorem callReturnsFrom_byteSize (ids : Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers)
    (sizeTarget : CallTarget program (byteSizeFunction objectPointer ids) ids.size
      (sizeFunction objectPointer ids))
    (toStringTarget : CallTarget program (sizeFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids))
    (boxTarget : CallTarget program (byteSizeFunction objectPointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full))
    {memory : Memory.State} {block : Block} (valid : memory.validBlock block) {text : String}
    (holds : stringRep.holds memory text (.pointer block Offset.zero)) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (byteSizeFunction objectPointer ids)
        [.pointer block Offset.zero] memory finalMemory
        (.long (Concrete.Runtime.taggedWord text.utf8ByteSize)) := by
  have fits : text.utf8ByteSize + 1 < UInt64.size := by
    obtain ⟨_, _, fits, -⟩ := holds
    unfold Concrete.Runtime.stringDataOffset at fits
    omega
  have read : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.string, objectPointer)] [.pointer block Offset.zero] ids.string objectPointer =
        some (.pointer block Offset.zero) :=
    declaredParameterValue?_cons_self [] [] objectPointer_declarationTypeBEq
  have derivation : ∀ locals : LocalEnvironment (clightModel program runtime),
      CallsReturnFrom program runtime (byteSizeFunction objectPointer ids) locals
        (byteSizeFunction objectPointer ids).body []
        (fun later var _ => var = declaredParameterValue? [(ids.string, objectPointer)]
          [.pointer block Offset.zero] ∧ memory.PreservesExistingBlocks later)
        (.long (Concrete.Runtime.taggedWord text.utf8ByteSize)) := by
    intro locals
    refine .sequence (.sequence (.sequence (.next (.call sizeTarget
      (S' := fun _ _ temps => temps ids.firstTemporary =
        some (.long (UInt64.ofNat (text.utf8ByteSize + 1))))
      (fun later var temps ⟨reader, preservation⟩ => ?_) (.next (.call boxTarget
        (S' := fun _ _ temps => temps ids.secondTemporary =
          some (.long (Concrete.Runtime.taggedWord text.utf8ByteSize)))
        (fun later var temps temporary => ?_)
        (.next (.tail fun later var temps temporary => ?_))))))))
    · subst reader
      obtain ⟨callMemory, callPreservation, call⟩ :=
        callReturnsFrom_size ids toStringTarget sizeOffset (preservation.validBlock valid)
          (stringRep_holds_preserved preservation valid holds)
      refine ⟨[.pointer block Offset.zero], _, callMemory, ?_, callPreservation, call, ?_⟩
      · show evalArgs? _ _ _ _ [.variable ids.string objectPointer] [objectPointer] = _
        simp only [evalArgs?, evalExpr?, read]
        rfl
      · simp [TempEnvironment.set]
    · obtain ⟨boxMemory, boxPreservation, boxCall⟩ :=
        (Bool.computes_box (program := program) (runtime := runtime) boxIds
          (UInt64.ofNat text.utf8ByteSize)).callReturnsFrom later
      refine ⟨[.long (UInt64.ofNat text.utf8ByteSize)], _, boxMemory, ?_, boxPreservation,
        boxCall, ?_⟩
      · show evalArgs? _ _ _ _ [boxArgument ids] [uint64Type] = _
        have sub : (clightModel program runtime).binary .sub
            (.long (UInt64.ofNat (text.utf8ByteSize + 1))) uint64Type
            ((clightModel program runtime).intValue (UInt32.ofNat 1)) signedIntType later =
              some (.long (UInt64.ofNat (text.utf8ByteSize + 1) - 1)) := rfl
        have word : UInt64.ofNat (text.utf8ByteSize + 1) - 1 = UInt64.ofNat text.utf8ByteSize := by
          rw [UInt64.ofNat_add]
          simp
        simp only [evalArgs?, evalExpr?, boxArgument, temporary, Clight.Expr.typeOf, sub]
        rw [word]
        rfl
      · simp only [TempEnvironment.set, ↓reduceIte]
        rw [UInt64.toNat_ofNat_of_lt' (by omega)]
    · simp only [execStmt?, evalExpr?, temporary]
      rfl
  obtain ⟨finalMemory, outside, run⟩ := callReturnsFrom_of_callsReturnOwned_at
    (function := byteSizeFunction objectPointer ids) (arguments := [.pointer block Offset.zero])
    (var := declaredParameterValue? [(ids.string, objectPointer)] [.pointer block Offset.zero])
    (fun _ => False) (by simp [byteSizeFunction])
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ (fun h => .inl (member_of_declaredParameterValue? h)) memory
    (fun _ outside => outside.elim) fun {locals _ _} entry =>
      ⟨_, ⟨rfl, Memory.functionEntry_preservesExistingBlocks program runtime entry⟩,
        (derivation locals).callsReturnOwned _⟩
  exact ⟨finalMemory, .mk outside.frontierMonotone fun block valid =>
    outside.agrees block valid not_false, run⟩

/-- **`lean_string_utf8_byte_size` returns the scalar object of the size, below `2 ^ 63`.** Under
the premises of `callReturnsFrom_byteSize`, on a string object `text` whose UTF-8 size is below
`2 ^ 63` (`Source.Model.bound`), the returned word `taggedWord text.utf8ByteSize` is the
scalar object of the natural number `text.utf8ByteSize`: every ghost reads it as that number in
every memory (`MpzGhost.natOf`). A string object only gives a size below `2 ^ 64 - 33`
(`stringRep`), so the bound is a premise. -/
theorem callReturnsFrom_byteSize_small (ids : Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers)
    (sizeTarget : CallTarget program (byteSizeFunction objectPointer ids) ids.size
      (sizeFunction objectPointer ids))
    (toStringTarget : CallTarget program (sizeFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids))
    (boxTarget : CallTarget program (byteSizeFunction objectPointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full))
    {memory : Memory.State} {block : Block} (valid : memory.validBlock block) {text : String}
    (holds : stringRep.holds memory text (.pointer block Offset.zero))
    (small : text.utf8ByteSize < Source.Model.bound) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (byteSizeFunction objectPointer ids)
        [.pointer block Offset.zero] memory finalMemory
        (.long (Concrete.Runtime.taggedWord text.utf8ByteSize)) ∧
      ∀ (ghost : MpzGhost) (later : Memory.State),
        ghost.natOf later (.long (Concrete.Runtime.taggedWord text.utf8ByteSize)) =
          some text.utf8ByteSize := by
  obtain ⟨finalMemory, preservation, run⟩ :=
    callReturnsFrom_byteSize ids boxIds sizeTarget toStringTarget boxTarget sizeOffset valid holds
  exact ⟨finalMemory, preservation, run, fun ghost later =>
    MpzGhost.natOf_taggedWord ghost later small⟩

end CertiLean.Tactic.Header.StringSize
