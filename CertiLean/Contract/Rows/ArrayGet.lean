/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Get
public import CertiLean.Contract.Rows.StringSize
public import CertiLean.Runtime.Header.Inline.ArrayGetDefinitions

/-!
# The execution of `lean_array_get_core` and `lean_array_uget_borrowed` on every slot

`ArrayGetClight.getCoreFunction` and `ArrayGetClight.ugetBorrowedFunction` are the Clight bodies
of `lean_array_get_core` and `lean_array_uget_borrowed`, transcribed from `lean.h` together with
their callee `lean_to_array` (`StringSizeClight.toStringFunction` at the array identifiers). This
module runs them on an object pointer and a `size_t` index and proves the returned value: the
64-bit word at byte `arrayDataOffset + 8 * i` of the object, slot `i` of `m_data`.

* `slotOffset_toNat`: the pointer arithmetic `m_data + i` from offset 0 lands at byte
  `arrayDataOffset + 8 * i` when that is below `2 ^ 64`.
* `callReturnsFrom_getCore`: `lean_array_get_core(o, i)` returns the word of slot `i` and
  preserves every existing block, for every object block, every index and every slot word that is
  a pointer or a 64-bit integer.
* `callReturnsFrom_ugetBorrowed`: the same for `lean_array_uget_borrowed(a, i)`, which calls
  `lean_array_get_core(a, i)`.
* `callReturnsFrom_ugetBorrowed_of_contract`: every call that the contract
  `Contract.ArrayUgetBorrowed` admits, with a pointer or integer slot word, is a call of the
  Clight body that returns the contract's result: the body implements the contract row of
  `Array.ugetBorrowed`.

## Scope

The theorems hold for every checked program whose global environment resolves the calls to these
bodies (`CallTarget`) and whose `lean_array_object` layout puts `m_data` at byte 24, for every
array object at offset 0 of a valid block and every index word. The index is not compared with
the size: `lean_array_get_core` reads whatever slot it is given (its bound is an assertion that
release builds drop), so the only premise on the index is that the slot load succeeds.

`lean_array_fget_borrowed`, which unboxes its index first (`lean_unbox`) and then calls
`lean_array_get_core`, is run in `CertiLean.Contract.Rows.ArrayFget`.

## Not covered

The owned getters `lean_array_fget` and `lean_array_uget`, which add `lean_inc` of the result.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.ArrayGet

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.StringSizeClight (toStringFunction)
open CertiLean.EmitC.ArrayGetClight
open CertiLean.Source.Claim (arrayDataOffset)
open CertiLean.Tactic.Header.StringSize (computes_toString objectPointer_declarationTypeBEq)

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The LP64 `lean_object *`. -/
local notation "objectPointer" =>
  InitializationHeaderClight.objectPointerType LP64ClightContext.context

/-- A slot word that the return of `lean_object *` passes unchanged: a pointer or a 64-bit
integer (a boxed scalar). -/
def SlotWord (value : Value) : Prop :=
  (∃ block offset, value = .pointer block offset) ∨ ∃ word, value = .long word

/-- **The address of slot `i`.** From offset 0, the member offset 24 of `m_data` plus `i` scaled
by the 8 bytes of `lean_object *` is byte `arrayDataOffset + 8 * i`, when that is below
`2 ^ 64`. -/
theorem slotOffset_toNat {index : UInt64} (fits : arrayDataOffset + 8 * index.toNat < 2 ^ 64) :
    (FixedWord.add (Offset.zero + Offset.ofInt 24) (Scalar.scaledOffset 8 index)).toNat =
      arrayDataOffset + 8 * index.toNat := by
  have word : FixedWord.add (Offset.zero + Offset.ofInt 24) (Scalar.scaledOffset 8 index) =
      24 + 8 * index := rfl
  rw [word, UInt64.toNat_add, UInt64.toNat_mul]
  unfold arrayDataOffset at fits
  have eight : (8 : UInt64).toNat = 8 := rfl
  have twentyFour : (24 : UInt64).toNat = 24 := rfl
  rw [eight, twentyFour]
  unfold arrayDataOffset
  omega

/-- **`lean_array_get_core` on every slot.** In every program whose `lean_to_array` at
`ids.toString` is `StringSizeClight.toStringFunction` (`CallTarget`) and whose composite
environment places `m_data` of `lean_array_object` (`ids.stringObject`, `ids.dataMember`) at byte
24 (`dataOffset`), the call of the Clight1 `lean_array_get_core`
(`ArrayGetClight.getCoreFunction`, lean.h:1055) on a pointer to offset 0 of a valid block and an
index word `index` returns the 64-bit word `value` at byte `arrayDataOffset + 8 * index` of the
block, when that word is a pointer or an integer, in a memory that preserves the blocks of the
calling memory. -/
theorem callReturnsFrom_getCore (ids : Identifiers)
    (toArrayTarget : CallTarget program (getCoreFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids.toIdentifiers))
    (dataOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.dataMember = some (Offset.ofInt 24, .full))
    (distinct : ids.object ≠ ids.index)
    {memory : Memory.State} {block : Block} (valid : memory.validBlock block) {index : UInt64}
    (fits : arrayDataOffset + 8 * index.toNat < 2 ^ 64) {value : Value} (word : SlotWord value)
    (slot : memory.load .int64 block ((arrayDataOffset + 8 * index.toNat : Nat) : Int) =
      some value) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (getCoreFunction objectPointer ids)
        [.pointer block Offset.zero, .long index] memory finalMemory value := by
  have byValue : ∀ parameter ∈ (getCoreFunction objectPointer ids).parameters,
      ClightSemantics.ByValueType parameter.2 := fun _ member => by
    simp only [getCoreFunction, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .pointer _ _
    · exact .long _ _
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    functionEntry_nonempty program runtime (getCoreFunction objectPointer ids)
      [.pointer block Offset.zero, .long index] memory (by simp [getCoreFunction, distinct])
      byValue rfl
  have readObject : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.object, objectPointer), (ids.index, ScalarClight.uint64Type)]
      [.pointer block Offset.zero, .long index] ids.object objectPointer =
        some (.pointer block Offset.zero) :=
    declaredParameterValue?_cons_self _ _ objectPointer_declarationTypeBEq
  have readIndex : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.object, objectPointer), (ids.index, ScalarClight.uint64Type)]
      [.pointer block Offset.zero, .long index] ids.index ScalarClight.uint64Type =
        some (.long index) := by
    have sameIndex : Program.declarationTypeBEq ScalarClight.uint64Type
        ScalarClight.uint64Type = true := rfl
    have different : decide (ids.object = ids.index) = false := decide_eq_false distinct
    have key : ∀ {V : Type} (x y : V), declaredParameterValue?
        [(ids.object, objectPointer), (ids.index, ScalarClight.uint64Type)] [x, y]
          ids.index ScalarClight.uint64Type = some y := by
      intro V x y
      simp only [declaredParameterValue?, List.zip_cons_cons, List.zip_nil_left,
        List.find?_cons, different, Bool.false_and, decide_true, Bool.true_and,
        sameIndex, Option.map_some]
    exact key _ _
  have frame := FrameMemory.ofFunctionEntry
    (var := declaredParameterValue? [(ids.object, objectPointer),
      (ids.index, ScalarClight.uint64Type)] [.pointer block Offset.zero, .long index])
    entry byValue ⟨fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue?
  obtain ⟨callMemory, callPreservation, run⟩ :=
    (computes_toString (program := program) (runtime := runtime) ids.toIdentifiers block
      Offset.zero).callReturnsFrom bodyMemory
  have callFrame := frame.preserved callPreservation
  obtain ⟨finalMemory, free⟩ :=
    callFrame.allocated.freeLocalsExists ((functionEntryLocalBlocksInjective program runtime) entry)
  refine ⟨finalMemory,
    callFrame.preserves.freeList (Memory.functionEntry_blocksOfLocalsFresh program runtime entry)
      free, fun continuation => ?_⟩
  have slotLoad : callMemory.load .int64 block ((arrayDataOffset + 8 * index.toNat : Nat) : Int) =
      some value := by
    rw [← callFrame.preserves.load valid]
    exact slot
  have laws := (globalEnvironmentAtEveryMemory program runtime).atMemory bodyMemory
  have resolution := laws.functionDefinitionResolution toArrayTarget.namesNodup ids.toString
    (.internal (toStringFunction objectPointer ids.toIdentifiers)) toArrayTarget.member
  have hlocal : locals ids.toString = none :=
    ClightSemantics.FunctionEntry1.localAbsent entry toArrayTarget.absent
  have arguments := evalArgs?_sound (frame.evalVar temps)
    (args := [.variable ids.object objectPointer])
    (types := [objectPointer]) (vs := [.pointer block Offset.zero]) (by
      simp only [evalArgs?, evalExpr?, readObject]
      rfl)
  let after := temps.set ids.firstTemporary (.pointer block Offset.zero)
  have pointerEvaluation : EvalExpr (clightModel program runtime) locals after callMemory
      (.tempVariable ids.firstTemporary (StringSizeClight.stringPointerType ids.toIdentifiers))
      (.pointer block Offset.zero) :=
    .temp (by simp [after, TempEnvironment.set])
  have structEvaluation : EvalExpr (clightModel program runtime) locals after callMemory
      (.dereference
        (.tempVariable ids.firstTemporary (StringSizeClight.stringPointerType ids.toIdentifiers))
        (StringSizeClight.stringType ids.toIdentifiers))
      (.pointer block Offset.zero) :=
    .lvalue (.dereference pointerEvaluation) rfl
  have dataEvaluation : EvalExpr (clightModel program runtime) locals after callMemory
      (.field
        (.dereference
          (.tempVariable ids.firstTemporary (StringSizeClight.stringPointerType ids.toIdentifiers))
          (StringSizeClight.stringType ids.toIdentifiers))
        ids.dataMember (dataType objectPointer))
      (.pointer block (Offset.zero + Offset.ofInt 24)) :=
    .lvalue (.structField structEvaluation rfl dataOffset) rfl
  have indexEvaluation := callFrame.evalVar after ids.index ScalarClight.uint64Type (.long index)
    readIndex
  have slotPointer : EvalExpr (clightModel program runtime) locals after callMemory
      (.binary .add
        (.field
          (.dereference
            (.tempVariable ids.firstTemporary
              (StringSizeClight.stringPointerType ids.toIdentifiers))
            (StringSizeClight.stringType ids.toIdentifiers))
          ids.dataMember (dataType objectPointer))
        (.variable ids.index ScalarClight.uint64Type) (.pointer objectPointer Clight.noAttr))
      (.pointer block
        (FixedWord.add (Offset.zero + Offset.ofInt 24) (Scalar.scaledOffset 8 index))) :=
    .binary dataEvaluation indexEvaluation rfl
  have slotEvaluation : EvalExpr (clightModel program runtime) locals after callMemory
      (slotRead objectPointer ids) value := by
    refine .lvalue (.dereference slotPointer) ?_
    show Memory.dereferenceLocation objectPointer callMemory block
      (FixedWord.add (Offset.zero + Offset.ofInt 24) (Scalar.scaledOffset 8 index)) .full =
        some value
    simp only [Memory.dereferenceLocation, accessMode, InitializationHeaderClight.objectPointerType,
      Memory.State.loadPointer_eq, slotOffset_toNat fits]
    exact slotLoad
  have returnCast : (clightModel program runtime).cast value objectPointer objectPointer
      finalMemory = some value := by
    rcases word with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  obtain ⟨traces, steps⟩ := run (.call (some ids.firstTemporary)
    (getCoreFunction objectPointer ids) locals temps
    (.sequence (.return (some (slotRead objectPointer ids))) continuation))
  exact ⟨_, Steps.internal_function _ _ _ _ _ _ _ _ _ entry <|
    .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.call rfl
      (.lvalue (.global hlocal resolution.symbol)
        (laws.fundefDereference (.internal (toStringFunction objectPointer ids.toIdentifiers))
          resolution.block))
      arguments ((laws.findFunctionAtZero _).trans resolution.functionPointer) rfl) <|
    (steps.trans (.single .returnState)).trans <|
    .cons .skipSequence <|
    .single (.returnSome slotEvaluation returnCast free)⟩

/-- **`lean_array_uget_borrowed` on every slot.** In every program whose `lean_array_get_core` at
`ids.getCore` is `ArrayGetClight.getCoreFunction` and whose `lean_to_array` at `ids.toString` is
`StringSizeClight.toStringFunction` (`CallTarget`s), and whose composite environment places
`m_data` of `lean_array_object` at byte 24 (`dataOffset`), the call of the Clight1
`lean_array_uget_borrowed` (`ArrayGetClight.ugetBorrowedFunction`, lean.h:1104) on a pointer to
offset 0 of a valid block and an index word `index` returns the pointer or integer word `value`
at byte `arrayDataOffset + 8 * index` of the block, in a memory that preserves the blocks of the
calling memory. -/
theorem callReturnsFrom_ugetBorrowed (ids : Identifiers)
    (getCoreTarget : CallTarget program (ugetBorrowedFunction objectPointer ids) ids.getCore
      (getCoreFunction objectPointer ids))
    (toArrayTarget : CallTarget program (getCoreFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids.toIdentifiers))
    (dataOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.dataMember = some (Offset.ofInt 24, .full))
    (distinctCore : ids.object ≠ ids.index) (distinct : ids.string ≠ ids.index)
    {memory : Memory.State} {block : Block} (valid : memory.validBlock block) {index : UInt64}
    (fits : arrayDataOffset + 8 * index.toNat < 2 ^ 64) {value : Value} (word : SlotWord value)
    (slot : memory.load .int64 block ((arrayDataOffset + 8 * index.toNat : Nat) : Int) =
      some value) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (ugetBorrowedFunction objectPointer ids)
        [.pointer block Offset.zero, .long index] memory finalMemory value := by
  let var := declaredParameterValue? (V := (clightModel program runtime).Value)
    [(ids.string, objectPointer), (ids.index, ScalarClight.uint64Type)]
    [.pointer block Offset.zero, .long index]
  have readArray : var ids.string objectPointer = some (.pointer block Offset.zero) :=
    declaredParameterValue?_cons_self _ _ objectPointer_declarationTypeBEq
  have readIndex : var ids.index ScalarClight.uint64Type = some (.long index) := by
    have sameIndex : Program.declarationTypeBEq ScalarClight.uint64Type
        ScalarClight.uint64Type = true := rfl
    have different : decide (ids.string = ids.index) = false := decide_eq_false distinct
    have key : ∀ {V : Type} (x y : V), declaredParameterValue?
        [(ids.string, objectPointer), (ids.index, ScalarClight.uint64Type)] [x, y]
          ids.index ScalarClight.uint64Type = some y := by
      intro V x y
      simp only [declaredParameterValue?, List.zip_cons_cons, List.zip_nil_left,
        List.find?_cons, different, Bool.false_and, decide_true, Bool.true_and,
        sameIndex, Option.map_some]
    exact key _ _
  have derivation : ∀ locals : LocalEnvironment (clightModel program runtime),
      CallsReturnFrom program runtime (ugetBorrowedFunction objectPointer ids) locals
        (ugetBorrowedFunction objectPointer ids).body []
        (fun later var' _ => var' = var ∧ memory.PreservesExistingBlocks later) value := by
    intro locals
    refine .sequence (.sequence (.next (.call getCoreTarget
      (S' := fun _ _ temps => temps ids.firstTemporary = some value)
      (fun later var' temps ⟨reader, preservation⟩ => ?_)
      (.next (.tail fun later var' temps temporary => ?_)))))
    · subst reader
      obtain ⟨callMemory, callPreservation, call⟩ :=
        callReturnsFrom_getCore ids toArrayTarget dataOffset distinctCore
          (preservation.validBlock valid) fits word
          (by rw [← preservation.load valid]; exact slot)
      refine ⟨[.pointer block Offset.zero, .long index], _, callMemory, ?_, callPreservation,
        call, ?_⟩
      · show evalArgs? _ _ _ _ [.variable ids.string objectPointer,
          .variable ids.index ScalarClight.uint64Type] [objectPointer, ScalarClight.uint64Type] = _
        simp only [evalArgs?, evalExpr?, readArray, readIndex]
        rfl
      · first
          | exact ite_eq_left_of_eq_true _ _ (eq_self _)
          | (simp only [TempEnvironment.set, ↓reduceIte]; rfl)
          | simp [TempEnvironment.set]
    · simp only [execStmt?, evalExpr?, temporary]
      rcases word with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  obtain ⟨finalMemory, outside, run⟩ := callReturnsFrom_of_callsReturnOwned_at
    (function := ugetBorrowedFunction objectPointer ids)
    (arguments := [.pointer block Offset.zero, .long index]) (var := var)
    (fun _ => False) (by simp [ugetBorrowedFunction, distinct])
    (fun _ member => by
      simp only [ugetBorrowedFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact .pointer _ _
      · exact .long _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ (fun h => .inl (member_of_declaredParameterValue? h))
    memory (fun _ outside => outside.elim) fun {locals _ _} entry =>
      ⟨_, ⟨rfl, Memory.functionEntry_preservesExistingBlocks program runtime entry⟩,
        (derivation locals).callsReturnOwned _⟩
  exact ⟨finalMemory, .mk outside.frontierMonotone fun block valid =>
    outside.agrees block valid not_false, run⟩

/-- **The Clight `lean_array_uget_borrowed` implements its contract.** Under the program premises
of `callReturnsFrom_ugetBorrowed`, every call that `Contract.ArrayUgetBorrowed` admits (an array
object at a valid block, an index word below its size, the result the slot word) whose slot word
is a pointer or an integer is a call of the Clight body that returns that result, in a memory
that preserves the blocks of the calling memory. -/
theorem callReturnsFrom_ugetBorrowed_of_contract (ids : Identifiers)
    (getCoreTarget : CallTarget program (ugetBorrowedFunction objectPointer ids) ids.getCore
      (getCoreFunction objectPointer ids))
    (toArrayTarget : CallTarget program (getCoreFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids.toIdentifiers))
    (dataOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.dataMember = some (Offset.ofInt 24, .full))
    (distinctCore : ids.object ≠ ids.index) (distinct : ids.string ≠ ids.index)
    {arguments : List Value} {memory finalMemory : Memory.State} {result : Value}
    (admitted : Runtime.Contract.ArrayUgetBorrowed arguments memory result finalMemory)
    (valid : ∀ block, arguments.head? = some (.pointer block Offset.zero) →
      memory.validBlock block)
    (word : SlotWord result) :
    ∃ callMemory, memory.PreservesExistingBlocks callMemory ∧
      CallReturnsFrom program runtime (ugetBorrowedFunction objectPointer ids) arguments memory
        callMemory result := by
  obtain ⟨block, size, capacity, index, rfl, ⟨-, -, -, le, fits⟩, below, -, slot⟩ := admitted
  exact callReturnsFrom_ugetBorrowed ids getCoreTarget toArrayTarget dataOffset distinctCore
    distinct (valid block rfl)
    (calc arrayDataOffset + 8 * index.toNat ≤ arrayDataOffset + 8 * capacity := by omega
      _ < UInt64.size := fits
      _ = 2 ^ 64 := rfl) word slot

end CertiLean.Tactic.Header.ArrayGet
