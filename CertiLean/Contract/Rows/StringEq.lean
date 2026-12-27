/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.String
public import CertiLean.Contract.Rows.StringSize
public import CertiLean.Contract.String.Eq
public import CertiLean.Runtime.Header.Inline.StringEqDefinitions

/-!
# The execution of `lean_string_eq` and `lean_string_dec_eq` on every two string objects

`StringEqClight.eqFunction` and `StringEqClight.decEqFunction` are the Clight bodies of
`lean_string_eq` and `lean_string_dec_eq`, transcribed from `lean.h`. This module runs them on two
string objects in the memory form `stringRep` and proves the returned C `bool`, at every runtime
that includes the contract `Contract.StringEqCold` of the external `lean_string_eq_cold`
(`ContractLayer.IncludesOf`).

* `binary_sameObject`: the pointer comparison `s1 == s2` on two pointers to offset 0 of blocks
  where both pointers are valid (`Memory.State.validPointer`, CompCert's `Mem.valid_pointer`) is
  the equality of the blocks: CompCert compares the offsets in one block and answers `false` on
  two valid pointers into different blocks; on an invalid pointer it has no value.
* `callReturnsFrom_eq`: `lean_string_eq(s1, s2)` returns 1 when the two strings are equal and 0
  otherwise, and preserves every existing block. The same block answers 1 at once (one block holds
  one string, `stringObjectRep.functional`); otherwise the two `m_size` words are compared,
  different sizes answer 0, and equal sizes call `lean_string_eq_cold`, whose contract returns the
  equality of the bytes.
* `callReturnsFrom_decEq`: `lean_string_dec_eq(s1, s2)` returns the same `uint8_t`.

Both theorems hold in every reading of string objects (`ObjectReading`), so also for a string of a
compacted region.

## Scope

The theorems hold for every checked program whose global environment resolves `lean_string_size`,
`lean_to_string` and `lean_string_eq` to these bodies and `lean_string_eq_cold` to its external
declaration, whose `lean_string_object` puts `m_size` at byte 8, and for every two strings whose
objects sit at offset 0 of valid blocks with a valid pointer at offset 0. A string object
(`stringRep`) reads its words from offset 4 on, so the validity at offset 0 is a premise: in
every object of the runtime it is the reference count word.

## Use

`Tactic.Header.Inline.String.decEq_refines` proves the claim of `String.decEq` from
`callReturnsFrom_decEq`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.StringEq

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime (MpzGhost)
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.StringEqClight
open CertiLean.Source.Claim (stringObjectRep)

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The LP64 `lean_object *`. -/
local notation "objectPointer" =>
  InitializationHeaderClight.objectPointerType LP64ClightContext.context

/-- **The pointer comparison `s1 == s2`.** On two pointers to offset 0 of blocks where both
pointers are valid, the Clight `==` of `clightModel` at `lean_object *` is the C `int` of the
equality of the blocks. -/
theorem binary_sameObject {memory : Memory.State} {block block' : Block}
    (pointer : memory.validPointer block 0 = true)
    (pointer' : memory.validPointer block' 0 = true) :
    (clightModel program runtime).binary .equal (.pointer block Offset.zero) objectPointer
      (.pointer block' Offset.zero) objectPointer memory =
        some (Scalar.valueOfBool (decide (block = block'))) := by
  have classify : classifyCompare objectPointer objectPointer = .pointerPointer := rfl
  have zero : (Offset.zero.toNat : Int) = 0 := rfl
  have equal : Scalar.comparisonOfOperation .equal = some .equal := rfl
  have word : Scalar.compareWord .unsigned .equal Offset.zero Offset.zero = true := rfl
  dsimp only [clightModel]
  by_cases same : block = block'
  · subst same
    simp [Scalar.binary, Scalar.compare, Scalar.pointerCompare, Scalar.Context.weakValidPointer,
      Memory.scalarContext, pointer, classify, zero, equal, word]
  · simp [Scalar.binary, Scalar.compare, Scalar.pointerCompare, Memory.scalarContext, pointer,
      pointer', same, classify, zero, equal, Scalar.compareDifferentBlocks]

/-- The `==` of two `size_t` words in `clightModel` is the C `int` of their equality. -/
private theorem binary_sameSize {memory : Memory.State} (word word' : UInt64) :
    (clightModel program runtime).binary .equal (.long word) uint64Type (.long word') uint64Type
      memory = some (Scalar.valueOfBool (FixedWord.equal word word')) := rfl

/-- Two size words `n + 1` and `n' + 1` below `2 ^ 64` are equal exactly when `n = n'`. -/
private theorem equal_sizeWord {n n' : Nat} (fits : n + 1 < UInt64.size)
    (fits' : n' + 1 < UInt64.size) :
    FixedWord.equal (UInt64.ofNat (n + 1)) (UInt64.ofNat (n' + 1)) = decide (n = n') := by
  simp only [FixedWord.equal, FixedWord.toBits, FixedWidth.equal]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, UInt64.toBitVec_inj, decide_eq_true_eq]
  constructor
  · intro same
    have := congrArg UInt64.toNat same
    rw [UInt64.toNat_ofNat_of_lt' fits, UInt64.toNat_ofNat_of_lt' fits'] at this
    omega
  · rintro rfl
    rfl

/-- The truth value of `Scalar.valueOfBool b` at the C `int` type is `b`. -/
private theorem boolValue_valueOfBool {memory : Memory.State} (b : Bool) :
    (clightModel program runtime).boolValue (Scalar.valueOfBool b) signedIntType memory =
      some b := by
  cases b <;> rfl

/-- The C `bool` `if p then 1 else 0` casts to itself at `_Bool`, from `_Bool` and from `int`,
and to `uint8_t`. -/
private theorem cast_answer (p : Prop) [Decidable p] (memory : Memory.State) :
    (clightModel program runtime).cast (.int (if p then 1 else 0)) boolType boolType memory =
        some (.int (if p then 1 else 0)) ∧
      (clightModel program runtime).cast (.int (if p then 1 else 0)) signedIntType boolType
        memory = some (.int (if p then 1 else 0)) ∧
      (clightModel program runtime).cast (.int (if p then 1 else 0)) boolType uint8Type memory =
        some (.int (if p then 1 else 0)) := by
  by_cases h : p <;> simp only [h, ↓reduceIte] <;> exact ⟨rfl, rfl, rfl⟩

/-- A valid pointer stays valid in every later memory that preserves its block. -/
theorem validPointer_preserved {memory later : Memory.State}
    (preservation : memory.PreservesExistingBlocks later) {block : Block}
    (valid : memory.validBlock block) {offset : Int}
    (pointer : memory.validPointer block offset = true) :
    later.validPointer block offset = true := by
  unfold Memory.State.validPointer at pointer ⊢
  rw [← (preservation.agrees block valid).hasPermission]
  exact pointer

/-- The two parameters of `lean_string_eq` and `lean_string_dec_eq` read their arguments. -/
private theorem read_parameters (ids : Identifiers) (distinct : ids.first ≠ ids.second) {V : Type}
    (x y : V) :
    declaredParameterValue? [(ids.first, objectPointer), (ids.second, objectPointer)] [x, y]
        ids.first objectPointer = some x ∧
      declaredParameterValue? [(ids.first, objectPointer), (ids.second, objectPointer)] [x, y]
        ids.second objectPointer = some y := by
  have different : decide (ids.first = ids.second) = false := decide_eq_false distinct
  refine ⟨declaredParameterValue?_cons_self _ _ StringSize.objectPointer_declarationTypeBEq, ?_⟩
  simp only [declaredParameterValue?, List.zip_cons_cons, List.zip_nil_left, List.find?_cons,
    different, Bool.false_and, decide_true, Bool.true_and,
    StringSize.objectPointer_declarationTypeBEq, Option.map_some]

/-- The bytes of two strings are equal exactly when the strings are. -/
private theorem toUTF8_data_eq_iff (text text' : String) :
    text.toUTF8.data = text'.toUTF8.data ↔ text = text' := by
  rw [← String.toByteArray_inj]
  exact ⟨fun same => congrArg ByteArray.mk same, fun same => congrArg ByteArray.data same⟩

/-- A predicate on the states selected by a C decision `decide p`. -/
private theorem ite_states {α β γ : Type} {p : Prop} [Decidable p] {A B : α → β → γ → Prop}
    {x : α} {y : β} {z : γ} (yes : p → A x y z) (no : ¬p → B x y z) :
    (if decide p then A else B) x y z := by
  by_cases h : p
  · simp only [decide_eq_true h, ↓reduceIte]; exact yes h
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; exact no h

/-- **`lean_string_eq` on two string objects.** In every program whose `lean_string_size` at
`ids.size` is `StringSizeClight.sizeFunction` and whose `lean_to_string` at `ids.toString` is
`StringSizeClight.toStringFunction` (`CallTarget`s), whose `lean_string_eq_cold` at `ids.cold` is
the external of `Contract.stringEqColdEntry` (`ExternalTarget`), and whose composite environment
places `m_size` of `lean_string_object` at byte 8 (`sizeOffset`), at every runtime that includes
the contract of `lean_string_eq_cold`, the call of the Clight1 `lean_string_eq`
(`StringEqClight.eqFunction`, lean.h:1561-1563) on two string objects `text` and `text'` at
offset 0 of valid blocks with valid pointers at offset 0 returns the C `bool` of `text = text'`,
in a memory that preserves the blocks of the calling memory. The two parameters and the two size
temporaries are distinct identifiers, as in every C function. -/
theorem callReturnsFrom_eq [reading : ObjectReading] (ids : Identifiers) {ghost : MpzGhost}
    (distinct : ids.first ≠ ids.second) (sizesDistinct : ids.secondSize ≠ ids.firstSize)
    (sizeTarget : CallTarget program (eqFunction objectPointer ids) ids.size
      (StringSizeClight.sizeFunction objectPointer ids.toIdentifiers))
    (toStringTarget : CallTarget program
      (StringSizeClight.sizeFunction objectPointer ids.toIdentifiers) ids.toString
      (StringSizeClight.toStringFunction objectPointer ids.toIdentifiers))
    (coldTarget : ExternalTarget program (eqFunction objectPointer ids) ids.cold
      Concrete.Runtime.Contract.stringEqColdEntry.external [objectPointer, objectPointer]
      boolType Clight.defaultCallingConvention)
    (includes : Concrete.Runtime.ContractLayer.IncludesOf
      [Concrete.Runtime.Contract.stringEqColdEntry] runtime ghost)
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full))
    {memory : Memory.State} {block block' : Block}
    (valid : memory.validBlock block) (valid' : memory.validBlock block')
    (pointer : memory.validPointer block 0 = true)
    (pointer' : memory.validPointer block' 0 = true) {text text' : String}
    (holds : ObjectReading.strings.holds memory text (.pointer block Offset.zero))
    (holds' : ObjectReading.strings.holds memory text' (.pointer block' Offset.zero)) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (eqFunction objectPointer ids)
        [.pointer block Offset.zero, .pointer block' Offset.zero] memory finalMemory
        (.int (if text = text' then 1 else 0)) := by
  have fits : text.utf8ByteSize + 1 < UInt64.size := by
    obtain ⟨_, _, fits, -⟩ := ObjectReading.object holds
    unfold Concrete.Runtime.stringDataOffset at fits
    omega
  have fits' : text'.utf8ByteSize + 1 < UInt64.size := by
    obtain ⟨_, _, fits, -⟩ := ObjectReading.object holds'
    unfold Concrete.Runtime.stringDataOffset at fits
    omega
  obtain ⟨readFirst, readSecond⟩ := read_parameters ids distinct
    (V := (clightModel program runtime).Value) (.pointer block Offset.zero)
    (.pointer block' Offset.zero)
  have answerCast := cast_answer (program := program) (runtime := runtime) (text = text')
  have derivation : ∀ locals : LocalEnvironment (clightModel program runtime),
      CallsReturnFrom program runtime (eqFunction objectPointer ids) locals
        (eqFunction objectPointer ids).body []
        (fun later var _ => var = declaredParameterValue?
          [(ids.first, objectPointer), (ids.second, objectPointer)]
          [.pointer block Offset.zero, .pointer block' Offset.zero] ∧
            memory.PreservesExistingBlocks later)
        (.int (if text = text' then 1 else 0)) := by
    intro locals
    have returned : CallsReturnFrom program runtime (eqFunction objectPointer ids) locals .skip
        [.return (some (.tempVariable ids.orTemporary signedIntType))]
        (fun _ _ temps => temps ids.orTemporary = some (.int (if text = text' then 1 else 0)))
        (.int (if text = text' then 1 else 0)) :=
      .next (.tail fun later _ _ answer => by
        simp only [execStmt?, evalExpr?, answer]
        exact congrArg (Option.map _) ((answerCast later).2.1))
    refine .sequence (.sequence (.next (.ifThenElse
      (thenStates := fun later var _ => block = block' ∧ var = declaredParameterValue?
          [(ids.first, objectPointer), (ids.second, objectPointer)]
          [.pointer block Offset.zero, .pointer block' Offset.zero] ∧
            memory.PreservesExistingBlocks later)
      (elseStates := fun later var _ => block ≠ block' ∧ var = declaredParameterValue?
          [(ids.first, objectPointer), (ids.second, objectPointer)]
          [.pointer block Offset.zero, .pointer block' Offset.zero] ∧
            memory.PreservesExistingBlocks later)
      (fun later var temps ⟨reader, preservation⟩ => ?_)
      (.setTemp (fun later var temps ⟨same, _⟩ => ?_) returned) ?_)))
    · subst reader
      refine ⟨_, decide (block = block'), ?_, boolValue_valueOfBool _, ite_states
        (fun same => ⟨same, rfl, preservation⟩) (fun same => ⟨same, rfl, preservation⟩)⟩
      simp only [sameObject, evalExpr?, readFirst, readSecond, Clight.Expr.typeOf]
      exact binary_sameObject (validPointer_preserved preservation valid pointer)
        (validPointer_preserved preservation valid' pointer')
    · subst same
      have equal : text = text' := stringObjectRep.functional memory text text' _
        (ObjectReading.object holds) (ObjectReading.object holds')
      refine ⟨_, rfl, ?_⟩
      simp [TempEnvironment.set, equal]
      rfl
    · refine .sequence (.sequence (.sequence (.next (.call sizeTarget
        (S' := fun later var temps =>
          var = declaredParameterValue? [(ids.first, objectPointer), (ids.second, objectPointer)]
              [.pointer block Offset.zero, .pointer block' Offset.zero] ∧
            memory.PreservesExistingBlocks later ∧
            temps ids.firstSize = some (.long (UInt64.ofNat (text.utf8ByteSize + 1))))
        (fun later var temps ⟨_, reader, preservation⟩ => ?_)
        (.next (.call sizeTarget
          (S' := fun later var temps =>
            var = declaredParameterValue? [(ids.first, objectPointer), (ids.second, objectPointer)]
                [.pointer block Offset.zero, .pointer block' Offset.zero] ∧
              memory.PreservesExistingBlocks later ∧
              temps ids.firstSize = some (.long (UInt64.ofNat (text.utf8ByteSize + 1))) ∧
              temps ids.secondSize = some (.long (UInt64.ofNat (text'.utf8ByteSize + 1))))
          (fun later var temps ⟨reader, preservation, firstSize⟩ => ?_)
          (.next (.ifThenElse
            (thenStates := fun later var _ =>
              var = declaredParameterValue?
                  [(ids.first, objectPointer), (ids.second, objectPointer)]
                  [.pointer block Offset.zero, .pointer block' Offset.zero] ∧
                memory.PreservesExistingBlocks later ∧ text.utf8ByteSize = text'.utf8ByteSize)
            (elseStates := fun _ _ _ => text.utf8ByteSize ≠ text'.utf8ByteSize)
            (fun later var temps ⟨reader, preservation, firstSize, secondSize⟩ => ?_)
            ?_ ?_))))))))
      · subst reader
        obtain ⟨callMemory, callPreservation, call⟩ :=
          StringSize.callReturnsFrom_size ids.toIdentifiers toStringTarget sizeOffset
            (preservation.validBlock valid)
            (StringSize.stringRep_holds_preserved preservation valid holds)
        refine ⟨[.pointer block Offset.zero], _, callMemory, ?_, callPreservation, call, rfl,
          preservation.trans callPreservation, ?_⟩
        · show evalArgs? _ _ _ _ [.variable ids.first objectPointer] [objectPointer] = _
          simp only [evalArgs?, evalExpr?, readFirst]
          rfl
        · simp [TempEnvironment.set]
      · subst reader
        obtain ⟨callMemory, callPreservation, call⟩ :=
          StringSize.callReturnsFrom_size ids.toIdentifiers toStringTarget sizeOffset
            (preservation.validBlock valid')
            (StringSize.stringRep_holds_preserved preservation valid' holds')
        refine ⟨[.pointer block' Offset.zero], _, callMemory, ?_, callPreservation, call, rfl,
          preservation.trans callPreservation, ?_, ?_⟩
        · show evalArgs? _ _ _ _ [.variable ids.second objectPointer] [objectPointer] = _
          simp only [evalArgs?, evalExpr?, readSecond]
          rfl
        · simp [TempEnvironment.set, sizesDistinct.symm, firstSize]
        · simp [TempEnvironment.set]
      · refine ⟨_, decide (text.utf8ByteSize = text'.utf8ByteSize), ?_, boolValue_valueOfBool _,
          ite_states (fun same => ⟨reader, preservation, same⟩) id⟩
        simp only [sameSize, evalExpr?, firstSize, secondSize, Clight.Expr.typeOf]
        have compare := binary_sameSize (program := program) (runtime := runtime)
          (memory := later) (UInt64.ofNat (text.utf8ByteSize + 1))
          (UInt64.ofNat (text'.utf8ByteSize + 1))
        rw [equal_sizeWord fits fits'] at compare
        exact compare
      · refine .sequence (.sequence (.sequence (.next (.external coldTarget
          (S' := fun _ _ temps =>
            temps ids.coldTemporary = some (.int (if text = text' then 1 else 0)))
          (fun later var temps ⟨reader, preservation, sizes⟩ => ?_)
          (.next (.setTemp
            (S' := fun _ _ temps =>
              temps ids.orTemporary = some (.int (if text = text' then 1 else 0)))
            (fun later _ temps cold => ⟨.int (if text = text' then 1 else 0), by
              simp only [evalExpr?, cold, Clight.Expr.typeOf]
              exact (answerCast later).1, by simp [TempEnvironment.set]⟩)
            (.next (.setTemp
              (fun later _ temps answer => ⟨.int (if text = text' then 1 else 0), by
                simp only [evalExpr?, answer, Clight.Expr.typeOf]
                exact (answerCast later).2.1, by simp [TempEnvironment.set]⟩)
              returned))))))))
        subst reader
        have holdsLater := StringSize.stringRep_holds_preserved preservation valid holds
        have holdsLater' := StringSize.stringRep_holds_preserved preservation valid' holds'
        refine ⟨[.pointer block Offset.zero, .pointer block' Offset.zero], ?_,
          runtime.emptyTrace, later, .int (if text = text' then 1 else 0),
          .refl later, includes.exact (List.mem_singleton_self _)
            ⟨_, _, text, text', rfl, ObjectReading.object holdsLater,
              ObjectReading.object holdsLater', sizes,
              by simp only [toUTF8_data_eq_iff], rfl⟩, ?_⟩
        · simp only [arguments, evalArgs?, evalExpr?, readFirst, readSecond]
          rfl
        · simp [setOptionalTemp, TempEnvironment.set]
      · refine .sequence (.next (.setTemp (fun _ _ temps different =>
          ⟨.int (if text = text' then 1 else 0), ?_, by simp [TempEnvironment.set]⟩) returned))
        have unequal : ¬text = text' := fun same => different (congrArg String.utf8ByteSize same)
        simp only [unequal, ↓reduceIte]
        rfl
  obtain ⟨finalMemory, outside, run⟩ := callReturnsFrom_of_callsReturnOwned_at
    (function := eqFunction objectPointer ids)
    (arguments := [.pointer block Offset.zero, .pointer block' Offset.zero])
    (var := declaredParameterValue? [(ids.first, objectPointer), (ids.second, objectPointer)]
      [.pointer block Offset.zero, .pointer block' Offset.zero])
    (fun _ => False) (by simp [eqFunction, distinct])
    (fun _ member => by
      simp only [eqFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ (fun h => .inl (member_of_declaredParameterValue? h))
    memory (fun _ outside => outside.elim) fun {locals _ _} entry =>
      ⟨_, ⟨rfl, Memory.functionEntry_preservesExistingBlocks program runtime entry⟩,
        (derivation locals).callsReturnOwned _⟩
  exact ⟨finalMemory, .mk outside.frontierMonotone fun block valid =>
    outside.agrees block valid not_false, run⟩

/-- **`lean_string_dec_eq` on two string objects.** Under the premises of `callReturnsFrom_eq`,
in every program whose `lean_string_eq` at `ids.eq` is `StringEqClight.eqFunction`
(`CallTarget`), the call of the Clight1 `lean_string_dec_eq` (`StringEqClight.decEqFunction`,
lean.h:1567) on two string objects `text` and `text'` returns the `uint8_t` of `text = text'`, in
a memory that preserves the blocks of the calling memory. -/
theorem callReturnsFrom_decEq [reading : ObjectReading] (ids : Identifiers) {ghost : MpzGhost}
    (distinct : ids.first ≠ ids.second) (sizesDistinct : ids.secondSize ≠ ids.firstSize)
    (eqTarget : CallTarget program (decEqFunction objectPointer ids) ids.eq
      (eqFunction objectPointer ids))
    (sizeTarget : CallTarget program (eqFunction objectPointer ids) ids.size
      (StringSizeClight.sizeFunction objectPointer ids.toIdentifiers))
    (toStringTarget : CallTarget program
      (StringSizeClight.sizeFunction objectPointer ids.toIdentifiers) ids.toString
      (StringSizeClight.toStringFunction objectPointer ids.toIdentifiers))
    (coldTarget : ExternalTarget program (eqFunction objectPointer ids) ids.cold
      Concrete.Runtime.Contract.stringEqColdEntry.external [objectPointer, objectPointer]
      boolType Clight.defaultCallingConvention)
    (includes : Concrete.Runtime.ContractLayer.IncludesOf
      [Concrete.Runtime.Contract.stringEqColdEntry] runtime ghost)
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full))
    {memory : Memory.State} {block block' : Block}
    (valid : memory.validBlock block) (valid' : memory.validBlock block')
    (pointer : memory.validPointer block 0 = true)
    (pointer' : memory.validPointer block' 0 = true) {text text' : String}
    (holds : ObjectReading.strings.holds memory text (.pointer block Offset.zero))
    (holds' : ObjectReading.strings.holds memory text' (.pointer block' Offset.zero)) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (decEqFunction objectPointer ids)
        [.pointer block Offset.zero, .pointer block' Offset.zero] memory finalMemory
        (.int (if text = text' then 1 else 0)) := by
  obtain ⟨readFirst, readSecond⟩ := read_parameters ids distinct
    (V := (clightModel program runtime).Value) (.pointer block Offset.zero)
    (.pointer block' Offset.zero)
  have answerCast := cast_answer (program := program) (runtime := runtime) (text = text')
  have derivation : ∀ locals : LocalEnvironment (clightModel program runtime),
      CallsReturnFrom program runtime (decEqFunction objectPointer ids) locals
        (decEqFunction objectPointer ids).body []
        (fun later var _ => var = declaredParameterValue?
          [(ids.first, objectPointer), (ids.second, objectPointer)]
          [.pointer block Offset.zero, .pointer block' Offset.zero] ∧
            memory.PreservesExistingBlocks later)
        (.int (if text = text' then 1 else 0)) := by
    intro locals
    refine .sequence (.sequence (.next (.call eqTarget
      (S' := fun _ _ temps =>
        temps ids.decTemporary = some (.int (if text = text' then 1 else 0)))
      (fun later var temps ⟨reader, preservation⟩ => ?_)
      (.next (.tail fun later _ _ answer => ?_)))))
    · subst reader
      obtain ⟨callMemory, callPreservation, call⟩ :=
        callReturnsFrom_eq ids distinct sizesDistinct sizeTarget toStringTarget coldTarget includes
          sizeOffset (preservation.validBlock valid) (preservation.validBlock valid')
          (validPointer_preserved preservation valid pointer)
          (validPointer_preserved preservation valid' pointer')
          (StringSize.stringRep_holds_preserved preservation valid holds)
          (StringSize.stringRep_holds_preserved preservation valid' holds')
      refine ⟨[.pointer block Offset.zero, .pointer block' Offset.zero], _, callMemory, ?_,
        callPreservation, call, ?_⟩
      · show evalArgs? _ _ _ _ (arguments objectPointer ids) [objectPointer, objectPointer] = _
        simp only [arguments, evalArgs?, evalExpr?, readFirst, readSecond]
        rfl
      · simp [TempEnvironment.set]
    · simp only [execStmt?, evalExpr?, answer]
      exact congrArg (Option.map _) ((answerCast later).2.2)
  obtain ⟨finalMemory, outside, run⟩ := callReturnsFrom_of_callsReturnOwned_at
    (function := decEqFunction objectPointer ids)
    (arguments := [.pointer block Offset.zero, .pointer block' Offset.zero])
    (var := declaredParameterValue? [(ids.first, objectPointer), (ids.second, objectPointer)]
      [.pointer block Offset.zero, .pointer block' Offset.zero])
    (fun _ => False) (by simp [decEqFunction, distinct])
    (fun _ member => by
      simp only [decEqFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ (fun h => .inl (member_of_declaredParameterValue? h))
    memory (fun _ outside => outside.elim) fun {locals _ _} entry =>
      ⟨_, ⟨rfl, Memory.functionEntry_preservesExistingBlocks program runtime entry⟩,
        (derivation locals).callsReturnOwned _⟩
  exact ⟨finalMemory, .mk outside.frontierMonotone fun block valid =>
    outside.agrees block valid not_false, run⟩


end CertiLean.Tactic.Header.StringEq
