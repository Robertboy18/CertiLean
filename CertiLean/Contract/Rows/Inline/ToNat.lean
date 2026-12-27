/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Inline.Calls

public import CertiLean.Contract.Big.Word
public import CertiLean.Contract.Rows.Inline.Callees
public import CertiLean.Contract.Rows.Inline.Step

/-!
# The conversions of unsigned words to natural numbers

The claims of `lean_uint8_to_nat`, `lean_uint16_to_nat`, `lean_uint32_to_nat`, `lean_uint64_to_nat`
and `lean_usize_to_nat` for every word. The three narrow functions call `lean_usize_to_nat`. The two
wide ones box a word below `2 ^ 63` and call `lean_big_uint64_to_nat` or `lean_big_usize_to_nat`
on the others, whose contracts are premises.

Each body serves two externs, `UIntN.toNat` and the projection `UIntN.toBitVec`, whose value is the
same number at run time.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ToNat

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header.NatArithRun (lp64InitializationIds lp64LiteralIds)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- `lean_usize_to_nat`. -/
abbrev usizeFunction : Clight.Function :=
  Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context lp64InitializationIds
    lp64LiteralIds

/-- `lean_big_usize_to_nat`. -/
def bigUSize : Clight.Ident × Clight.GlobDef :=
  (lp64LiteralIds.bigUSizeToNat, .function (RuntimeHeaderClight.externalFundef
    LP64ClightContext.context (Contract.NatArith.family.entry .usizeToNat).spec))

/-- `lean_big_uint64_to_nat`. -/
def bigUInt64 : Clight.Ident × Clight.GlobDef :=
  (cName "lean_big_uint64_to_nat", .function (RuntimeHeaderClight.externalFundef
    LP64ClightContext.context (Contract.BigWord.bigUInt64.entry ()).spec))

/-- The C code. -/
def code : Source.ScalarKind → Code
  | .uint8 => narrow .i8 "lean_uint8_to_nat"
  | .uint16 => narrow .i16 "lean_uint16_to_nat"
  | .uint32 => narrow .i32 "lean_uint32_to_nat"
  | .uint64 => {
      symbol := "lean_uint64_to_nat"
      function := UIntHeaderClight.uint64ToNatFunction cName
      callees := [box, bigUInt64]
      contracts := Contract.BigWord.bigUInt64.entries }
  | .usize => {
      symbol := "lean_usize_to_nat"
      function := usizeFunction
      callees := [box, bigUSize]
      contracts := Contract.NatArith.family.entries }
where
  /-- The code of a narrow conversion. It does not define `lean_big_usize_to_nat`, the slow path of
  `lean_usize_to_nat`, which no small word reaches. -/
  narrow (size : Clight.IntSize) (symbol : String) : Code := {
    symbol
    function := UIntHeaderClight.toNatFunction size cName
    callees := [(lp64LiteralIds.usizeToNat, .function (.internal usizeFunction)), box] }

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {memory : Memory.State}

/-- The tagged word of a small number is the result. -/
theorem returnsNat_tagged {n : Nat} (small : n < Source.Model.bound) (final : Memory.State) :
    ReturnsNat ghost memory n final (.long (taggedWord n)) :=
  ⟨MpzGhost.natOf_taggedWord _ _ small, fun large => absurd small (Nat.not_lt.mpr large)⟩

/-- `lean_usize_to_nat` on a small word. -/
theorem usize_small (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (member : box ∈ program.input.definitions) {w : UInt64}
    (small : w.toNat < Source.Model.bound) :
    Returned program runtime usizeFunction [.long w] memory (ReturnsNat ghost memory w.toNat) :=
  (NatAdd.computes_usizeToNat_small lp64InitializationIds (literalIds := lp64LiteralIds)
    (by decide +kernel) (by decide +kernel) ⟨nodup, member, by decide +kernel⟩ small).returned
      memory (returnsNat_tagged small)

/-- `lean_usize_to_nat` on every word. -/
theorem usize_returned (setting : Setting (code .usize) program runtime ids ghost memory)
    (w : UInt64) :
    Returned program runtime usizeFunction [.long w] memory (ReturnsNat ghost memory w.toNat) := by
  by_cases small : w.toNat < Source.Model.bound
  · exact usize_small setting.within.nodup (setting.within.callee (.head _)) small
  · exact (NatArithBig.usizeToNat_big_callReturn lp64InitializationIds
      (literalIds := lp64LiteralIds) (by decide +kernel) (by decide +kernel)
      ⟨setting.within.nodup, setting.within.callee (.tail _ (.head _)), by decide +kernel⟩
      setting.contracts setting.framed (Nat.not_lt.mp small) memory fun later preserved =>
        Contract.NatArith.family.admits_of_satisfiable (setting.ready later preserved)).returned

/-- The narrow conversions: the call of `lean_usize_to_nat` on the widened word, which is small. -/
theorem narrow_returned (framed : ghost.Framed) {size : Clight.IntSize}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (member : (lp64LiteralIds.usizeToNat, .function (.internal usizeFunction)) ∈
      program.input.definitions) (boxMember : box ∈ program.input.definitions)
    {u : UInt32} (small : u.toNat < Source.Model.bound)
    (narrow : ∀ m, (clightModel program runtime).cast (.int u) (.int size .unsigned Clight.noAttr)
      (.int size .unsigned Clight.noAttr) m = some (.int u)) :
    Returned program runtime (UIntHeaderClight.toNatFunction size cName) [.int u] memory
      (ReturnsNat ghost memory u.toNat) := by
  refine returned_of_bodyRuns (by simp [UIntHeaderClight.toNatFunction, UIntHeaderClight.toNat])
    (fun _ member => by cases List.mem_singleton.mp member; exact .int _ _ _) rfl
    ⟨narrow, trivial⟩ fun {_ temps bodyMemory} entered _ => ?_
  have widen : (Word32.toLong .unsigned u).toNat = u.toNat := by
    simp [Word32.toLong]
  obtain ⟨v, after, preserved, returns, run⟩ := usize_small (runtime := runtime) (ghost := ghost)
    (memory := bodyMemory) nodup boxMember (w := Word32.toLong .unsigned u)
    (by rw [widen]; exact small)
  rw [widen] at returns
  refine .sequence (.callBack (callee := usizeFunction)
    ⟨nodup, member, by cases size <;> decide +kernel⟩ ?_ (preserved.outside _) run
    (.next (.return (u := v)
      (value?_set ..)
      (NatArithBig.castedValue_of_natOf Program.GeneratedMainInlineHeader.identifiers returns.1 _)
      fun final leaves => returns.leaves framed entered leaves)))
  have read : declaredParameterValue? (V := Value) [(cName "a", .int size .unsigned Clight.noAttr)]
      [.int u] (cName "a") (.int size .unsigned Clight.noAttr) = some (.int u) :=
    declaredParameterValue?_cons_self _ _ (by cases size <;> rfl)
  show values? program runtime _ _ _ [.cast (.variable (cName "a") _) ScalarClight.uint64Type]
    [ScalarClight.uint64Type] = _
  simp only [values?, value?]
  erw [read]
  rfl

/-- The comparison `n <= LEAN_MAX_SMALL_NAT` on a word that is not small. -/
theorem compare_large {w : UInt64} (large : Source.Model.bound ≤ w.toNat) (m : Memory.State) :
    (clightModel program runtime).binary .lessEqual (.long w)
      (LiteralInlineClight.sizeType LP64ClightContext.context)
      (.long Clight1Literal.smallNatLimitWord)
      (LiteralInlineClight.sizeType LP64ClightContext.context) m = some (.int Word32.zero) := by
  have limit : Clight1Literal.smallNatLimitWord.toNat = 2 ^ 63 - 1 := by decide
  have false : FixedWord.unsignedLessEqual w Clight1Literal.smallNatLimitWord = false := by
    show decide (w.toNat ≤ Clight1Literal.smallNatLimitWord.toNat) = false
    have bound_eq : Source.Model.bound = 2 ^ 63 := rfl
    rw [limit]
    exact decide_eq_false (by omega)
  show some (Scalar.valueOfBool (FixedWord.unsignedLessEqual w Clight1Literal.smallNatLimitWord)) = _
  rw [false]
  rfl

/-- `lean_uint64_to_nat` on every word. -/
theorem uint64_returned (setting : Setting (code .uint64) program runtime ids ghost memory)
    (w : UInt64) :
    Returned program runtime (UIntHeaderClight.uint64ToNatFunction cName) [.long w] memory
      (ReturnsNat ghost memory w.toNat) := by
  have boxMember := setting.within.callee (.head _)
  have bigMember := setting.within.callee (.tail _ (.head _))
  refine returned_of_bodyRuns
    (by simp [UIntHeaderClight.uint64ToNatFunction, UIntHeaderClight.uint64ToNat])
    (fun _ member => by cases List.mem_singleton.mp member; exact .long _ _) rfl
    ⟨fun _ => rfl, trivial⟩ fun {_ temps bodyMemory} entered _ => ?_
  have read : declaredParameterValue? (V := Value)
      (UIntHeaderClight.uint64ToNatFunction cName).parameters
      [.long w] (cName "n") ScalarClight.uint64Type = some (.long w) :=
    declaredParameterValue?_cons_self _ _ rfl
  have limit := Clight1Literal.sizeMaximum_shiftRight program runtime bodyMemory
  have arguments : values? program runtime (declaredParameterValue?
      (UIntHeaderClight.uint64ToNatFunction cName).parameters [.long w]) temps bodyMemory
      [.variable (cName "n") ScalarClight.uint64Type] [ScalarClight.uint64Type] =
        some [.long w] := by
    simp only [values?, value?, read]
    rfl
  have condition (c : Value)
      (compare : (clightModel program runtime).binary .lessEqual (.long w)
        (LiteralInlineClight.sizeType LP64ClightContext.context)
        (.long Clight1Literal.smallNatLimitWord)
        (LiteralInlineClight.sizeType LP64ClightContext.context) bodyMemory = some c) :
      value? program runtime (declaredParameterValue?
        (UIntHeaderClight.uint64ToNatFunction cName).parameters [.long w]) temps bodyMemory
        (.binary .lessEqual (.variable (cName "n") ScalarClight.uint64Type)
          (.binary .shiftRight
            (.constLong (UInt64.ofNat 18446744073709551615) ScalarClight.uint64Type)
            ScalarClight.one ScalarClight.uint64Type) ScalarClight.signedIntType) = some c := by
    have shifted : value? program runtime (declaredParameterValue?
        (UIntHeaderClight.uint64ToNatFunction cName).parameters [.long w]) temps bodyMemory
        (.binary .shiftRight
            (.constLong (UInt64.ofNat 18446744073709551615) ScalarClight.uint64Type)
            ScalarClight.one ScalarClight.uint64Type) =
          some (.long Clight1Literal.smallNatLimitWord) := limit
    rw [value?, shifted]
    simp only [value?, read]
    exact compare
  by_cases small : w.toNat < Source.Model.bound
  · obtain ⟨v, after, preserved, rfl, run⟩ :=
      (Bool.computes_box (program := program) (runtime := runtime) lp64InitializationIds w).returned
        bodyMemory (R := fun _ v => v = .long (taggedWord w.toNat)) fun _ => rfl
    refine .ifThenElse (decision := true)
      (condition _ (Clight1Literal.smallNat_compare_of_lt program runtime bodyMemory small))
      rfl (.sequence (.callBack
        (callee := Clight1.InitializationHeader.boxFunction LP64ClightContext.context
          lp64InitializationIds) ⟨setting.within.nodup, boxMember, by decide +kernel⟩ arguments
        (preserved.outside _) run (.next (.return (u := .long (taggedWord w.toNat))
          (value?_set ..) rfl
          fun final _ => returnsNat_tagged small final))))
  · have large := Nat.not_lt.mp small
    obtain ⟨v, after, external, returns⟩ :=
      Contract.BigWord.bigUInt64.call_returns setting.contracts
        (Contract.BigWord.bigUInt64.admits_of_satisfiable (setting.ready bodyMemory entered))
        (s := ()) (arguments := [.long w]) ⟨w, rfl, large, rfl⟩ trivial
    have outcome : ReturnsNat ghost bodyMemory w.toNat after v :=
      returnsNat_of_returns returns
    refine .ifThenElse (decision := false) (condition _ (compare_large large bodyMemory)) rfl
      (.sequence (.external ⟨setting.within.nodup, bigMember, by decide +kernel⟩ arguments
        ((preserved_of_returns returns).outside _) external (.next (.return (u := v)
          (value?_set ..)
          (NatArithBig.castedValue_of_natOf Program.GeneratedMainInlineHeader.identifiers
            outcome.1 _)
          fun final leaves => outcome.leaves setting.framed entered leaves))))
where
  /-- The outcome of a contract that builds a number, as the result of a call. -/
  returnsNat_of_returns {before after : Memory.State} {n : Nat} {v : Value}
      (returns : Contract.NatArith.Returns ghost before .built n v after) :
      ReturnsNat ghost before n after v := by
    refine ⟨Contract.NatArith.natOf_of_returns returns, fun large => ?_⟩
    rcases returns with ⟨fits, -, -⟩ | ⟨-, rfl, allocation, -, -, count, writable⟩
    · exact absurd large (Nat.not_le.mpr fits)
    · exact ⟨_, rfl, Nat.le_refl _, allocation.freshBlockValid, count, writable⟩
  /-- It preserves the blocks. -/
  preserved_of_returns {before after : Memory.State} {n : Nat} {v : Value}
      (returns : Contract.NatArith.Returns ghost before .built n v after) :
      before.PreservesExistingBlocks after := by
    rcases returns with ⟨-, -, rfl⟩ | ⟨-, -, allocation, -⟩
    · exact .refl _
    · exact allocation.preservesExistingBlocks

/-- The call of the conversion of a kind on every word. -/
theorem returned (kind : Source.ScalarKind)
    (setting : Setting (code kind) program runtime ids ghost memory) (w : kind.Word) :
    Returned program runtime (code kind).function [Header.scalarValue kind w] memory
      (ReturnsNat ghost memory (kind.wordToNat w)) := by
  have bound_eq : Source.Model.bound = 2 ^ 63 := rfl
  cases kind
  · have fits := w.toNat_lt
    have number : w.toUInt32.toNat = w.toNat := by simp
    have := narrow_returned (runtime := runtime) (memory := memory) setting.framed
      setting.within.nodup (setting.within.callee (.head _))
      (setting.within.callee (.tail _ (.head _))) (size := .i8) (u := w.toUInt32)
      (by rw [number]; omega) fun _ => congrArg (fun u => some (Value.int u))
        (by rw [Tactic.Header.UInt32.cast_i8_unsigned]; simp)
    rwa [number] at this
  · have fits := w.toNat_lt
    have number : w.toUInt32.toNat = w.toNat := by simp
    have := narrow_returned (runtime := runtime) (memory := memory) setting.framed
      setting.within.nodup (setting.within.callee (.head _))
      (setting.within.callee (.tail _ (.head _))) (size := .i16) (u := w.toUInt32)
      (by rw [number]; omega) fun _ => congrArg (fun u => some (Value.int u))
        (by rw [Tactic.Header.UInt32.cast_i16_unsigned]; simp)
    rwa [number] at this
  · have fits := w.toNat_lt
    exact narrow_returned setting.framed setting.within.nodup (setting.within.callee (.head _))
      (setting.within.callee (.tail _ (.head _))) (size := .i32) (u := w) (by omega)
      (fun _ => rfl)
  · exact uint64_returned setting w
  · exact usize_returned setting w

/-- **The conversion of a word to a number implements every function `f` that returns the number of
its argument.** -/
theorem refines {α β : Type} [Word α] [Natural β] (f : α → β)
    (number : ∀ a, Natural.number (f a) = (Word.kind α).wordToNat (Word.word a)) :
    Refines (Step.unary f) MpzTied (code (Word.kind α)) :=
  refines_unary (by constructor <;> cases Word.kind α <;> decide +kernel)
    (by cases Word.kind α <;> rfl)
    (show _ = [wordType (Word.kind α)] by cases Word.kind α <;> rfl) fun setting a x passed => by
    subst passed
    show Returned _ _ _ _ _ (ReturnsNat _ _ (Natural.number (f a)))
    rw [number]
    exact returned _ setting _

inline_rows f in [UInt8.toNat, UInt8.toBitVec, UInt16.toNat, UInt16.toBitVec, UInt32.toNat,
  UInt32.toBitVec, UInt64.toNat, UInt64.toBitVec] := refines f fun _ => rfl

inline_rows f in [USize.toNat, USize.toBitVec] :=
  refines f fun a => by exact a.toNat_toUInt64.symm

end CertiLean.Tactic.Header.Inline.ToNat
