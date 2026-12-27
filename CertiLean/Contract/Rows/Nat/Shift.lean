/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.ArithBig
public import CertiLean.Runtime.Header.Inline.Nat.ShiftDefinitions
public import CertiLean.Simulation.Rows.SizeShift

/-!
# `lean_nat_shiftr`: the small path

The Clight1 `lean_nat_shiftr` (`NatArithClight.shiftRightFunction`, lean.h:1910-1919, behind the
extern `Nat.shiftRight`):

* `computes_natShiftRight_small`: run by the concrete model on the tagged words of every
  `a < 2 ^ 63` and `b < 2 ^ 63`, the function has an execution returning the tagged word of
  `a >>> b`: the C text unboxes both words into `s1` and `s2`, sets `r` to `s1 >> s2` when
  `s2 < sizeof(size_t)*8` (the `size_t` `64`) and to `0` otherwise, and boxes `r` with
  `lean_box`. On `b < 64` the word shift is the shift of the numbers; on `b ≥ 64` the number
  `a < 2 ^ 63` shifted right by `b` is `0`. It holds in every program whose `lean_is_scalar` is the
  adapted external, whose `lean_unbox` is the inline header's body or the contract header's
  external and whose `lean_box` is the Clight1 `lean_box` of LP64, at every runtime that includes
  the adapted `lean_is_scalar`. The slow path is not called.
* `natShiftRight_callReturn`: on every pair of values that the ghost reads as numbers `a` and `b`
  with `b < 2 ^ 32` or `a >>> b = 0` (`Contract.NatArith.Guard`), under the contracts of
  `Contract.Nat.Arith`, the call returns a value that the ghost reads as `a >>> b`: two
  tagged words take the small path (on every such pair), every other pair calls
  `lean_nat_big_shiftr`, whose contract holds on the guarded pairs only.

These cover all programs with these call targets, not one example.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

@[expose] public section

/- As in `Tactic.Header.SizeShift`: `simp` closes `a ≤ a` with the type's own `le_refl`. -/
attribute [-simp] Std.le_refl

namespace CertiLean.Tactic.Header.NatShift

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.NatArithClight (ShiftIdentifiers shiftRightFunction shiftRightAssign
  shiftRightSmallStatement)
open CertiLean.Tactic.Header.NatArithBig (CallReturnsNat big_callReturn)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- `sizeof(size_t) * 8` (`UIntHeaderClight.sizeBits`) evaluates to the `unsigned long` `64` in
the concrete model, at every reader, temporaries and memory. -/
theorem evalExpr_sizeBits
    (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (temps : TempEnvironment (clightModel program runtime))
    (memory : (clightModel program runtime).Memory) :
    evalExpr? (clightModel program runtime) var temps memory
      (UIntHeaderClight.sizeBits ScalarClight.uint64Type) = some (Value.long 64) := by
  simp only [UIntHeaderClight.sizeBits, evalExpr?, Clight.Expr.typeOf]
  rw [show (clightModel program runtime).sizeValue
        ((clightModel program runtime).sizeOf ScalarClight.uint64Type) = Value.long 8 from
      SizeShift.sizeOf_long program.composites .unsigned Clight.noAttr,
    show (clightModel program runtime).intValue 8 = Value.int 8 from rfl]
  first
    | exact UIntType.binary_mul_sizeBits memory
    | simp only [UIntType.binary_mul_sizeBits]

/-- **`lean_nat_shiftr` on two small `Nat`s.** In every program whose `lean_is_scalar` at
`ids.isScalar` is the adapted external (`ExternalTarget`), whose `lean_unbox` at `ids.unbox` is the
inline header's body or the contract header's external (`Unbox.UnboxCall`) and whose `lean_box` at
`ids.box` is the Clight1 `lean_box` of LP64 over `boxIds` (`CallTarget`), over the
`lean_object *` of `headerIds` and of LP64 (`boxPointer`), at every runtime that includes the
adapted `lean_is_scalar`, the Clight1 `lean_nat_shiftr` (`NatArithClight.shiftRightFunction`,
lean.h:1910-1919) has an execution returning, on the tagged words of every `a < 2 ^ 63` and
`b < 2 ^ 63`, the tagged word of `a >>> b`, when its parameters `a1` and `a2` and its locals `s1`,
`s2` and `r` differ. Its slow path `lean_nat_big_shiftr` is not called. The statement is
`Computes`: for every initial memory there exists a final memory preserving its existing blocks
such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem computes_natShiftRight_small {ids : ShiftIdentifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue, ids.shifted].Nodup)
    (isScalarTarget : ExternalTarget program (shiftRightFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime
      (shiftRightFunction (objectPointer headerIds) ids) ids.unbox (objectPointer headerIds))
    (boxTarget : CallTarget program (shiftRightFunction (objectPointer headerIds) ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Nat} (firstSmall : a < 2 ^ 63)
    (secondSmall : b < 2 ^ 63) :
    Computes program runtime (shiftRightFunction (objectPointer headerIds) ids)
      [.long (taggedWord a), .long (taggedWord b)] (.long (taggedWord (a >>> b))) := by
  have names := distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at names
  obtain ⟨⟨first_ne_second, -, -, -⟩, ⟨second_ne_firstValue, -, -⟩,
    ⟨firstValue_ne_secondValue, -⟩, -⟩ := names
  have firstUnboxed : taggedWord a >>> 1 = UInt64.ofNat a :=
    Contract.OfNat.taggedWord_shiftRight firstSmall
  have secondUnboxed : taggedWord b >>> 1 = UInt64.ofNat b :=
    Contract.OfNat.taggedWord_shiftRight secondSmall
  have firstRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord a), .long (taggedWord b)]
      ids.first (objectPointer headerIds) = some (.long (taggedWord a)) :=
    declaredParameterValue?_cons_self _ _
      (NatCompare.objectPointerType_declarationTypeBEq headerIds)
  have secondRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord a), .long (taggedWord b)]
      ids.second (objectPointer headerIds) = some (.long (taggedWord b)) := by
    have reads : ∀ {V : Type} (u v : V), declaredParameterValue?
        [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)] [u, v]
        ids.second (objectPointer headerIds) = some v := by
      intro V u v
      have different : decide (ids.first = ids.second) = false :=
        decide_eq_false first_ne_second
      simp only [declaredParameterValue?, List.zip_cons_cons, List.zip_nil_left,
        List.find?_cons, different, Bool.false_and, decide_true, Bool.true_and,
        NatCompare.objectPointerType_declarationTypeBEq, Option.map_some]
    exact reads _ _
  have byValue : scalarTypeBEq ScalarClight.uint64Type ScalarClight.uint64Type = true := rfl
  have boxType : NatToIntClight.bigType (objectPointer headerIds) =
      functionType (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds) := by
    rw [← boxPointer]
    rfl
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord a), .long (taggedWord b)])
    (by simpa [shiftRightFunction] using distinct)
    (fun _ member => by
      simp only [shiftRightFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  refine .sequence (.sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, firstRead]; rfl)
    (fun memory => ⟨_, memory, .refl memory,
      isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd _))⟩) (.next ?_)))))
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]) (fun _ => rfl) ?_
  refine .sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, secondRead]; rfl)
    (fun memory => ⟨_, memory, .refl memory,
      isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd _))⟩) (.next ?_))))
  refine .setTemp (u := .int (UInt32.ofNat 1))
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]; rfl) (.next ?_)
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) ?_
  rw [ite_eq_left rfl, shiftRightSmallStatement]
  refine .sequence (.sequence (.sequence (.next (unboxCall.callsReturn
    (fun memory => by simp only [evalArgs?, evalExpr?, firstRead]; rfl) (.next ?_)))))
  refine .assign (u := .long (UInt64.ofNat a)) (v := .long (UInt64.ofNat a))
    (by simp [shiftRightFunction]) byValue
    (fun _ => by simp [evalExpr?, TempEnvironment.set, firstUnboxed]) (fun _ => rfl) (.next ?_)
  refine .sequence (.sequence (.sequence (.next (unboxCall.callsReturn
    (fun memory => by
      simp only [evalArgs?, evalExpr?, setVariable, second_ne_firstValue, ↓reduceIte,
        secondRead]
      rfl) (.next ?_)))))
  refine .assign (u := .long (UInt64.ofNat b)) (v := .long (UInt64.ofNat b))
    (by simp [shiftRightFunction]) byValue
    (fun _ => by simp [evalExpr?, TempEnvironment.set, secondUnboxed]) (fun _ => rfl) (.next ?_)
  have firstValueRead : setVariable (V := (clightModel program runtime).Value) (setVariable
      (declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [Value.long (taggedWord a), Value.long (taggedWord b)]) ids.firstValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat a))) ids.secondValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat b)) ids.firstValue ScalarClight.uint64Type =
          some (Value.long (UInt64.ofNat a)) := by
    simp only [setVariable, firstValue_ne_secondValue, byValue, ↓reduceIte]
    rfl
  have secondValueRead : setVariable (V := (clightModel program runtime).Value) (setVariable
      (declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [Value.long (taggedWord a), Value.long (taggedWord b)]) ids.firstValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat a))) ids.secondValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat b)) ids.secondValue ScalarClight.uint64Type =
          some (Value.long (UInt64.ofNat b)) := by
    simp only [setVariable, byValue, ↓reduceIte]
    rfl
  have firstWord : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have secondWord : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have less : FixedWord.unsignedLess (UInt64.ofNat b) 64 = decide (b < 64) := by
    simp only [FixedWord.unsignedLess, FixedWord.toBits, FixedWidth.unsignedLess, BitVec.ult,
        UInt64.toNat_toBitVec,
      secondWord, UInt64.reduceToNat]
  have compare : ∀ memory, (clightModel program runtime).binary .less (.long (UInt64.ofNat b))
      ScalarClight.uint64Type (.long 64) ScalarClight.uint64Type memory =
        some (Scalar.valueOfBool (decide (b < 64))) := fun _ => by
    rw [← less]
    rfl
  refine .sequence (.sequence (.sequence (.next ?_)))
  refine .ifThenElse (u := Scalar.valueOfBool (decide (b < 64))) (decision := decide (b < 64))
    (fun memory => by
      simp only [evalExpr?, secondValueRead, evalExpr_sizeBits, Clight.Expr.typeOf]
      exact compare memory)
    (fun _ => by cases decide (b < 64) <;> rfl) ?_
  -- the value of `r`, and the shift of the numbers it boxes
  obtain ⟨word, wordValue, wordNat⟩ : ∃ word : UInt64,
      (∀ (temps' : TempEnvironment (clightModel program runtime)) memory,
        evalExpr? (clightModel program runtime)
        (setVariable (setVariable (declaredParameterValue?
          [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
          [Value.long (taggedWord a), Value.long (taggedWord b)]) ids.firstValue
          ScalarClight.uint64Type (Value.long (UInt64.ofNat a))) ids.secondValue
          ScalarClight.uint64Type (Value.long (UInt64.ofNat b))) temps' memory
        (if decide (b < 64) then
          .cast (.binary .shiftRight (.variable ids.firstValue ScalarClight.uint64Type)
            (.variable ids.secondValue ScalarClight.uint64Type) ScalarClight.uint64Type)
            ScalarClight.uint64Type
        else .cast ScalarClight.zero ScalarClight.uint64Type) = some (Value.long word)) ∧
      word.toNat = a >>> b := by
    rcases Nat.lt_or_ge b 64 with below | above
    · have amount : UInt64.ofNat b % 64 = UInt64.ofNat b :=
        UInt64.toNat_inj.1 (by
          simp only [UInt64.toNat_mod, secondWord, UInt64.reduceToNat]
          exact Nat.mod_eq_of_lt below)
      refine ⟨UInt64.ofNat a >>> UInt64.ofNat b, fun _ memory => ?_, ?_⟩
      · have shift := UIntType.binary_shiftRight_uint64Type (program := program)
          (runtime := runtime) (UInt64.ofNat a) (UInt64.ofNat b) memory
        rw [amount] at shift
        simp only [decide_eq_true below, ↓reduceIte, evalExpr?, firstValueRead, secondValueRead,
          Clight.Expr.typeOf, shift]
        exact (Checked.cast_steps _ memory).2.1
      · rw [UInt64.toNat_shiftRight, firstWord, secondWord, Nat.mod_eq_of_lt below]
    · refine ⟨0, fun _ memory => ?_, ?_⟩
      · simp only [decide_eq_false (Nat.not_lt.mpr above), Bool.false_eq_true, ↓reduceIte,
          evalExpr?, ScalarClight.zero, Clight.Expr.typeOf, Option.bind_some]
        simp [header_simp, ScalarClight.signedIntType, ScalarClight.uint64Type] <;> rfl
      · exact (Nat.shiftRight_eq_zero a b (Nat.lt_of_lt_of_le firstSmall
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  have shiftedRead : setVariable (V := (clightModel program runtime).Value) (setVariable
      (setVariable (declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [Value.long (taggedWord a), Value.long (taggedWord b)]) ids.firstValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat a))) ids.secondValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat b))) ids.shifted ScalarClight.uint64Type (Value.long word)
        ids.shifted ScalarClight.uint64Type = some (Value.long word) := by
    simp only [setVariable, byValue, ↓reduceIte]
    rfl
  have boxed := Bool.computes_box (program := program) (runtime := runtime) boxIds word
  rw [wordNat] at boxed
  have branch : (if decide (b < 64) then
      Clight.Statement.makeSeq [.setTemp ids.zeroTemporary
        (.cast (.binary .shiftRight (.variable ids.firstValue ScalarClight.uint64Type)
          (.variable ids.secondValue ScalarClight.uint64Type) ScalarClight.uint64Type)
          ScalarClight.uint64Type)]
      else Clight.Statement.makeSeq [.setTemp ids.zeroTemporary
        (.cast ScalarClight.zero ScalarClight.uint64Type)]) =
      Clight.Statement.makeSeq [.setTemp ids.zeroTemporary
        (if decide (b < 64) then
          .cast (.binary .shiftRight (.variable ids.firstValue ScalarClight.uint64Type)
            (.variable ids.secondValue ScalarClight.uint64Type) ScalarClight.uint64Type)
            ScalarClight.uint64Type
        else .cast ScalarClight.zero ScalarClight.uint64Type)] := by
    cases decide (b < 64) <;> rfl
  rw [branch]
  refine .sequence (.next (.setTemp (u := .long word) (wordValue _) (.next ?_)))
  refine .assign (u := .long word) (v := .long word) (by simp [shiftRightFunction]) byValue
    (fun _ => by simp [evalExpr?, TempEnvironment.set])
    (fun memory => (Checked.cast_steps word memory).2.1) (.next ?_)
  rw [boxType]
  refine .sequence (.sequence (.next (.call boxTarget (vs := [.long word])
    (v := .long (taggedWord (a >>> b)))
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.shifted ScalarClight.uint64Type]
        [ScalarClight.uint64Type] = _
      simp only [evalArgs?, evalExpr?, shiftedRead, Clight.Expr.typeOf, Option.bind]
      rfl)
    boxed (.next ?_))))
  refine .tail fun memory => ?_
  simp [execStmt?, evalExpr?, TempEnvironment.set]
  rfl

/-- **`lean_nat_shiftr` on every guarded pair of numbers, under the contracts.** In every program
that satisfies the premises of `computes_natShiftRight_small` and whose slow path at `ids.big` is
the external of the contract of `big .shiftRight` in `NatArith.family`, at every runtime that
includes the contracts of the family at a ghost with the frame law, on every `x` and `y` that the
ghost reads as `a` and `b` in every memory that preserves the blocks of `memory`, where it also
admits the contracts, with `b < 2 ^ 32` or `a >>> b = 0`, the call of the Clight1
`lean_nat_shiftr` returns a value that the ghost reads in the final memory as `a >>> b`. Two tagged
words take the small path, whose result is below `2 ^ 63`, on every pair; every other pair is a
`HeapPair` and calls the slow path, whose contract holds on the guarded pairs. -/
theorem natShiftRight_callReturn {ids : ShiftIdentifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue, ids.shifted].Nodup)
    (isScalarTarget : ExternalTarget program (shiftRightFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime
      (shiftRightFunction (objectPointer headerIds) ids) ids.unbox (objectPointer headerIds))
    (boxTarget : CallTarget program (shiftRightFunction (objectPointer headerIds) ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (bigTarget : ExternalTarget program (shiftRightFunction (objectPointer headerIds) ids)
      ids.big (Contract.NatArith.family.entry (.big .shiftRight)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Nat} (memory : Memory.State)
    (guard : b < 2 ^ 32 ∨ a >>> b = 0)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    CallReturnsNat program runtime ghost (shiftRightFunction (objectPointer headerIds) ids) [x, y]
      memory (a >>> b) := by
  obtain ⟨-, readX, readY⟩ := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  rcases NatArithBig.tagged_or_heapPair readX readY with ⟨fa, fb, rfl, rfl⟩ | heap
  · have small : a >>> b < Source.Model.bound := Nat.lt_of_le_of_lt (Nat.shiftRight_le a b) fa
    obtain ⟨finalMemory, preservation, run⟩ :=
      (computes_natShiftRight_small boxIds distinct isScalarTarget unboxCall boxTarget
        boxPointer isScalar fa fb).callReturn memory
    exact ⟨_, finalMemory, preservation, MpzGhost.natOf_taggedWord _ _ small,
      fun large => absurd small (Nat.not_lt.mpr large), run⟩
  · exact big_callReturn (op := .shiftRight) rfl rfl rfl
      (by simpa [shiftRightFunction] using distinct) isScalarTarget bigTarget isScalar contracts
      framed heap rfl guard memory reads

end CertiLean.Tactic.Header.NatShift
