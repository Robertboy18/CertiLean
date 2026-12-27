/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.ArithBig
public import CertiLean.Runtime.Header.Inline.Nat.DivDefinitions

/-!
# `lean_nat_div` and `lean_nat_mod`: the small path and the calls under the contracts

The Clight1 `lean_nat_div` and `lean_nat_mod` (`NatArithClight.Division.function`, lean.h:1767-1778
and :1721-1732, behind the externs `Nat.div` and `Nat.mod`), for both operations at once:

* `divRem?_ofNat`: the C quotient and remainder of two `size_t` words of numbers below `2 ^ 64` by a
  nonzero divisor are defined and are the words of `a / b` and `a % b`.
* `computes_natDivision_small`: run by the concrete model on the tagged words `taggedWord a` and
  `taggedWord b` of every `a < 2 ^ 63` and `b < 2 ^ 63` (the scalar objects of `a` and `b`), the
  function has an execution returning the scalar object of `a / b` or `a % b`
  (`Contract.NatArith.apply` at `Division.contract`), in both branches of `n2 == 0`: `lean_box(0)`
  or `lean_box(n1)` when `b = 0` (`Nat.div_zero`, `Nat.mod_zero`), and `lean_box(n1 / n2)` or
  `lean_box(n1 % n2)` otherwise. It holds at every runtime that includes the adapted
  `lean_is_scalar` (`IsScalarRuntimeLayer.Includes`) and in every program in which
  `lean_is_scalar` is that adapted external, `lean_unbox` is the inline header's body or the
  contract header's external (`Unbox.UnboxCall`) and `lean_box` is the Clight1 `lean_box` of LP64
  (`Clight1.InitializationHeader.boxFunction`), over the same `lean_object *` (`boxPointer`): the
  premises of `NatSub.computes_natSub_small`. The slow path is not called.
* `natDivision_big_callReturn`: on a heap argument (`NatArithBig.HeapPair`) on which the slow path
  builds its result (`Contract.NatArith.effect`), the instance of `NatArithBig.big_callReturn` at
  the function returns a value that the ghost of the contracts reads as `op.contract.apply a b`
  (`CallReturnsNat`).
* `natDivision_familyCallReturn`: every pair of values that the ghost reads as numbers takes one
  of the two paths, at a slow path under the contract of a member of any `Contract.Family` on
  `Nat` whose outcomes are `Contract.NatArith.Returns` (`NatArithBig.family_callReturn`), on the
  pairs of its domain on which it builds its result.
* `natDivision_callReturn`: its instance at `Contract.NatArith.family`, on every pair on which the
  slow path builds its result.

These cover all programs with these call targets, not one example. One call is not covered: a big
first argument of `lean_nat_mod` by the tagged zero is returned itself with one more reference
(`Effect.remainder`), which `CallReturnsNat` does not state, as the store of its count changes a
block of the memory.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatDivision

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.NatSubClight (Identifiers)
open CertiLean.EmitC.NatArithClight (Division)
open CertiLean.Tactic.Header.NatArithBig (HeapPair CallReturnsNat big_callReturn)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

/-- The operation of the contract family `Contract.Nat.Arith` that a division function
implements: `Contract.NatArith.apply` at it is the Lean meaning of the function (`a / b`,
`a % b`), and `Contract.NatArith.symbol` at it is its slow path. -/
def _root_.CertiLean.EmitC.NatArithClight.Division.contract :
    Division → Contract.NatArith
  | .div => .div
  | .mod => .mod

/-- **The C quotient and remainder of two `size_t`.** `n1 / n2` and `n1 % n2` (`FixedWord.div?` and
`FixedWord.rem?` at `.unsigned`, CompCert `divlu` and `modlu`) of the words of `a < 2 ^ 64` and of
`b < 2 ^ 64`, `b ≠ 0`, are defined and are the words of `a / b` and `a % b`. -/
theorem divRem?_ofNat {a b : Nat} (firstSmall : a < 2 ^ 64) (secondSmall : b < 2 ^ 64)
    (nonzero : b ≠ 0) :
    FixedWord.div? .unsigned (UInt64.ofNat a) (UInt64.ofNat b) = some (UInt64.ofNat (a / b)) ∧
      FixedWord.rem? .unsigned (UInt64.ofNat a) (UInt64.ofNat b) = some (UInt64.ofNat (a % b)) := by
  have firstWord : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt' firstSmall
  have secondWord : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' secondSmall
  have notZero : (UInt64.ofNat b).toBitVec ≠ FixedWidth.zero 64 := by
    intro equal
    have value := congrArg BitVec.toNat equal
    rw [UInt64.toNat_toBitVec, secondWord] at value
    exact nonzero (value.trans (by decide))
  unfold FixedWord.div? FixedWord.rem? FixedWidth.div? FixedWidth.rem? FixedWidth.unsignedDiv?
    FixedWidth.unsignedRem?
  dsimp only [FixedWord.toBits]
  rw [ite_eq_right notZero, ite_eq_right notZero]
  constructor
  · show some (Word64.ofBits _) = _
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.div_le_self a b) firstSmall)]
    show ((UInt64.ofNat a).toBitVec / (UInt64.ofNat b).toBitVec).toNat = _
    rw [BitVec.toNat_udiv, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, firstWord, secondWord]
  · show some (Word64.ofBits _) = _
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.mod_le a b) firstSmall)]
    show ((UInt64.ofNat a).toBitVec % (UInt64.ofNat b).toBitVec).toNat = _
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, firstWord, secondWord]

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_nat_div` and `lean_nat_mod` on two small `Nat`s.** In every program whose
`lean_is_scalar` at `ids.isScalar` is the adapted external (`ExternalTarget`), whose `lean_unbox`
at `ids.unbox` is the inline header's body or the contract header's external (`Unbox.UnboxCall`)
and whose `lean_box` at `ids.box` is the Clight1 `lean_box` of LP64 (`CallTarget`), over the
`lean_object *` of `headerIds` and of LP64 (`boxPointer`), at every runtime that includes the
adapted `lean_is_scalar`, the Clight1 `lean_nat_div` or `lean_nat_mod` (`op`,
`NatArithClight.Division.function`, lean.h:1767-1778, :1794-1805) has an execution returning, on
the tagged words of every `a < 2 ^ 63` and `b < 2 ^ 63`, the tagged word of `a / b` or `a % b`
(`op.contract.apply a b`), `b = 0` included, when its parameters `a1` and `a2` and its locals
`n1` and `n2` differ. Its slow path is not called. The statement is `Computes`: for every initial
memory there exists a final memory preserving its existing blocks such that, for every
continuation, some finite execution returns the stated value to `continuation.callContinuation`
in that final memory. -/
theorem computes_natDivision_small (op : Division) {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue].Nodup)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime (op.function (objectPointer headerIds) ids)
      ids.unbox (objectPointer headerIds))
    (boxTarget : CallTarget program (op.function (objectPointer headerIds) ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Nat} (firstSmall : a < 2 ^ 63)
    (secondSmall : b < 2 ^ 63) :
    Computes program runtime (op.function (objectPointer headerIds) ids)
      [.long (taggedWord a), .long (taggedWord b)]
      (.long (taggedWord (op.contract.apply a b))) := by
  have names := distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at names
  obtain ⟨⟨first_ne_second, -, -⟩, ⟨second_ne_firstValue, -⟩, firstValue_ne_secondValue, -⟩ := names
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
    (by simpa [Division.function] using distinct)
    (fun _ member => by
      simp only [Division.function, List.mem_cons, List.not_mem_nil, or_false] at member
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
  refine .sequence (.sequence (.sequence (.next (unboxCall.callsReturn
    (fun memory => by simp only [evalArgs?, evalExpr?, firstRead]; rfl) (.next ?_)))))
  refine .assign (u := .long (UInt64.ofNat a)) (v := .long (UInt64.ofNat a))
    (by simp [Division.function]) byValue
    (fun _ => by simp [evalExpr?, TempEnvironment.set, firstUnboxed]) (fun _ => rfl) (.next ?_)
  refine .sequence (.sequence (.sequence (.next (unboxCall.callsReturn
    (fun memory => by
      simp only [evalArgs?, evalExpr?, setVariable, second_ne_firstValue, ↓reduceIte,
        secondRead]
      rfl) (.next ?_)))))
  refine .assign (u := .long (UInt64.ofNat b)) (v := .long (UInt64.ofNat b))
    (by simp [Division.function]) byValue
    (fun _ => by simp [evalExpr?, TempEnvironment.set, secondUnboxed]) (fun _ => rfl) (.next ?_)
  refine .sequence (.next ?_)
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
  have equal : FixedWord.equal (UInt64.ofNat b) (Word32.toLong .signed (UInt32.ofNat 0)) =
      decide (b = 0) := by
    have zero : Word32.toLong .signed (UInt32.ofNat 0) = UInt64.ofNat 0 := by decide
    rw [zero]
    by_cases same : b = 0
    · subst same
      rfl
    · rw [decide_eq_false same]
      show decide ((UInt64.ofNat b).toBitVec = (UInt64.ofNat 0).toBitVec) = false
      apply decide_eq_false
      intro equalBits
      have value := congrArg BitVec.toNat equalBits
      rw [UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, secondWord] at value
      exact same value
  refine .ifThenElse
    (u := Scalar.valueOfBool
      (FixedWord.equal (UInt64.ofNat b) (Word32.toLong .signed (UInt32.ofNat 0))))
    (decision := decide (b = 0))
    (fun _ => by
      first
        | (simp only [evalExpr?, secondValueRead, Clight.Expr.typeOf] <;> rfl)
        | (simp [evalExpr?, secondValueRead] <;> rfl))
    (fun _ => by rw [equal]; cases decide (b = 0) <;> rfl) ?_
  rw [boxType]
  by_cases zero : b = 0
  · subst zero
    cases op
    · rw [show Division.div.contract.apply a 0 = 0 from Nat.div_zero a]
      refine .sequence (.sequence (.next (.call boxTarget (vs := [.long 0])
        (v := .long (taggedWord 0))
        (fun memory => by
          show evalArgs? _ _ _ _ [ScalarClight.zero] [ScalarClight.uint64Type] = _
          simp only [evalArgs?, evalExpr?, ScalarClight.zero]; rfl)
        (Bool.computes_box boxIds 0) (.next ?_))))
      refine .tail fun memory => ?_
      simp [execStmt?, evalExpr?, TempEnvironment.set]
      rfl
    · have boxed := Bool.computes_box (program := program) (runtime := runtime) boxIds
        (UInt64.ofNat a)
      rw [firstWord] at boxed
      rw [show Division.mod.contract.apply a 0 = a from Nat.mod_zero a]
      refine .sequence (.sequence (.next (.call boxTarget (vs := [.long (UInt64.ofNat a)])
        (v := .long (taggedWord a))
        (fun memory => by
          show evalArgs? _ _ _ _ [.variable ids.firstValue ScalarClight.uint64Type]
            [ScalarClight.uint64Type] = _
          simp only [evalArgs?, evalExpr?, firstValueRead, Clight.Expr.typeOf, Option.bind]
          rfl)
        boxed (.next ?_))))
      refine .tail fun memory => ?_
      simp [execStmt?, evalExpr?, TempEnvironment.set]
      rfl
  · rw [decide_eq_false zero]
    have below : a < 2 ^ 64 := by omega
    obtain ⟨quotient, remainder⟩ := divRem?_ofNat below (by omega : b < 2 ^ 64) zero
    have evaluated : ∀ memory, (clightModel program runtime).binary op.operation
        (.long (UInt64.ofNat a)) ScalarClight.uint64Type (.long (UInt64.ofNat b))
        ScalarClight.uint64Type memory = some (.long (UInt64.ofNat (op.contract.apply a b))) := by
      intro memory
      cases op
      · show Option.map _ (FixedWord.div? .unsigned _ _) = _
        rw [quotient]
        rfl
      · show Option.map _ (FixedWord.rem? .unsigned _ _) = _
        rw [remainder]
        rfl
    have bounded : op.contract.apply a b < 2 ^ 64 := by
      cases op
      · exact Nat.lt_of_le_of_lt (Nat.div_le_self a b) below
      · exact Nat.lt_of_le_of_lt (Nat.mod_le a b) below
    have boxed := Bool.computes_box (program := program) (runtime := runtime) boxIds
      (UInt64.ofNat (op.contract.apply a b))
    rw [UInt64.toNat_ofNat_of_lt' bounded] at boxed
    refine .sequence (.sequence (.next (.call boxTarget
      (vs := [.long (UInt64.ofNat (op.contract.apply a b))])
      (v := .long (taggedWord (op.contract.apply a b)))
      (fun memory => by
        show evalArgs? _ _ _ _ [.binary op.operation
          (.variable ids.firstValue ScalarClight.uint64Type)
          (.variable ids.secondValue ScalarClight.uint64Type) ScalarClight.uint64Type]
          [ScalarClight.uint64Type] = _
        simp only [evalArgs?, evalExpr?, firstValueRead, secondValueRead, Clight.Expr.typeOf,
          Option.bind, evaluated memory]
        rfl)
      boxed (.next ?_))))
    refine .tail fun memory => ?_
    simp [execStmt?, evalExpr?, TempEnvironment.set]
    rfl

/-- **`lean_nat_div` and `lean_nat_mod` on a heap argument, under the contract of the slow
path.** The instance of `NatArithBig.big_callReturn` at the Clight1 function of `op` with distinct
names of the parameters `a1` and `a2` and the locals `n1` and `n2`, and the runtime function
`big op.contract`, on a `HeapPair` `x` and `y` on which the slow path builds its result: the
ghost reads the result in the final memory as `op.contract.apply a b`, the zero divisor
included. -/
theorem natDivision_big_callReturn (op : Division) {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue].Nodup)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program (op.function (objectPointer headerIds) ids)
      ids.big (Contract.NatArith.family.entry (.big op.contract)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} (heap : HeapPair x y)
    (built : op.contract.effect x y = .built) {a b : Nat} (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    CallReturnsNat program runtime ghost (op.function (objectPointer headerIds) ids) [x, y]
      memory (op.contract.apply a b) :=
  big_callReturn rfl rfl rfl (by simpa [Division.function] using distinct) isScalarTarget
    bigTarget isScalar contracts framed heap built (by cases op <;> trivial) memory reads

/-- **`lean_nat_div` and `lean_nat_mod` on every pair of numbers, under the contract of a member
of a family.** Under the premises of `computes_natDivision_small`, let the slow path `ids.big` of
the Clight1 function of `op` name the external of the contract of the member `s` of a family
`family` of runtime functions on `Nat` whose outcomes are those of `Contract.NatArith.Returns`, and
the runtime include the adapted `lean_is_scalar` and the contracts of the family at a ghost with
the frame law. On every `x` and `y` that the ghost reads as `a` and `b` in every memory that
preserves the blocks of `memory`, where it also admits the contracts, on which `s` builds its
result, and which, when they are not two tagged words, are a call of the domain of `s` with the
number `op.contract.apply a b` in each such memory, the call of the function returns a value that
the ghost reads in the final memory as `op.contract.apply a b`. Two tagged words take the fast
path, whose result is at most `a`; every other pair is a `HeapPair` and calls the slow path
(`NatArithBig.family_callReturn`). -/
theorem natDivision_familyCallReturn (op : Division) {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue].Nodup)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime (op.function (objectPointer headerIds) ids)
      ids.unbox (objectPointer headerIds))
    (boxTarget : CallTarget program (op.function (objectPointer headerIds) ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    {S : Type} {family : Contract.Family S Nat}
    (returns_eq : family.Returns = Contract.NatArith.Returns) {s : S}
    (bigTarget : ExternalTarget program (op.function (objectPointer headerIds) ids)
      ids.big (family.entry s).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Nat}
    (built : family.effect s [x, y] = .built) (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      family.Admits ghost later ∧ ghost.natOf later x = some a ∧ ghost.natOf later y = some b)
    (domain : ∀ {later : Memory.State}, ¬ (Contract.IsTaggedWord x ∧ Contract.IsTaggedWord y) →
      ghost.natOf later x = some a → ghost.natOf later y = some b →
        family.Domain s ghost later [x, y] (op.contract.apply a b)) :
    CallReturnsNat program runtime ghost (op.function (objectPointer headerIds) ids) [x, y]
      memory (op.contract.apply a b) := by
  obtain ⟨-, readX, readY⟩ := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  rcases NatArithBig.tagged_or_heapPair readX readY with ⟨fa, fb, rfl, rfl⟩ | heap
  · have small : op.contract.apply a b < Source.Model.bound := by
      cases op
      · exact Nat.lt_of_le_of_lt (Nat.div_le_self a b) fa
      · exact Nat.lt_of_le_of_lt (Nat.mod_le a b) fa
    obtain ⟨finalMemory, preservation, run⟩ :=
      (computes_natDivision_small op boxIds distinct isScalarTarget unboxCall boxTarget
        boxPointer isScalar fa fb).callReturn memory
    exact ⟨_, finalMemory, preservation, MpzGhost.natOf_taggedWord _ _ small,
      fun large => absurd small (Nat.not_lt.mpr large), run⟩
  · exact NatArithBig.family_callReturn rfl rfl rfl
      (by simpa [Division.function] using distinct) isScalarTarget returns_eq bigTarget isScalar
      contracts framed heap (NatArithBig.castedValue_of_natOf headerIds readX)
      (NatArithBig.castedValue_of_natOf headerIds readY) built memory fun later preservation => by
        obtain ⟨admits, readX, readY⟩ := reads later preservation
        exact ⟨admits, domain heap.not_tagged readX readY⟩

/-- **`lean_nat_div` and `lean_nat_mod` on every pair of numbers where the slow path builds its
result, under the contracts.** Under the premises of `computes_natDivision_small` and
`natDivision_big_callReturn`, on every `x` and `y` that the ghost reads as `a` and `b` in every
memory that preserves the blocks of `memory`, where it also admits the contracts, and on which the
slow path builds its result (`built`, every pair for `lean_nat_div`), the call of the Clight1
function of `op` returns a value that the ghost reads in the final memory as
`op.contract.apply a b`: the instance of `natDivision_familyCallReturn` at `NatArith.family` and
the member `big op.contract`. -/
theorem natDivision_callReturn (op : Division) {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue].Nodup)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime (op.function (objectPointer headerIds) ids)
      ids.unbox (objectPointer headerIds))
    (boxTarget : CallTarget program (op.function (objectPointer headerIds) ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (bigTarget : ExternalTarget program (op.function (objectPointer headerIds) ids)
      ids.big (Contract.NatArith.family.entry (.big op.contract)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Nat}
    (built : op.contract.effect x y = .built) (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    CallReturnsNat program runtime ghost (op.function (objectPointer headerIds) ids) [x, y]
      memory (op.contract.apply a b) :=
  natDivision_familyCallReturn op boxIds distinct isScalarTarget unboxCall boxTarget boxPointer rfl
    bigTarget isScalar contracts framed built memory reads fun notTagged readX readY =>
      ⟨x, y, a, b, rfl, notTagged, readX, readY, by cases op <;> trivial, rfl⟩

end CertiLean.Tactic.Header.NatDivision
