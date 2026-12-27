/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.Division
public import CertiLean.Runtime.Header.Inline.CallSiteReach
public import CertiLean.Runtime.Header.Inline.Nat.MulDefinitions

/-!
# The execution of `lean_nat_mul`

The Clight1 `lean_nat_mul` (`NatMulClight.function`, lean.h:1751-1765, behind the extern
`Nat.mul`) of LP64 (`LEAN_MAX_SMALL_NAT` is `LiteralInlineClight.smallNatLimitExpression`), in every
program in which `lean_is_scalar` is the adapted external, `lean_unbox` is the inline header's
body or the contract header's external (`Unbox.UnboxCall`), and, where they are called, `lean_box`
is the Clight1 `lean_box` of LP64 and `lean_nat_overflow_mul` and `lean_nat_big_mul` are the
externals of their contracts in `Contract.NatArith.family`. Each theorem covers all programs with
these call targets, not one example.

* `reach_natMul`: on the tagged words of every `a < 2 ^ 63` and `b < 2 ^ 63`, the body runs to
  `return a1;` when `a = 0`, and otherwise, with `n1`, `n2` and `r` holding `a`, `b` and the word
  of `a * b`, to `return lean_box(r);` when `a * b < 2 ^ 63` and to
  `return lean_nat_overflow_mul(n1, n2);` when `2 ^ 63 ≤ a * b` (`mulStop`): the test
  `r <= LEAN_MAX_SMALL_NAT && r / n1 == n2` holds exactly when the product does not overflow
  (`fits_iff`).
* `computes_natMul_small`: on such words with `a * b < 2 ^ 63` the function has an execution
  returning `taggedWord (a * b)` (`Computes`).
* `natMul_overflow_callReturn`: on such words with `2 ^ 63 ≤ a * b`, under the contract of
  `lean_nat_overflow_mul`, the call returns a fresh block that the ghost reads as `a * b`.
* `natMul_big_callReturn`: on a heap argument, under the contract of `lean_nat_big_mul`.
* `natMul_callReturn`: on every pair of numbers, under the contracts, the call returns a value
  that the ghost reads as `a * b`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatMul

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.NatMulClight (Identifiers function)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

/-- `NatMulClight.limit` is the expression `smallNatLimitExpression` of `LEAN_MAX_SMALL_NAT` at
LP64. -/
theorem smallNatLimitExpression_lp64 :
    LiteralInlineClight.smallNatLimitExpression LP64ClightContext.context = NatMulClight.limit :=
  rfl

local notation "limit" => NatMulClight.limit

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **The call of `lean_unbox` as a step of a run to a stop.** The `CallsReach` form of
`UnboxCall.callsReturn`: when the arguments `args` evaluate to `[.long w]` in every memory, the
call `result = identifier(args)` of `lean_unbox` reaches `stop` when `skip` reaches it with
`w >>> 1` in `result`. -/
theorem _root_.CertiLean.Tactic.Header.Unbox.UnboxCall.callsReach {function : Clight.Function}
    {identifier : Clight.Ident} {pointer : Clight.CType}
    (unbox : Unbox.UnboxCall program runtime function identifier pointer)
    {stop : (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      Clight.Statement → List Clight.Statement → TempEnvironment (clightModel program runtime) →
        Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {result : Clight.Ident} {args : List Clight.Expr} {pending : List Clight.Statement}
    {temps : TempEnvironment (clightModel program runtime)} {w : UInt64}
    (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args [pointer] =
      some [.long w])
    (hrest : CallsReach program runtime function stop var .skip pending
      (temps.set result (.long (w >>> 1)))) :
    CallsReach program runtime function stop var
      (.call (some result) (.variable identifier (NatCompareClight.unboxType pointer)) args)
      pending temps := by
  cases unbox with
  | internal pointer_eq target =>
      subst pointer_eq
      exact .call target hargs (Unbox.computes_unbox _ w) hrest
  | external target contracts =>
      exact .external target hargs
        (fun memory => ⟨_, memory, .refl memory,
          contracts.exact Contract.unboxEntry_mem_registry ⟨w, rfl, rfl, rfl⟩⟩) hrest

/-- The test `r <= LEAN_MAX_SMALL_NAT && r / n1 == n2` of `lean_nat_mul` on `n1 = a ≠ 0` and
`n2 = b`, with `r` the word of `a * b`: when `r` is at most `LEAN_MAX_SMALL_NAT`, `r / n1 == n2`
holds exactly when `a * b < 2 ^ 63`, the product does not overflow. -/
theorem fits_iff {a b : Nat} (nonzero : a ≠ 0) (fits : a * b % 2 ^ 64 < 2 ^ 63) :
    a * b % 2 ^ 64 / a = b ↔ a * b < 2 ^ 63 := by
  constructor
  · intro same
    have below := Nat.mul_div_le (a * b % 2 ^ 64) a
    rw [same] at below
    omega
  · intro small
    rw [Nat.mod_eq_of_lt (show a * b < 2 ^ 64 by omega),
      Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero nonzero)]

/-- The states at which the run of `lean_nat_mul` on the tagged words of small `a` and `b` stops
(`reach_natMul`): on `a = 0`, `return a1;` at a reader of `a1` as `taggedWord a`; otherwise, with
no pending statement and with `n1`, `n2` and `r` read as `a`, `b` and the word of `a * b`,
`return lean_box(r);` when `a * b < 2 ^ 63` and `return lean_nat_overflow_mul(n1, n2);`
otherwise. -/
abbrev mulStop (pointer : Clight.CType) (ids : Identifiers) (a b : Nat)
    (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (statement : Clight.Statement) (pending : List Clight.Statement)
    (temps : TempEnvironment (clightModel program runtime)) : Prop :=
  (a = 0 ∧ statement = .return (some (.variable ids.first pointer)) ∧
      ∀ memory, evalExpr? (clightModel program runtime) var temps memory
        (.variable ids.first pointer) = some (.long (taggedWord a))) ∨
    (a ≠ 0 ∧ pending = [] ∧
      (∀ memory, evalExpr? (clightModel program runtime) var temps memory
        (.variable ids.firstValue ScalarClight.uint64Type) = some (.long (UInt64.ofNat a))) ∧
      (∀ memory, evalExpr? (clightModel program runtime) var temps memory
        (.variable ids.secondValue ScalarClight.uint64Type) = some (.long (UInt64.ofNat b))) ∧
      (∀ memory, evalExpr? (clightModel program runtime) var temps memory
        (.variable ids.product ScalarClight.uint64Type) = some (.long (UInt64.ofNat (a * b)))) ∧
      statement = if a * b < 2 ^ 63 then
          IntArithClight.returnCall pointer ids.boxTemporary
            (.variable ids.box (NatToIntClight.bigType pointer))
            [.variable ids.product ScalarClight.uint64Type]
        else
          IntArithClight.returnCall pointer ids.overflowTemporary
            (.variable ids.overflow (NatMulClight.overflowType pointer))
            [.variable ids.firstValue ScalarClight.uint64Type,
              .variable ids.secondValue ScalarClight.uint64Type])

/-- **The run of `lean_nat_mul` on two small `Nat`s to its last statement.** In every program
whose `lean_is_scalar` at `ids.isScalar` is the adapted external (`ExternalTarget`) and whose
`lean_unbox` at `ids.unbox` is the inline header's body or the contract header's external
(`Unbox.UnboxCall`), at every runtime that includes the adapted `lean_is_scalar`, the Clight1
`lean_nat_mul` of LP64 (`NatMulClight.function`, lean.h:1751-1765), from every temporaries and the
reader of the parameters `a1` and `a2` as the tagged words of every `a < 2 ^ 63` and `b < 2 ^ 63`,
reaches a state of `mulStop` (`CallsReach`) when its parameters `a1` and `a2` and its locals `n1`,
`n2` and `r` differ: both arguments are scalars and `lean_unbox` reads `a` into `n1`; on `a = 0`
it stops at `return a1;`, otherwise it reads `b` into `n2`, stores the word of `a * b` in `r`, and
the test `r <= LEAN_MAX_SMALL_NAT && r / n1 == n2` holds exactly when `a * b < 2 ^ 63`
(`fits_iff`), so it stops at `return lean_box(r);` or at `return lean_nat_overflow_mul(n1, n2);`.
Neither `lean_box`, `lean_nat_overflow_mul` nor `lean_nat_big_mul` is called on the way. -/
theorem reach_natMul {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue, ids.product].Nodup)
    (isScalarTarget : ExternalTarget program (function (objectPointer headerIds) limit ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime
      (function (objectPointer headerIds) limit ids) ids.unbox (objectPointer headerIds))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Nat} (firstSmall : a < 2 ^ 63)
    (secondSmall : b < 2 ^ 63) (temps : TempEnvironment (clightModel program runtime)) :
    CallsReach program runtime (function (objectPointer headerIds) limit ids)
      (mulStop (objectPointer headerIds) ids a b)
      (declaredParameterValue?
        [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
        [.long (taggedWord a), .long (taggedWord b)])
      (function (objectPointer headerIds) limit ids).body [] temps := by
  have names := distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at names
  obtain ⟨⟨first_ne_second, first_ne_firstValue, -, -⟩, ⟨second_ne_firstValue, -, -⟩,
    ⟨firstValue_ne_secondValue, firstValue_ne_product⟩, secondValue_ne_product, -⟩ := names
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
  have firstWord : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt' (by
    first | omega | (simp only [UInt64.size]; omega))
  have secondWord : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' (by
    first | omega | (simp only [UInt64.size]; omega))
  -- `lean_is_scalar(a1) && lean_is_scalar(a2)`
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
  -- `n1 = lean_unbox(a1)`
  refine .sequence (.sequence (.sequence (.next (unboxCall.callsReach
    (fun memory => by simp only [evalArgs?, evalExpr?, firstRead]; rfl) (.next ?_)))))
  refine .assign (u := .long (UInt64.ofNat a)) (v := .long (UInt64.ofNat a))
    (by simp [function]) byValue
    (fun _ => by simp [evalExpr?, TempEnvironment.set, firstUnboxed]) (fun _ => rfl) (.next ?_)
  -- `if (n1 == 0) return a1;`
  have zeroTest : FixedWord.equal (UInt64.ofNat a) (Word32.toLong .signed (UInt32.ofNat 0)) =
      decide (a = 0) := by
    have zero : Word32.toLong .signed (UInt32.ofNat 0) = UInt64.ofNat 0 := by decide
    rw [zero]
    by_cases same : a = 0
    · subst same
      rfl
    · rw [decide_eq_false same]
      show decide ((UInt64.ofNat a).toBitVec = (UInt64.ofNat 0).toBitVec) = false
      apply decide_eq_false
      intro equalBits
      have value := congrArg BitVec.toNat equalBits
      rw [UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, firstWord] at value
      exact same value
  refine .sequence (.sequence (.next ?_))
  refine .ifThenElse
    (u := Scalar.valueOfBool
      (FixedWord.equal (UInt64.ofNat a) (Word32.toLong .signed (UInt32.ofNat 0))))
    (decision := decide (a = 0))
    (fun _ => by
      first
        | (simp only [evalExpr?, setVariable, byValue, ↓reduceIte, Clight.Expr.typeOf] <;> rfl)
        | (simp [evalExpr?, setVariable] <;> rfl))
    (fun _ => by rw [zeroTest]; cases decide (a = 0) <;> rfl) ?_
  by_cases zero : a = 0
  · subst zero
    rw [decide_eq_true rfl]
    refine .sequence (.next (.here (.inl ⟨rfl, rfl, fun memory => by
      first
        | (simp only [evalExpr?, setVariable, first_ne_firstValue, ↓reduceIte, firstRead]; done)
        | (simp [evalExpr?, setVariable, first_ne_firstValue, firstRead]; done)
        | (simp [evalExpr?, setVariable, first_ne_firstValue, firstRead] <;> rfl)⟩)))
  rw [decide_eq_false zero]
  -- `n2 = lean_unbox(a2)`
  refine .next (.sequence (.sequence (.sequence (.next (unboxCall.callsReach
    (fun memory => by
      simp only [evalArgs?, evalExpr?, setVariable, second_ne_firstValue, ↓reduceIte,
        secondRead]
      rfl) (.next ?_))))))
  refine .assign (u := .long (UInt64.ofNat b)) (v := .long (UInt64.ofNat b))
    (by simp [function]) byValue
    (fun _ => by simp [evalExpr?, TempEnvironment.set, secondUnboxed]) (fun _ => rfl) (.next ?_)
  -- `r = n1 * n2`, the word of `a * b`
  have productWord : UInt64.ofNat a * UInt64.ofNat b = UInt64.ofNat (a * b) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mul, firstWord, secondWord, UInt64.toNat_ofNat']
    <;> first | rfl | simp [UInt64.size]
  refine .sequence (.sequence (.next ?_))
  refine .assign (u := .long (UInt64.ofNat (a * b))) (v := .long (UInt64.ofNat (a * b)))
    (by simp [function]) byValue
    (fun _ => by
      simp only [evalExpr?, setVariable, firstValue_ne_secondValue, byValue, ↓reduceIte,
        Clight.Expr.typeOf]
      rw [← productWord]
      rfl) (fun _ => rfl) (.next ?_)
  -- the reads of `r`, `n1` and `n2`
  have productRead : ∀ (var : Clight.Ident → Clight.CType →
      Option (clightModel program runtime).Value),
      setVariable var ids.product ScalarClight.uint64Type (Value.long (UInt64.ofNat (a * b)))
        ids.product ScalarClight.uint64Type = some (Value.long (UInt64.ofNat (a * b))) := by
    intro var
    simp only [setVariable, byValue, ↓reduceIte] <;> rfl
  have firstValueRead : ∀ (var : Clight.Ident → Clight.CType →
      Option (clightModel program runtime).Value),
      setVariable (setVariable (setVariable var ids.firstValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat a))) ids.secondValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat b))) ids.product ScalarClight.uint64Type
        (Value.long (UInt64.ofNat (a * b))) ids.firstValue ScalarClight.uint64Type =
          some (Value.long (UInt64.ofNat a)) := by
    intro var
    simp only [setVariable, firstValue_ne_secondValue, firstValue_ne_product, byValue,
      ↓reduceIte] <;> rfl
  have secondValueRead : ∀ (var : Clight.Ident → Clight.CType →
      Option (clightModel program runtime).Value),
      setVariable (setVariable var ids.secondValue ScalarClight.uint64Type
        (Value.long (UInt64.ofNat b))) ids.product ScalarClight.uint64Type
        (Value.long (UInt64.ofNat (a * b))) ids.secondValue ScalarClight.uint64Type =
          some (Value.long (UInt64.ofNat b)) := by
    intro var
    simp only [setVariable, secondValue_ne_product, byValue, ↓reduceIte] <;> rfl
  have limitValue : ∀ (var : Clight.Ident → Clight.CType →
      Option (clightModel program runtime).Value)
      (temps : TempEnvironment (clightModel program runtime)) memory,
      evalExpr? (clightModel program runtime) var temps memory limit =
        some (.long Clight1Literal.smallNatLimitWord) := fun _ _ memory => by
    rw [← smallNatLimitExpression_lp64]
    exact Clight1Literal.sizeMaximum_shiftRight program runtime memory
  have productToNat : (UInt64.ofNat (a * b)).toNat = a * b % 2 ^ 64 := UInt64.toNat_ofNat'
  refine .sequence (.sequence (.next ?_))
  by_cases fits : a * b % 2 ^ 64 < 2 ^ 63
  · -- `r <= LEAN_MAX_SMALL_NAT`, then `_t'5 = (r / n1 == n2)`
    have productBelow : (UInt64.ofNat (a * b)).toNat <
        CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 := by
      rw [productToNat, CertiLean.Runtime.smallNatBound_lean64]
      exact fits
    have productMod : UInt64.ofNat (a * b) = UInt64.ofNat (a * b % 2 ^ 64) := by
      apply UInt64.toNat_inj.mp
      rw [productToNat, UInt64.toNat_ofNat', Nat.mod_mod]
    have divide : ∀ memory, (clightModel program runtime).binary .div
        (.long (UInt64.ofNat (a * b))) ScalarClight.uint64Type (.long (UInt64.ofNat a))
        ScalarClight.uint64Type memory = some (.long (UInt64.ofNat (a * b % 2 ^ 64 / a))) := by
      intro memory
      show Option.map _ (FixedWord.div? .unsigned _ _) = _
      rw [productMod, (NatDivision.divRem?_ofNat (Nat.mod_lt _ (by decide)) (by omega) zero).1]
      rfl
    have quotientWord : (UInt64.ofNat (a * b % 2 ^ 64 / a)).toNat = a * b % 2 ^ 64 / a :=
      UInt64.toNat_ofNat_of_lt' (by
        first
          | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
          | (simp only [UInt64.size]
             exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))))
    have fitsValue : FixedWord.equal (UInt64.ofNat (a * b % 2 ^ 64 / a)) (UInt64.ofNat b) =
        decide (a * b < 2 ^ 63) := by
      show decide ((UInt64.ofNat (a * b % 2 ^ 64 / a)).toBitVec = (UInt64.ofNat b).toBitVec) = _
      refine decide_eq_decide.mpr (Iff.trans ?_ (fits_iff zero fits))
      constructor
      · intro equalBits
        have value := congrArg BitVec.toNat equalBits
        rw [UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, quotientWord, secondWord] at value
        exact value
      · intro same
        rw [same]
    refine .ifThenElse (u := .int Word32.one) (decision := true)
      (fun memory => by
        simp only [evalExpr?, productRead, limitValue, Clight.Expr.typeOf]
        exact Clight1Literal.smallNat_compare_of_lt program runtime memory productBelow)
      (fun memory => Clight1Literal.smallNat_boolValue program runtime memory) ?_
    refine .sequence (.next (.setTemp (u := Scalar.valueOfBool (decide (a * b < 2 ^ 63)))
      (fun memory => by
        have equal : (clightModel program runtime).binary .equal
            (.long (UInt64.ofNat (a * b % 2 ^ 64 / a))) ScalarClight.uint64Type
            (.long (UInt64.ofNat b)) ScalarClight.uint64Type memory =
              some (Scalar.valueOfBool
                (FixedWord.equal (UInt64.ofNat (a * b % 2 ^ 64 / a)) (UInt64.ofNat b))) := rfl
        simp only [evalExpr?, productRead, firstValueRead, secondValueRead, Clight.Expr.typeOf,
          divide memory, equal, fitsValue]
        generalize decide (a * b < 2 ^ 63) = c
        cases c <;> rfl) (.next ?_)))
    refine .ifThenElse (u := Scalar.valueOfBool (decide (a * b < 2 ^ 63)))
      (decision := decide (a * b < 2 ^ 63))
      (fun _ => by
        first
          | (simp only [evalExpr?, TempEnvironment.set]; done)
          | (simp [evalExpr?, TempEnvironment.set]; done)
          | (generalize decide (a * b < 2 ^ 63) = c
             cases c <;> simp [evalExpr?, TempEnvironment.set]))
      (fun _ => by
        generalize decide (a * b < 2 ^ 63) = c
        cases c <;> rfl) ?_
    exact .here (.inr ⟨zero, rfl,
      fun _ => by simp only [evalExpr?, firstValueRead] <;> rfl,
      fun _ => by simp only [evalExpr?, secondValueRead] <;> rfl,
      fun _ => by simp only [evalExpr?, productRead] <;> rfl,
      by
        first
          | (simp only [decide_eq_true_eq]; done)
          | (by_cases small : a * b < 2 ^ 63 <;> simp [small])⟩)
  · -- `r > LEAN_MAX_SMALL_NAT`: `_t'5 = 0`
    have large : ¬ a * b < 2 ^ 63 := fun small =>
      fits (Nat.lt_of_le_of_lt (Nat.mod_le _ _) small)
    have above : ¬ FixedWord.unsignedLessEqual (UInt64.ofNat (a * b))
        Clight1Literal.smallNatLimitWord = true := by
      have fit : 2 ^ 63 - 1 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by decide))
      have limitWord : Clight1Literal.smallNatLimitWord.toNat = 2 ^ 63 - 1 :=
        (UInt64.toNat_ofNat' (n := 2 ^ 63 - 1)).trans (Nat.mod_eq_of_lt fit)
      show ¬ decide ((UInt64.ofNat (a * b)).toNat ≤ Clight1Literal.smallNatLimitWord.toNat) = true
      rw [limitWord, productToNat]
      simp only [decide_eq_true_eq]
      omega
    refine .ifThenElse (u := .int Word32.zero) (decision := false)
      (fun memory => by
        simp only [evalExpr?, productRead, limitValue, Clight.Expr.typeOf]
        have compare : (clightModel program runtime).binary .lessEqual
            (.long (UInt64.ofNat (a * b))) (LiteralInlineClight.sizeType LP64ClightContext.context)
            (.long Clight1Literal.smallNatLimitWord)
            (LiteralInlineClight.sizeType LP64ClightContext.context) memory =
              some (.int Word32.zero) := by
          rw [← productWord] at above
          simp [clightModel, Scalar.binary, Scalar.compare, Scalar.binaryArithmetic,
            Scalar.evaluateWord, Scalar.cast, Scalar.valueOfBool, Scalar.compareWord,
            LiteralInlineClight.sizeType, InitializationHeaderClight.sizeType,
            LP64ClightContext.context, Surface.TargetModel.lp64, Surface.IntegerModel.lp64,
            typeConversion, removeAttributes, changeAttributes, classifyCompare,
            classifyBinaryArithmetic, binaryArithmeticType, classifyCast,
            Scalar.comparisonOfOperation, above]
        exact compare)
      (fun _ => rfl) ?_
    refine .setTemp (u := .int Word32.zero)
      (fun _ => by first | rfl | (simp [evalExpr?, ScalarClight.zero]; done) | decide) (.next ?_)
    refine .ifThenElse (u := .int Word32.zero) (decision := false)
      (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) ?_
    exact .here (.inr ⟨zero, rfl,
      fun _ => by simp only [evalExpr?, firstValueRead] <;> rfl,
      fun _ => by simp only [evalExpr?, secondValueRead] <;> rfl,
      fun _ => by simp only [evalExpr?, productRead] <;> rfl,
      by simp only [large, ↓reduceIte] <;> rfl⟩)

/-- **`lean_nat_mul` on two small `Nat`s with a small product.** In every program whose
`lean_is_scalar` at `ids.isScalar` is the adapted external (`ExternalTarget`), whose `lean_unbox`
at `ids.unbox` is the inline header's body or the contract header's external (`Unbox.UnboxCall`)
and whose `lean_box` at `ids.box` is the Clight1 `lean_box` of LP64 (`CallTarget`), over the
`lean_object *` of `headerIds` and of LP64 (`boxPointer`), at every runtime that includes the
adapted `lean_is_scalar`, the Clight1 `lean_nat_mul` of LP64 (`NatMulClight.function`,
lean.h:1751-1765) has an execution returning, on the tagged words of every `a < 2 ^ 63` and
`b < 2 ^ 63` with `a * b < 2 ^ 63`, the tagged word of `a * b`, when its parameters `a1` and `a2`
and its locals `n1`, `n2` and `r` differ: the run reaches `return a1;` on `a = 0` and
`return lean_box(r);` otherwise (`reach_natMul`). Neither `lean_nat_overflow_mul` nor
`lean_nat_big_mul` is called. The statement is `Computes`: for every initial memory there exists
a final memory preserving its existing blocks such that, for every continuation, some finite
execution returns the stated value to `continuation.callContinuation` in that final memory. -/
theorem computes_natMul_small {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue, ids.product].Nodup)
    (isScalarTarget : ExternalTarget program (function (objectPointer headerIds) limit ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime
      (function (objectPointer headerIds) limit ids) ids.unbox (objectPointer headerIds))
    (boxTarget : CallTarget program (function (objectPointer headerIds) limit ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Nat} (firstSmall : a < 2 ^ 63)
    (secondSmall : b < 2 ^ 63) (productSmall : a * b < 2 ^ 63) :
    Computes program runtime (function (objectPointer headerIds) limit ids)
      [.long (taggedWord a), .long (taggedWord b)] (.long (taggedWord (a * b))) := by
  have boxType : NatToIntClight.bigType (objectPointer headerIds) =
      functionType (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds) := by
    rw [← boxPointer]
    rfl
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord a), .long (taggedWord b)])
    (by simpa [function] using distinct)
    (fun _ member => by
      simp only [function, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps =>
      (reach_natMul distinct isScalarTarget unboxCall isScalar firstSmall secondSmall
        temps).callsReturn ?_
  rintro var' statement pending temps' (⟨rfl, rfl, read⟩ | ⟨-, rfl, -, -, read, rfl⟩)
  · -- `return a1;`
    rw [Nat.zero_mul]
    refine .tail fun memory => ?_
    first
      | (simp [execStmt?, read] <;> rfl)
      | (simp only [execStmt?, read, Option.bind_some] <;> rfl)
  -- `return lean_box(r);`
  rw [ite_eq_left_of_eq_true _ _ (eq_true productSmall)]
  have boxed := Bool.computes_box (program := program) (runtime := runtime) boxIds
    (UInt64.ofNat (a * b))
  rw [UInt64.toNat_ofNat_of_lt' (by first | omega | (simp only [UInt64.size]; omega))] at boxed
  rw [boxType]
  refine .sequence (.sequence (.next (.call boxTarget (vs := [.long (UInt64.ofNat (a * b))])
    (v := .long (taggedWord (a * b)))
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.product ScalarClight.uint64Type]
        [ScalarClight.uint64Type] = _
      simp only [evalArgs?, read memory, Clight.Expr.typeOf, Option.bind]
      rfl)
    boxed (.next ?_))))
  refine .tail fun memory => ?_
  simp [execStmt?, evalExpr?, TempEnvironment.set]
  rfl

/-- **`lean_nat_mul` on two small `Nat`s whose product overflows, under the contract of
`lean_nat_overflow_mul`.** Under the premises of `reach_natMul`, with `lean_nat_overflow_mul` at
`ids.overflow` the external of its contract in `NatArith.family` (`ExternalTarget`), at a runtime
that includes the contracts of the family at a ghost with the frame law, the call of the Clight1
`lean_nat_mul` from `memory` on the tagged words of every `a < 2 ^ 63` and `b < 2 ^ 63` with
`2 ^ 63 ≤ a * b`, where the ghost admits the contracts in every memory that preserves the blocks
of `memory`, returns a fresh block that the ghost reads in the final memory as `a * b`
(`CallReturnsNat`): the run reaches `return lean_nat_overflow_mul(n1, n2);` with `n1` and `n2`
holding `a` and `b` (`reach_natMul`), and the contract of `lean_nat_overflow_mul` builds the
product. -/
theorem natMul_overflow_callReturn {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue, ids.product].Nodup)
    (isScalarTarget : ExternalTarget program (function (objectPointer headerIds) limit ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime
      (function (objectPointer headerIds) limit ids) ids.unbox (objectPointer headerIds))
    (overflowTarget : ExternalTarget program (function (objectPointer headerIds) limit ids)
      ids.overflow (Contract.NatArith.family.entry .overflowMul).external
      [ScalarClight.uint64Type, ScalarClight.uint64Type] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {a b : Nat} (firstSmall : a < 2 ^ 63) (secondSmall : b < 2 ^ 63)
    (large : 2 ^ 63 ≤ a * b) (memory : Memory.State)
    (admitted : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later) :
    NatArithBig.CallReturnsNat program runtime ghost (function (objectPointer headerIds) limit ids)
      [.long (taggedWord a), .long (taggedWord b)] memory (a * b) := by
  have bound : Source.Model.bound = 2 ^ 63 := rfl
  have firstWord : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt' (by
    first | omega | (simp only [UInt64.size]; omega))
  have secondWord : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' (by
    first | omega | (simp only [UInt64.size]; omega))
  have parameters : (function (objectPointer headerIds) limit ids).parameters =
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)] := rfl
  have byValue : ∀ parameter ∈ (function (objectPointer headerIds) limit ids).parameters,
      ClightSemantics.ByValueType parameter.2 := fun _ member => by
    simp only [parameters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact .pointer _ _
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime (function (objectPointer headerIds) limit ids)
      [.long (taggedWord a), .long (taggedWord b)] memory
      (by simpa [function] using distinct) byValue (by rw [parameters]; rfl)
  -- The fast path up to `return lean_nat_overflow_mul(n1, n2);` (`reach_natMul`).
  obtain ⟨var', statement, pending, temps', reached, stop, frame, run⟩ :=
    (reach_natMul distinct isScalarTarget unboxCall isScalar firstSmall secondSmall
      temps).steps entry
      (.ofFunctionEntry entry byValue ⟨fun _ => rfl, fun _ => rfl, trivial⟩
        member_of_declaredParameterValue?)
  obtain ⟨rfl, -, -⟩ | ⟨-, rfl, firstRead, secondRead, -, statementEq⟩ := stop
  · rw [Nat.zero_mul] at large
    exact absurd large (by decide)
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.mpr large))] at statementEq
  subst statementEq
  -- The call of `lean_nat_overflow_mul` under its contract.
  obtain ⟨result, callMemory, external, returns⟩ :=
    Contract.NatArith.family.call_returns contracts (admitted reached frame.preserves)
      (s := .overflowMul) (arguments := [.long (UInt64.ofNat a), .long (UInt64.ofNat b)])
      (k := a * b)
      ⟨UInt64.ofNat a, UInt64.ofNat b, rfl, by rw [firstWord, bound]; exact firstSmall,
        by rw [secondWord, bound]; exact secondSmall,
        by rw [firstWord, secondWord, bound]; exact large, by rw [firstWord, secondWord]⟩
      trivial
  have outcome : Contract.NatArith.Returns ghost reached .built (a * b) result callMemory :=
    returns
  have back := Contract.NatArith.natOf_of_returns outcome
  obtain ⟨-, rfl, allocation, -, -, count, writable⟩ : Source.Model.bound ≤ a * b ∧
      Contract.Allocates ghost reached ((a * b : Nat) : Int) result callMemory := by
    rcases outcome with ⟨fits, -, -⟩ | big
    · exact absurd large (Nat.not_le.mpr fits)
    · exact big
  have callPreservation : reached.PreservesExistingBlocks callMemory :=
    allocation.preservesExistingBlocks
  have callFrame := frame.preserved callPreservation
  obtain ⟨finalMemory, freeLocals⟩ := callFrame.allocated.freeLocalsExists
    (Memory.functionEntry_localBlocksInjective program runtime entry)
  have notFreed : ∀ range ∈ (clightModel program runtime).blocksOfLocals locals,
      reached.nextBlock ≠ range.1 := by
    intro range member same
    obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
    exact reached.validBlock_ne_nextBlock _ (frame.allocated.blockValid lookup) same.symm
  have freed := callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals
  have reading : ghost.natOf finalMemory (.pointer reached.nextBlock Offset.zero) =
      some (a * b) := by
    have agrees := framed.agrees freed
    simp only [MpzGhost.natOf, ite_true] at back ⊢
    rw [agrees]
    exact back
  refine ⟨_, finalMemory,
    callFrame.preserves.freeList (Memory.functionEntry_blocksOfLocalsFresh program runtime entry)
      freeLocals, reading, fun _ =>
    ⟨reached.nextBlock, rfl, frame.preserves.frontierMonotone, ?_, ?_, ?_⟩, ?_⟩
  · rw [Memory.State.nextBlock_freeList freeLocals]
    exact allocation.freshBlockValid
  · unfold DecRef.CountAt at count ⊢
    rw [← freed.load]
    exact count
  · rw [← freed.validAccess .int32 0 .writable]
    exact writable
  -- `return lean_nat_overflow_mul(n1, n2);`, from the state that `reach_natMul` reaches.
  have overflowSteps : ∀ (caller : Clight.Function) (temporary : Clight.Ident)
      (locals : LocalEnvironment (clightModel program runtime))
      (temps : TempEnvironment (clightModel program runtime))
      (continuation : Continuation (clightModel program runtime)),
      Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
        (.calling (.external (Contract.NatArith.family.entry .overflowMul).external
            [ScalarClight.uint64Type, ScalarClight.uint64Type] (objectPointer headerIds)
            Clight.defaultCallingConvention) [.long (UInt64.ofNat a), .long (UInt64.ofNat b)]
          (.call (some temporary) caller locals temps continuation) reached)
        [runtime.emptyTrace, (clightModel program runtime).emptyTrace]
        (.executing caller .skip continuation locals
          (temps.set temporary (.pointer reached.nextBlock Offset.zero)) callMemory) :=
    fun _ _ _ _ _ => .cons (.externalFunction external) (.cons .returnState (.refl _))
  let overflowFunction :=
    (Laws.globalEnvironment program runtime reached).resolveFunctionMember
      overflowTarget.namesNodup overflowTarget.member locals
      (entry.localAbsent overflowTarget.absent)
  have classifyOverflow : (clightModel program runtime).classifyFunction
      (NatMulClight.overflowType (objectPointer headerIds)) =
        some ([ScalarClight.uint64Type, ScalarClight.uint64Type], objectPointer headerIds,
          Clight.defaultCallingConvention) := rfl
  have arguments : EvalExprList (clightModel program runtime) locals temps' reached
      [.variable ids.firstValue ScalarClight.uint64Type,
        .variable ids.secondValue ScalarClight.uint64Type]
      [ScalarClight.uint64Type, ScalarClight.uint64Type]
      [.long (UInt64.ofNat a), .long (UInt64.ofNat b)] :=
    evalArgs?_sound (frame.evalVar temps')
      (by simp only [evalArgs?, firstRead reached, secondRead reached] <;> rfl)
  have returnCast : (clightModel program runtime).cast (.pointer reached.nextBlock Offset.zero)
      (objectPointer headerIds) (function (objectPointer headerIds) limit ids).returnType
      callMemory = some (.pointer reached.nextBlock Offset.zero) := rfl
  intro caller target callerLocals callerTemps continuation
  obtain ⟨_, prefixSteps⟩ := run (.call (some target) caller callerLocals callerTemps continuation)
  apply Exists.intro
  apply Steps.internal_function _ _ _ _ _ _ _ _ _ entry
  apply prefixSteps.trans
  simp only [IntArithClight.returnCall, pendingContinuation]
  clight_steps [classifyOverflow, overflowFunction.evaluation, overflowFunction.findFunction,
    arguments, overflowSteps, returnCast, freeLocals]

/-- **`lean_nat_mul` on a heap argument, under the contract of the slow path.** The instance of
`NatArithBig.big_callReturn` at the Clight1 `lean_nat_mul` of LP64 with distinct names of the
parameters `a1` and `a2` and the locals `n1`, `n2` and `r`, and the runtime function
`lean_nat_big_mul` (`big .mul`), on a `HeapPair` `x` and `y` that the ghost reads as `a` and `b`:
the ghost reads the result in the final memory as `a * b`. -/
theorem natMul_big_callReturn {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue, ids.product].Nodup)
    (isScalarTarget : ExternalTarget program (function (objectPointer headerIds) limit ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program (function (objectPointer headerIds) limit ids)
      ids.big (Contract.NatArith.family.entry (.big .mul)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} (heap : NatArithBig.HeapPair x y) {a b : Nat}
    (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    NatArithBig.CallReturnsNat program runtime ghost (function (objectPointer headerIds) limit ids)
      [x, y] memory (a * b) :=
  NatArithBig.big_callReturn (op := .mul) rfl rfl rfl (by simpa [function] using distinct)
    isScalarTarget bigTarget isScalar contracts framed heap rfl trivial memory reads

/-- **`lean_nat_mul` on every pair of numbers, under the contracts.** Under the premises of
`computes_natMul_small`, `natMul_overflow_callReturn` and `natMul_big_callReturn`, on every `x`
and `y` that the ghost reads as `a` and `b` in every memory that preserves the blocks of `memory`,
where it also admits the contracts of `NatArith.family`, the call of the Clight1 `lean_nat_mul`
returns a value that the ghost reads in the final memory as `a * b` (`CallReturnsNat`): two tagged
words return the tagged product when it is below `2 ^ 63` and call `lean_nat_overflow_mul`
otherwise; every other pair is a `HeapPair` and calls `lean_nat_big_mul`. -/
theorem natMul_callReturn {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue, ids.product].Nodup)
    (isScalarTarget : ExternalTarget program (function (objectPointer headerIds) limit ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime
      (function (objectPointer headerIds) limit ids) ids.unbox (objectPointer headerIds))
    (boxTarget : CallTarget program (function (objectPointer headerIds) limit ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (overflowTarget : ExternalTarget program (function (objectPointer headerIds) limit ids)
      ids.overflow (Contract.NatArith.family.entry .overflowMul).external
      [ScalarClight.uint64Type, ScalarClight.uint64Type] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program (function (objectPointer headerIds) limit ids)
      ids.big (Contract.NatArith.family.entry (.big .mul)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Nat} (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    NatArithBig.CallReturnsNat program runtime ghost (function (objectPointer headerIds) limit ids)
      [x, y] memory (a * b) := by
  obtain ⟨-, readX, readY⟩ := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  rcases NatArithBig.tagged_or_heapPair readX readY with ⟨fa, fb, rfl, rfl⟩ | heap
  · by_cases small : a * b < 2 ^ 63
    · obtain ⟨finalMemory, preservation, run⟩ :=
        (computes_natMul_small boxIds distinct isScalarTarget unboxCall boxTarget boxPointer
          isScalar fa fb small).callReturn memory
      exact ⟨_, finalMemory, preservation, MpzGhost.natOf_taggedWord _ _ small,
        fun large => absurd small (Nat.not_lt.mpr large), run⟩
    · exact natMul_overflow_callReturn distinct isScalarTarget unboxCall overflowTarget isScalar
        contracts framed fa fb (Nat.not_lt.mp small) memory
        fun later preserved => (reads later preserved).1
  · exact natMul_big_callReturn distinct isScalarTarget bigTarget isScalar contracts framed heap
      memory reads

end CertiLean.Tactic.Header.NatMul
