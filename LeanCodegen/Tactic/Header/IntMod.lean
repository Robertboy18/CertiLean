/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.IntModDefinitions
import LeanCodegen.Tactic.Header.IntEmod

/-!
# `lean_int_mod` on small `Int`s: its header row

The 64-bit fast path of `lean_int_mod` (lean.h:1978-1987, Lean 4.35.0, behind the extern
`Int.tmod`) on two scalar objects:

```c
int64_t v1 = lean_scalar_to_int64(a1);
int64_t v2 = lean_scalar_to_int64(a2);
if (v2 == 0)
    return a1;
else
    return lean_int64_to_int(v1 % v2);
```

It is the fast path of `lean_int_emod` without the correction, so it reuses that word arithmetic
(`Tactic.Header.IntEmod`: `rem?_ofNat_emod`, `tmod_bounds`, `equal_zero_ofNat_emod`):

* `tmod_small`: `Int.tmod a b` is small for every `a` and every small `b ≠ 0`;
* `rem?_ofNat_tmod`: the C remainder `v1 % v2` of the `int64_t` words of a small `a` and a small
  `b ≠ 0` is the word of `Int.tmod a b`;
* `computes_intTmod_small`: the Clight1 body of `lean_int_mod`
  (`IntArithClight.clight1IntModFunction` of `Runtime.Header.Inline.IntModDefinitions`) has an
  execution returning, on the scalar objects of every small `a` and every small `b`, `b = 0`
  included, the scalar object of `Int.tmod a b`, in every program that provides the callees it
  reaches on LP64 (`Computes`: for every initial memory there exists a final memory preserving its
  existing blocks such that, for every continuation, some finite execution returns the stated value
  to `continuation.callContinuation` in that final memory; it says nothing about the other
  executions).

The row is a statement about that one Clight1 function. No dispatcher node calls it and
`ToClight.intArithDefinitions` does not lower it, so no generated program reaches it.
-/

namespace LeanCodegen.Tactic.Header.IntArith

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Source.Model (IntSmall)

/-- `Int.tmod a b` is small for every `a` and every small `b ≠ 0`: `|a.tmod b| < |b| ≤ 2 ^ 31`. -/
theorem tmod_small {a b : Int} (secondSmall : IntSmall b) (nonzero : b ≠ 0) :
    IntSmall (a.tmod b) := by
  have bounds := tmod_bounds (a := a) nonzero
  unfold IntSmall at *
  omega

/-- **The remainder of `lean_int_mod` on small `Int`s.** The C remainder `v1 % v2` of two
`int64_t` (`Word64.rem?` at `.signed`) of the words of a small `a` and a small `b ≠ 0` is defined
and is the word of `Int.tmod a b`. -/
theorem rem?_ofNat_tmod {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (nonzero : b ≠ 0) :
    Word64.rem? .signed (UInt64.ofNat (a % 2 ^ 64).toNat) (UInt64.ofNat (b % 2 ^ 64).toNat) =
      some (UInt64.ofNat ((a.tmod b) % 2 ^ 64).toNat) := by
  obtain ⟨r, defined, value⟩ := rem?_ofNat_emod firstSmall secondSmall nonzero
  rw [defined]
  congr 1
  apply UInt64.toBitVec_inj.mp
  apply BitVec.toInt_inj.mp
  rw [value, toInt_ofNat_emod (tmod_small (a := a) secondSmall nonzero)]

/-! ## The header row of `Int.tmod` -/

section Row

open LeanCodegen.CompCert.V318.ClightSemantics
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.IntArithClight (Identifiers ModIdentifiers clight1Int64ToIntFunction
  clight1IntModFunction)
open LeanCodegen.Source.Model (intPayload)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {headerIds : InlineHeaderClight.Identifiers}

/-- **`lean_int_mod` on two small `Int`s.** At the premises of `computes_intEmod_small` (the adapted
`lean_is_scalar`, `lean_scalar_to_int64` over the inline header's `lean_unbox`, `lean_int64_to_int`
over the Clight1 `lean_box` of LP64, `boxPointer` and the `lean_is_scalar` layer), the Clight1
`lean_int_mod` (`IntArithClight.clight1IntModFunction`, lean.h:1978-2000) has an execution
returning, on the scalar objects of every small `a` and every small `b` (`IntSmall`), `b = 0`
included, the scalar object of `Int.tmod a b`, when the names of its parameters `a1` and `a2` and of
its four locals differ (`names_nodup`). `Computes` gives, for every initial memory, a final memory
preserving its existing blocks such that, for every continuation, some finite execution returns the
stated value to `continuation.callContinuation` in that final memory, and says nothing about the
other executions. In that execution the 64-bit branch runs: it returns `a1` when `b = 0`
(`Int.tmod_zero`), and otherwise `lean_int64_to_int` of the word of `Int.tmod a b`
(`rem?_ofNat_tmod`, `tmod_small`). Neither `lean_scalar_to_int`, `lean_int_to_int` nor the slow path
`lean_int_big_mod` is called, so the row has no premise on them. -/
theorem computes_intTmod_small {ids : Identifiers} {m : ModIdentifiers}
    {scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (names_nodup :
      [ids.first, ids.second, m.longFirst, m.longSecond, m.intFirst, m.intSecond].Nodup)
    (isScalarTarget : ExternalTarget program
      (clight1IntModFunction (objectPointer headerIds) ids m) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToInt64Target : CallTarget program
      (clight1IntModFunction (objectPointer headerIds) ids m) ids.scalarToInt64
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType))
    (unboxTarget : CallTarget program
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType) scalarUnbox
      (Clight1Header.unboxFunction headerIds))
    (int64ToIntTarget : CallTarget program
      (clight1IntModFunction (objectPointer headerIds) ids m) ids.int64ToInt
      (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Int} (firstSmall : IntSmall a)
    (secondSmall : IntSmall b) :
    Computes program runtime (clight1IntModFunction (objectPointer headerIds) ids m)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      (.long (taggedWord (intPayload (a.tmod b)))) := by
  have first_ne_second : ids.first ≠ ids.second := fun same => by simp [same] at names_nodup
  have first_ne_v1 : ids.first ≠ m.longFirst := fun same => by simp [same] at names_nodup
  have first_ne_v2 : ids.first ≠ m.longSecond := fun same => by simp [same] at names_nodup
  have second_ne_v1 : ids.second ≠ m.longFirst := fun same => by simp [same] at names_nodup
  have v1_ne_v2 : m.longFirst ≠ m.longSecond := fun same => by simp [same] at names_nodup
  have longType : scalarTypeBEq ScalarClight.signedLongType ScalarClight.signedLongType = true :=
    rfl
  have firstRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      ids.first (objectPointer headerIds) = some (.long (taggedWord (intPayload a))) :=
    declaredParameterValue?_cons_self _ _
      (NatCompare.objectPointerType_declarationTypeBEq headerIds)
  have secondRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      ids.second (objectPointer headerIds) = some (.long (taggedWord (intPayload b))) := by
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
  obtain ⟨x, firstWord⟩ : ∃ x, UInt64.ofNat (a % 2 ^ 64).toNat = x := ⟨_, rfl⟩
  obtain ⟨y, secondWord⟩ : ∃ y, UInt64.ofNat (b % 2 ^ 64).toNat = y := ⟨_, rfl⟩
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))])
    (by first | exact names_nodup | simpa [clight1IntModFunction] using names_nodup)
    (fun _ member => by
      simp only [clight1IntModFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  -- `lean_is_scalar(a1) && lean_is_scalar(a2)` (`scalarsStatement`), as in
  -- `computes_intBinary_small` and `computes_intEmod_small`.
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
  -- `sizeof(void *) == 8`.
  refine .sequence (.next ?_)
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true) (fun _ => rfl)
    (fun _ => rfl) ?_
  -- `v1 = lean_scalar_to_int64(a1)`.
  refine .sequence (.sequence (.sequence (.next (.call scalarToInt64Target (v := .long x)
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.first (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, firstRead]; rfl)
    (by
      rw [← firstWord, ← Contract.OfNat.scalarToInt64_taggedWord firstSmall]
      exact computes_scalarToInt64 unboxTarget _)
    (.next (.assign (u := .long x) (v := .long x) (by simp [clight1IntModFunction]) longType
      (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) (.next ?_)))))))
  -- `v2 = lean_scalar_to_int64(a2)`.
  refine .sequence (.sequence (.sequence (.next (.call scalarToInt64Target (v := .long y)
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.second (objectPointer headerIds)]
        [objectPointer headerIds] = _
      first
        | (simp only [evalArgs?, evalExpr?, setVariable, second_ne_v1, ↓reduceIte, secondRead]
           <;> rfl)
        | (simp [evalArgs?, evalExpr?, setVariable, second_ne_v1, secondRead]))
    (by
      rw [← secondWord, ← Contract.OfNat.scalarToInt64_taggedWord secondSmall]
      exact computes_scalarToInt64 unboxTarget _)
    (.next (.assign (u := .long y) (v := .long y) (by simp [clight1IntModFunction]) longType
      (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) (.next ?_)))))))
  -- `if (v2 == 0)`.
  refine .sequence (.next ?_)
  by_cases zero : b = 0
  · have equalTrue : Word64.equal y (Word32.toLong .signed (UInt32.ofNat 0)) = true := by
      rw [← secondWord, equal_zero_ofNat_emod secondSmall] <;> exact decide_eq_true zero
    have result : a.tmod b = a := by rw [zero, Int.tmod_zero]
    rw [result]
    refine .ifThenElse
      (u := Scalar.valueOfBool (Word64.equal y (Word32.toLong .signed (UInt32.ofNat 0))))
      (decision := true)
      (fun _ => by
        first
          | (simp only [evalExpr?, setVariable, ↓reduceIte, longType] <;> rfl)
          | (simp [evalExpr?, setVariable, longType] <;> rfl))
      (fun _ => by rw [equalTrue] <;> rfl) ?_
    -- `return a1`.
    refine .sequence (.next ?_)
    refine .tail fun memory => ?_
    first
      | (simp [execStmt?, evalExpr?, setVariable, first_ne_v2, first_ne_v1, firstRead] <;> rfl)
      | (simp only [execStmt?, evalExpr?, setVariable, first_ne_v2, first_ne_v1, ↓reduceIte,
          firstRead] <;> rfl)
  · have equalFalse : Word64.equal y (Word32.toLong .signed (UInt32.ofNat 0)) = false := by
      rw [← secondWord, equal_zero_ofNat_emod secondSmall] <;> exact decide_eq_false zero
    have word := rem?_ofNat_tmod firstSmall secondSmall zero
    rw [firstWord, secondWord] at word
    have modulo : ∀ memory, (clightModel program runtime).binary .mod (.long x)
        ScalarClight.signedLongType (.long y) ScalarClight.signedLongType memory =
          some (.long (UInt64.ofNat ((a.tmod b) % 2 ^ 64).toNat)) := by
      intro memory
      first
        | (show Option.map _ (Word64.rem? .signed x y) = _
           rw [word] <;> rfl)
        | (have remainder : (clightModel program runtime).binary .mod (.long x)
              ScalarClight.signedLongType (.long y) ScalarClight.signedLongType memory =
                (Word64.rem? .signed x y).map (fun word => .long word) := rfl
           rw [remainder, word] <;> rfl)
    refine .ifThenElse
      (u := Scalar.valueOfBool (Word64.equal y (Word32.toLong .signed (UInt32.ofNat 0))))
      (decision := false)
      (fun _ => by
        first
          | (simp only [evalExpr?, setVariable, ↓reduceIte, longType] <;> rfl)
          | (simp [evalExpr?, setVariable, longType] <;> rfl))
      (fun _ => by rw [equalFalse] <;> rfl) ?_
    -- `return lean_int64_to_int(v1 % v2)`, at the word of `a.tmod b`.
    refine .sequence (.sequence (.next (.call int64ToIntTarget
      (vs := [.long (UInt64.ofNat ((a.tmod b) % 2 ^ 64).toNat)])
      (fun memory => by
        show evalArgs? _ _ _ _ [.binary .mod (.variable m.longFirst ScalarClight.signedLongType)
            (.variable m.longSecond ScalarClight.signedLongType) ScalarClight.signedLongType]
          [ScalarClight.signedLongType] = _
        first
          | (simp only [evalArgs?, evalExpr?, setVariable, v1_ne_v2, ↓reduceIte, longType,
              Clight.Expr.typeOf, modulo]; done)
          | (simp only [evalArgs?, evalExpr?, setVariable, v1_ne_v2, ↓reduceIte, longType,
              Clight.Expr.typeOf, modulo] <;> rfl)
          | (simp [evalArgs?, evalExpr?, setVariable, v1_ne_v2, longType, modulo]; done)
          | (simp [evalArgs?, evalExpr?, setVariable, v1_ne_v2, longType, modulo] <;> rfl))
      (computes_int64ToInt_small boxIds boxTarget boxPointer (tmod_small (a := a) secondSmall zero))
      (.next ?_))))
    refine .tail fun memory => ?_
    simp [execStmt?, evalExpr?, TempEnvironment.set] <;> rfl

end Row

end LeanCodegen.Tactic.Header.IntArith
