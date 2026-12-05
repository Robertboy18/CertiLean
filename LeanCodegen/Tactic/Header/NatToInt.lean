/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.CallSite
import LeanCodegen.Runtime.Contract.IntOfNat
import LeanCodegen.Tactic.Header.Unbox

/-!
# `lean_nat_to_int` returns a small tagged word, at a runtime with only the `lean_is_scalar` layer

`computes_natToInt_small` states that the Clight1 `lean_nat_to_int`
(`NatToIntClight.clight1NatToIntFunction`, lean.h:1879-1889, behind the extern `Int.ofNat`), run by
the concrete model on the tagged word `taggedWord n` of `n < 2 ^ 31` (the scalar object of `n`),
returns that word, at every runtime that includes the adapted `lean_is_scalar`
(`IsScalarRuntimeLayer.Includes`) and in every program in which `lean_is_scalar` is that adapted
external and `lean_unbox` is the inline header's internal body (`Clight1Header.unboxFunction`).
Neither the contract of `lean_unbox` nor that of `lean_big_size_t_to_int` is assumed: the call of
`lean_unbox` is the header's body by `Unbox.computes_unbox`, and `lean_big_size_t_to_int` is not
called, as the test `v <= LEAN_MAX_SMALL_INT` holds below `2 ^ 31`
(`Contract.IntOfNat.unsignedLessEqual_ofNat`). The premises that stay are the runtime premise
`IsScalarRuntimeLayer.Includes runtime` and the two call targets of the program. The theorem is the
small branch only (no heap object, no `n ≥ 2 ^ 31`), and no certify route uses it yet, so it adds
no `certified_decide` coverage.

The proof runs the body by `computes_of_callsReturn_reader` at the reader
`declaredParameterValue?` (the parameter `a` is a `lean_object *`): the call of `lean_is_scalar`
by `CallsReturn.external`, the call of `lean_unbox` by `CallsReturn.call`, the assignment of the
local `v` by `CallsReturn.assign`, and the rest (the `LEAN_MAX_SMALL_INT` conditional, the test
and `return a`) by `execStmt?`. `Runtime.Contract.IntOfNat.tagged_callReturn` is the same run
under the contracts of the external `lean_unbox` and `lean_big_size_t_to_int`.
-/

namespace LeanCodegen.Tactic.Header.NatToInt

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.NatToIntClight (clight1NatToIntFunction Identifiers)

/-- **`lean_nat_to_int` on a small tagged word.** In every program whose `lean_is_scalar` at
`ids.isScalar` is the adapted external (`ExternalTarget`) and whose `lean_unbox` at `ids.unbox` is
the inline header's body `Clight1Header.unboxFunction headerIds` (`CallTarget`), at every runtime
that includes the adapted `lean_is_scalar`, the Clight1 `lean_nat_to_int` over the `lean_object *`
of `headerIds` returns its argument `taggedWord n` for every `n < 2 ^ 31`, when its parameter `a`
and its local `v` differ. -/
theorem computes_natToInt_small {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    (argument_ne_value : ids.argument ≠ ids.value)
    (isScalarTarget : ExternalTarget program
      (clight1NatToIntFunction (InlineHeaderClight.objectPointerType headerIds) ids) ids.isScalar
      AdaptedHeader.isScalar [InlineHeaderClight.objectPointerType headerIds]
      AdaptedHeader.uint8Type Clight.defaultCallingConvention)
    (unboxTarget : CallTarget program
      (clight1NatToIntFunction (InlineHeaderClight.objectPointerType headerIds) ids) ids.unbox
      (Clight1Header.unboxFunction headerIds))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {n : Nat} (small : n < 2 ^ 31) :
    Computes program runtime
      (clight1NatToIntFunction (InlineHeaderClight.objectPointerType headerIds) ids)
      [.long (taggedWord n)] (.long (taggedWord n)) := by
  have unboxed : taggedWord n >>> 1 = UInt64.ofNat n :=
    Contract.OfNat.taggedWord_shiftRight (by omega)
  have sameType : Program.declarationTypeBEq (InlineHeaderClight.objectPointerType headerIds)
      (InlineHeaderClight.objectPointerType headerIds) = true := by
    simp [Program.declarationTypeBEq, InlineHeaderClight.objectPointerType,
      ProjectionHeaderClight.objectPointerType, ProjectionHeaderClight.objectType]
  have argumentRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.argument, InlineHeaderClight.objectPointerType headerIds)] [.long (taggedWord n)]
      ids.argument (InlineHeaderClight.objectPointerType headerIds) = some (.long (taggedWord n)) :=
    declaredParameterValue?_cons_self [] [] sameType
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? [(ids.argument, InlineHeaderClight.objectPointerType headerIds)]
      [.long (taggedWord n)])
    (by simpa [clight1NatToIntFunction] using argument_ne_value)
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  refine .sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, argumentRead]; rfl)
    (fun memory => ⟨_, memory, .refl memory,
      isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd n))⟩) (.next ?_))))
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]) (fun _ => rfl) ?_
  refine .sequence (.sequence (.sequence (.next (.call unboxTarget
    (fun memory => by
      show evalArgs? _ _ _ _
        [.variable ids.argument (InlineHeaderClight.objectPointerType headerIds)]
        [InlineHeaderClight.objectPointerType headerIds] = _
      simp only [evalArgs?, evalExpr?, argumentRead]; rfl)
    (Unbox.computes_unbox headerIds (taggedWord n)) (.next ?_)))))
  refine .assign (u := .long (taggedWord n >>> 1)) (v := .long (taggedWord n >>> 1))
    (by simp [clight1NatToIntFunction]) rfl
    (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) (.next ?_)
  refine .tail fun memory => ?_
  obtain ⟨wordSize, wordSizeComparison, wordSizeTrue⟩ : ∃ wordSize,
      (clightModel program runtime).binary .equal
          ((clightModel program runtime).sizeValue
            ((clightModel program runtime).sizeOf (.pointer .void Clight.noAttr)))
          ScalarClight.uint64Type ((clightModel program runtime).intValue (UInt32.ofNat 8))
          ScalarClight.signedIntType memory = some wordSize ∧
        (clightModel program runtime).boolValue wordSize ScalarClight.signedIntType memory =
          some true :=
    ⟨_, rfl, rfl⟩
  obtain ⟨bound, boundCast, compare⟩ : ∃ bound,
      (clightModel program runtime).cast
          ((clightModel program runtime).intValue (UInt32.ofNat 2147483647))
          ScalarClight.signedIntType ScalarClight.signedIntType memory = some bound ∧
      (clightModel program runtime).binary .lessEqual (.long (UInt64.ofNat n))
          ScalarClight.uint64Type bound ScalarClight.signedIntType memory =
        some (Scalar.valueOfBool
          (Word64.unsignedLessEqual (UInt64.ofNat n) (UInt64.ofNat 2147483647))) :=
    ⟨_, rfl, rfl⟩
  have byValue : scalarTypeBEq ScalarClight.uint64Type ScalarClight.uint64Type = true := rfl
  have testValue : (clightModel program runtime).boolValue
      (Scalar.valueOfBool (Word64.unsignedLessEqual (UInt64.ofNat n) (UInt64.ofNat 2147483647)))
      ScalarClight.signedIntType memory = some true := by
    rw [Contract.IntOfNat.unsignedLessEqual_ofNat (by omega), decide_eq_true small]
    rfl
  simp only [NatToIntClight.boundStatement, NatToIntClight.returnArgument,
    Clight.Statement.makeSeq, Clight.Statement.makeSeqFrom, execStmt?, evalExpr?,
    NatToIntClight.intMaximum, NatCompareClight.wordSizeTest, Clight.Expr.typeOf,
    wordSizeComparison, wordSizeTrue, boundCast, byValue, setVariable, TempEnvironment.set,
    unboxed, compare, testValue, argument_ne_value, argumentRead, clight1NatToIntFunction,
    ↓reduceIte, Option.bind_some, Option.map_some]
  rfl

end LeanCodegen.Tactic.Header.NatToInt
