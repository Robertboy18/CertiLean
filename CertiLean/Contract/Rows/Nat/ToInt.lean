/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.IntOfNat
public import CertiLean.Contract.Rows.Unbox
public import CertiLean.Contract.Rows.UnboxCall
public import CertiLean.Runtime.Header.Inline.CallSite

/-!
# `lean_nat_to_int` returns a small tagged word, at a runtime with the `lean_is_scalar` layer

`computes_natToInt_small_of` states that the Clight1 `lean_nat_to_int` over every pointer type
`.pointer element attr`, run on the tagged word `taggedWord n` of `n < 2 ^ 31`, returns that word
at every runtime that includes the adapted `lean_is_scalar`, in every program whose `lean_unbox`
is either header's (`Unbox.UnboxCall`): the inline header's internal body, or the external of
the contract header at a runtime that includes the contracts of the registry. The second is the
`lean_nat_to_int` of `ToClight.natToIntDefinitions` under the LP64 header, whose `lean_unbox` is
external. `computes_natToInt_small` is its instance at the inline header's body.

`computes_natToInt_small` states that the Clight1 `lean_nat_to_int`
(`NatToIntClight.clight1NatToIntFunction`, lean.h:1977-1987, behind the extern `Int.ofNat`), run by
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

@[expose] public section

namespace CertiLean.Tactic.Header.NatToInt

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.NatToIntClight (clight1NatToIntFunction Identifiers)

/-- **`lean_nat_to_int` on a small tagged word, at either `lean_unbox`.** In every program whose
`lean_is_scalar` at `ids.isScalar` is the adapted external (`ExternalTarget`) and whose
`lean_unbox` at `ids.unbox` is either header's (`Unbox.UnboxCall`: the inline header's body, or
the external `Contract.unboxEntry.external` at a runtime that includes the contracts of the
registry), at every runtime that includes the adapted `lean_is_scalar`, the Clight1
`lean_nat_to_int` over the pointer type `.pointer element attr` returns its argument
`taggedWord n` for every `n < 2 ^ 31`, when its parameter `a` and its local `v` differ and the
pointer type matches itself (`Program.declarationTypeBEq`). -/
theorem computes_natToInt_small_of {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {ids : Identifiers} {element : Clight.CType}
    {attr : Clight.Attr}
    (sameType : Program.declarationTypeBEq (.pointer element attr) (.pointer element attr) = true)
    (argument_ne_value : ids.argument ≠ ids.value)
    (isScalarTarget : ExternalTarget program
      (clight1NatToIntFunction (.pointer element attr) ids) ids.isScalar
      AdaptedHeader.isScalar [.pointer element attr]
      AdaptedHeader.uint8Type Clight.defaultCallingConvention)
    (unbox : Unbox.UnboxCall program runtime
      (clight1NatToIntFunction (.pointer element attr) ids) ids.unbox (.pointer element attr))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {n : Nat} (small : n < 2 ^ 31) :
    Computes program runtime (clight1NatToIntFunction (.pointer element attr) ids)
      [.long (taggedWord n)] (.long (taggedWord n)) := by
  have unboxed : taggedWord n >>> 1 = UInt64.ofNat n :=
    Contract.OfNat.taggedWord_shiftRight (by omega)
  have argumentRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.argument, .pointer element attr)] [.long (taggedWord n)]
      ids.argument (.pointer element attr) = some (.long (taggedWord n)) :=
    declaredParameterValue?_cons_self [] [] sameType
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? [(ids.argument, .pointer element attr)]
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
  refine .sequence (.sequence (.sequence (.next (unbox.callsReturn
    (fun memory => by
      show evalArgs? _ _ _ _
        [.variable ids.argument (.pointer element attr)]
        [.pointer element attr] = _
      simp only [evalArgs?, evalExpr?, argumentRead]; rfl)
    (.next ?_)))))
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
          (FixedWord.unsignedLessEqual (UInt64.ofNat n) (UInt64.ofNat 2147483647))) :=
    ⟨_, rfl, rfl⟩
  have byValue : scalarTypeBEq ScalarClight.uint64Type ScalarClight.uint64Type = true := rfl
  have testValue : (clightModel program runtime).boolValue
      (Scalar.valueOfBool (FixedWord.unsignedLessEqual (UInt64.ofNat n) (UInt64.ofNat 2147483647)))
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

/-- **`lean_nat_to_int` on a small tagged word.** In every program whose `lean_is_scalar` at
`ids.isScalar` is the adapted external (`ExternalTarget`) and whose `lean_unbox` at `ids.unbox` is
the inline header's body `Clight1Header.unboxFunction headerIds` (`CallTarget`), at every runtime
that includes the adapted `lean_is_scalar`, the Clight1 `lean_nat_to_int` over the `lean_object *`
of `headerIds` returns its argument `taggedWord n` for every `n < 2 ^ 31`, when its parameter `a`
and its local `v` differ: `computes_natToInt_small_of` at `Unbox.UnboxCall.internal`. -/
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
      [.long (taggedWord n)] (.long (taggedWord n)) :=
  computes_natToInt_small_of
    (by simp [Program.declarationTypeBEq, ObjectHeaderIdentifiers.objectType])
    argument_ne_value isScalarTarget (.internal rfl unboxTarget) isScalar small

end CertiLean.Tactic.Header.NatToInt
