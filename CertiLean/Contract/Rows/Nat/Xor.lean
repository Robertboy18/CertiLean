/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.ArithBig
public import CertiLean.Runtime.Header.Inline.Nat.XorDefinitions

/-!
# `lean_nat_lxor`: the small path

The Clight1 `lean_nat_lxor` (`NatArithClight.xorFunction`, lean.h:1869-1875, behind the extern
`Nat.xor`):

* `computes_natXor_small`: run by the concrete model on the tagged words of every `a < 2 ^ 63`
  and `b < 2 ^ 63`, the function has an execution returning the tagged word of `a ^^^ b`: the C
  text unboxes both words, takes their `size_t` exclusive or (the word of `a ^^^ b`) and boxes
  it with `lean_box`. It holds in every program whose `lean_is_scalar` is the adapted external,
  whose `lean_unbox` is the inline header's body or the contract header's external and whose
  `lean_box` is the Clight1 `lean_box` of LP64, at every runtime that includes the adapted
  `lean_is_scalar`. The slow path is not called.
* `natXor_callReturn`: on every pair of values that the ghost reads as numbers `a` and `b`, under
  the contracts of `Contract.Nat.Arith`, the call returns a value that the ghost reads as
  `a ^^^ b`: two tagged words take the small path, every other pair calls `lean_nat_big_xor`.

These cover all programs with these call targets, not one example.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatXor

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.NatSubClight (Identifiers)
open CertiLean.EmitC.NatArithClight (xorFunction xorSmallStatement)
open CertiLean.Tactic.Header.NatArithBig (CallReturnsNat big_callReturn)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_nat_lxor` on two small `Nat`s.** In every program whose `lean_is_scalar` at
`ids.isScalar` is the adapted external (`ExternalTarget`), whose `lean_unbox` at `ids.unbox` is the
inline header's body or the contract header's external (`Unbox.UnboxCall`) and whose `lean_box` at
`ids.box` is the Clight1 `lean_box` of LP64 over `boxIds` (`CallTarget`), over the
`lean_object *` of `headerIds` and of LP64 (`boxPointer`), at every runtime that includes the
adapted `lean_is_scalar`, the Clight1 `lean_nat_lxor` (`NatArithClight.xorFunction`,
lean.h:1869-1875) has an execution returning, on the tagged words of every `a < 2 ^ 63` and
`b < 2 ^ 63`, the tagged word of `a ^^^ b`, when its parameters `a1` and `a2` differ and its two
unbox temporaries differ. Its slow path `lean_nat_big_xor` is not called. The statement is
`Computes`: for every initial memory there exists a final memory preserving its existing blocks
such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem computes_natXor_small {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (first_ne_second : ids.first ≠ ids.second)
    (unbox_ne : ids.firstUnboxTemporary ≠ ids.secondUnboxTemporary)
    (isScalarTarget : ExternalTarget program (xorFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime (xorFunction (objectPointer headerIds) ids)
      ids.unbox (objectPointer headerIds))
    (boxTarget : CallTarget program (xorFunction (objectPointer headerIds) ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Nat} (firstSmall : a < 2 ^ 63)
    (secondSmall : b < 2 ^ 63) :
    Computes program runtime (xorFunction (objectPointer headerIds) ids)
      [.long (taggedWord a), .long (taggedWord b)] (.long (taggedWord (a ^^^ b))) := by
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
  have firstWord : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have secondWord : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have xorWord : (UInt64.ofNat a ^^^ UInt64.ofNat b).toNat = a ^^^ b := by
    rw [UInt64.toNat_xor, firstWord, secondWord]
  have boxType : NatToIntClight.bigType (objectPointer headerIds) =
      functionType (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds) := by
    rw [← boxPointer]
    rfl
  have boxed := Bool.computes_box (program := program) (runtime := runtime) boxIds
    (UInt64.ofNat a ^^^ UInt64.ofNat b)
  rw [xorWord] at boxed
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord a), .long (taggedWord b)])
    (by simpa [xorFunction] using first_ne_second)
    (fun _ member => by
      simp only [xorFunction, List.mem_cons, List.not_mem_nil, or_false] at member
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
  rw [ite_eq_left rfl, xorSmallStatement, boxType]
  refine .sequence (.sequence (.sequence (.sequence (.next (unboxCall.callsReturn
    (fun memory => by simp only [evalArgs?, evalExpr?, firstRead]; rfl)
    (.next (unboxCall.callsReturn
    (fun memory => by simp only [evalArgs?, evalExpr?, secondRead]; rfl)
    (.next ?_))))))))
  refine .call boxTarget (vs := [.long (UInt64.ofNat a ^^^ UInt64.ofNat b)])
    (v := .long (taggedWord (a ^^^ b)))
    (fun memory => by
      show evalArgs? _ _ _ _ [.binary .xor (.tempVariable ids.firstUnboxTemporary
        ScalarClight.uint64Type) (.tempVariable ids.secondUnboxTemporary ScalarClight.uint64Type)
        ScalarClight.uint64Type] [ScalarClight.uint64Type] = _
      simp only [evalArgs?, evalExpr?, TempEnvironment.set, unbox_ne, ↓reduceIte, firstUnboxed,
        secondUnboxed, Clight.Expr.typeOf, Option.bind]
      rfl)
    boxed (.next (.tail fun memory => ?_))
  simp [execStmt?, evalExpr?, TempEnvironment.set]
  rfl

/-- **`lean_nat_lxor` on every pair of numbers, under the contracts.** In every program that
satisfies the premises of `computes_natXor_small` and whose slow path at `ids.big` is the external
of the contract of `big .xor` in `NatArith.family`, at every runtime that includes the contracts of
the family at a ghost with the frame law, on every `x` and `y` that the ghost reads as `a` and `b`
in every memory that preserves the blocks of `memory`, where it also admits the contracts, the
call of the Clight1 `lean_nat_lxor` returns a value that the ghost reads in the final memory as
`a ^^^ b`. Two tagged words take the small path, whose result is below `2 ^ 63`; every other pair
is a `HeapPair` and calls the slow path. -/
theorem natXor_callReturn {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (first_ne_second : ids.first ≠ ids.second)
    (unbox_ne : ids.firstUnboxTemporary ≠ ids.secondUnboxTemporary)
    (isScalarTarget : ExternalTarget program (xorFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime (xorFunction (objectPointer headerIds) ids)
      ids.unbox (objectPointer headerIds))
    (boxTarget : CallTarget program (xorFunction (objectPointer headerIds) ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (bigTarget : ExternalTarget program (xorFunction (objectPointer headerIds) ids)
      ids.big (Contract.NatArith.family.entry (.big .xor)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Nat} (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    CallReturnsNat program runtime ghost (xorFunction (objectPointer headerIds) ids) [x, y]
      memory (a ^^^ b) := by
  obtain ⟨-, readX, readY⟩ := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  rcases NatArithBig.tagged_or_heapPair readX readY with ⟨fa, fb, rfl, rfl⟩ | heap
  · have small : a ^^^ b < Source.Model.bound := Nat.xor_lt_two_pow fa fb
    obtain ⟨finalMemory, preservation, run⟩ :=
      (computes_natXor_small boxIds first_ne_second unbox_ne isScalarTarget unboxCall boxTarget
        boxPointer isScalar fa fb).callReturn memory
    exact ⟨_, finalMemory, preservation, MpzGhost.natOf_taggedWord _ _ small,
      fun large => absurd small (Nat.not_lt.mpr large), run⟩
  · exact big_callReturn (op := .xor) rfl rfl rfl
      (by simpa [xorFunction] using first_ne_second) isScalarTarget bigTarget isScalar contracts
      framed heap rfl trivial memory reads

end CertiLean.Tactic.Header.NatXor
