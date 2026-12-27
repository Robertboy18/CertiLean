/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.ArithBig
public import CertiLean.Runtime.Header.Inline.Nat.BitwiseDefinitions

/-!
# `lean_nat_land` and `lean_nat_lor`: the small path and the calls under the contracts

The Clight1 `lean_nat_land` and `lean_nat_lor` (`NatArithClight.TaggedBitwise.function`,
lean.h:1853-1859 and :1861-1867, behind the externs `Nat.land` and `Nat.lor`), for both
operations at once:

* `TaggedBitwise.fastPath_tagged`: the `size_t` `&` and `|` of the tagged words of `a < 2 ^ 63`
  and `b < 2 ^ 63` are the tagged words of `a &&& b` and `a ||| b` (the fast path of the contract
  family `Contract.Nat.Arith` at the operation), as both low bits are `1`.
* `computes_natBitwise_small`: run by the concrete model on the tagged words of every `a < 2 ^ 63`
  and `b < 2 ^ 63`, the function has an execution returning the tagged word of `a &&& b` or
  `a ||| b`, without a call of `lean_box` or `lean_unbox`: the C text returns
  `(lean_object *)((size_t)a1 & (size_t)a2)` or `|`. It holds at every runtime that includes the
  adapted `lean_is_scalar` and in every program in which `lean_is_scalar` is that adapted
  external. The slow path is not called.
* `natBitwise_callReturn`: every pair of values that the ghost of the contracts reads as numbers
  takes one of the two paths, so the call returns a value that the ghost reads as
  `op.contract.apply a b` (`CallReturnsNat`): two tagged words by `computes_natBitwise_small`,
  every heap argument (`NatArithBig.HeapPair`) by the instance of `NatArithBig.big_callReturn` at
  the function.

These cover all programs with these call targets, not one example.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatBitwise

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.NatSubClight (Identifiers)
open CertiLean.EmitC.NatArithClight (TaggedBitwise)
open CertiLean.Tactic.Header.NatArithBig (CallReturnsNat big_callReturn)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

/-- The operation of the contract family `Contract.Nat.Arith` that a bitwise function
implements: `Contract.NatArith.apply` at it is the Lean meaning of the function (`a &&& b`,
`a ||| b`), and `Contract.NatArith.symbol` at it is its slow path. -/
def _root_.CertiLean.EmitC.NatArithClight.TaggedBitwise.contract :
    TaggedBitwise → Contract.NatArith
  | .land => .land
  | .lor => .lor

/-- **The fast path on two tagged words.** The fast path of the contract of `op` on the tagged
words of `a < 2 ^ 63` and `b < 2 ^ 63`, the `size_t` `&` or `|` of the two words, is the tagged
word of `op.contract.apply a b`. -/
theorem _root_.CertiLean.EmitC.NatArithClight.TaggedBitwise.fastPath_tagged (op : TaggedBitwise)
    {a b : Nat} (fa : a < Source.Model.bound) (fb : b < Source.Model.bound) :
    op.contract.fastPath (taggedWord a) (taggedWord b) =
      some (taggedWord (op.contract.apply a b)) := by
  rw [Contract.NatArith.fastPath_tagged _ fa fb]
  apply ite_eq_left
  cases op
  · exact Nat.lt_of_le_of_lt Nat.and_le_left fa
  · exact Nat.or_lt_two_pow fa fb

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_nat_land` and `lean_nat_lor` on two small `Nat`s.** In every program whose
`lean_is_scalar` at `ids.isScalar` is the adapted external (`ExternalTarget`), at every runtime
that includes the adapted `lean_is_scalar`, the Clight1 `lean_nat_land` or `lean_nat_lor` (`op`,
`NatArithClight.TaggedBitwise.function`, lean.h:1853-1859, :1861-1867) over the `lean_object *`
of `headerIds` has an execution returning, on the tagged words of every `a < 2 ^ 63` and
`b < 2 ^ 63`, the tagged word of `a &&& b` or `a ||| b` (`op.contract.apply a b`), when its
parameters `a1` and `a2` differ. Its slow path is not called. The statement is `Computes`: for
every initial memory there exists a final memory preserving its existing blocks such that, for
every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem computes_natBitwise_small (op : TaggedBitwise) {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers} (distinct : ids.first ≠ ids.second)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Nat} (firstSmall : a < 2 ^ 63)
    (secondSmall : b < 2 ^ 63) :
    Computes program runtime (op.function (objectPointer headerIds) ids)
      [.long (taggedWord a), .long (taggedWord b)]
      (.long (taggedWord (op.contract.apply a b))) := by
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
      have different : decide (ids.first = ids.second) = false := decide_eq_false distinct
      simp only [declaredParameterValue?, List.zip_cons_cons, List.zip_nil_left,
        List.find?_cons, different, Bool.false_and, decide_true, Bool.true_and,
        NatCompare.objectPointerType_declarationTypeBEq, Option.map_some]
    exact reads _ _
  have evaluated : ∀ memory, (clightModel program runtime).binary op.operation
      (.long (taggedWord a)) ScalarClight.uint64Type (.long (taggedWord b))
      ScalarClight.uint64Type memory = some (.long (taggedWord (op.contract.apply a b))) := by
    intro memory
    show _ = Option.map Value.long (some (taggedWord (op.contract.apply a b)))
    rw [← op.fastPath_tagged firstSmall secondSmall]
    cases op <;> rfl
  have toWord : ∀ memory (w : UInt64), (clightModel program runtime).cast (.long w)
      (objectPointer headerIds) ScalarClight.uint64Type memory = some (.long w) :=
    fun _ _ => rfl
  have toPointer : ∀ memory (w : UInt64), (clightModel program runtime).cast (.long w)
      ScalarClight.uint64Type (objectPointer headerIds) memory = some (.long w) :=
    fun _ _ => rfl
  have samePointer : ∀ memory (w : UInt64), (clightModel program runtime).cast (.long w)
      (objectPointer headerIds) (objectPointer headerIds) memory = some (.long w) :=
    fun _ _ => rfl
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord a), .long (taggedWord b)])
    (by simpa [TaggedBitwise.function] using distinct)
    (fun _ member => by
      simp only [TaggedBitwise.function, List.mem_cons, List.not_mem_nil, or_false] at member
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
  refine .sequence (.next (.tail fun memory => ?_))
  simp only [execStmt?, evalExpr?, firstRead, secondRead, Clight.Expr.typeOf, toWord,
    Option.bind, evaluated memory, toPointer, TaggedBitwise.function, samePointer]
  rfl

/-- **`lean_nat_land` and `lean_nat_lor` on every pair of numbers, under the contracts.** In every
program that satisfies the premises of `computes_natBitwise_small` and whose slow path at `ids.big`
is the external of the contract of `big op.contract` in `NatArith.family`, at every runtime that
includes the contracts of the family at a ghost with the frame law, on every `x` and `y`
that the ghost reads as `a` and `b` in every memory that preserves the blocks of `memory`, where
it also admits the contracts, the call of the Clight1 function of `op` returns a value that the
ghost reads in the final memory as `op.contract.apply a b`. Two tagged words take the fast path,
whose result is below `2 ^ 63`; every other pair is a `HeapPair` and calls the slow path. -/
theorem natBitwise_callReturn (op : TaggedBitwise) {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers} (distinct : ids.first ≠ ids.second)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program (op.function (objectPointer headerIds) ids)
      ids.big (Contract.NatArith.family.entry (.big op.contract)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Nat} (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    CallReturnsNat program runtime ghost (op.function (objectPointer headerIds) ids) [x, y]
      memory (op.contract.apply a b) := by
  obtain ⟨-, readX, readY⟩ := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  rcases NatArithBig.tagged_or_heapPair readX readY with ⟨fa, fb, rfl, rfl⟩ | heap
  · have small : op.contract.apply a b < Source.Model.bound := by
      cases op
      · exact Nat.lt_of_le_of_lt Nat.and_le_left fa
      · exact Nat.or_lt_two_pow fa fb
    obtain ⟨finalMemory, preservation, run⟩ :=
      (computes_natBitwise_small op distinct isScalarTarget isScalar fa fb).callReturn memory
    exact ⟨_, finalMemory, preservation, MpzGhost.natOf_taggedWord _ _ small,
      fun large => absurd small (Nat.not_lt.mpr large), run⟩
  · exact big_callReturn rfl rfl rfl (by simpa [TaggedBitwise.function] using distinct)
      isScalarTarget bigTarget isScalar contracts framed heap (by cases op <;> rfl)
      (by cases op <;> trivial) memory reads

end CertiLean.Tactic.Header.NatBitwise
