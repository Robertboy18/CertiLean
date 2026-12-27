/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.IntArith
public import CertiLean.Contract.Rows.ArrayGet
public import CertiLean.Contract.Rows.UnboxCall

/-!
# The execution of `lean_array_fget_borrowed` on every slot

`ArrayGetClight.fgetBorrowedFunction` is the Clight body of `lean_array_fget_borrowed`
(lean.h:1112-1114), the extern of `Array.getInternalBorrowed`: it unboxes its index with
`lean_unbox` and calls `lean_array_get_core`. This module runs it on an array object pointer and
a boxed index and proves the returned value.

* `UnboxCall.callsReturnFrom`: the call of `lean_unbox` (the inline header's body or the contract
  header's external, `Unbox.UnboxCall`) as a `CallsReturnFrom` step of its caller.
* `callReturnsFrom_fgetBorrowed`: `lean_array_fget_borrowed(a, lean_box(i))` returns the word of
  slot `i` and preserves every existing block, for every object block, every index below
  `Source.Model.bound` whose slot address fits in 64 bits and every slot word that is a pointer
  or a 64-bit integer.
* `callReturnsFrom_fgetBorrowed_of_contract`: every call that the contract
  `Contract.ArrayGetBorrowed` admits, with a pointer or integer slot word, is a call of the
  Clight body that returns the contract's result.

## Scope

The theorems hold for every checked program whose global environment resolves `lean_unbox` to
either header (`Unbox.UnboxCall`) and `lean_array_get_core` and `lean_to_array` to their bodies
(`CallTarget`), and whose `lean_array_object` layout puts `m_data` at byte 24.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.ArrayGet

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.StringSizeClight (toStringFunction)
open CertiLean.EmitC.ArrayGetClight
open CertiLean.Source.Claim (arrayDataOffset)
open CertiLean.Tactic.Header.StringSize (objectPointer_declarationTypeBEq)
open CertiLean.Tactic.Header.Unbox (UnboxCall computes_unbox)

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The LP64 `lean_object *`. -/
local notation "objectPointer" =>
  InitializationHeaderClight.objectPointerType LP64ClightContext.context

/-- **The call of `lean_unbox` as a `CallsReturnFrom` step.** When `identifier` is `lean_unbox`
(`UnboxCall`) and, from every state of `S`, the arguments evaluate to `[.long w]` for some `w`
and every memory that preserves the blocks of the state's memory, with `w >>> 1` in `result`, is
a state of `S'`, the call `result = identifier(args)` at the type `size_t (pointer)`, followed by
`pending`, returns `v` when `skip` followed by `pending` returns `v` from the states of `S'`. -/
theorem _root_.CertiLean.Tactic.Header.Unbox.UnboxCall.callsReturnFrom
    {function : Clight.Function} {identifier : Clight.Ident} {pointer : Clight.CType}
    (unbox : UnboxCall program runtime function identifier pointer)
    {locals : LocalEnvironment (clightModel program runtime)} {result : Clight.Ident}
    {args : List Clight.Expr} {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      TempEnvironment (clightModel program runtime) → Prop}
    {v : (clightModel program runtime).Value}
    (hcall : ∀ memory var temps, S memory var temps → ∃ w : UInt64,
      evalArgs? (clightModel program runtime) var temps memory args [pointer] = some [.long w] ∧
      ∀ finalMemory, memory.PreservesExistingBlocks finalMemory →
        S' finalMemory var (temps.set result (.long (w >>> 1))))
    (hrest : CallsReturnFrom program runtime function locals .skip pending S' v) :
    CallsReturnFrom program runtime function locals
      (.call (some result) (.variable identifier (NatCompareClight.unboxType pointer)) args)
      pending S v := by
  cases unbox with
  | internal pointer_eq target =>
      subst pointer_eq
      refine .call target (fun memory var temps state => ?_) hrest
      obtain ⟨w, hargs, next⟩ := hcall memory var temps state
      obtain ⟨finalMemory, preservation, run⟩ :=
        (computes_unbox (program := program) (runtime := runtime) _ w).callReturnsFrom memory
      exact ⟨[.long w], _, finalMemory, hargs, preservation, run, next _ preservation⟩
  | external target contracts =>
      refine .external target (fun memory var temps state => ?_) hrest
      obtain ⟨w, hargs, next⟩ := hcall memory var temps state
      exact ⟨[.long w], hargs, _, memory, _, .refl memory,
        contracts.exact Contract.unboxEntry_mem_registry ⟨w, rfl, rfl, rfl⟩,
        next _ (.refl memory)⟩

/-- **`lean_array_fget_borrowed` on every slot.** In every program whose `lean_unbox` at
`ids.unbox` is either header's (`Unbox.UnboxCall`), whose `lean_array_get_core` at `ids.getCore`
is `ArrayGetClight.getCoreFunction` and whose `lean_to_array` at `ids.toString` is
`StringSizeClight.toStringFunction` (`CallTarget`s), and whose composite environment places
`m_data` of `lean_array_object` at byte 24 (`dataOffset`), the call of the Clight1
`lean_array_fget_borrowed` (`ArrayGetClight.fgetBorrowedFunction`, lean.h:1112) on a pointer to
offset 0 of a valid block and the boxed index `lean_box(index)` (`taggedWord index`), for every
`index < Source.Model.bound`, returns the pointer or integer word `value` at byte
`arrayDataOffset + 8 * index` of the block, in a memory that preserves the blocks of the calling
memory. -/
theorem callReturnsFrom_fgetBorrowed (ids : Identifiers)
    (unbox : UnboxCall program runtime (fgetBorrowedFunction objectPointer ids) ids.unbox
      objectPointer)
    (getCoreTarget : CallTarget program (fgetBorrowedFunction objectPointer ids) ids.getCore
      (getCoreFunction objectPointer ids))
    (toArrayTarget : CallTarget program (getCoreFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids.toIdentifiers))
    (dataOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.dataMember = some (Offset.ofInt 24, .full))
    (distinctCore : ids.object ≠ ids.index) (distinct : ids.string ≠ ids.index)
    {memory : Memory.State} {block : Block} (valid : memory.validBlock block) {index : Nat}
    (small : index < Source.Model.bound) (fits : arrayDataOffset + 8 * index < 2 ^ 64)
    {value : Value} (word : SlotWord value)
    (slot : memory.load .int64 block ((arrayDataOffset + 8 * index : Nat) : Int) = some value) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (fgetBorrowedFunction objectPointer ids)
        [.pointer block Offset.zero, .long (taggedWord index)] memory finalMemory value := by
  have unboxed : (taggedWord index >>> 1).toNat = index :=
    MpzGhost.taggedWord_shiftRight_toNat small
  let var := declaredParameterValue? (V := (clightModel program runtime).Value)
    [(ids.string, objectPointer), (ids.index, objectPointer)]
    [.pointer block Offset.zero, .long (taggedWord index)]
  have readArray : var ids.string objectPointer = some (.pointer block Offset.zero) :=
    declaredParameterValue?_cons_self _ _ objectPointer_declarationTypeBEq
  have readIndex : var ids.index objectPointer = some (.long (taggedWord index)) := by
    have different : decide (ids.string = ids.index) = false := decide_eq_false distinct
    have key : ∀ {V : Type} (x y : V), declaredParameterValue?
        [(ids.string, objectPointer), (ids.index, objectPointer)] [x, y]
          ids.index objectPointer = some y := by
      intro V x y
      simp only [declaredParameterValue?, List.zip_cons_cons, List.zip_nil_left,
        List.find?_cons, different, Bool.false_and, decide_true, Bool.true_and,
        objectPointer_declarationTypeBEq, Option.map_some]
    exact key _ _
  have derivation : ∀ locals : LocalEnvironment (clightModel program runtime),
      CallsReturnFrom program runtime (fgetBorrowedFunction objectPointer ids) locals
        (fgetBorrowedFunction objectPointer ids).body []
        (fun later var' _ => var' = var ∧ memory.PreservesExistingBlocks later) value := by
    intro locals
    refine .sequence (.sequence (.sequence (.next (unbox.callsReturnFrom
      (S' := fun later var' temps => var' = var ∧ memory.PreservesExistingBlocks later ∧
        temps ids.firstTemporary = some (.long (taggedWord index >>> 1)))
      (fun later var' temps ⟨reader, preservation⟩ => ?_)
      (.next (.call getCoreTarget
        (S' := fun _ _ temps => temps ids.secondTemporary = some value)
        (fun later var' temps ⟨reader, preservation, unboxTemp⟩ => ?_)
        (.next (.tail fun later var' temps temporary => ?_))))))))
    · subst reader
      refine ⟨taggedWord index, ?_, fun final finalPreservation =>
        ⟨rfl, preservation.trans finalPreservation, by
          first
            | exact ite_eq_left_of_eq_true _ _ (eq_self _)
            | (simp only [TempEnvironment.set, ↓reduceIte]; rfl)
            | simp [TempEnvironment.set]⟩⟩
      simp only [evalArgs?, evalExpr?, readIndex]
      rfl
    · subst reader
      obtain ⟨callMemory, callPreservation, call⟩ :=
        callReturnsFrom_getCore ids toArrayTarget dataOffset distinctCore
          (preservation.validBlock valid) (index := taggedWord index >>> 1)
          (by rw [unboxed]; exact fits) word
          (by rw [unboxed, ← preservation.load valid]; exact slot)
      refine ⟨[.pointer block Offset.zero, .long (taggedWord index >>> 1)], _, callMemory, ?_,
        callPreservation, call, ?_⟩
      · show evalArgs? _ _ _ _ [.variable ids.string objectPointer,
          .tempVariable ids.firstTemporary ScalarClight.uint64Type]
          [objectPointer, ScalarClight.uint64Type] = _
        simp only [evalArgs?, evalExpr?, readArray, unboxTemp]
        rfl
      · first
          | exact ite_eq_left_of_eq_true _ _ (eq_self _)
          | (simp only [TempEnvironment.set, ↓reduceIte]; rfl)
          | simp [TempEnvironment.set]
    · simp only [execStmt?, evalExpr?, temporary]
      rcases word with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  obtain ⟨finalMemory, outside, run⟩ := callReturnsFrom_of_callsReturnOwned_at
    (function := fgetBorrowedFunction objectPointer ids)
    (arguments := [.pointer block Offset.zero, .long (taggedWord index)]) (var := var)
    (fun _ => False) (by simp [fgetBorrowedFunction, distinct])
    (fun _ member => by
      simp only [fgetBorrowedFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact .pointer _ _
      · exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ (fun h => .inl (member_of_declaredParameterValue? h))
    memory (fun _ outside => outside.elim) fun {locals _ _} entry =>
      ⟨_, ⟨rfl, Memory.functionEntry_preservesExistingBlocks program runtime entry⟩,
        (derivation locals).callsReturnOwned _⟩
  exact ⟨finalMemory, .mk outside.frontierMonotone fun block valid =>
    outside.agrees block valid not_false, run⟩

/-- **The Clight `lean_array_fget_borrowed` implements its contract.** Under the program premises
of `callReturnsFrom_fgetBorrowed`, every call that `Contract.ArrayGetBorrowed` admits (an array
object at a valid block, a boxed index below its size, the result the slot word) whose slot word
is a pointer or an integer is a call of the Clight body that returns that result, in a memory
that preserves the blocks of the calling memory. -/
theorem callReturnsFrom_fgetBorrowed_of_contract (ids : Identifiers)
    (unbox : UnboxCall program runtime (fgetBorrowedFunction objectPointer ids) ids.unbox
      objectPointer)
    (getCoreTarget : CallTarget program (fgetBorrowedFunction objectPointer ids) ids.getCore
      (getCoreFunction objectPointer ids))
    (toArrayTarget : CallTarget program (getCoreFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids.toIdentifiers))
    (dataOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.dataMember = some (Offset.ofInt 24, .full))
    (distinctCore : ids.object ≠ ids.index) (distinct : ids.string ≠ ids.index)
    {arguments : List Value} {memory finalMemory : Memory.State} {result : Value}
    (admitted : Runtime.Contract.ArrayGetBorrowed arguments memory result finalMemory)
    (valid : ∀ block, arguments.head? = some (.pointer block Offset.zero) →
      memory.validBlock block)
    (word : SlotWord result) :
    ∃ callMemory, memory.PreservesExistingBlocks callMemory ∧
      CallReturnsFrom program runtime (fgetBorrowedFunction objectPointer ids) arguments memory
        callMemory result := by
  obtain ⟨block, size, capacity, index, rfl, ⟨-, -, -, le, fits⟩, below, -, slot⟩ := admitted
  have fits' : arrayDataOffset + 8 * index < 2 ^ 64 :=
    calc arrayDataOffset + 8 * index ≤ arrayDataOffset + 8 * capacity := by omega
      _ < UInt64.size := fits
      _ = 2 ^ 64 := rfl
  have bound : Source.Model.bound = 2 ^ 63 := rfl
  exact callReturnsFrom_fgetBorrowed ids unbox getCoreTarget toArrayTarget dataOffset distinctCore
    distinct (valid block rfl) (by rw [bound]; unfold arrayDataOffset at fits'; omega) fits' word
    slot

end CertiLean.Tactic.Header.ArrayGet
