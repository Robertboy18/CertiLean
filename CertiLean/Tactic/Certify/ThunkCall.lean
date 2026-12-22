/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.ThunkGet
import CertiLean.Tactic.Certify.ThunkTie
import CertiLean.Tactic.Certify.ArrayTie

/-!
# The external call step of `Thunk.get`

`Thunk.get` is `lean_thunk_get_own` (`Contract.thunkGetEntry`): on a forced thunk it returns the
word at offset 8 of the thunk object with one more reference. Under the thunk tie
(`ThunkTie`, a part of the tie of the array route at the operations on strings and thunks) that
word is related to the value of the thunk, so the source step `Source.Model.ArrayOp.thunkGet`
(the value, incremented by one) has an `ExternalCallRunAt` of `lean_thunk_get_own`.

* `thunkGetExternal_callRunAt`: that call step, at every runtime that includes the contract.
-/

namespace CertiLean.Tactic.Certify.ThunkCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Tactic.Certify.ArrayCall

/-- **The external call step of `Thunk.get` under the counts.** At every runtime that includes
the contract of `lean_thunk_get_own`, the source read of the value `result` of a forced thunk
object at `a` with its increment by one, satisfying `resultTyped`, has an
`ExternalCallRunAt (GatedCountedTie True strings thunks)` of `lean_thunk_get_own` on the thunk when
`strings` and `thunks` hold (the thunk tie gives the word at offset 8 related to `result`): a
tagged value keeps the memory and the state; for a heap value the counts give its count word and
its write, which keeps the relation, the tie of the array route at the live count of a valid
state, the counts and every reserved block, in the same world. -/
theorem thunkGetExternal_callRunAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {strings thunks : Prop}
    {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.thunkGetEntry] runtime ghost)
    (stringed : strings) (thunked : thunks) {parameterTypes : List Clight.CType}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {a} {o}
    {closure : Option CertiLean.Runtime.Value} (found : state.heap a = some o)
    (payload : o.payload = .thunk (some result) closure)
    (increment : CertiLean.Runtime.Increment result 1 true false state finalState)
    (typed : resultTyped result) :
    ExternalCallRunAt (GatedCountedTie True strings thunks) program runtime projectionIds
      Contract.thunkGetEntry.external parameterTypes resultTyped [.heap a] state finalState
      result := by
  intro reserved allocation memory argumentValues relation tie _reservedValid related _casted
  obtain ⟨target, rfl, pointer⟩ : ∃ target, argumentValues = [target] ∧
      allocation.ValueRelation (.heap a) target := by
    cases related with
    | cons head rest => cases rest; exact ⟨_, rfl, head⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain ⟨word, loaded, wordRelated⟩ :=
    (tie.1.2 stringed).2 thunked a o result closure found payload
  have counts := tie.2 trivial
  have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    simp
  cases increment with
  | taggedChecked k =>
      have tagged := ValueRelation.eq_long_of_tagged
        (show EmbeddedValueRelation allocation.embedding _ _ from wordRelated).representation
      exact ⟨_, _, memory, allocation, includes.call (.entry (List.mem_singleton_self _) rfl rfl
        ⟨_, rfl, loaded, Or.inl ⟨_, tagged, taggedWord_mod_two k, rfl⟩⟩),
        BlockAllocation.Extends.refl allocation, Memory.State.PreservesReservedBlocks.refl _ _,
        relation, tie, wordRelated, typed⟩
  | @heap object b _ _ _ lookup =>
      obtain ⟨⟨rc, count, encodes⟩, -, writable⟩ := counts b object lookup
      obtain ⟨finalMemory, effect⟩ :=
        RefCountRuntimeLayer.exists_incrementMemory_of_encodes (n := 1) count encodes writable
      have pointed := (EmbeddedValueRelation.heap_iff.mp wordRelated).2
      have target : IncrementTarget allocation (.heap b) 1 memory finalMemory := effect
      have one : (1 : USize).toNat = 1 := by simp
      have step : CertiLean.Runtime.Increment (.heap b) (1 : USize).toNat true false state
          (state.replaceObject b
            (object.withReferences (object.header.references.increment 1))) := by
        rw [one]
        exact .heap lookup
      have routed := tie.1.increment relation lookup
        (fun _ _ _ _ => (relation.sourceWellFormed.validObjects b object lookup).1) effect
      rw [one] at routed
      exact ⟨_, _, finalMemory, allocation,
        includes.call (.entry (List.mem_singleton_self _) rfl rfl
          ⟨_, rfl, loaded, Or.inr ⟨_, pointed, effect⟩⟩),
        BlockAllocation.Extends.refl allocation,
        IncrementTarget.preservesReservedBlocks relation.avoidsReserved
          (fun _ same => by cases same; exact relation.heapAddressBelow lookup) target,
        relation.increment small step target,
        ⟨routed, fun _ => counts.increment_zero relation small step target⟩,
        wordRelated, typed⟩

end CertiLean.Tactic.Certify.ThunkCall
