/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Certify.ThunkTie
public import CertiLean.Contract.Exact.Objects
public import CertiLean.Contract.StepsTo
public import CertiLean.Contract.ThunkGet

/-!
# The external call step of `Thunk.get`

`Thunk.get` is `lean_thunk_get_own` (`Contract.thunkGetEntry`): on a forced thunk it returns the
word at offset 8 of the thunk object with one more reference. Under the thunk tie (`ThunkTie`) that
word is related to the value of the thunk, so the call refines the source step
`Source.Model.ArrayOp.thunkGet` (the value, incremented by one).

* `thunkGetExternal_callRunAt`: that call step, under the counts and every tie that gives the thunk
  tie and survives an increment, at every runtime that includes the contract.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ThunkCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **The external call step of `Thunk.get` under the counts.** The tie `good` gives the thunk tie
(`thunks`) and survives an increment (`keeps`). At every runtime that includes the contract of
`lean_thunk_get_own`, the source read of the value `result` of a forced thunk at `a`, with its
increment by one, has an `ExternalCallRunAt (WithCounts 0 good)` of `lean_thunk_get_own` on the
thunk: the thunk tie gives the word at offset 8 related to `result`, and the counts give its count
word and its write (`StepsTo.exists_increment`). -/
theorem thunkGetExternal_callRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (thunks : ∀ {allocation state memory}, good allocation state memory →
      ThunkTie allocation state memory)
    (keeps : KeepsIncrementZero good)
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf [Contract.thunkGetEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} {a} {o}
    {closure : Option CertiLean.Runtime.Value} (found : state.heap a = some o)
    (payload : o.payload = .thunk (some result) closure)
    (increment : CertiLean.Runtime.Increment result 1 true false state finalState)
    (typed : resultTyped result) :
    ExternalCallRunAt (WithCounts 0 good) program runtime projectionIds
      Contract.thunkGetEntry.external parameterTypes resultTyped [.heap a] state finalState
      result := by
  refine RuleRefines.externalCallRunAt includes (List.mem_singleton_self _) ?_ typed
  intro reserved allocation memory words relation held _ related
  cases related with
  | cons head rest =>
    cases rest
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
    obtain ⟨word, loaded, value⟩ := thunks held.2 a o result closure found payload
    obtain ⟨laterMemory, steps, incremented⟩ :=
      StepsTo.exists_increment keeps relation held value increment
    exact ⟨word, _, laterMemory, ⟨_, rfl, loaded, incremented.runs⟩, steps, value⟩

end CertiLean.Tactic.Certify.ThunkCall
