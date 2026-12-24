/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanExamples.CallChain.Mid
import CertiLean.Simulation.Dispatcher
import CertiLean.Simulation.Concrete.Body.RunTarget
import CertiLean.EndToEnd.Body.Profile

/-!
# The `call` node of the run check

`mid` of the call chain (`CertiLean.EndToEnd.CallChain`) has the body
`let _x.5 := leaf x.4; return _x.5`, an ordinary call of the function `leaf` of the same program.

* `leafRunTarget`: `leaf` as a run call target (`RunCallTarget`) of the primitives of the
  dispatcher profile, whose calls are the modeled externs (`Source.Model.Prim`): no call of
  `leaf` is one of them, so the empty call relation covers its calls, and every fact of a call of
  the target holds of it.
* `mid_checkRun`: the body of `mid` passes the strict run check (every returned local owned)
  against the witness `call 0 leaf` from headroom 0 with its parameter owned, at the run call
  targets `[leafRunTarget]`. The kernel evaluates the check. `mid_checkRun_noTarget`: without a
  run call target the check rejects the body.
* `mid_argumentsCountedRefines`: the claim of the run check on `mid`
  (`BodyProfile.checkRun_argumentsCountedRefines`).
* `prims_callBelow`: every call of the primitives of the dispatcher profile keeps the heap below
  the next address, the premise `callBelow` of `LocalsRunReady.persistent`; `mid_persistent`: its
  instance at the body of `mid`, whose executions keep persistent values persistent;
  `mid_bodyRuns_persistent`: the same for the body runs of `mid`
  (`RunCallTarget.bodyRuns_persistent`);
* `mid_bodyRuns_keeps`: the body runs of `mid` keep their caller's frame
  (`RunCallTarget.bodyRuns_keeps`, the `keeps` field of a run call target).

These are instances at one program of the general `call` node: `LocalsRunReady.call` and the case
of `BodyProfile.checkRun_sound` hold for every program and every run call target.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd CertiLean.EndToEnd.CallChain

namespace CertiLeanTest.Heap.RunCall

/-- `leaf` as a run call target of the primitives of the dispatcher profile at `globals`: their
calls are the modeled externs, none of which is `leaf`, so the empty call relation covers them. -/
noncomputable def leafRunTarget (globals : GlobalInfo) :
    RunCallTarget checked (EndToEnd.dispatcher checked) EndToEnd.dispatcherIds
      (Source.Model.prims.withPartialApply globals) where
  declaration := leafDeclaration
  identifier := leafIdentifier
  function := leafLowered.function
  member := EndToEnd.mem_of_lookup lookup_leaf
  definitionNamesNodup := definitionNamesNodup_of programCertificate checked_input
  headroom := 0
  finalHeadroom := 0
  calls _ _ _ _ _ := False
  covers called :=
    absurd (Source.Model.Prim.mem_primNames called) (by rw [leafDeclaration_name]; decide)
  keeps := CertiLean.Runtime.runCallsKeep_empty
  callRun called := called.elim
  callPersistent called := called.elim

/-- The body of `mid` passes the strict run check (it returns an owned local) against
`call 0 leaf` at `[leafRunTarget]`, from headroom 0 with its parameter owned. The kernel evaluates
the check. -/
theorem mid_checkRun :
    (BodyProfile.dispatcher checked midGlobals).checkRun none none
        (midCallee (EndToEnd.dispatcher checked)) [] [] [leafRunTarget midGlobals] true 0
        (.call 0 .leaf) 0
        ((midCallee (EndToEnd.dispatcher checked)).declaration.params.toList.map Param.fvarId) []
        (midCallee (EndToEnd.dispatcher checked)).code = true := by
  kernel_rfl

/-- Without a run call target the run check rejects the body of `mid`. -/
theorem mid_checkRun_noTarget :
    (BodyProfile.dispatcher checked midGlobals).checkRun none none
        (midCallee (EndToEnd.dispatcher checked)) [] [] [] false 0 (.call 0 .leaf) 0
        ((midCallee (EndToEnd.dispatcher checked)).declaration.params.toList.map Param.fvarId) []
        (midCallee (EndToEnd.dispatcher checked)).code = false := by
  kernel_rfl

/-- The claim of the run check on `mid`: its function refines its body from headroom 0 to 0 from
every caller whose arguments are `ArgumentsReady` (`BodyProfile.checkRun_argumentsCountedRefines`
at `mid_checkRun`). -/
theorem mid_argumentsCountedRefines :
    ArgumentsCountedRefines checked (EndToEnd.dispatcher checked) EndToEnd.dispatcherIds
      (Source.Model.prims.withPartialApply midGlobals) midLowered.function midDeclaration midCode
      0 0 :=
  BodyProfile.checkRun_argumentsCountedRefines (certified := programCertificate) mid_checkRun
    checked_input rfl (show [(uniqFVarId 4).name].Nodup by simp) (by decide +kernel)

/-- Every call of the primitives of the dispatcher profile, a modeled extern, keeps the heap below
the next address (`Source.Model.Prim.frame`): the premise `callBelow` of
`LocalsRunReady.persistent`. -/
theorem prims_callBelow (globals : GlobalInfo) :
    ∀ {name values state finalState result},
      (Source.Model.prims.withPartialApply globals).call name values state finalState result →
        CertiLean.Runtime.State.HeapBelowNext state →
          CertiLean.Runtime.State.HeapBelowNext finalState :=
  fun call below => (Source.Model.Prim.frame below call).2.1

/-- Every execution of the body of `mid` from a state whose heap lies below its next address ends
with the heap below the next address and keeps every persistent value persistent
(`LocalsRunReady.persistent` at `mid_checkRun`). -/
theorem mid_persistent {joins : JoinEnv} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (below : state.HeapBelowNext)
    (execution :
      Exec (CertiLean.Runtime.model (Source.Model.prims.withPartialApply midGlobals)) joins
        state (midCallee (EndToEnd.dispatcher checked)).code (.returned result finalState)) :
    finalState.HeapBelowNext ∧ ∀ value, state.Persistent value → finalState.Persistent value :=
  LocalsRunReady.persistent
    (BodyProfile.checkRun_sound (certified := programCertificate) rfl
      (definitionNamesNodup_of programCertificate checked_input) _ _ _ _ _
      (midCallee (EndToEnd.dispatcher checked)).returnTypesReady mid_checkRun)
    (prims_callBelow midGlobals) below execution

/-- Every body run of `mid` from a state whose heap lies below its next address keeps every
persistent value persistent (`RunCallTarget.bodyRuns_persistent` at `mid_checkRun`). -/
theorem mid_bodyRuns_persistent {name : Name} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result value : CertiLean.Runtime.Value}
    (called :
      RunCallTarget.bodyRuns (Source.Model.prims.withPartialApply midGlobals) midDeclaration
        (midCallee (EndToEnd.dispatcher checked)).code name values state finalState result)
    (below : state.HeapBelowNext) (persists : state.Persistent value) :
    finalState.Persistent value :=
  RunCallTarget.bodyRuns_persistent
    (BodyProfile.checkRun_sound (certified := programCertificate) rfl
      (definitionNamesNodup_of programCertificate checked_input) _ _ _ _ _
      (midCallee (EndToEnd.dispatcher checked)).returnTypesReady mid_checkRun)
    (prims_callBelow midGlobals) called below persists

/-- Every body run of `mid` keeps its caller's frame: the `keeps` field of a run call target for
`mid` at headroom 0 (`RunCallTarget.bodyRuns_keeps` at the strict check `mid_checkRun`). -/
theorem mid_bodyRuns_keeps :
    CertiLean.Runtime.RunCallsKeep
      (RunCallTarget.bodyRuns (Source.Model.prims.withPartialApply midGlobals) midDeclaration
        (midCallee (EndToEnd.dispatcher checked)).code)
      midDeclaration.name 0 0 :=
  RunCallTarget.bodyRuns_keeps
    (BodyProfile.checkRun_sound (certified := programCertificate) rfl
      (definitionNamesNodup_of programCertificate checked_input) _ _ _ _ _
      (midCallee (EndToEnd.dispatcher checked)).returnTypesReady mid_checkRun)
    (show [(uniqFVarId 4).name].Nodup by simp)

end CertiLeanTest.Heap.RunCall

#print axioms CertiLeanTest.Heap.RunCall.leafRunTarget
#print axioms CertiLeanTest.Heap.RunCall.mid_checkRun
#print axioms CertiLeanTest.Heap.RunCall.mid_checkRun_noTarget
#print axioms CertiLeanTest.Heap.RunCall.mid_argumentsCountedRefines
#print axioms CertiLeanTest.Heap.RunCall.prims_callBelow
#print axioms CertiLeanTest.Heap.RunCall.mid_persistent
#print axioms CertiLeanTest.Heap.RunCall.mid_bodyRuns_persistent
#print axioms CertiLeanTest.Heap.RunCall.mid_bodyRuns_keeps
