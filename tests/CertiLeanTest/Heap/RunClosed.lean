/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanExamples.CallChain.Mid
import CertiLean.Simulation.Dispatcher
import CertiLean.Simulation.Concrete.Body.RunClosed

/-!
# A run call target of a closed model

`mid` of the call chain (`CertiLean.EndToEnd.CallChain`) has the body
`let _x.5 := leaf x.4; return _x.5`. In the closed model
`Source.Model.prims.closeCallsAt midGlobals [midDeclaration]` of the module `[mid]`:

* `leafClosedTarget`: `leaf` as a run call target of that model: `leaf` is neither `mid` nor a
  modeled extern, so the model has no call of `leaf` and the empty call relation covers its calls.
* `mid_checkRunClosed`: the body of `mid` passes the strict run check at `[leafClosedTarget]` from
  headroom 0 back to 0 with its parameter owned, under the profile with no facts (an ordinary call
  needs none). The kernel evaluates the check.
* `midClosedTarget`: `mid` as a run call target of that model whose calls are the body runs of
  `mid` (`RunCallTarget.ofClosed`).

These are instances at one program and module of `RunCallTarget.ofClosed`, which holds for every
program, module and callee.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd CertiLean.EndToEnd.CallChain

namespace CertiLeanTest.Heap.RunClosed

/-- `leaf` as a run call target of the closed model of `[mid]`: a call at the name of `leaf` there
is neither a body run of `mid` nor a modeled extern, so the empty call relation covers it. -/
noncomputable def leafClosedTarget :
    RunCallTarget checked (EndToEnd.dispatcher checked) EndToEnd.dispatcherIds
      (Source.Model.prims.closeCallsAt midGlobals [midDeclaration]) where
  declaration := leafDeclaration
  identifier := leafIdentifier
  function := leafLowered.function
  member := EndToEnd.mem_of_lookup lookup_leaf
  definitionNamesNodup := definitionNamesNodup_of programCertificate checked_input
  headroom := 0
  finalHeadroom := 0
  calls _ _ _ _ _ := False
  covers called := by
    rcases Source.closedCall_cases called with primitive | ⟨declaration, member, named, _⟩
    · exact absurd (Source.Model.Prim.mem_primNames primitive)
        (by rw [leafDeclaration_name]; decide)
    · rw [List.mem_singleton] at member
      subst member
      exact absurd named (by rw [midDeclaration_name, leafDeclaration_name]; decide)
  keeps := CertiLean.Runtime.runCallsKeep_empty
  callRun called := called.elim
  callPersistent called := called.elim

/-- The body of `mid` passes the strict run check against `call 0 leaf` at `[leafClosedTarget]`
in the closed model of `[mid]`, from headroom 0 back to 0 with its parameter owned, under the
profile with no facts. The kernel evaluates the check. -/
theorem mid_checkRunClosed :
    ({} : BodyProfile checked (EndToEnd.dispatcher checked) EndToEnd.dispatcherIds
        EndToEnd.Config.lp64Facts.header
        (Source.Model.prims.closeCallsAt midGlobals [midDeclaration])).checkRun none none
        (midCallee (EndToEnd.dispatcher checked)) [] [] [leafClosedTarget] true 0
        (.call 0 .leaf) 0
        ((midCallee (EndToEnd.dispatcher checked)).declaration.params.toList.map Param.fvarId) []
        (midCallee (EndToEnd.dispatcher checked)).code = true := by
  kernel_rfl

/-- `mid` as a run call target of the closed model of `[mid]`: its calls are the body runs of
`mid` (`RunCallTarget.ofClosed` at `mid_checkRunClosed`). -/
noncomputable def midClosedTarget :
    RunCallTarget checked (EndToEnd.dispatcher checked) EndToEnd.dispatcherIds
      (Source.Model.prims.closeCallsAt midGlobals [midDeclaration]) :=
  RunCallTarget.ofClosed (certified := programCertificate) mid_checkRunClosed checked_input rfl
    (show [(uniqFVarId 4).name].Nodup by simp) (by decide +kernel)
    (EndToEnd.mem_of_lookup lookup_mid) (List.mem_singleton_self _) (by simp)
    (fun called =>
      absurd (Source.Model.Prim.mem_primNames called)
        (show midDeclaration.name ∉ Source.primNames by rw [midDeclaration_name]; decide))

/-- The calls of `midClosedTarget` are the body runs of `mid`. -/
example :
    midClosedTarget.calls =
      RunCallTarget.bodyRuns (Source.Model.prims.closeCallsAt midGlobals [midDeclaration])
        midDeclaration midCode :=
  rfl

end CertiLeanTest.Heap.RunClosed

#print axioms CertiLeanTest.Heap.RunClosed.leafClosedTarget
#print axioms CertiLeanTest.Heap.RunClosed.mid_checkRunClosed
#print axioms CertiLeanTest.Heap.RunClosed.midClosedTarget
