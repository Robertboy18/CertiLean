/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.JoinLine

/-!
# The generated callee of a body whose join points are inside `cases` arms

`JoinLineReady` admits join points anywhere, and its callee is a `JoinedCallee`. A body with no join
point outside the arms of its `cases` (`topJoinFree`) is emitted with no labeled block after its
own, so it also has a `GeneratedCallee`, the callee of the module theorems of the counted route
(`RouteBodyReady.moduleCallRunOn`).

* `Input.routeCalleeCheck`: the test of the line route with join points, and `topJoinFree`.
* `Input.RouteCalleeReady`: what it gives, for every input; `RouteCalleeReady.callee` is the callee.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace Closing

/-- Whether a body declares no join point outside the arms of its `cases`. -/
def topJoinFree : Code .impure → Bool
  | .let _ next | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .oset _ _ _ next
  | .uset _ _ _ next | .sset _ _ _ _ _ next | .setTag _ _ next | .del _ next => topJoinFree next
  | .jp _ _ => false
  | _ => true

/-- A body with no join point outside the arms of its `cases` is emitted without labeled blocks. -/
theorem emitJoinPoints_of_topJoinFree {context : Direct.Context} :
    ∀ {code : Code .impure}, topJoinFree code = true →
      Direct.emitJoinPoints context code = .ok []
  | .let _ next, free | .inc _ _ _ _ next, free | .dec _ _ _ _ _ next, free
  | .oset _ _ _ next, free | .uset _ _ _ next, free | .sset _ _ _ _ _ next, free
  | .setTag _ _ next, free | .del _ next, free => by
      simp only [topJoinFree] at free
      simpa only [Direct.emitJoinPoints] using emitJoinPoints_of_topJoinFree free
  | .jp _ _, free => by simp [topJoinFree] at free
  | .cases _, _ | .return _, _ | .jmp _ _, _ | .unreach _, _ => by
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]

namespace Input

variable (input : Input)

/-- The test of the line route with join points (`joinLineCalleeCheck`), for a body with no join
point outside the arms of its `cases`. -/
def routeCalleeCheck : Bool :=
  input.joinLineCalleeCheck && topJoinFree input.code

/-- The facts of the generated callee of a body whose join points are inside `cases` arms: those of
the line route with join points, and no join point outside them. -/
structure RouteCalleeReady : Prop extends input.JoinLineCalleeReady where
  topJoinFree : Closing.topJoinFree input.code = true

/-- `routeCalleeCheck` is sound. -/
theorem of_routeCalleeCheck (checked : input.routeCalleeCheck = true) : input.RouteCalleeReady := by
  rw [routeCalleeCheck, Bool.and_eq_true] at checked
  exact ⟨of_joinLineCalleeCheck _ checked.1, checked.2⟩

/-- `of_routeCalleeCheck` with the test run on the input with an evaluation equal to its own
(`withEvaluation`), whose source identifiers the certifier computes from character lists. -/
theorem of_routeCalleeCheck_of_evaluation_eq {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).routeCalleeCheck = true) :
    input.RouteCalleeReady := by
  have ready := of_routeCalleeCheck _ checked
  rwa [withEvaluation_eq] at ready

variable {input}

/-- The facts of the body of an input whose join points are inside `cases` arms, with the globals
`joinLineGlobals input.directContext input.code`. -/
def RouteCalleeReady.calleeBody (ready : input.RouteCalleeReady) : input.CalleeBody where
  joinPoints := emitJoinPoints_of_topJoinFree ready.topJoinFree
  selfCallsReady := ready.selfCalls
  localPartialApplicationsReady := ready.body.localPartialApplicationsReady
  globals := joinLineGlobals input.directContext input.code
  globalsCovered := contextCoversGlobals_joinLineGlobals _ _
  ready := by
    rw [← input.cParameters_eq]
    exact ready.body.codeReady_parameters

/-- **The generated callee of a body whose join points are inside `cases` arms**, at every checked
program with the input of `input.program` and every runtime interface. -/
noncomputable def RouteCalleeReady.callee (ready : input.RouteCalleeReady)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    [SameInput program input.program] : GeneratedCallee program runtime :=
  ready.toCalleeEntryReady.callee ready.calleeBody program runtime

end Input

end Closing

end CertiLean.EndToEnd
