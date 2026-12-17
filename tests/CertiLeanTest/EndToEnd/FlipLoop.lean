/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.FlipLoop.Certified
import CertiLean.Simulation.Concrete.Body.Callee
import CertiLean.Simulation.Concrete.SelfTail.Callee
import CertiLean.Tactic.Axioms

/-!
# Tests for the closed theorem of `flipLoop`

`flipLoop b x` calls itself once on `false` when `b` is `true`, and returns `x`. Its generated C
function assigns `b = _x_3` and jumps back to `_start` instead of calling itself.
`execution_closed` at the fixed runtime `dispatcher checked` relates the call of that function to
every source execution of the body under the closed calls of the module; `returns` at that runtime
reads off the returned byte. The examples instantiate them at concrete bytes,
instantiate the generic self tail recursion `SelfTailFunction.closedRecursive` at `flipLoop`,
instantiate the call knot `closedPrimitives_callsRefine` of the module `[declaration]` over the
fixed runtime, instantiate the framed step of a self tail call `GeneratedCallee.selfTailFramed`
at the self tail call of `flipLoop`, and check their axioms. The last example is the statement of
the retired `casesReady`.
-/

namespace CertiLeanTest.EndToEnd.FlipLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.EndToEnd.FlipLoop

/-- The source run of the body on `true` and `7` makes the closed self call and returns `7`; the
call of the generated C function on `1` and `7` takes Clight1 steps to a state related to that
result. -/
example (projectionIds : ProjectionHeaderClight.Identifiers) (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ finalState entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function) [.int 1, .int 7] continuation
            initialMemory)
          traces targetState ∧
        ResultRelation checked (dispatcher checked) closedPrimitives
          projectionIds continuation.callContinuation entryLocals rootAllocation
          (.returned (.scalar (.uint8 7)) finalState) targetState := by
  have result : flipLoop true 7 = 7 := by simp [flipLoop]
  obtain ⟨finalState, sourceRun⟩ := sourceExecution true 7
  rw [result] at sourceRun
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related⟩ :=
    execution_closed true 7 (dispatcher checked) projectionIds initialMemory continuation
      sourceRun
  exact ⟨finalState, entryLocals, rootAllocation, traces, targetState, steps, related⟩

/-- On `true` and `7` the function jumps back to `_start` once and returns `7`. -/
example (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) [.int 1, .int 7] continuation initialMemory)
        traces (.returning (.int 7) continuation.callContinuation finalMemory) := by
  have result : flipLoop true 7 = 7 := by simp [flipLoop]
  have run := returns true 7 (dispatcher checked) initialMemory continuation
  rw [result] at run
  exact run

/-- On `false` and `200` the function returns `200` without jumping. -/
example (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) [.int 0, .int 200] continuation
          initialMemory)
        traces (.returning (.int 200) continuation.callContinuation finalMemory) := by
  have result : flipLoop false 200 = 200 := by simp [flipLoop]
  have run := returns false 200 (dispatcher checked) initialMemory continuation
  rw [result] at run
  exact run

/-- The generic self tail recursion at `flipLoop`: its body is a located recursive simulation
over the closed module `[declaration]` in every continuation. -/
example (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked (dispatcher checked)))
    (rootAllocation : BlockAllocation)
    (sourceResult : ExecResult (CertiLean.Runtime.model closedPrimitives)) :
    LocatedRecursive checked (dispatcher checked) closedPrimitives projectionIds directContext
      lowered continuation continuation targetLocals rootAllocation JoinEnv.empty sourceResult
      (LoopParameters.loopCode trueArm) [] :=
  (selfTailFunction (dispatcher checked)).closedRecursive

/-- `flipLoop` as a declaration of its module over the fixed runtime: every typed call of
`flipLoop` in `closedPrimitives` runs `lowered.function` from every caller frame, with the
result at `declaration`'s result type. -/
example (projectionIds : ProjectionHeaderClight.Identifiers)
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (typed : ModuleArgumentsTyped [declaration] ``flipLoop arguments)
    (call : closedPrimitives.call ``flipLoop arguments state finalState result) :
    ClightCallRun checked (dispatcher checked) projectionIds lowered.function
      (GeneratedValueType · declaration.type) arguments state finalState result :=
  closedCall_run (runtime := dispatcher checked) typed call

/-- The framed step of the self tail call of `flipLoop` at its site, over the closed calls of the
module `[declaration]` (`GeneratedCallee.selfTailFramed`): its restarts are those of
`SelfTailCallee.restart`, whose calls run from `_start` by `SelfTailCallee.startRunsWith` at
the framed body `framedBody`. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {rootMemory : Memory.State}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model closedPrimitives)} :
    FramedLocatedRecursive checked runtime closedPrimitives projectionIds
      (callee runtime).directContext (callee runtime).lowered functionContinuation
      executionContinuation targetLocals rootAllocation reserved rootMemory declaration.type
      sourceJoins sourceResult (.let tailLet (.return (uniqFVarId 4))) := by
  have selfName : (selfTailFunction runtime).callee.declaration.name = ``flipLoop := name_eq
  obtain ⟨header⟩ := lp64BoxHeader
  exact
    (callee runtime).selfTailFramed (certified := programCertificate) checked_input rfl site
      header fun _ argumentArray resultId =>
        (selfTailFunction runtime).restart
          (fun _ _ _ _ _ call =>
            (selfTailFunction runtime).startRunsWith (P := [declaration]) (functions := functions)
              (fun {_ _} =>
                SelfTailCallee.BodyAt.bodyWith
                  (framedBody runtime (fun _ _ _ _ literal => literal)))
              (by
                rw [selfName]
                exact fun _ _ _ _ => Source.Model.Prim.not_of_not_mem (by decide +kernel))
              (fun _ member _ => List.mem_singleton.mp member)
              (by
                rw [selfName]
                exact (by simp [functions] : functions ``flipLoop = some lowered.function))
              call reserved rootMemory)
          argumentArray resultId

/-- `flipLoop` as a declaration of its module from its framed body under the refinement of every
call (`SelfTailCallee.moduleCalleeOfLocated`): the closed calls of the module of names other
than `flipLoop` refine by the call knot `closedPrimitives_callsRefine`. -/
noncomputable example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    ModuleCallee checked runtime projectionIds [declaration]
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [declaration])) functions
      declaration :=
  have selfName : (selfTailFunction runtime).callee.declaration.name = ``flipLoop := name_eq
  (selfTailFunction runtime).moduleCalleeOfLocated
    (fun _ _ restart => framedBody runtime (fun _ _ _ _ literal => literal) (restart _))
    (closedPrimitives_callsRefine.mono fun _ _ _ _ _ call => call.2)
    (by
      rw [selfName]
      exact fun _ _ _ _ => Source.Model.Prim.not_of_not_mem (by decide +kernel))
    (fun _ member _ => List.mem_singleton.mp member)
    (by
      rw [selfName]
      exact (by simp [functions] : functions ``flipLoop = some lowered.function))

/-- The framed simulation of a certified body (`CalleeBodyReady.framedLocatedRecursive`) is the
`located` premise of `SelfTailCallee.moduleCalleeOfLocated`, at every self tail recursive
declaration whose body has a body certificate; its restarts are not used. -/
noncomputable example
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (f : SelfTailFunction program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      CalleeBodyReady certified program runtime projectionIds P primitives functions f.callee
        f.callee.code)
    (others : CallsRefine program runtime projectionIds P functions
      (SelfTailCallee.callsExcept f.callee.declaration.name
        fun name arguments state finalState result =>
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result))
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (unique : ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (mapped : functions f.callee.declaration.name = some f.callee.lowered.function)
    (nonvoid : ∀ d ∈ P, ∀ parameter ∈ d.params.toList, parameter.type.isVoid = false) :
    ModuleCallee program runtime projectionIds P primitives functions f.callee.declaration :=
  f.moduleCalleeOfLocated
    (fun closed refined _ =>
      ready.framedLocatedRecursive checkedProgramInput baseContext_eq closed refined
        (fun _ _ => CallsRefineWith.entries_of_nonvoid
          (run := ClightCallRun program runtime projectionIds) nonvoid refined)
        f.callee.returnTypesReady)
    others primitiveCalls unique mapped

/-- The statement of the retired `casesReady`: `codeReady` proves this
premise in place by `cases_ready` (`cases_code_ready`). The `cases` on `b` has one alternative for
each constructor of `Bool`. -/
example :
    CasesReady globals
      (.mk ``UInt8 uint8 (uniqFVarId 1)
        ⟨[.ctorAlt (constructor ``Bool.false 0) (.return (uniqFVarId 2)),
          .ctorAlt (constructor ``Bool.true 1) trueArm]⟩) := by
  cases_ready [globals, constructor]

/-- info: #assert_axioms: checked 19, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms execution_closed returns sourceExecution
  SelfTailFunction.recursiveUnder SelfTailCallee.startRuns SelfTailFunction.execution_closed
  SelfTailFunction.execution_closed_scalars SelfTailCallee.restart
  SelfTailCallee.moduleCallee moduleCallee closedPrimitives_callsRefine closedCall_run
  SelfTailCallee.startRunsWith SelfTailCallee.clightCallRun_of_startRuns
  SelfTailCallee.function_body GeneratedCallee.selfTailFramed SelfTailCallee.startRunsOn
  SelfTailCallee.moduleCalleeOfLocated CallsRefine.ofSplit

end CertiLeanTest.EndToEnd.FlipLoop
