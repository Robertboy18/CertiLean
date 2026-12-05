/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ShiftLoop.Body
import LeanCodegen.EndToEnd.CalleeEntry
import LeanCodegen.EndToEnd.RefinesFrom
import LeanCodegen.Source.Clight
import LeanCodegen.Tactic.CodeReady

/-!
# The generated C function of `shiftLoop` runs its self tail call

The body of `shiftLoop` cases on `b`; its `true` arm binds `_x.4 := 0` and calls
`shiftLoop _x.4 y y` in tail position, which the emitter turns into
`b = _x_4; x = y; goto _start`. This module makes `shiftLoop` an instance of the generic self
tail recursion of `SelfTail.Closed` and composes the closed execution theorem:

* `callee` is `shiftLoop` as a `GeneratedCallee`: its declaration, lowered function, placement at
  `_start` and the facts of its function section; its parameter origins and parameter facts come
  from the check `parametersChecked` (`parameterOrigins`).
* `selfTailFunction` is `shiftLoop` as a `SelfTailFunction`: `callee`, its distinct and
  non-`void` parameters, and its located body `bodyRecursive` under every restart premise
  `SelfTailRestart`. The restart itself is the generic `SelfTailFunction.recursiveUnder`.
* `execution_closed` is the closed theorem for `closedPrimitives`: the call of the Clight function
  on the bytes of `b`, `x` and `y` takes Clight1 steps to a state related to the source result,
  by the generic entry `SelfTailFunction.execution_closed` from the empty heap.
* `sourceExecution` runs the body from the entry state to `shiftLoop b x y`, the `true` arm
  through the closed call of the body on `false`, `y` and `y` (`Source.closedCall_body`), and
  `returns` reads off the result: the call returns `shiftLoop b x y`.

Kept while `lake exe certify` selects no fragment for `shiftLoop` (a self tail
call with three parameters): this module and `EndToEnd.FlipLoop` are the sole
evidence for a self tail call.
-/

namespace LeanCodegen.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd.LoopParameters

noncomputable section

/-! ## The frame at `_start` -/

theorem params_eq : declaration.params.toList = [bParameter, xParameter, yParameter] := by
  kernel_rfl

theorem currentParameters_eq :
    directContext.currentParameters.toList = [bParameter, xParameter, yParameter] := by
  kernel_rfl

/-- The parameters `b`, `x` and `y` are `uint8` in their types and in the emitter context, and
the lowering at `_start` binds their C names, as variables, to the C parameters of the same
position. -/
codegen_certificate parametersChecked

/-- Each binding of the lowering at `_start` has the LP64 identifier of its name. -/
codegen_certificate identifiersChecked

codegen_certificate namesNodup

/-! ## The readiness of the body -/

/--
`shiftLoop` calls itself, of arity three; the constructors `false` and `true` of `Bool` have the
tags `0` and `1`.
-/
def globals : GlobalInfo where
  functionArity name := if name = ``shiftLoop then some 3 else none
  constructorTags name :=
    if name = ``Bool.false ∨ name = ``Bool.true then [0, 1] else []

theorem globalsCovered : Readiness.ContextCoversGlobals directContext globals :=
  .ofSingleFunction (fun _ => rfl) information (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    ⟨⟨.uint8, by kernel_rfl⟩, ⟨.uint8, by kernel_rfl⟩, ⟨.uint8, by kernel_rfl⟩,
      ⟨.uint8, by kernel_rfl⟩, trivial⟩

/-- The compiler readiness of the body: the `cases` on `b`, the literal and the self call. -/
theorem codeReady :
    CodeReady globals RuntimeLimits.lean64
      (Scope.empty.addParams [bParameter, xParameter, yParameter]) code := by
  cases_code_ready [constructor, parameter, tailArguments, globals]

/-- The only call of the body is the self call `shiftLoop _x.4 y y`, whose arguments are
variables. -/
theorem selfCallsReady :
    Readiness.CodeSelfCallsReady directContext.currentFunction
      directContext.currentParameters.toList code := by
  refine .cases ?_
  intro alternative member
  simp only [Cases.alts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .constructor .return
  · refine .constructor (.letDecl trivial (.letDecl (fun _ => ?_) .return))
    rw [currentParameters_eq]
    exact .fvar _ _ (.fvar _ _ (.fvar _ _ .nil))

/-- The body creates no partial application. -/
def partialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) directContext LP64ClightContext.context
      code :=
  .cases
    (.cons (.constructor .return)
      (.cons (.constructor (.letDecl () (.letDecl () .return))) .nil))

/-- The body creates no partial application in the generated function. -/
def partialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady directContext
      LP64ClightContext.context lowered.function code :=
  .cases
    (.cons (.constructor .return)
      (.cons (.constructor (.letDecl () (.letDecl () .return))) .nil))

/-- The body of `shiftLoop` declares no join point. -/
codegen_certificate emitJoinPoints_eq (name := joinPoints)

/-! ## The self tail recursive function -/

/-- `shiftLoop` as a generated function of `checked`: its emitted placement at `_start`, readiness
facts and parameter origins, each computed by the kernel from the recorded module. -/
def callee (runtime : Concrete.Runtime.Interface) : GeneratedCallee checked runtime where
  baseContext := resolved.context ShiftLoop.runtime
  directContext := directContext
  declaration := declaration
  code := code
  info := information
  lowered := lowered
  placement := placement .stop
  outerEmpty := rfl
  joinPoints := joinPoints
  context_eq := rfl
  functionInfo := requireFunction_eq
  active := by decide +kernel
  value := value_eq
  functionEmission := definition_eq
  parametersReady :=
    translationUnit.envelope.functionSection.functionParametersCNamesReady declaration_mem
  boxedParametersReady :=
    translationUnit.envelope.functionSection.boxedEntryParametersReady declaration_mem
  labelsUnique :=
    translationUnit.envelope.functionSection.codeGeneratedLabelsUnique declaration_mem value_eq
  cNamesReady := translationUnit.envelope.functionSection.codeCNamesReady declaration_mem value_eq
  joinResolutionReady :=
    translationUnit.envelope.functionSection.codeJoinResolutionReady declaration_mem value_eq
  jumpTypesReady :=
    translationUnit.envelope.functionSection.codeJumpTypesReady declaration_mem value_eq
  selfCallsReady := selfCallsReady
  partialApplicationsReady := ⟨partialApplicationsReady runtime⟩
  objectRepresentationsReady :=
    translationUnit.envelope.functionSection.codeObjectRepresentationsReady declaration_mem
      value_eq
  scalarBoxingReady :=
    translationUnit.envelope.functionSection.codeScalarBoxingReady declaration_mem value_eq
  returnTypesReady :=
    translationUnit.envelope.functionSection.codeReturnTypesReady declaration_mem value_eq
  partialApplicationLocalsReady :=
    PartialApplicationLocalReadiness.Environment.empty ⟨partialApplicationLocalsReady⟩
  globals := globals
  globalsCovered := globalsCovered
  ready := by
    rw [params_eq]
    exact codeReady
  origins := parameterOrigins parametersChecked
  parameters_eq := (clightParameters_parameterOrigins parametersChecked).symm
  namesNodup := namesNodup
  parametersByValue := byValueType_of_parametersReady (of_parametersReady parametersChecked)
  loweringIdentifiers := sourceIdentifiersAgree_of_check identifiersChecked
  localNamesInjective :=
    localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
      (by decide +kernel)
  parameterTypes := localType_of_parametersReady parametersChecked

/-- The name of the internalized declaration, checked by the kernel. -/
theorem name_eq : declaration.name = ``shiftLoop := by
  kernel_rfl

/-- `shiftLoop` as a self tail recursive generated function: its body `bodyRecursive` takes the
restart of its self tail call `site`. -/
def selfTailFunction (runtime : Concrete.Runtime.Interface) :
    SelfTailFunction checked runtime where
  callee := callee runtime
  parameterNamesNodup := by
    rw [show (callee runtime).declaration = declaration from rfl, params_eq]
    decide +kernel
  nonvoid := by
    rw [show (callee runtime).declaration = declaration from rfl, params_eq]
    intro parameter member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> kernel_rfl
  notPrimitive := by
    rw [show (callee runtime).declaration = declaration from rfl, name_eq]
    decide +kernel
  body := fun restart =>
    bodyRecursive (fun _ _ _ _ literal => literal) (restart site.argumentArray (uniqFVarId 5) [])

/-- The primitives of the closed module `[declaration]`: a call of `shiftLoop` runs its body. -/
abbrev closedPrimitives : LeanCodegen.Runtime.Primitives :=
  Source.Model.prims.closeCalls [declaration]

/-! ## The entry state -/

/-- The source state at entry: `b` holds the byte of the Boolean `b`, `x` and `y` hold `x` and
`y`, and the heap is empty. -/
def entryState (b : Bool) (x y : UInt8) : LeanCodegen.Runtime.State :=
  ((LeanCodegen.Runtime.State.empty.write (uniqFVarId 1) (.scalar (.uint8 b.toUInt8))).write
      (uniqFVarId 2) (.scalar (.uint8 x))).write (uniqFVarId 3) (.scalar (.uint8 y))

theorem entryState_read_b {b : Bool} {x y : UInt8} :
    (entryState b x y).read (uniqFVarId 1) = some (.scalar (.uint8 b.toUInt8)) := by
  simp [entryState, LeanCodegen.Runtime.State.write,
    LeanCodegen.Runtime.State.read]

theorem entryState_read_x {b : Bool} {x y : UInt8} :
    (entryState b x y).read (uniqFVarId 2) = some (.scalar (.uint8 x)) := by
  simp [entryState, LeanCodegen.Runtime.State.write,
    LeanCodegen.Runtime.State.read]

/-! ## The closed theorem -/

/--
**The generated C function of `shiftLoop` refines its impure LCNF body, through its self tail
call.**

`lowered.function` is the Clight function that the complete program `checked`, assembled from
the C file Lean emits for `shiftLoop`, defines at `identifier`. Its `true` arm assigns
`b = _x_4` and `x = y` and jumps back to `_start`. For every `b : Bool` and `x y : UInt8`,
`RefinesFrom` under `closedPrimitives`, whose calls of `shiftLoop` run its body, from the entry
state binding the parameters to `b.toUInt8`, `x` and `y`: for every runtime interface, memory
and continuation, and every source execution of the body from that state, the call of that
function on the 32-bit integers of `b.toUInt8`, `x` and `y` in the concrete Clight model
`clightModel checked runtime` takes Clight1 steps to a state related to the same source result
by `ResultRelation`.
-/
theorem execution_closed (b : Bool) (x y : UInt8) :
    RefinesFrom checked lowered.function closedPrimitives (entryState b x y) code
      [.uint8 b.toUInt8, .uint8 x, .uint8 y] := by
  intro runtime _ initialMemory continuation _ sourceExecution
  have declaration_eq : (selfTailFunction runtime).callee.declaration = declaration := rfl
  exact (selfTailFunction runtime).execution_closed_scalars parametersChecked continuation
    initialMemory (arguments := [.uint8 b.toUInt8, .uint8 x, .uint8 y])
    (by rw [declaration_eq, params_eq]; rfl) (by rw [declaration_eq, params_eq]; rfl)
    sourceExecution

/-! ## The returned byte -/

/-- The body of `shiftLoop` from the entry state returns `shiftLoop b x y`: on `true` the closed
call `shiftLoop 0 y y` runs the body on `false`. -/
theorem sourceExecution (b : Bool) (x y : UInt8) :
    ∃ finalState,
      Exec (LeanCodegen.Runtime.model closedPrimitives) JoinEnv.empty (entryState b x y) code
        (.returned (.scalar (.uint8 (shiftLoop b x y))) finalState) := by
  cases b with
  | false =>
      have result_eq : shiftLoop false x y = x := by simp [shiftLoop]
      rw [result_eq]
      exact ⟨_, LoopParameters.falseExecution (primitives := closedPrimitives)
          entryState_read_b entryState_read_x⟩
  | true =>
      have result_eq : shiftLoop true x y = y := by simp [shiftLoop]
      rw [result_eq]
      have inner :=
        Source.closedCall_body
          (rt := LeanCodegen.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [declaration])))
          (prim := Source.Model.prims.call) (enter := Source.Model.enter)
          (leave := Source.Model.leave)
          (List.mem_singleton_self declaration) value_eq
          (vs := [.scalar (.uint8 0), .scalar (.uint8 y), .scalar (.uint8 y)])
          (s := (entryState true x y).write (uniqFVarId 4) (.scalar (.uint8 0)))
          (s₀ :=
            (((Source.Model.enter
                ((entryState true x y).write (uniqFVarId 4) (.scalar (.uint8 0)))).write
              (uniqFVarId 1) (.scalar (.uint8 0))).write (uniqFVarId 2) (.scalar (.uint8
                  y))).write (uniqFVarId 3)
              (.scalar (.uint8 y)))
          (by rw [params_eq]; rfl)
          (LoopParameters.falseExecution (primitives := closedPrimitives)
            (by
              rw [LeanCodegen.Runtime.State.read_write_of_name_ne _ (uniqFVarId 3) (uniqFVarId 1) _
                  (by decide),
                LeanCodegen.Runtime.State.read_write_of_name_ne _ (uniqFVarId 2) (uniqFVarId 1) _
                    (by decide)]
              exact Source.Model.read_write_same _ _ _)
            (by
              rw [LeanCodegen.Runtime.State.read_write_of_name_ne _ (uniqFVarId 3) (uniqFVarId 2) _
                  (by decide)]
              exact Source.Model.read_write_same _ _ _))
      rw [name_eq] at inner
      exact
        ⟨_, .cases
          (discr := (.scalar (.uint8 (Bool.toUInt8 true)) : LeanCodegen.Runtime.Value))
          (tag := 1) (body := trueArm)
          (show (entryState true x y).read (uniqFVarId 1) = _ from entryState_read_b) rfl rfl
          (.letStep (.literal .uint8)
            (.letStep
              (.fullApply
                (.cons
                  (.fvar (by
                    simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                      LeanCodegen.Runtime.State.read]))
                  (.cons
                    (.fvar (by
                      simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                        LeanCodegen.Runtime.State.read, entryState]))
                    (.cons
                      (.fvar (by
                        simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                          LeanCodegen.Runtime.State.read, entryState]))
                      .nil)))
                inner)
              (.return (by
                simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                  LeanCodegen.Runtime.State.read]))))⟩

/--
**The call of `shiftLoop`'s generated C function returns `shiftLoop b x y`.**

For every `b : Bool` and `x y : UInt8`, `Returns` at the bytes `b.toUInt8`, `x` and `y` and
the result byte `shiftLoop b x y`: for every runtime interface, memory and continuation, the call
of `lowered.function` on the 32-bit integers of `b.toUInt8`, `x` and `y` in the concrete Clight
model `clightModel checked runtime`, which on `true` assigns `b` and `x` and jumps back to
`_start`, returns the 32-bit integer of the byte `shiftLoop b x y`. The returning state carries
`continuation.callContinuation`, the given continuation without its sequence, loop and switch
frames.
-/
theorem returns (b : Bool) (x y : UInt8) :
    Returns checked lowered.function [.uint8 b.toUInt8, .uint8 x, .uint8 y]
      (.uint8 (shiftLoop b x y)) := by
  intro runtime initialMemory continuation
  obtain ⟨_, sourceRun⟩ := sourceExecution b x y
  exact Source.returns_of_source ⟨_, _, sourceRun, rfl⟩ fun projectionIds _ run =>
    execution_closed b x y runtime projectionIds initialMemory continuation run

end

end LeanCodegen.EndToEnd.ShiftLoop
