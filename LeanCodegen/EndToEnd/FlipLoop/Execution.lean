/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Dispatcher
import LeanCodegen.EndToEnd.FlipLoop.Body
import LeanCodegen.EndToEnd.CalleeEntry
import LeanCodegen.EndToEnd.RefinesFrom
import LeanCodegen.Source.Clight
import LeanCodegen.Tactic.CodeReady

/-!
# The generated C function of `flipLoop` runs its self tail call

The body of `flipLoop` cases on `b`; its `true` arm binds `_x.3 := 0` and calls `flipLoop _x.3 x`
in tail position, which the emitter turns into `b = _x_3; goto _start`. `FlipLoop.bodyRecursive`
is the located body under the hypothesis `restart`: after the jump, the body at `_start` runs to
a state related to the result of the source call. This module makes `flipLoop` an instance of the
generic self tail recursion of `SelfTail.Closed` and composes the closed execution theorem:

* `callee` is `flipLoop` as a `GeneratedCallee`: its declaration, lowered function, placement at
  `_start` and the facts of its function section; its parameter origins and parameter facts come
  from the check `parametersChecked` (`parameterOrigins`).
* `selfTailFunction` is `flipLoop` as a `SelfTailFunction`: `callee`, its distinct and non-`void`
  parameters, and its located body `bodyRecursive` under every restart premise
  `SelfTailRestart`. The restart itself is the generic `SelfTailFunction.recursiveUnder`.
* `execution_closed` is the closed theorem for `closedPrimitives`: the call of the Clight function
  on the bytes of `b` and `x` takes Clight1 steps to a state related to the source result,
  by the generic entry `SelfTailFunction.execution_closed` from the empty heap.
* `sourceExecution` runs the body from the entry state to `flipLoop b x`, the `true` arm through
  the closed call of the body on `false` (`Source.closedCall_body`), and `returns` reads off the
  result: the call returns `flipLoop b x`.
* `moduleCallee` is `flipLoop` as a declaration of a module (`ModuleCallee`), from its framed body
  `framedBody`; `closedPrimitives_callsRefine` is the call knot of the module `[declaration]`
  (`bodiesRefine_of_moduleCallees`), and `closedCall_run` its consequence: every typed call of
  `flipLoop` in `closedPrimitives` is a `ClightCallRun` of `lowered.function`.

Kept while `lake exe certify` selects no fragment for `flipLoop` (a self tail
call): this module is the sole evidence for a self tail call.
-/

namespace LeanCodegen.EndToEnd.FlipLoop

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

theorem params_eq : declaration.params.toList = [bParameter, xParameter] := by
  kernel_rfl

theorem currentParameters_eq :
    directContext.currentParameters.toList = [bParameter, xParameter] := by
  kernel_rfl

/-- The parameters `b` and `x` are `uint8` in their types and in the emitter context, and the
lowering at `_start` binds their C names, as variables, to the C parameters of the same
position. -/
codegen_certificate parametersChecked

/-- Each binding of the lowering at `_start` has the LP64 identifier of its name. -/
codegen_certificate identifiersChecked

codegen_certificate namesNodup

/-! ## The readiness of the body -/

/--
`flipLoop` calls itself, of arity two; the constructors `false` and `true` of `Bool` have the
tags `0` and `1`.
-/
def globals : GlobalInfo where
  functionArity name := if name = ``flipLoop then some 2 else none
  constructorTags name :=
    if name = ``Bool.false ∨ name = ``Bool.true then [0, 1] else []

theorem globalsCovered : Readiness.ContextCoversGlobals directContext globals :=
  .ofSingleFunction (fun _ => rfl) information (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    ⟨⟨.uint8, by kernel_rfl⟩, ⟨.uint8, by kernel_rfl⟩, ⟨.uint8, by kernel_rfl⟩, trivial⟩

/-- The compiler readiness of the body: the `cases` on `b`, the literal and the self call. -/
theorem codeReady :
    CodeReady globals RuntimeLimits.lean64
      (Scope.empty.addParams [bParameter, xParameter]) code := by
  cases_code_ready [constructor, parameter, tailArguments, globals]

/-- The only call of the body is the self call `flipLoop _x.3 x`, whose arguments are variables. -/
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
    exact .fvar _ _ (.fvar _ _ .nil)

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

/-- The body of `flipLoop` declares no join point. -/
codegen_certificate emitJoinPoints_eq (name := joinPoints)

/-! ## The self tail recursive function -/

/-- `flipLoop` as a generated function of `checked`: its emitted placement at `_start`, readiness
facts and parameter origins, each computed by the kernel from the recorded module. -/
def callee (runtime : Concrete.Runtime.Interface) : GeneratedCallee checked runtime where
  baseContext := resolved.context FlipLoop.runtime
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
theorem name_eq : declaration.name = ``flipLoop := by
  kernel_rfl

/-- `flipLoop` as a self tail recursive generated function: its body `bodyRecursive` takes the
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
    rcases member with rfl | rfl <;> kernel_rfl
  notPrimitive := by
    rw [show (callee runtime).declaration = declaration from rfl, name_eq]
    decide +kernel
  body := fun restart =>
    bodyRecursive (frame := none) (fun _ _ _ _ literal => literal) trivial
      (restart site.argumentArray (uniqFVarId 4) [])

/-- The primitives of the closed module `[declaration]`: a call of `flipLoop` runs its body. -/
abbrev closedPrimitives : LeanCodegen.Runtime.Primitives :=
  Source.Model.prims.closeCalls [declaration]

/-! ## `flipLoop` as a declaration of its module -/

/-- The Clight function of the module `[declaration]`: the lowered function of `flipLoop`. -/
def functions (name : Name) : Option Clight.Function :=
  if name = ``flipLoop then some lowered.function else none

/-- The framed body of `flipLoop` (`bodyRecursive` at the root frame) under every framed restart
of its self tail call, over every primitive set whose literals evaluate as in the concrete
runtime. -/
theorem framedBody (runtime : Concrete.Runtime.Interface)
    {primitives : LeanCodegen.Runtime.Primitives}
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    (selfTailFunction runtime).FramedBody primitives :=
  fun restart =>
    bodyRecursive literalRefinement x_returnReady (restart site.argumentArray (uniqFVarId 4) [])

/-- `flipLoop` as a declaration of every module `P` in which `declaration` is the only
declaration named `flipLoop`, over primitives with the concrete literals and no primitive call of
`flipLoop`, for every map `functions` that sends `flipLoop` to `lowered.function`
(`SelfTailFunction.moduleCallee` with `framedBody`). -/
def moduleCallee (runtime : Concrete.Runtime.Interface)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ primitives.call ``flipLoop arguments state finalState result)
    (unique : ∀ d ∈ P, d.name = ``flipLoop → d = declaration)
    (mapped : functions ``flipLoop = some lowered.function) :
    ModuleCallee checked runtime projectionIds P primitives functions declaration :=
  have selfName : (selfTailFunction runtime).callee.declaration.name = ``flipLoop := name_eq
  (selfTailFunction runtime).moduleCallee (framedBody runtime literalRefinement)
    (by rw [selfName]; exact primitiveCalls)
    (fun d member same => unique d member (same.trans selfName))
    (by rw [selfName]; exact mapped)

/-- **The call knot for `flipLoop`.** The calls of `closedPrimitives` refine: each typed call of
`flipLoop` runs `lowered.function` (`callsRefine_closeCalls` and `bodiesRefine_of_moduleCallees`
with `moduleCallee`). -/
theorem closedPrimitives_callsRefine
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    CallsRefine checked runtime projectionIds [declaration] functions closedPrimitives.call :=
  callsRefine_closeCalls
    (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
      Source.Model.Prim.eq_none (by decide +kernel) primitive)
    (bodiesRefine_of_moduleCallees fun d member => by
      rw [List.mem_singleton] at member
      subst member
      exact
        moduleCallee runtime (fun _ _ _ _ literal => literal)
          (fun _ _ _ _ => Source.Model.Prim.not_of_not_mem (by decide +kernel))
          (fun _ member _ => List.mem_singleton.mp member) (by simp [functions]))

/--
**Every closed call of `flipLoop` runs its generated C function.** For every runtime interface,
a call of `flipLoop` in `closedPrimitives` on arguments of the parameter types of `declaration`
is a `ClightCallRun` of `lowered.function` in the concrete Clight model
`clightModel checked runtime`: from every caller frame, the call steps back to the caller with
the result in its temporary, in a memory that keeps the caller's `reserved` blocks, related to the
final source state and result, and the result has the generated type of `declaration`'s result
type.
-/
theorem closedCall_run
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {arguments : List LeanCodegen.Runtime.Value}
    {state finalState : LeanCodegen.Runtime.State} {result : LeanCodegen.Runtime.Value}
    (typed : ModuleArgumentsTyped [declaration] ``flipLoop arguments)
    (call : closedPrimitives.call ``flipLoop arguments state finalState result) :
    ClightCallRun checked runtime projectionIds lowered.function
      (GeneratedValueType · declaration.type) arguments state finalState result :=
  ClightCallRun.mono
    (fun moduleTyped => by
      obtain ⟨d, member, -, resultTyped⟩ :=
        moduleTyped ⟨declaration, List.mem_singleton_self _, name_eq⟩
      rw [List.mem_singleton.mp member] at resultTyped
      exact resultTyped)
    (closedPrimitives_callsRefine ``flipLoop arguments state finalState result ⟨typed, call⟩
      lowered.function (by simp [functions])).2

/-! ## The entry state -/

/-! ## The closed theorem -/

/--
**The generated C function of `flipLoop` refines its impure LCNF body, through its self tail
call.**

`lowered.function` is the Clight function that the complete program `checked`, assembled from
the C file Lean emits for `flipLoop`, defines at `identifier`. Its `true` arm assigns `b = _x_3`
and jumps back to `_start`. For every `b : Bool` and `x : UInt8`, `RefinesFrom` under
`closedPrimitives`, whose calls of `flipLoop` run its body, from the entry state binding the
parameters to `b.toUInt8` and `x`: for every runtime interface, memory and continuation, and
every source execution of the body from that state, the call of that function on the 32-bit
integers of `b.toUInt8` and `x` in the concrete Clight model `clightModel checked runtime` takes
Clight1 steps to a state related to the same source result by `ResultRelation`.
-/
theorem execution_closed (b : Bool) (x : UInt8) :
    RefinesFrom checked lowered.function closedPrimitives (boolByteEntryState b x) code
      [.uint8 b.toUInt8, .uint8 x] := by
  intro runtime _ initialMemory continuation _ sourceExecution
  have declaration_eq : (selfTailFunction runtime).callee.declaration = declaration := rfl
  exact (selfTailFunction runtime).execution_closed_scalars parametersChecked continuation
    initialMemory (arguments := [.uint8 b.toUInt8, .uint8 x])
    (by rw [declaration_eq, params_eq]; rfl) (by rw [declaration_eq, params_eq]; rfl)
    sourceExecution

/-! ## The returned byte -/

/-- The body of `flipLoop` from the entry state returns `flipLoop b x`: on `true` the closed call
`flipLoop 0 x` runs the body on `false`. -/
theorem sourceExecution (b : Bool) (x : UInt8) :
    ∃ finalState,
      Exec (LeanCodegen.Runtime.model closedPrimitives) JoinEnv.empty (boolByteEntryState b x) code
        (.returned (.scalar (.uint8 (flipLoop b x))) finalState) := by
  have result_eq : flipLoop b x = x := by
    cases b <;> simp [flipLoop]
  rw [result_eq]
  cases b with
  | false => exact ⟨_, LoopParameters.falseExecution (primitives := closedPrimitives)
          boolByteEntryState_read_b boolByteEntryState_read_x⟩
  | true =>
      have inner :=
        Source.closedCall_body
          (rt := LeanCodegen.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [declaration])))
          (prim := Source.Model.prims.call) (enter := Source.Model.enter)
          (leave := Source.Model.leave)
          (List.mem_singleton_self declaration) value_eq
          (vs := [.scalar (.uint8 0), .scalar (.uint8 x)])
          (s := (boolByteEntryState true x).write (uniqFVarId 3) (.scalar (.uint8 0)))
          (s₀ :=
            ((Source.Model.enter ((boolByteEntryState true x).write (uniqFVarId 3)
                (.scalar (.uint8 0)))).write
              (uniqFVarId 1) (.scalar (.uint8 0))).write (uniqFVarId 2) (.scalar (.uint8 x)))
          (by rw [params_eq]; rfl)
          (LoopParameters.falseExecution (primitives := closedPrimitives)
            (by
              rw [LeanCodegen.Runtime.State.read_write_of_name_ne _ (uniqFVarId 2) (uniqFVarId 1) _
                  (by decide)]
              exact Source.Model.read_write_same _ _ _)
            (Source.Model.read_write_same _ _ _))
      rw [name_eq] at inner
      exact
        ⟨_, .cases
          (discr := (.scalar (.uint8 (Bool.toUInt8 true)) : LeanCodegen.Runtime.Value))
          (tag := 1) (body := trueArm)
          (show (boolByteEntryState true x).read (uniqFVarId 1) = _ from
            boolByteEntryState_read_b) rfl rfl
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
                        LeanCodegen.Runtime.State.read, boolByteEntryState]))
                    .nil))
                inner)
              (.return (by
                simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                  LeanCodegen.Runtime.State.read]))))⟩

/--
**The call of `flipLoop`'s generated C function returns `flipLoop b x`.**

For every `b : Bool` and `x : UInt8`, `Returns` at the bytes `b.toUInt8` and `x` and the
result byte `flipLoop b x`: for every runtime interface, memory and continuation, the call of
`lowered.function` on the 32-bit integers of `b.toUInt8` and `x` in the concrete Clight model
`clightModel checked runtime`, which on `true` assigns `b` and jumps back to `_start`, returns
the 32-bit integer of the byte `flipLoop b x`. The returning state carries
`continuation.callContinuation`, the given continuation without its sequence, loop and switch
frames.
-/
theorem returns (b : Bool) (x : UInt8) :
    Returns checked lowered.function [.uint8 b.toUInt8, .uint8 x] (.uint8 (flipLoop b x)) := by
  intro runtime initialMemory continuation
  obtain ⟨_, sourceRun⟩ := sourceExecution b x
  exact Source.returns_of_source ⟨_, _, sourceRun, rfl⟩ fun projectionIds _ run =>
    execution_closed b x runtime projectionIds initialMemory continuation run

end

end LeanCodegen.EndToEnd.FlipLoop
