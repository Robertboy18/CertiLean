/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Route.Sparse

/-!
# The callee of a body of the counted route

The callee of a member of a module on the counted route (`RouteBodyReady.moduleCallRunOn`) is a
`JoinedCallee`: the body may declare join points anywhere, before its first `cases` too.

* `Input.routeValueCheck`: the test of a `let` value of the counted route, which admits the values
  of the line route and partial applications.
* `Input.routeCalleeCheck`: the test of the line route with join points at `routeValueCheck`.
* `Input.RouteCalleeReady`: what it gives, for every input; `RouteCalleeReady.callee` is the callee.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace Closing

/-- Whether the function `name` of a partial application resolves in the emitter context
`directContext` (`Direct.requireFunction`) to a C name with an identifier in `clightContext` that is
no parameter or variable of the Clight function `function`. -/
def callableCheck (directContext : Direct.Context) (clightContext : ToClight.Context)
    (function : Clight.Function) (name : Name) : Bool :=
  match Direct.requireFunction directContext name with
  | .ok info =>
      match clightContext.identifier info.cName with
      | some identifier =>
          decide (identifier ∉ (function.parameters ++ function.variables).map Prod.fst)
      | none => false
  | .error _ => false

/-- `callableCheck` is sound. -/
theorem callableEntry_of_callableCheck {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function} {name : Name}
    (checked : callableCheck directContext clightContext function name = true) :
    Nonempty (PartialApplicationLocalReadiness.CallableEntry directContext clightContext function
      name) := by
  unfold callableCheck at checked
  split at checked
  · next info emission =>
      split at checked
      · next identifier resolution =>
          exact ⟨⟨info, emission, identifier, resolution, of_decide_eq_true checked⟩⟩
      · cases checked
  · cases checked

namespace Input

variable (input : Input)

/-- Whether a `let` value of the type `type` is one of the counted route: one of the line route with
join points (`lineValueCheck` at `joinLineGlobals`), or a partial application of a function to fewer
arguments than its arity (`lineArity`), each erased or a variable of `bound`, whose C name is no
parameter or variable of the C function (`callableCheck`). -/
def routeValueCheck (bound : List FVarId) (type : Expr) : LetValue .impure → Bool
  | .pap name arguments =>
      (match lineArity input.directContext name with
        | some arity => decide (arguments.size < arity)
        | none => false) && argumentsCheck bound arguments &&
        callableCheck input.directContext LP64ClightContext.context input.lowered.function name
  | value => lineValueCheck (joinLineGlobals input.directContext input.code) bound type value

variable {input} in
/-- A `let` value of the counted route is ready for the compiler in a scope that has the variables
of `bound`. -/
theorem letReady_of_routeValueCheck {scope : Scope} {bound : List FVarId} {type : Expr}
    {value : LetValue .impure} (variables : ∀ fvarId ∈ bound, scope.variables fvarId)
    (checked : input.routeValueCheck bound type value = true) :
    LetReady (joinLineGlobals input.directContext input.code) RuntimeLimits.lean64 scope type
      value := by
  cases value
  case pap name arguments _ =>
    simp only [routeValueCheck, Bool.and_eq_true] at checked
    refine ⟨?_, argsReady_of_argumentsCheck variables checked.1.2⟩
    have below := checked.1.1
    show match lineArity input.directContext name with
      | some arity => arguments.size < arity
      | none => False
    split at below
    · next arity found => simpa only [found] using of_decide_eq_true below
    · cases below
  all_goals exact letReady_of_lineValueCheck variables checked

variable {input} in
/-- The function of a `let` value of the counted route that is a partial application is no local of
the C function. -/
theorem localReady_of_routeValueCheck {bound : List FVarId} {type : Expr}
    {value : LetValue .impure} (checked : input.routeValueCheck bound type value = true) :
    Nonempty (PartialApplicationLocalReadiness.LetValueReady input.directContext
      LP64ClightContext.context input.lowered.function value) := by
  cases value
  case pap name arguments _ =>
    simp only [routeValueCheck, Bool.and_eq_true] at checked
    exact callableEntry_of_callableCheck checked.2
  all_goals exact ⟨()⟩

/-- The counted entry checks using the local name table of `reference`.
Members of a module use the same recording, hence the same local name table. -/
def routeChecksWith (reference : Input) : Bool :=
  input.isCode &&
    Sparse.check input.routeValueCheck (joinLineGlobals input.directContext input.code)
      (input.cParameters.map (·.fvarId)) input.code &&
    selfCallsCheck input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code &&
    input.functionCheck && input.calleeEntryCheck && input.namesCheck && reference.localNamesCheck &&
    input.externNameCheck

/-- The test of the counted route: the checks of the line route with join points
(`joinLineCalleeCheck`) with the test `routeValueCheck` of the `let` values. -/
def routeCalleeCheck : Bool := input.routeChecksWith input

/-- The facts of the callee of a body of the counted route: the entry facts of the callee route, a
body of the line route with join points whose `let` values pass `routeValueCheck`, and ready
arguments of its self calls. -/
structure RouteCalleeReady : Prop extends input.CalleeEntryReady where
  body :
    Sparse.Ready input.routeValueCheck (joinLineGlobals input.directContext input.code)
      (input.cParameters.map (·.fvarId)) input.code
  selfCalls :
    Readiness.CodeSelfCallsReady input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code

/-- `routeCalleeCheck` is sound. -/
theorem of_routeCalleeCheck (checked : input.routeCalleeCheck = true) : input.RouteCalleeReady := by
  simp only [routeCalleeCheck, routeChecksWith, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨isCode, body⟩, selfCalls⟩, function⟩, entry⟩, names⟩, localNames⟩, externName⟩ :=
    checked
  exact {
    toCalleeEntryReady :=
      of_calleeEntryChecks input isCode function entry names localNames externName
    body := Sparse.of_check _ _ _ _ body
    selfCalls := selfCallsReady_of_selfCallsCheck selfCalls }

/-- `of_routeCalleeCheck` with the test run on the input with an evaluation equal to its own
(`withEvaluation`), whose source identifiers the certifier gives by their digits. -/
theorem of_routeCalleeCheck_of_evaluation_eq {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).routeCalleeCheck = true) :
    input.RouteCalleeReady := by
  have ready := of_routeCalleeCheck _ checked
  rwa [withEvaluation_eq] at ready

/-- An input that is ready for the counted route is ready for the line route when its body is one of the line route
(`lineCheck`): the other facts of the two are the same. The check runs on an evaluation equal to that of the input. -/
theorem RouteCalleeReady.lineCalleeReady {input : Input} (ready : input.RouteCalleeReady) {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked :
      let checkedInput := input.withEvaluation evaluation evaluation_eq
      lineCheck (lineGlobals checkedInput.directContext checkedInput.code) (checkedInput.cParameters.map (·.fvarId))
        checkedInput.code = true) :
    input.LineCalleeReady := by
  rw [withEvaluation_eq] at checked
  exact { ready with body := LineReady.of_lineCheck checked }

/-- Check each member against the same local names. Sharing this argument across
the conjunction lets the kernel check the recording's distinct names once. -/
theorem of_routeChecksWith (reference : Input) (same : input.recording = reference.recording)
    {evaluation : Evaluation} (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).routeChecksWith reference = true) :
    input.RouteCalleeReady := by
  apply input.of_routeCalleeCheck_of_evaluation_eq evaluation_eq
  rw [withEvaluation_eq] at checked ⊢
  have locals : input.resolved.internalized.locals = reference.resolved.internalized.locals :=
    congrArg (fun r : Recording => r.internalized.locals) same
  have names : input.localNamesCheck = reference.localNamesCheck := by
    unfold localNamesCheck
    rw [locals]
  unfold routeCalleeCheck routeChecksWith
  rw [names]
  exact checked

variable {input}

/-- **The callee of a body of the counted route**, at every checked program with the input of
`input.program` and every runtime interface: `CalleeEntryReady.joinedCallee` with the checked table of constructor
tags. Function arities do not depend on that table. -/
noncomputable def RouteCalleeReady.callee (ready : input.RouteCalleeReady)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    [SameInput program input.program] : JoinedCallee program runtime :=
  ready.toCalleeEntryReady.joinedCallee ready.selfCalls
    (PartialApplicationLocalReadiness.Environment.empty
      (ready.body.line.localPartialApplicationsReady localReady_of_routeValueCheck))
    (Sparse.globals input.routeValueCheck (joinLineGlobals input.directContext input.code)
      (input.cParameters.map (·.fvarId)) input.code)
    (contextCoversGlobals_of_functionArity rfl)
    (by
      rw [← input.cParameters_eq]
      apply ready.body.line.codeReady_parameters
      intro scope bound type value variables checked
      have letReady := letReady_of_routeValueCheck variables checked
      cases value <;> exact letReady)
    program runtime

end Input

end Closing

end CertiLean.EndToEnd
