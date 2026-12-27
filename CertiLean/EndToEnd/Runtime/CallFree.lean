/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Deterministic
public import CertiLean.Simulation.Runtime.ReturnsAt

import all CertiLean.CompCert.V318.Semantics.Model

/-!
# A call-free run at every runtime interface

`Model.withEvents model events` is `model` with its trace type, its empty trace and its external
calls replaced by those of `events` (`Model.Events`). States and continuations carry over
unchanged (`State.withEvents`), and so do the evaluation and function-entry relations
(`EvalExpr.withEvents`, `FunctionEntry1.withEvents`): they do not read the traces or the external
calls. A step from a state that calls no external function (`State.CallsExternal`) has the
empty trace and is a step of the new model (`Step.withEvents`), so a run of a call of a function
with a call-free body, which calls no external function before it returns, is a run of the new
model (`Steps.withEvents_of_callFree`).

In the concrete model, `clightModel program runtime'` is `clightModel program runtime` with the
events of `runtime'`, so the return of such a call at one runtime interface is its return at
every runtime interface (`ReturnsAtCalls.returns_of_callFree`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

/-- The trace type, the empty trace and the external calls of a Clight model, the fields of the
model that `Model.withEvents` replaces. -/
structure Model.Events (model : Model) where
  /-- The traces. -/
  Trace : Type
  /-- The trace of a step that calls no external function. -/
  emptyTrace : Trace
  /-- The external calls. -/
  externalCall :
    Clight.ExternalFunction → List model.Value → model.Memory →
      Trace → model.Value → model.Memory → Prop

/-- `model` with the traces and the external calls of `events`. -/
def Model.withEvents (model : Model) (events : model.Events) : Model :=
  { model with
    Trace := events.Trace
    emptyTrace := events.emptyTrace
    externalCall := events.externalCall }

variable {model : Model} {events : model.Events}

/-- A continuation of `model` as a continuation of `model.withEvents events`. -/
def Continuation.withEvents (events : model.Events) :
    Continuation model → Continuation (model.withEvents events)
  | .stop => .stop
  | .sequence next continuation => .sequence next (continuation.withEvents events)
  | .loopBody body increment continuation =>
      .loopBody body increment (continuation.withEvents events)
  | .loopIncrement body increment continuation =>
      .loopIncrement body increment (continuation.withEvents events)
  | .switch continuation => .switch (continuation.withEvents events)
  | .call result function locals temps continuation =>
      .call result function locals temps (continuation.withEvents events)

/-- A state of `model` as a state of `model.withEvents events`. -/
def State.withEvents (events : model.Events) :
    State model → State (model.withEvents events)
  | .executing function statement continuation locals temps memory =>
      .executing function statement (continuation.withEvents events) locals temps memory
  | .calling function arguments continuation memory =>
      .calling function arguments (continuation.withEvents events) memory
  | .returning value continuation memory =>
      .returning value (continuation.withEvents events) memory

/-- Taking the call continuation commutes with `Continuation.withEvents`. -/
theorem Continuation.callContinuation_withEvents (continuation : Continuation model) :
    (continuation.withEvents events).callContinuation =
      continuation.callContinuation.withEvents events := by
  induction continuation with
  | stop => rfl
  | sequence _ _ ih => exact ih
  | loopBody _ _ _ ih => exact ih
  | loopIncrement _ _ _ ih => exact ih
  | switch _ ih => exact ih
  | call => rfl

/-- A call continuation stays one. -/
theorem Continuation.IsCall.withEvents {continuation : Continuation model}
    (call : continuation.IsCall) : (continuation.withEvents events).IsCall := by
  cases continuation <;> first | exact trivial | exact call.elim

/-- The result of a label search as one of `model.withEvents events`. -/
def foundWithEvents (events : model.Events) :
    Option (Clight.Statement × Continuation model) →
      Option (Clight.Statement × Continuation (model.withEvents events)) :=
  Option.map fun found => (found.1, found.2.withEvents events)

mutual

/-- A label search under a continuation of `model.withEvents events` finds what it finds under the
continuation of `model`. -/
theorem findLabel_withEvents (label : Clight.Ident) :
    (statement : Clight.Statement) → (continuation : Continuation model) →
      findLabel label statement (continuation.withEvents events) =
        foundWithEvents events (findLabel label statement continuation)
  | .sequence first second, continuation => by
      rw [findLabel, findLabel]
      rw [show Continuation.sequence second (continuation.withEvents events) =
          (Continuation.sequence second continuation).withEvents events from rfl,
        findLabel_withEvents label first, findLabel_withEvents label second]
      cases findLabel label first (Continuation.sequence second continuation) <;> rfl
  | .ifThenElse _ thenBranch elseBranch, continuation => by
      rw [findLabel, findLabel, findLabel_withEvents label thenBranch,
        findLabel_withEvents label elseBranch]
      cases findLabel label thenBranch continuation <;> rfl
  | .loop body increment, continuation => by
      rw [findLabel, findLabel]
      rw [show Continuation.loopBody body increment (continuation.withEvents events) =
          (Continuation.loopBody body increment continuation).withEvents events from rfl,
        show Continuation.loopIncrement body increment (continuation.withEvents events) =
          (Continuation.loopIncrement body increment continuation).withEvents events from rfl,
        findLabel_withEvents label body, findLabel_withEvents label increment]
      cases findLabel label body (Continuation.loopBody body increment continuation) <;> rfl
  | .switch _ statements, continuation => by
      rw [findLabel, findLabel]
      rw [show Continuation.switch (continuation.withEvents events) =
          (Continuation.switch continuation).withEvents events from rfl]
      exact findLabelInLabeled_withEvents label statements _
  | .label candidate body, continuation => by
      rw [findLabel, findLabel]
      by_cases same : candidate = label
      · simp only [same, ↓reduceIte]
        rfl
      · simp only [same, ↓reduceIte]
        exact findLabel_withEvents label body continuation
  | .skip, _ => rfl
  | .assign _ _, _ => rfl
  | .setTemp _ _, _ => rfl
  | .call _ _ _, _ => rfl
  | .builtin _ _ _ _, _ => rfl
  | .break, _ => rfl
  | .continue, _ => rfl
  | .return _, _ => rfl
  | .goto _, _ => rfl

/-- `findLabel_withEvents` for the alternatives of a `switch`. -/
theorem findLabelInLabeled_withEvents (label : Clight.Ident) :
    (statements : Clight.LabeledStatements) → (continuation : Continuation model) →
      findLabelInLabeled label statements (continuation.withEvents events) =
        foundWithEvents events (findLabelInLabeled label statements continuation)
  | .nil, _ => rfl
  | .cons _ statement tail, continuation => by
      rw [findLabelInLabeled, findLabelInLabeled]
      rw [show Continuation.sequence (sequenceOfLabeledStatements tail)
            (continuation.withEvents events) =
          (Continuation.sequence (sequenceOfLabeledStatements tail)
            continuation).withEvents events from rfl,
        findLabel_withEvents label statement, findLabelInLabeled_withEvents label tail]
      cases findLabel label statement
        (Continuation.sequence (sequenceOfLabeledStatements tail) continuation) <;> rfl

end

mutual

/-- An r-value evaluation of `model` is one of `model.withEvents events`: evaluation reads no trace
and no external call. -/
theorem EvalExpr.withEvents {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {memory : model.Memory} {expression : Clight.Expr} {value : model.Value} :
    EvalExpr model locals temps memory expression value →
      EvalExpr (model.withEvents events) locals temps memory expression value
  | .constInt => .constInt
  | .constFloat => .constFloat
  | .constSingle => .constSingle
  | .constLong => .constLong
  | .temp lookup => .temp lookup
  | .addressOf lvalue => .addressOf (EvalLValue.withEvents lvalue)
  | .unary operand operation => .unary (EvalExpr.withEvents operand) operation
  | .binary left right operation =>
      .binary (EvalExpr.withEvents left) (EvalExpr.withEvents right) operation
  | .cast operand cast => .cast (EvalExpr.withEvents operand) cast
  | .sizeOf => .sizeOf
  | .alignOf => .alignOf
  | .lvalue lvalue dereference => .lvalue (EvalLValue.withEvents lvalue) dereference

/-- An l-value evaluation of `model` is one of `model.withEvents events`. -/
theorem EvalLValue.withEvents {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {memory : model.Memory} {expression : Clight.Expr} {block : model.Block}
    {offset : model.Offset} {bitfield : model.Bitfield} :
    EvalLValue model locals temps memory expression block offset bitfield →
      EvalLValue (model.withEvents events) locals temps memory expression block offset bitfield
  | .local lookup => .local lookup
  | .global absent symbol => .global absent symbol
  | .dereference pointer => .dereference (EvalExpr.withEvents pointer)
  | .structField pointer type field => .structField (EvalExpr.withEvents pointer) type field
  | .unionField pointer type field => .unionField (EvalExpr.withEvents pointer) type field

end

/-- An argument evaluation of `model` is one of `model.withEvents events`. -/
theorem EvalExprList.withEvents {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {memory : model.Memory} {expressions : List Clight.Expr} {types : List Clight.CType}
    {values : List model.Value}
    (evaluation : EvalExprList model locals temps memory expressions types values) :
    EvalExprList (model.withEvents events) locals temps memory expressions types values := by
  induction evaluation with
  | nil => exact .nil
  | cons heval hcast _ ih => exact .cons heval.withEvents hcast ih

/-- Local allocation does not use the traces or the external calls. -/
theorem AllocateVariables.withEvents {allocator : LocalAllocator model}
    {locals : LocalEnvironment model} {memory : model.Memory}
    {variables : List (Clight.Ident × Clight.CType)} {finalLocals : LocalEnvironment model}
    {finalMemory : model.Memory} :
    AllocateVariables model allocator locals memory variables finalLocals finalMemory →
      AllocateVariables (model.withEvents events) allocator locals memory variables
        finalLocals finalMemory
  | .nil _ _ => .nil _ _
  | .cons _ _ _ _ _ _ _ _ _ allocate rest => .cons _ _ _ _ _ _ _ _ _ allocate rest.withEvents

/-- Parameter binding does not use the traces or the external calls. -/
theorem BindParameters.withEvents {locals : LocalEnvironment model}
    {memory : model.Memory} {parameters : List (Clight.Ident × Clight.CType)}
    {values : List model.Value} {finalMemory : model.Memory} :
    BindParameters model locals memory parameters values finalMemory →
      BindParameters (model.withEvents events) locals memory parameters values finalMemory
  | .nil _ => .nil _
  | .cons _ _ _ _ _ _ _ _ _ lookup assign rest =>
      .cons _ _ _ _ _ _ _ _ _ lookup assign rest.withEvents

/-- The undefined temporaries are those of `model`. -/
theorem createUndefinedTemps_withEvents (temporaries : List (Clight.Ident × Clight.CType)) :
    createUndefinedTemps (model.withEvents events) temporaries =
      createUndefinedTemps model temporaries := by
  induction temporaries with
  | nil => rfl
  | cons head tail ih =>
      obtain ⟨identifier, type⟩ := head
      simp only [createUndefinedTemps, ih]
      rfl

/-- CompCert's `function_entry1` does not use the traces or the external calls. -/
theorem FunctionEntry1.withEvents {allocator : LocalAllocator model}
    {function : Clight.Function} {arguments : List model.Value} {initialMemory : model.Memory}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {finalMemory : model.Memory} :
    FunctionEntry1 model allocator function arguments initialMemory locals temps finalMemory →
      FunctionEntry1 (model.withEvents events) allocator function arguments
        initialMemory locals temps finalMemory
  | .intro allocatedMemory namesNodup allocation parameters temporaries =>
      .intro allocatedMemory namesNodup allocation.withEvents parameters.withEvents
        (temporaries.trans (createUndefinedTemps_withEvents _).symm)

/-- **A step that calls no external function is a step of `model.withEvents events`**, with the
empty trace, when the function entry of the second model contains that of the first. -/
theorem Step.withEvents {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withEvents events)}
    (entry :
      ∀ {function arguments memory locals temps memory'},
        functionEntry function arguments memory locals temps memory' →
          functionEntry' function arguments memory locals temps memory')
    {source target : State model} {trace : model.Trace}
    (internal : ¬ source.CallsExternal)
    (step : Step model functionEntry source trace target) :
    Step (model.withEvents events) functionEntry' (source.withEvents events) events.emptyTrace
      (target.withEvents events) := by
  cases step with
  | assign hlvalue hrvalue hcast hassign =>
      exact .assign hlvalue.withEvents hrvalue.withEvents hcast hassign
  | setTemp heval => exact .setTemp heval.withEvents
  | call hclassify hfunction harguments hfind htype =>
      exact .call hclassify hfunction.withEvents harguments.withEvents hfind htype
  | builtin => exact (internal trivial).elim
  | sequence => exact .sequence
  | skipSequence => exact .skipSequence
  | continueSequence => exact .continueSequence
  | breakSequence => exact .breakSequence
  | ifThenElse heval hbool => exact .ifThenElse heval.withEvents hbool
  | loop => exact .loop
  | skipLoopBody => exact .skipLoopBody
  | continueLoopBody => exact .continueLoopBody
  | breakLoopBody => exact .breakLoopBody
  | skipLoopIncrement => exact .skipLoopIncrement
  | breakLoopIncrement => exact .breakLoopIncrement
  | returnNone hfree =>
      simp only [State.withEvents]
      rw [← Continuation.callContinuation_withEvents]
      exact .returnNone hfree
  | returnSome heval hcast hfree =>
      simp only [State.withEvents]
      rw [← Continuation.callContinuation_withEvents]
      exact .returnSome heval.withEvents hcast hfree
  | skipCall hcall hfree => exact .skipCall hcall.withEvents hfree
  | switch heval hargument => exact .switch heval.withEvents hargument
  | skipSwitch => exact .skipSwitch
  | breakSwitch => exact .breakSwitch
  | continueSwitch => exact .continueSwitch
  | label => exact .label
  | goto hfind =>
      refine .goto ?_
      rw [Continuation.callContinuation_withEvents, findLabel_withEvents, hfind]
      rfl
  | internalFunction hentry => exact .internalFunction (entry hentry)
  | externalFunction => exact (internal trivial).elim
  | returnState => exact .returnState

/-- **A call of a function with a call-free body, from `stop`, runs in `model.withEvents events`**:
each step of the run before the return calls no external function (`CallFreeState.step`), so it
is a step of the new model (`Step.withEvents`), and the return to `stop` is the last state. -/
theorem Steps.withEvents_of_callFree {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withEvents events)}
    (entry :
      ∀ {function arguments memory locals temps memory'},
        functionEntry function arguments memory locals temps memory' →
          functionEntry' function arguments memory locals temps memory')
    {function : Clight.Function} (callFree : function.body.callFree)
    {source target : State model} {traces : List model.Trace}
    (state : CallFreeState function .stop source)
    (steps : Steps model functionEntry source traces target) :
    ∃ traces' : List (model.withEvents events).Trace,
      Steps (model.withEvents events) functionEntry' (source.withEvents events) traces'
        (target.withEvents events) := by
  induction steps with
  | refl => exact ⟨[], .refl _⟩
  | cons step tail ih =>
      have moved := step.withEvents (events := events) entry state.not_callsExternal
      have call : (Continuation.stop : Continuation model).IsCall := trivial
      rcases state.step callFree call step with middle | ⟨value, memory, rfl⟩
      · obtain ⟨traces', rest⟩ := ih middle
        exact ⟨_ :: traces', .cons moved rest⟩
      · cases tail with
        | refl => exact ⟨[_], .single moved⟩
        | cons step' _ => exact (Step.not_returning_stop step').elim

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws

/-- The traces and the external calls of the runtime interface `runtime'` as events of the
concrete model at `runtime`; `clightModel program runtime` with them is
`clightModel program runtime'`. -/
def runtimeEvents (program : CheckedProgram) (runtime runtime' : Concrete.Runtime.Interface) :
    (clightModel program runtime).Events where
  Trace := runtime'.Trace
  emptyTrace := runtime'.emptyTrace
  externalCall := runtime'.externalCall

/-- **A call-free return at one runtime interface is a return at any other.** When the body of
`function` is call-free, the run of its call from `stop` at `runtime` calls no external function,
so it is a run at `runtime'` (`ClightSemantics.Steps.withEvents_of_callFree`), and rebased onto
any continuation it is `ReturnsAt` at `runtime'` (`ClightSemantics.Steps.rebase_returning`). -/
theorem ReturnsAt.of_callFree {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (runtime' : Concrete.Runtime.Interface) {function : Clight.Function}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    (callFree : function.body.callFree = true)
    (returns : ReturnsAtCalls program runtime function arguments result) :
    ReturnsAt program runtime' function arguments result := by
  intro initialMemory continuation
  obtain ⟨traces, finalMemory, steps⟩ := returns initialMemory .stop trivial
  obtain ⟨traces', moved⟩ := ClightSemantics.Steps.withEvents_of_callFree
    (events := runtimeEvents program runtime runtime')
    (functionEntry := Clight1FunctionEntry program runtime)
    (functionEntry' := Clight1FunctionEntry program runtime')
    (fun entered => ClightSemantics.FunctionEntry1.withEvents
      (events := runtimeEvents program runtime runtime') (allocator := allocator program runtime)
      entered) callFree .calling steps
  have moved' : ClightSemantics.Steps (clightModel program runtime')
      (Clight1FunctionEntry program runtime')
      (.calling (.internal function) (arguments.map scalarValue) .stop initialMemory) traces'
      (.returning (scalarValue result) .stop finalMemory) := moved
  exact ⟨traces', finalMemory, ClightSemantics.Steps.rebase_returning continuation
    (source := .calling (.internal function) (arguments.map scalarValue) .stop initialMemory)
    trivial (scalarValue_ne_undefined result) moved'⟩

/-- **A call-free return at one runtime interface is `Returns`**: `ReturnsAt.of_callFree` at
every runtime interface. A certified function whose body is call-free, such as a self tail call
emitted as a jump, returns at every runtime interface from its return at `dispatcher`. -/
theorem ReturnsAtCalls.returns_of_callFree {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    (callFree : function.body.callFree = true)
    (returns : ReturnsAtCalls program runtime function arguments result) :
    Returns program function arguments result :=
  returns_iff_forall_returnsAt.2 fun runtime' => ReturnsAt.of_callFree runtime' callFree returns

end CertiLean.EndToEnd
