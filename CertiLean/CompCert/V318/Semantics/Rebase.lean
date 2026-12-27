/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Steps

/-!
# Running a Clight execution under another call continuation

`Continuation.rebase continuation base` replaces the final `stop` of `continuation` by `base`;
`State.rebase` does the same in the continuation of a state. When `base` is a call continuation
(`Continuation.IsCall`: `stop` or a caller frame), every Clight step commutes with rebasing
(`Step.rebase`), and so does every finite execution (`Steps.rebase`): an execution that runs a
function called with the empty continuation `stop` is also an execution of the same call from any
caller frame. The step cases that inspect the continuation are the returns (through
`Continuation.callContinuation`, `callContinuation_rebase`), `skip` at the end of a function body
(`Continuation.IsCall`), and `goto` (through `findLabel`, `findLabel_rebase`).

`Steps.callReturn` packages the use made of this by function calls: a call of a function with the
continuation `stop` that runs to a return state is followed, from a caller frame, by the return
step into that frame.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

variable {model : Model}

/-- `continuation` with its final `stop` replaced by `base`. -/
def Continuation.rebase (continuation base : Continuation model) : Continuation model :=
  match continuation with
  | .stop => base
  | .sequence next continuation => .sequence next (continuation.rebase base)
  | .loopBody body increment continuation =>
      .loopBody body increment (continuation.rebase base)
  | .loopIncrement body increment continuation =>
      .loopIncrement body increment (continuation.rebase base)
  | .switch continuation => .switch (continuation.rebase base)
  | .call result function locals temps continuation =>
      .call result function locals temps (continuation.rebase base)

/-- A state with the final `stop` of its continuation replaced by `base`. -/
def State.rebase (state : State model) (base : Continuation model) : State model :=
  match state with
  | .executing function statement continuation locals temps memory =>
      .executing function statement (continuation.rebase base) locals temps memory
  | .calling function arguments continuation memory =>
      .calling function arguments (continuation.rebase base) memory
  | .returning value continuation memory =>
      .returning value (continuation.rebase base) memory

/-- The call continuation of a call continuation is itself. -/
theorem Continuation.callContinuation_of_isCall {continuation : Continuation model}
    (call : continuation.IsCall) : continuation.callContinuation = continuation := by
  cases continuation <;> first | rfl | exact call.elim

/-- Rebasing onto `base` commutes with taking the call continuation when the continuation has a
caller frame or `base` is a call continuation. -/
theorem Continuation.callContinuation_rebase {base continuation : Continuation model}
    (call : continuation.callContinuation = .stop → base.IsCall) :
    (continuation.rebase base).callContinuation = continuation.callContinuation.rebase base := by
  induction continuation with
  | stop => exact Continuation.callContinuation_of_isCall (call rfl)
  | sequence _ _ ih => exact ih call
  | loopBody _ _ _ ih => exact ih call
  | loopIncrement _ _ _ ih => exact ih call
  | switch _ ih => exact ih call
  | call => rfl

/-- Rebasing a call continuation onto a call continuation gives a call continuation. -/
theorem Continuation.IsCall.rebase {base continuation : Continuation model}
    (baseCall : base.IsCall) (call : continuation.IsCall) :
    (continuation.rebase base).IsCall := by
  cases continuation <;> first | exact baseCall | exact trivial | exact call.elim

/-- The result of a label search rebased onto `base`. -/
def rebaseFound (base : Continuation model) :
    Option (Clight.Statement × Continuation model) →
      Option (Clight.Statement × Continuation model) :=
  Option.map fun found => (found.1, found.2.rebase base)

mutual

/-- A label search under a rebased continuation finds the same statement, under the rebased
continuation of the original search. -/
theorem findLabel_rebase (base : Continuation model) (label : Clight.Ident) :
    (statement : Clight.Statement) → (continuation : Continuation model) →
      findLabel label statement (continuation.rebase base) =
        rebaseFound base (findLabel label statement continuation)
  | .sequence first second, continuation => by
      rw [findLabel, findLabel]
      rw [show Continuation.sequence second (continuation.rebase base) =
          (Continuation.sequence second continuation).rebase base from rfl,
        findLabel_rebase base label first, findLabel_rebase base label second]
      cases findLabel label first (Continuation.sequence second continuation) <;> rfl
  | .ifThenElse _ thenBranch elseBranch, continuation => by
      rw [findLabel, findLabel, findLabel_rebase base label thenBranch,
        findLabel_rebase base label elseBranch]
      cases findLabel label thenBranch continuation <;> rfl
  | .loop body increment, continuation => by
      rw [findLabel, findLabel]
      rw [show Continuation.loopBody body increment (continuation.rebase base) =
          (Continuation.loopBody body increment continuation).rebase base from rfl,
        show Continuation.loopIncrement body increment (continuation.rebase base) =
          (Continuation.loopIncrement body increment continuation).rebase base from rfl,
        findLabel_rebase base label body, findLabel_rebase base label increment]
      cases findLabel label body (Continuation.loopBody body increment continuation) <;> rfl
  | .switch _ statements, continuation => by
      rw [findLabel, findLabel]
      rw [show Continuation.switch (continuation.rebase base) =
          (Continuation.switch continuation).rebase base from rfl]
      exact findLabelInLabeled_rebase base label statements _
  | .label candidate body, continuation => by
      rw [findLabel, findLabel]
      by_cases same : candidate = label
      · simp only [same, ↓reduceIte]
        rfl
      · simp only [same, ↓reduceIte]
        exact findLabel_rebase base label body continuation
  | .skip, _ => rfl
  | .assign _ _, _ => rfl
  | .setTemp _ _, _ => rfl
  | .call _ _ _, _ => rfl
  | .builtin _ _ _ _, _ => rfl
  | .break, _ => rfl
  | .continue, _ => rfl
  | .return _, _ => rfl
  | .goto _, _ => rfl

/-- `findLabel_rebase` for the alternatives of a `switch`. -/
theorem findLabelInLabeled_rebase (base : Continuation model) (label : Clight.Ident) :
    (statements : Clight.LabeledStatements) → (continuation : Continuation model) →
      findLabelInLabeled label statements (continuation.rebase base) =
        rebaseFound base (findLabelInLabeled label statements continuation)
  | .nil, _ => rfl
  | .cons _ statement tail, continuation => by
      rw [findLabelInLabeled, findLabelInLabeled]
      rw [show Continuation.sequence (sequenceOfLabeledStatements tail)
            (continuation.rebase base) =
          (Continuation.sequence (sequenceOfLabeledStatements tail) continuation).rebase base
          from rfl,
        findLabel_rebase base label statement, findLabelInLabeled_rebase base label tail]
      cases findLabel label statement
        (Continuation.sequence (sequenceOfLabeledStatements tail) continuation) <;> rfl

end

/-- Every Clight step commutes with rebasing onto a call continuation. -/
theorem Step.rebase {functionEntry : FunctionEntry model} {base : Continuation model}
    (call : base.IsCall) {source target : State model} {trace : model.Trace}
    (step : Step model functionEntry source trace target) :
    Step model functionEntry (source.rebase base) trace (target.rebase base) := by
  cases step with
  | assign hlvalue hrvalue hcast hassign => exact .assign hlvalue hrvalue hcast hassign
  | setTemp heval => exact .setTemp heval
  | call hclassify hfunction harguments hfind htype =>
      exact .call hclassify hfunction harguments hfind htype
  | builtin harguments hexternal => exact .builtin harguments hexternal
  | sequence => exact .sequence
  | skipSequence => exact .skipSequence
  | continueSequence => exact .continueSequence
  | breakSequence => exact .breakSequence
  | ifThenElse heval hbool => exact .ifThenElse heval hbool
  | loop => exact .loop
  | skipLoopBody => exact .skipLoopBody
  | continueLoopBody => exact .continueLoopBody
  | breakLoopBody => exact .breakLoopBody
  | skipLoopIncrement => exact .skipLoopIncrement
  | breakLoopIncrement => exact .breakLoopIncrement
  | returnNone hfree =>
      simp only [State.rebase]
      rw [← Continuation.callContinuation_rebase (fun _ => call)]
      exact .returnNone hfree
  | returnSome heval hcast hfree =>
      simp only [State.rebase]
      rw [← Continuation.callContinuation_rebase (fun _ => call)]
      exact .returnSome heval hcast hfree
  | skipCall hcall hfree => exact .skipCall (Continuation.IsCall.rebase call hcall) hfree
  | switch heval hargument => exact .switch heval hargument
  | skipSwitch => exact .skipSwitch
  | breakSwitch => exact .breakSwitch
  | continueSwitch => exact .continueSwitch
  | label => exact .label
  | goto hfind =>
      refine .goto ?_
      rw [Continuation.callContinuation_rebase (fun _ => call), findLabel_rebase, hfind]
      rfl
  | internalFunction hentry => exact .internalFunction hentry
  | externalFunction hexternal => exact .externalFunction hexternal
  | returnState => exact .returnState

/-- Every finite Clight execution commutes with rebasing onto a call continuation. -/
theorem Steps.rebase {functionEntry : FunctionEntry model} {base : Continuation model}
    (call : base.IsCall) {source target : State model} {traces : List model.Trace}
    (steps : Steps model functionEntry source traces target) :
    Steps model functionEntry (source.rebase base) traces (target.rebase base) := by
  induction steps with
  | refl => exact .refl _
  | cons step _ ih => exact .cons (step.rebase call) ih

/-- A call of `function` with the continuation `stop` that runs to a return state with the
continuation `stop` is, from every caller frame, a call that runs to that frame with the returned
value in the call's result temporary. -/
theorem Steps.callReturn {functionEntry : FunctionEntry model} {function : Clight.Fundef}
    {arguments : List model.Value} {memory finalMemory : model.Memory}
    {traces : List model.Trace} {value : model.Value}
    (steps :
      Steps model functionEntry (.calling function arguments .stop memory) traces
        (.returning value .stop finalMemory))
    (result : Option Clight.Ident) (caller : Clight.Function) (locals : LocalEnvironment model)
    (temps : TempEnvironment model) (continuation : Continuation model) :
    Steps model functionEntry
      (.calling function arguments (.call result caller locals temps continuation) memory)
      (traces ++ [model.emptyTrace])
      (.executing caller .skip continuation locals (setOptionalTemp result value temps)
        finalMemory) :=
  (steps.rebase (base := .call result caller locals temps continuation) trivial).trans
    (.single .returnState)

end CertiLean.CompCert.V318.ClightSemantics

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `eq_def` lemmas below. -/
attribute [local simp] CertiLean.CompCert.V318.ClightSemantics.Continuation.rebase
  CertiLean.CompCert.V318.ClightSemantics.Continuation.rebase.eq_def
