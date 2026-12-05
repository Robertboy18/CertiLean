/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Semantics.Deterministic
import LeanCodegen.CompCert.V318.Semantics.Rebase

/-!
# Determinism of the Clight steps of internal functions closed under calls

`CallFreeState` (`Semantics.Deterministic`) covers the call of a function whose body has no call.
This module covers a set `S` of internal functions closed under calls.

* `Clight.Statement.callsWithin callee`: the statement has no `builtin`, and the function
  expression of each of its calls satisfies `callee`.
* `EntryLocals functionEntry function locals`: `locals` are the local variables of an entry of
  `function`. `SetFrame functionEntry S`: the frames of a function of `S` with such local
  variables.
* `CallsClosed model functionEntry S callee`: the body of every function of `S` satisfies
  `callsWithin callee`, and in a frame of `SetFrame functionEntry S`, every function value of an
  expression that satisfies `callee` is found (`Model.findFunction`) as an internal function of
  `S`. `CallsClosed.of_callFree`: a function with a call-free body is closed alone.
* `Continuation.CallsWithinTo callee frame bottom`: the statements of the continuation satisfy
  `callsWithin callee` and its caller frames satisfy `frame`, down to `bottom`.
* `CallsState functionEntry S callee bottom`: the states of a call of a function of `S` with the
  call continuation `bottom` before it returns to `bottom`: the call states of functions of `S`,
  the states that execute a statement that satisfies `callsWithin callee` in a frame of
  `SetFrame functionEntry S`, and the states that return to a call continuation, each with a
  continuation that satisfies `CallsWithinTo` down to `bottom`. No state of `CallsState` calls an
  external function (`CallsState.not_callsExternal`), so its step is deterministic
  (`CallsState.step_unique`). When `S` is `CallsClosed`, a step from a state of `CallsState`
  that does not return to `bottom` stays in these states by `ExternalCallsState.step`
  (`Semantics.DeterministicExternal`: the states of `CallsState` and the calls of a set of
  external functions) with no external function (`CallsClosed.externalCallsClosed`).
* `Continuation.sizeOf_le_rebase`, `Continuation.call_rebase_ne`: a caller frame rebased onto
  `base` is not `base`.
-/

namespace LeanCodegen.CompCert.V318

mutual
/-- The statement has no `builtin`, and the function expression of each of its calls satisfies
`callee`. -/
def Clight.Statement.callsWithin (callee : Clight.Expr → Bool) : Clight.Statement → Bool
  | .call _ function _ => callee function
  | .builtin .. => false
  | .sequence first second => first.callsWithin callee && second.callsWithin callee
  | .ifThenElse _ thenBranch elseBranch =>
    thenBranch.callsWithin callee && elseBranch.callsWithin callee
  | .loop body increment => body.callsWithin callee && increment.callsWithin callee
  | .switch _ statements => statements.callsWithin callee
  | .label _ body => body.callsWithin callee
  | _ => true

/-- The labeled statements have no `builtin`, and the function expression of each of their calls
satisfies `callee`. -/
def Clight.LabeledStatements.callsWithin (callee : Clight.Expr → Bool) :
    Clight.LabeledStatements → Bool
  | .nil => true
  | .cons _ statement tail => statement.callsWithin callee && tail.callsWithin callee
end

/-- A call-free statement satisfies `callsWithin callee` for every `callee`. -/
theorem Clight.Statement.callsWithin_of_callFree (callee : Clight.Expr → Bool) :
    ∀ {statement : Clight.Statement}, statement.callFree → statement.callsWithin callee := by
  intro statement
  induction statement using Clight.Statement.rec
    (motive_2 := fun statements => statements.callFree → statements.callsWithin callee) <;>
    simp_all [Clight.Statement.callFree, Clight.Statement.callsWithin,
      Clight.LabeledStatements.callFree, Clight.LabeledStatements.callsWithin]

namespace ClightSemantics

variable {model : Model} {callee : Clight.Expr → Bool}

theorem sequenceOfLabeledStatements_callsWithin :
    ∀ {statements : Clight.LabeledStatements}, statements.callsWithin callee →
      (sequenceOfLabeledStatements statements).callsWithin callee
  | .nil, _ => rfl
  | .cons _ _ tail, h => by
    simp only [Clight.LabeledStatements.callsWithin, Bool.and_eq_true] at h
    simp [sequenceOfLabeledStatements, Clight.Statement.callsWithin, h.1,
      sequenceOfLabeledStatements_callsWithin (statements := tail) h.2]

theorem selectSwitchCase_callsWithin {value : Int} :
    ∀ {statements selected : Clight.LabeledStatements}, statements.callsWithin callee →
      selectSwitchCase value statements = some selected → selected.callsWithin callee
  | .nil, _, _, hs => by cases hs
  | .cons none _ tail, _, h, hs => by
    simp only [Clight.LabeledStatements.callsWithin, Bool.and_eq_true] at h
    exact selectSwitchCase_callsWithin (statements := tail) h.2 hs
  | .cons (some candidate) _ tail, _, h, hs => by
    have h' := h
    simp only [Clight.LabeledStatements.callsWithin, Bool.and_eq_true] at h'
    simp only [selectSwitchCase] at hs
    split at hs
    · cases hs; exact h
    · exact selectSwitchCase_callsWithin (statements := tail) h'.2 hs

theorem selectSwitchDefault_callsWithin :
    ∀ {statements : Clight.LabeledStatements}, statements.callsWithin callee →
      (selectSwitchDefault statements).callsWithin callee
  | .nil, h => by simpa [selectSwitchDefault] using h
  | .cons none _ _, h => by simpa [selectSwitchDefault] using h
  | .cons (some _) _ tail, h => by
    simp only [Clight.LabeledStatements.callsWithin, Bool.and_eq_true] at h
    simpa [selectSwitchDefault] using selectSwitchDefault_callsWithin (statements := tail) h.2

theorem selectSwitch_callsWithin {value : Int} {statements : Clight.LabeledStatements}
    (h : statements.callsWithin callee) : (selectSwitch value statements).callsWithin callee := by
  unfold selectSwitch
  split
  · exact selectSwitchCase_callsWithin h ‹_›
  · exact selectSwitchDefault_callsWithin h

/-- The statements of the continuation satisfy `callsWithin callee` and its caller frames satisfy
`frame`, down to `bottom`: a caller frame is `bottom` or satisfies `frame` with a continuation
that satisfies `CallsWithinTo` down to `bottom`. -/
def Continuation.CallsWithinTo (callee : Clight.Expr → Bool)
    (frame : Clight.Function → LocalEnvironment model → Prop) :
    Continuation model → Continuation model → Prop
  | .stop, bottom => .stop = bottom
  | .sequence next continuation, bottom =>
    next.callsWithin callee ∧ continuation.CallsWithinTo callee frame bottom
  | .loopBody body increment continuation, bottom =>
    body.callsWithin callee ∧ increment.callsWithin callee ∧
      continuation.CallsWithinTo callee frame bottom
  | .loopIncrement body increment continuation, bottom =>
    body.callsWithin callee ∧ increment.callsWithin callee ∧
      continuation.CallsWithinTo callee frame bottom
  | .switch continuation, bottom => continuation.CallsWithinTo callee frame bottom
  | .call result function locals temps continuation, bottom =>
    .call result function locals temps continuation = bottom ∨
      frame function locals ∧ continuation.CallsWithinTo callee frame bottom

variable {frame : Clight.Function → LocalEnvironment model → Prop}

/-- The call continuation of a continuation that satisfies `CallsWithinTo` satisfies it. -/
theorem Continuation.CallsWithinTo.callContinuation {bottom continuation : Continuation model}
    (h : continuation.CallsWithinTo callee frame bottom) :
    continuation.callContinuation.CallsWithinTo callee frame bottom := by
  induction continuation with
  | stop => exact h
  | sequence _ _ ih => exact ih h.2
  | loopBody _ _ _ ih => exact ih h.2.2
  | loopIncrement _ _ _ ih => exact ih h.2.2
  | switch _ ih => exact ih h
  | call => exact h

/-- The call continuation of every continuation is a call continuation. -/
theorem Continuation.isCall_callContinuation (continuation : Continuation model) :
    continuation.callContinuation.IsCall := by
  induction continuation with
  | stop => trivial
  | sequence _ _ ih => exact ih
  | loopBody _ _ _ ih => exact ih
  | loopIncrement _ _ _ ih => exact ih
  | switch _ ih => exact ih
  | call => trivial

/-- A call continuation satisfies `CallsWithinTo` down to itself. -/
theorem Continuation.IsCall.callsWithinTo_self {bottom : Continuation model} (h : bottom.IsCall) :
    bottom.CallsWithinTo callee frame bottom := by
  cases bottom with
  | stop => rfl
  | call => exact Or.inl rfl
  | _ => exact False.elim h

/-- A call continuation that satisfies `CallsWithinTo` down to `bottom` is `bottom` or a caller
frame that satisfies `frame` over a continuation that satisfies `CallsWithinTo`. -/
theorem Continuation.CallsWithinTo.eq_or_call {bottom continuation : Continuation model}
    (call : continuation.IsCall) (h : continuation.CallsWithinTo callee frame bottom) :
    continuation = bottom ∨ ∃ result function locals temps rest,
      continuation = .call result function locals temps rest ∧ frame function locals ∧
        rest.CallsWithinTo callee frame bottom := by
  cases continuation with
  | stop => exact .inl h
  | call result function locals temps rest =>
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨_, _, _, _, _, rfl, h⟩
  | _ => exact False.elim call

mutual
theorem findLabel_callsWithin {label : Clight.Ident} {bottom : Continuation model} :
    ∀ {statement : Clight.Statement} {continuation : Continuation model}
      {statement' : Clight.Statement} {continuation' : Continuation model},
      statement.callsWithin callee → continuation.CallsWithinTo callee frame bottom →
        findLabel label statement continuation = some (statement', continuation') →
          statement'.callsWithin callee ∧ continuation'.CallsWithinTo callee frame bottom
  | .sequence first second, continuation, _, _, h, hk, hf => by
    simp only [Clight.Statement.callsWithin, Bool.and_eq_true] at h
    simp only [findLabel] at hf
    split at hf
    · next heq =>
      cases hf
      exact findLabel_callsWithin h.1
        (show Continuation.CallsWithinTo callee frame (.sequence second continuation) bottom
          from ⟨h.2, hk⟩) heq
    · exact findLabel_callsWithin h.2 hk hf
  | .ifThenElse _ thenBranch elseBranch, continuation, _, _, h, hk, hf => by
    simp only [Clight.Statement.callsWithin, Bool.and_eq_true] at h
    simp only [findLabel] at hf
    split at hf
    · next heq =>
      cases hf
      exact findLabel_callsWithin h.1 hk heq
    · exact findLabel_callsWithin h.2 hk hf
  | .loop body increment, continuation, _, _, h, hk, hf => by
    have h' := h
    simp only [Clight.Statement.callsWithin, Bool.and_eq_true] at h'
    simp only [findLabel] at hf
    split at hf
    · next heq =>
      cases hf
      exact findLabel_callsWithin h'.1 (show Continuation.CallsWithinTo callee frame
        (.loopBody body increment continuation) bottom from ⟨h'.1, h'.2, hk⟩) heq
    · exact findLabel_callsWithin h'.2 (show Continuation.CallsWithinTo callee frame
        (.loopIncrement body increment continuation) bottom from ⟨h'.1, h'.2, hk⟩) hf
  | .switch _ statements, continuation, _, _, h, hk, hf => by
    simp only [Clight.Statement.callsWithin] at h
    simp only [findLabel] at hf
    exact findLabelInLabeled_callsWithin h
      (show Continuation.CallsWithinTo callee frame (.switch continuation) bottom from hk) hf
  | .label candidate body, continuation, _, _, h, hk, hf => by
    simp only [Clight.Statement.callsWithin] at h
    simp only [findLabel] at hf
    split at hf
    · cases hf
      exact ⟨h, hk⟩
    · exact findLabel_callsWithin h hk hf
  | .skip, _, _, _, _, _, hf => by simp [findLabel] at hf
  | .assign .., _, _, _, _, _, hf => by simp [findLabel] at hf
  | .setTemp .., _, _, _, _, _, hf => by simp [findLabel] at hf
  | .call .., _, _, _, _, _, hf => by simp [findLabel] at hf
  | .builtin .., _, _, _, _, _, hf => by simp [findLabel] at hf
  | .break, _, _, _, _, _, hf => by simp [findLabel] at hf
  | .continue, _, _, _, _, _, hf => by simp [findLabel] at hf
  | .return .., _, _, _, _, _, hf => by simp [findLabel] at hf
  | .goto .., _, _, _, _, _, hf => by simp [findLabel] at hf

theorem findLabelInLabeled_callsWithin {label : Clight.Ident} {bottom : Continuation model} :
    ∀ {statements : Clight.LabeledStatements} {continuation : Continuation model}
      {statement' : Clight.Statement} {continuation' : Continuation model},
      statements.callsWithin callee → continuation.CallsWithinTo callee frame bottom →
        findLabelInLabeled label statements continuation = some (statement', continuation') →
          statement'.callsWithin callee ∧ continuation'.CallsWithinTo callee frame bottom
  | .nil, _, _, _, _, _, hf => by simp [findLabelInLabeled] at hf
  | .cons _ statement tail, continuation, _, _, h, hk, hf => by
    simp only [Clight.LabeledStatements.callsWithin, Bool.and_eq_true] at h
    simp only [findLabelInLabeled] at hf
    split at hf
    · next heq =>
      cases hf
      exact findLabel_callsWithin h.1
        (show Continuation.CallsWithinTo callee frame
          (.sequence (sequenceOfLabeledStatements tail) continuation) bottom
          from ⟨sequenceOfLabeledStatements_callsWithin h.2, hk⟩) heq
    · exact findLabelInLabeled_callsWithin h.2 hk hf
end

/-- `locals` are the local variables of an entry of `function`: some call of `function` enters it
with `locals`. -/
def EntryLocals (functionEntry : FunctionEntry model) (function : Clight.Function)
    (locals : LocalEnvironment model) : Prop :=
  ∃ arguments memory temps memory', functionEntry function arguments memory locals temps memory'

/-- The frames of a function of `S` whose local variables are those of an entry of the
function. -/
def SetFrame (functionEntry : FunctionEntry model) (S : Clight.Function → Prop)
    (function : Clight.Function) (locals : LocalEnvironment model) : Prop :=
  S function ∧ EntryLocals functionEntry function locals

/-- **A set of internal functions closed under calls.** The body of every function of `S` has no
`builtin` and the function expression of each of its calls satisfies `callee`
(`Clight.Statement.callsWithin`); in a frame of a function of `S` whose local variables are those
of an entry of the function, every function value of an expression that satisfies `callee`, from
every temporaries and memory, that the model finds (`Model.findFunction`) is an internal function
of `S`. -/
structure CallsClosed (model : Model) (functionEntry : FunctionEntry model)
    (S : Clight.Function → Prop) (callee : Clight.Expr → Bool) : Prop where
  body : ∀ {function : Clight.Function}, S function → function.body.callsWithin callee = true
  resolves : ∀ {function : Clight.Function} {locals : LocalEnvironment model}
    {temps : TempEnvironment model} {memory : model.Memory} {expression : Clight.Expr}
    {value : model.Value} {fundef : Clight.Fundef}, S function →
      EntryLocals functionEntry function locals → callee expression = true →
        EvalExpr model locals temps memory expression value →
          model.findFunction value = some fundef →
            ∃ function', fundef = .internal function' ∧ S function'

/-- A function with a call-free body is closed under calls alone, with no callee expression. -/
theorem CallsClosed.of_callFree {functionEntry : FunctionEntry model} {function : Clight.Function}
    (hbody : function.body.callFree = true) :
    CallsClosed model functionEntry (· = function) fun _ => false where
  body h := h ▸ Clight.Statement.callsWithin_of_callFree _ hbody
  resolves _ _ h := nomatch h

/-- The states of a call of a function of `S` with the call continuation `bottom` before it
returns to `bottom`: the call states of the functions of `S`, the states that execute a statement
that satisfies `callsWithin callee` in a frame of `SetFrame functionEntry S`, and the states that
return to a call continuation, each with a continuation that satisfies `CallsWithinTo` down to
`bottom` with the frames of `SetFrame functionEntry S`. -/
inductive CallsState (functionEntry : FunctionEntry model) (S : Clight.Function → Prop)
    (callee : Clight.Expr → Bool) (bottom : Continuation model) : State model → Prop where
  | calling {function : Clight.Function} {arguments : List model.Value}
      {continuation : Continuation model} {memory : model.Memory} (hfunction : S function)
      (hcontinuation : continuation.CallsWithinTo callee (SetFrame functionEntry S) bottom) :
    CallsState functionEntry S callee bottom
      (.calling (.internal function) arguments continuation memory)
  | executing {function : Clight.Function} {statement : Clight.Statement}
      {continuation : Continuation model} {locals : LocalEnvironment model}
      {temps : TempEnvironment model} {memory : model.Memory}
      (hframe : SetFrame functionEntry S function locals)
      (hstatement : statement.callsWithin callee)
      (hcontinuation : continuation.CallsWithinTo callee (SetFrame functionEntry S) bottom) :
    CallsState functionEntry S callee bottom
      (.executing function statement continuation locals temps memory)
  | returning {value : model.Value} {continuation : Continuation model} {memory : model.Memory}
      (hcontinuation : continuation.CallsWithinTo callee (SetFrame functionEntry S) bottom)
      (call : continuation.IsCall) :
    CallsState functionEntry S callee bottom (.returning value continuation memory)

variable {functionEntry : FunctionEntry model} {S : Clight.Function → Prop}
  {bottom : Continuation model}

theorem CallsState.not_callsExternal {state : State model}
    (h : CallsState functionEntry S callee bottom state) : ¬ state.CallsExternal := by
  cases h with
  | calling => simp [State.CallsExternal]
  | returning => simp [State.CallsExternal]
  | @executing _ statement _ _ _ _ _ hs _ =>
    cases statement <;> simp_all [State.CallsExternal, Clight.Statement.callsWithin]

/-- A step from a state of `CallsState` is deterministic, trace included. -/
theorem CallsState.step_unique (hmodel : StepFunctional model functionEntry)
    {state target target' : State model} {trace trace' : model.Trace}
    (h : CallsState functionEntry S callee bottom state)
    (hstep : Step model functionEntry state trace target)
    (hstep' : Step model functionEntry state trace' target') : trace = trace' ∧ target = target' :=
  Step.unique hmodel h.not_callsExternal hstep hstep'

/-- `base` is not larger than a continuation rebased onto it. -/
theorem Continuation.sizeOf_le_rebase (continuation base : Continuation model) :
    sizeOf base ≤ sizeOf (continuation.rebase base) := by
  induction continuation with
  | stop => exact Nat.le_refl _
  | sequence _ _ ih => simp only [Continuation.rebase, Continuation.sequence.sizeOf_spec]; omega
  | loopBody _ _ _ ih => simp only [Continuation.rebase, Continuation.loopBody.sizeOf_spec]; omega
  | loopIncrement _ _ _ ih =>
    simp only [Continuation.rebase, Continuation.loopIncrement.sizeOf_spec]; omega
  | switch _ ih => simp only [Continuation.rebase, Continuation.switch.sizeOf_spec]; omega
  | call _ _ _ _ _ ih => simp only [Continuation.rebase, Continuation.call.sizeOf_spec]; omega

/-- A caller frame over a continuation rebased onto `base` is not `base`. -/
theorem Continuation.call_rebase_ne {base : Continuation model} (result : Option Clight.Ident)
    (function : Clight.Function) (locals : LocalEnvironment model) (temps : TempEnvironment model)
    (rest : Continuation model) :
    Continuation.call result function locals temps (rest.rebase base) ≠ base := by
  intro h
  have hsize := congrArg sizeOf h
  have hle := Continuation.sizeOf_le_rebase rest base
  simp only [Continuation.call.sizeOf_spec] at hsize
  omega

end ClightSemantics
end LeanCodegen.CompCert.V318
