/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.DeterministicCalls

/-!
# Determinism of the Clight steps of functions closed under internal and functional external calls

`CallsClosed` (`Semantics.DeterministicCalls`) covers a set `S` of internal functions whose calls
find only functions of `S`. This module adds a set `E` of external functions whose calls are
functional.

* `ExternalsFunctional model E`: from the same arguments and memory, every two calls of an
  external function of `E` have the same trace, result and final memory;
  `ExternalsFunctional.mono`: it holds for every subset of `E`.
* `ExternalCallsClosed model functionEntry S E callee`: the body of every function of `S`
  satisfies `callsWithin callee`, and in a frame of `SetFrame functionEntry S`, every function
  value of an expression that satisfies `callee` is found (`Model.findFunction`) as an internal
  function of `S` or as an external function of `E`. `CallsClosed.externalCallsClosed`:
  `CallsClosed` is the case where `E` is empty.
* `CallsInto model functionEntry S T callee`: the same for a set `T` of function definitions in the
  place of the external functions of `E`. A step from a state of `CallsState` stays in these states or
  calls a function of `T` (`CallsState.step`).
* `ExternalCallsState functionEntry S E callee bottom`: the states of `CallsState` and the call
  states of the external functions of `E` whose continuation is a call continuation that satisfies
  `CallsWithinTo` down to `bottom`. When `S` and `E` are `ExternalCallsClosed`, a step from such a
  state that does not return to `bottom` reaches such a state (`ExternalCallsState.step`); when
  `E` is also `ExternalsFunctional`, the step is deterministic, trace included
  (`ExternalCallsState.step_unique`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

variable {model : Model} {callee : Clight.Expr → Bool}

/-- The calls of the external functions of `E` are functional: from the same arguments and
memory, every two calls of an external function of `E` have the same trace, result and final
memory. -/
def ExternalsFunctional (model : Model) (E : Clight.ExternalFunction → Prop) : Prop :=
  ∀ {external : Clight.ExternalFunction} {arguments : List model.Value} {memory : model.Memory}
    {trace trace' : model.Trace} {result result' : model.Value}
    {memory' memory'' : model.Memory}, E external →
    model.externalCall external arguments memory trace result memory' →
      model.externalCall external arguments memory trace' result' memory'' →
        trace = trace' ∧ result = result' ∧ memory' = memory''

/-- `ExternalsFunctional` holds for every subset `E'` of a set `E` of functional external
functions. -/
theorem ExternalsFunctional.mono {E E' : Clight.ExternalFunction → Prop}
    (functional : ExternalsFunctional model E) (sub : ∀ {external}, E' external → E external) :
    ExternalsFunctional model E' :=
  fun member h h' => functional (sub member) h h'

/-- **A set of internal functions closed under calls into itself and into a set of external
functions.** The body of every function of `S` has no `builtin` and the function expression of
each of its calls satisfies `callee` (`Clight.Statement.callsWithin`); in a frame of a function
of `S` whose local variables are those of an entry of the function, every function value of an
expression that satisfies `callee`, from every temporaries and memory, that the model finds
(`Model.findFunction`) is an internal function of `S` or an external function of `E`. -/
structure ExternalCallsClosed (model : Model) (functionEntry : FunctionEntry model)
    (S : Clight.Function → Prop) (E : Clight.ExternalFunction → Prop)
    (callee : Clight.Expr → Bool) : Prop where
  body : ∀ {function : Clight.Function}, S function → function.body.callsWithin callee = true
  resolves : ∀ {function : Clight.Function} {locals : LocalEnvironment model}
    {temps : TempEnvironment model} {memory : model.Memory} {expression : Clight.Expr}
    {value : model.Value} {fundef : Clight.Fundef}, S function →
      EntryLocals functionEntry function locals → callee expression = true →
        EvalExpr model locals temps memory expression value →
          model.findFunction value = some fundef →
            (∃ function', fundef = .internal function' ∧ S function') ∨
              ∃ external argumentTypes resultType convention,
                fundef = .external external argumentTypes resultType convention ∧ E external

variable {functionEntry : FunctionEntry model} {S : Clight.Function → Prop}
  {E : Clight.ExternalFunction → Prop} {bottom : Continuation model}

/-- A set closed under internal calls is closed under calls with no external function. -/
theorem CallsClosed.externalCallsClosed (closed : CallsClosed model functionEntry S callee) :
    ExternalCallsClosed model functionEntry S (fun _ => False) callee where
  body := closed.body
  resolves hS hlocals hcallee heval hfind := .inl (closed.resolves hS hlocals hcallee heval hfind)

/-- **A set of internal functions that call only each other and the functions of `T`.** This is
`ExternalCallsClosed` with any set `T` of function definitions in the place of the external functions
of `E` (`ExternalCallsClosed.callsInto`). A function of `T` can be an internal one whose own calls are
not described. -/
structure CallsInto (model : Model) (functionEntry : FunctionEntry model)
    (S : Clight.Function → Prop) (T : Clight.Fundef → Prop) (callee : Clight.Expr → Bool) :
    Prop where
  body : ∀ {function : Clight.Function}, S function → function.body.callsWithin callee = true
  resolves : ∀ {function : Clight.Function} {locals : LocalEnvironment model}
    {temps : TempEnvironment model} {memory : model.Memory} {expression : Clight.Expr}
    {value : model.Value} {fundef : Clight.Fundef}, S function →
      EntryLocals functionEntry function locals → callee expression = true →
        EvalExpr model locals temps memory expression value →
          model.findFunction value = some fundef →
            (∃ function', fundef = .internal function' ∧ S function') ∨ T fundef

variable {T : Clight.Fundef → Prop}

/-- `ExternalCallsClosed` is `CallsInto` the external functions of `E`. -/
theorem ExternalCallsClosed.callsInto (closed : ExternalCallsClosed model functionEntry S E callee) :
    CallsInto model functionEntry S (fun fundef => ∃ external argumentTypes resultType convention,
      fundef = .external external argumentTypes resultType convention ∧ E external) callee :=
  ⟨closed.body, closed.resolves⟩

/-- `CallsInto` the external functions of `E` is `ExternalCallsClosed`. -/
theorem CallsInto.externalCallsClosed
    (closed : CallsInto model functionEntry S
      (fun fundef => ∃ external argumentTypes resultType convention,
        fundef = .external external argumentTypes resultType convention ∧ E external) callee) :
    ExternalCallsClosed model functionEntry S E callee :=
  ⟨closed.body, closed.resolves⟩

/-- `arguments` are values cast to the parameter types of `fundef`, as at every call of `fundef`. -/
def CastArguments (model : Model) (fundef : Clight.Fundef) (arguments : List model.Value) : Prop :=
  ∃ locals temps memory expressions types result convention,
    EvalExprList model locals temps memory expressions types arguments ∧
      fundefType fundef = .function types result convention

/-- The arguments of a call of a function with one parameter: one value cast to its type. -/
theorem CastArguments.single {function : Clight.Function} {type : Clight.CType}
    (parameters : function.parameters.map Prod.snd = [type]) {arguments : List model.Value}
    (cast : CastArguments model (.internal function) arguments) :
    ∃ value source memory argument, model.cast value source type memory = some argument ∧
      arguments = [argument] := by
  obtain ⟨_, _, _, _, types, _, _, evaluated, same⟩ := cast
  obtain rfl : [type] = types := parameters.symm.trans (Clight.CType.function.inj same).1
  cases evaluated with
  | cons _ equation rest => cases rest; exact ⟨_, _, _, _, equation, rfl⟩

/-- The states of a call of a function of `S` with the call continuation `bottom` before it
returns to `bottom`, when the functions of `S` may call the external functions of `E`: the states
of `CallsState functionEntry S callee bottom`, and the call states of the external functions of
`E` whose continuation is a call continuation that satisfies `CallsWithinTo` down to `bottom` with
the frames of `SetFrame functionEntry S`. -/
inductive ExternalCallsState (functionEntry : FunctionEntry model) (S : Clight.Function → Prop)
    (E : Clight.ExternalFunction → Prop) (callee : Clight.Expr → Bool)
    (bottom : Continuation model) : State model → Prop where
  | internal {state : State model} (h : CallsState functionEntry S callee bottom state) :
    ExternalCallsState functionEntry S E callee bottom state
  | external {external : Clight.ExternalFunction} {argumentTypes : List Clight.CType}
      {resultType : Clight.CType} {convention : Clight.CallingConvention}
      {arguments : List model.Value} {continuation : Continuation model} {memory : model.Memory}
      (hexternal : E external)
      (hcontinuation : continuation.CallsWithinTo callee (SetFrame functionEntry S) bottom)
      (call : continuation.IsCall) :
    ExternalCallsState functionEntry S E callee bottom
      (.calling (.external external argumentTypes resultType convention) arguments continuation
        memory)

/-- A step from a state of `CallsState functionEntry S callee bottom` that does not return to `bottom`
reaches such a state or calls a function of `T`, on arguments cast to its parameter types, when the
functions of `S` call only each other and those of `T`. -/
theorem CallsState.step (closed : CallsInto model functionEntry S T callee)
    {state target : State model} {trace : model.Trace}
    (h : CallsState functionEntry S callee bottom state)
    (hnot : ∀ value memory, state ≠ .returning value bottom memory)
    (hstep : Step model functionEntry state trace target) :
    CallsState functionEntry S callee bottom target ∨
      ∃ fundef arguments continuation memory,
        target = .calling fundef arguments continuation memory ∧ T fundef ∧
          CastArguments model fundef arguments ∧
          continuation.CallsWithinTo callee (SetFrame functionEntry S) bottom ∧
          continuation.IsCall := by
  cases h with
  | calling hf hk =>
    cases hstep with
    | internalFunction hentry =>
      exact .inl (.executing ⟨hf, _, _, _, _, hentry⟩ (closed.body hf) hk)
  | returning hk call =>
    rcases hk.eq_or_call call with rfl | ⟨result, function, locals, temps, rest, rfl, hframe, hrest⟩
    · exact absurd rfl (hnot _ _)
    · cases hstep with
      | returnState => exact .inl (.executing hframe rfl hrest)
  | executing hframe hs hk =>
    cases hstep with
    | assign => exact .inl (.executing hframe rfl hk)
    | setTemp => exact .inl (.executing hframe rfl hk)
    | call _ hfunction harguments hfind htype =>
      simp only [Clight.Statement.callsWithin] at hs
      rcases closed.resolves hframe.1 hframe.2 hs hfunction hfind with ⟨function', rfl, hf'⟩ | found
      · exact .inl (.calling hf' (Or.inr ⟨hframe, hk⟩))
      · exact .inr ⟨_, _, _, _, rfl, found, ⟨_, _, _, _, _, _, _, harguments, htype⟩,
          Or.inr ⟨hframe, hk⟩, trivial⟩
    | builtin => simp [Clight.Statement.callsWithin] at hs
    | sequence =>
      simp only [Clight.Statement.callsWithin, Bool.and_eq_true] at hs
      exact .inl (.executing hframe hs.1 ⟨hs.2, hk⟩)
    | skipSequence => exact .inl (.executing hframe hk.1 hk.2)
    | continueSequence => exact .inl (.executing hframe rfl hk.2)
    | breakSequence => exact .inl (.executing hframe rfl hk.2)
    | ifThenElse =>
      simp only [Clight.Statement.callsWithin, Bool.and_eq_true] at hs
      split
      · exact .inl (.executing hframe hs.1 hk)
      · exact .inl (.executing hframe hs.2 hk)
    | loop =>
      have hs' := hs
      simp only [Clight.Statement.callsWithin, Bool.and_eq_true] at hs'
      exact .inl (.executing hframe hs'.1 ⟨hs'.1, hs'.2, hk⟩)
    | skipLoopBody => exact .inl (.executing hframe hk.2.1 hk)
    | continueLoopBody => exact .inl (.executing hframe hk.2.1 hk)
    | breakLoopBody => exact .inl (.executing hframe rfl hk.2.2)
    | skipLoopIncrement =>
      exact .inl
        (.executing hframe (by simp [Clight.Statement.callsWithin, hk.1, hk.2.1]) hk.2.2)
    | breakLoopIncrement => exact .inl (.executing hframe rfl hk.2.2)
    | returnNone =>
      exact .inl (.returning hk.callContinuation (Continuation.isCall_callContinuation _))
    | returnSome =>
      exact .inl (.returning hk.callContinuation (Continuation.isCall_callContinuation _))
    | skipCall hcall => exact .inl (.returning hk hcall)
    | switch =>
      simp only [Clight.Statement.callsWithin] at hs
      exact .inl (.executing hframe
        (sequenceOfLabeledStatements_callsWithin (selectSwitch_callsWithin hs)) hk)
    | skipSwitch => exact .inl (.executing hframe rfl hk)
    | breakSwitch => exact .inl (.executing hframe rfl hk)
    | continueSwitch => exact .inl (.executing hframe rfl hk)
    | label =>
      simp only [Clight.Statement.callsWithin] at hs
      exact .inl (.executing hframe hs hk)
    | goto hfind =>
      obtain ⟨hs', hk'⟩ := findLabel_callsWithin (closed.body hframe.1) hk.callContinuation hfind
      exact .inl (.executing hframe hs' hk')

/-- When `S` and `E` are closed under calls and `bottom` is a call continuation, a step from a
state of `ExternalCallsState functionEntry S E callee bottom` that does not return to `bottom`
reaches a state of `ExternalCallsState functionEntry S E callee bottom`. -/
theorem ExternalCallsState.step (closed : ExternalCallsClosed model functionEntry S E callee)
    (hbottom : bottom.IsCall) {state target : State model} {trace : model.Trace}
    (h : ExternalCallsState functionEntry S E callee bottom state)
    (hnot : ∀ value memory, state ≠ .returning value bottom memory)
    (hstep : Step model functionEntry state trace target) :
    ExternalCallsState functionEntry S E callee bottom target := by
  -- `CallsState.step` does not need this premise; it stays in the statement.
  have _ := hbottom
  cases h with
  | external _ hk call =>
    cases hstep with
    | externalFunction => exact .internal (.returning hk call)
  | internal h =>
    rcases h.step closed.callsInto hnot hstep with
      h | ⟨_, _, _, _, rfl, ⟨_, _, _, _, rfl, hE⟩, _, hk, call⟩
    · exact .internal h
    · exact .external hE hk call

/-- A step from a state of `ExternalCallsState` is deterministic, trace included, when the calls
of the external functions of `E` are functional. -/
theorem ExternalCallsState.step_unique (hmodel : StepFunctional model functionEntry)
    (functional : ExternalsFunctional model E) {state target target' : State model}
    {trace trace' : model.Trace} (h : ExternalCallsState functionEntry S E callee bottom state)
    (hstep : Step model functionEntry state trace target)
    (hstep' : Step model functionEntry state trace' target') : trace = trace' ∧ target = target' := by
  cases h with
  | internal h => exact h.step_unique hmodel hstep hstep'
  | external hE _ _ =>
    cases hstep with
    | externalFunction hexternal =>
      cases hstep' with
      | externalFunction hexternal' =>
        obtain ⟨rfl, rfl, rfl⟩ := functional hE hexternal hexternal'
        exact ⟨rfl, rfl⟩

end CertiLean.CompCert.V318.ClightSemantics
