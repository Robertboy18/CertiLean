/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (cfrontend/Clight.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Semantics.Step

/-!
# Multi-step Clight executions

`Steps`, finite sequences of Clight transitions that keep each transition's trace, with
the composition lemmas generated-code proofs are built from: single steps, transitivity,
resolved `goto`, and entry into an internal function. A group of lemmas handles the
right-associated `sourceSeq` shape: exposing a nonempty head statement, continuing after
it reduces to `skip`, and entering a label at the head.

Most of the module executes the statement shapes CompCert's expression simplification
produces: sequences and conditionals; void and non-void calls to external or resolved
internal callees, with results placed in a fresh temporary, followed by a verified
statement, or stored through an l-value; the `makeseq` forms of plain assignments and
temporary updates; and value returns into the caller's result temporary. It closes with
`InitialState`, the invocation of the program's `main`, and `FinalState`, normal
termination with a 32-bit integer result.
-/

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

/-- A finite sequence of Clight transitions, retaining each transition trace. -/
inductive Steps
    (model : Model)
    (functionEntry : FunctionEntry model) :
    State model → List model.Trace → State model → Prop where
  | refl (state : State model) :
      Steps model functionEntry state [] state
  | cons
      (hstep :
        Step model functionEntry source trace middle)
      (htail :
        Steps model functionEntry middle traces target) :
      Steps model functionEntry source
        (trace :: traces) target

theorem Steps.single
    {model : Model}
    {functionEntry : FunctionEntry model}
    {source target : State model}
    {trace : model.Trace}
    (hstep : Step model functionEntry source trace target) :
    Steps model functionEntry source [trace] target := by
  exact .cons hstep (.refl target)

/-- Execute one resolved Clight `goto`, using the function-body label lookup. -/
theorem Steps.goto
    {model : Model}
    {functionEntry : FunctionEntry model}
    {function : Clight.Function}
    {label : Clight.Ident}
    {statement : Clight.Statement}
    {continuation continuation' : Continuation model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory : model.Memory}
    (hfind :
      findLabel label function.body
          continuation.callContinuation =
        some (statement, continuation')) :
    Steps model functionEntry
      (.executing function (.goto label)
        continuation locals temps memory)
      [model.emptyTrace]
      (.executing function statement
        continuation' locals temps memory) := by
  exact Steps.single (Step.goto hfind)

theorem Steps.trans
    {model : Model}
    {functionEntry : FunctionEntry model}
    {first middle last : State model}
    {firstTraces secondTraces : List model.Trace}
    (hfirst :
      Steps model functionEntry first firstTraces middle)
    (hsecond :
      Steps model functionEntry middle secondTraces last) :
    Steps model functionEntry first
      (firstTraces ++ secondTraces) last := by
  induction hfirst with
  | refl =>
      simpa using hsecond
  | cons hstep htail inductionHypothesis =>
      exact .cons hstep (inductionHypothesis hsecond)

/-- Enter an internal Clight function and continue with its body execution. -/
theorem Steps.internal_function
    {model : Model}
    {functionEntry : FunctionEntry model}
    (function : Clight.Function)
    (arguments : List model.Value)
    (continuation : Continuation model)
    (memory memory' : model.Memory)
    (locals : LocalEnvironment model)
    (temps : TempEnvironment model)
    (bodyTraces : List model.Trace)
    (target : State model)
    (hentry :
      functionEntry function arguments memory
        locals temps memory')
    (hbody :
      Steps model functionEntry
        (.executing function function.body continuation
          locals temps memory')
        bodyTraces target) :
    Steps model functionEntry
      (.calling (.internal function) arguments continuation memory)
      (model.emptyTrace :: bodyTraces)
      target := by
  exact .cons (.internalFunction hentry) hbody

/--
Trace prefix introduced when a nonempty statement is exposed at the head of
a `sourceSeq`. A nonempty suffix contributes the administrative Clight
`sequence` transition.
-/
def sourceSeqHeadTraces
    (model : Model)
    (tail : List Clight.Statement)
    (traces : List model.Trace) :
    List model.Trace :=
  match Clight.Statement.sourceSeq tail with
  | .skip => traces
  | _ => model.emptyTrace :: traces

/-- A sequence frame does not change the call continuation. -/
@[simp]
theorem Continuation.callContinuation_sequence
    {model : Model}
    (next : Clight.Statement)
    (continuation : Continuation model) :
    (Continuation.sequence next continuation).callContinuation =
      continuation.callContinuation :=
  rfl

/-- A loop-body frame does not change the call continuation. -/
@[simp]
theorem Continuation.callContinuation_loopBody
    {model : Model}
    (body increment : Clight.Statement)
    (continuation : Continuation model) :
    (Continuation.loopBody body increment continuation).callContinuation =
      continuation.callContinuation :=
  rfl

/-- A loop-increment frame does not change the call continuation. -/
@[simp]
theorem Continuation.callContinuation_loopIncrement
    {model : Model}
    (body increment : Clight.Statement)
    (continuation : Continuation model) :
    (Continuation.loopIncrement body increment continuation).callContinuation =
      continuation.callContinuation :=
  rfl

/-- A switch frame does not change the call continuation. -/
@[simp]
theorem Continuation.callContinuation_switch
    {model : Model}
    (continuation : Continuation model) :
    (Continuation.switch continuation).callContinuation =
      continuation.callContinuation :=
  rfl

/-- The call continuation of a call continuation is itself. -/
@[simp]
theorem Continuation.callContinuation_callContinuation
    {model : Model}
    (continuation : Continuation model) :
    continuation.callContinuation.callContinuation =
      continuation.callContinuation := by
  induction continuation with
  | stop => rfl
  | sequence _ _ ih => exact ih
  | loopBody _ _ _ ih => exact ih
  | loopIncrement _ _ _ ih => exact ih
  | switch _ ih => exact ih
  | call => rfl

/-- The continuation after a source-sequence suffix has the same call continuation. -/
theorem Continuation.callContinuation_afterSourceSeq
    {model : Model}
    (tail : List Clight.Statement)
    (continuation : Continuation model) :
    (Continuation.afterSourceSeq tail continuation).callContinuation =
      continuation.callContinuation := by
  generalize hsuffix :
      Clight.Statement.sourceSeq tail = suffix
  cases suffix <;>
    simp [Continuation.afterSourceSeq, hsuffix]

/--
Expose a nonempty head statement from the exact right-associated sequence
generated by `Clight.Statement.sourceSeq`, then reuse its execution under the
continuation for the remaining suffix.
-/
theorem Steps.sourceSeq_head
    {model : Model}
    {functionEntry : FunctionEntry model}
    (function : Clight.Function)
    (statement : Clight.Statement)
    (tail : List Clight.Statement)
    (continuation : Continuation model)
    (locals : LocalEnvironment model)
    (temps : TempEnvironment model)
    (memory : model.Memory)
    (traces : List model.Trace)
    (target : State model)
    (hstatement :
      statement ≠ .skip)
    (hexecution :
      Steps model functionEntry
        (.executing function statement
          (Continuation.afterSourceSeq tail continuation)
          locals temps memory)
        traces target) :
    Steps model functionEntry
      (.executing function
        (Clight.Statement.sourceSeq (statement :: tail))
        continuation locals temps memory)
      (sourceSeqHeadTraces model tail traces)
      target := by
  generalize hsuffix :
      Clight.Statement.sourceSeq tail = suffix at hexecution ⊢
  cases suffix <;>
    simp_all [Clight.Statement.sourceSeq,
      Clight.Statement.sourceSequence,
      Continuation.afterSourceSeq, sourceSeqHeadTraces]
  all_goals
    exact .cons .sequence hexecution

/--
After one source-sequence head reduces to `skip`, either the suffix is empty
and execution is already at the source sequence, or one `skip` transition
enters its nonempty suffix.
-/
theorem Steps.skip_afterSourceSeq
    {model : Model}
    {functionEntry : FunctionEntry model}
    (function : Clight.Function)
    (statements : List Clight.Statement)
    (continuation : Continuation model)
    (locals : LocalEnvironment model)
    (temps : TempEnvironment model)
    (memory : model.Memory) :
    Steps model functionEntry
      (.executing function .skip
        (Continuation.afterSourceSeq statements continuation)
        locals temps memory)
      (sourceSeqHeadTraces model statements [])
      (.executing function
        (Clight.Statement.sourceSeq statements)
        continuation locals temps memory) := by
  generalize hsuffix :
      Clight.Statement.sourceSeq statements = suffix
  cases suffix <;>
    simp [Continuation.afterSourceSeq, sourceSeqHeadTraces, hsuffix]
  all_goals
    first
    | exact .refl _
    | exact .single .skipSequence

/--
Enter a label occurring at the head of an exact source statement sequence.
The continuation retains the remaining source-sequence suffix.
-/
theorem Steps.sourceSeq_label_head
    {model : Model}
    {functionEntry : FunctionEntry model}
    (function : Clight.Function)
    (label : Clight.Ident)
    (body : Clight.Statement)
    (tail : List Clight.Statement)
    (continuation : Continuation model)
    (locals : LocalEnvironment model)
    (temps : TempEnvironment model)
    (memory : model.Memory) :
    Steps model functionEntry
      (.executing function
        (Clight.Statement.sourceSeq
          (Clight.Statement.label label body :: tail))
        continuation locals temps memory)
      (sourceSeqHeadTraces model tail [model.emptyTrace])
      (.executing function body
        (Continuation.afterSourceSeq tail continuation)
        locals temps memory) := by
  apply Steps.sourceSeq_head
  · intro hequality
    cases hequality
  · exact .cons .label (.refl _)

/--
Execute the left side of a Clight sequence to `skip`, enter the right side,
and continue with an existing execution of that right side.
-/
theorem Steps.sequence_then
    {model : Model}
    {functionEntry : FunctionEntry model}
    (function : Clight.Function)
    (first second : Clight.Statement)
    (continuation : Continuation model)
    (locals locals' : LocalEnvironment model)
    (temps temps' : TempEnvironment model)
    (memory memory' : model.Memory)
    (firstTraces secondTraces : List model.Trace)
    (target : State model)
    (hfirst :
      Steps model functionEntry
        (.executing function first
          (.sequence second continuation)
          locals temps memory)
        firstTraces
        (.executing function .skip
          (.sequence second continuation)
          locals' temps' memory'))
    (hsecond :
      Steps model functionEntry
        (.executing function second continuation
          locals' temps' memory')
        secondTraces target) :
    Steps model functionEntry
      (.executing function (.sequence first second)
        continuation locals temps memory)
      (model.emptyTrace ::
        firstTraces ++ model.emptyTrace :: secondTraces)
      target := by
  exact .cons .sequence <|
    hfirst.trans <|
      .cons .skipSequence hsecond

/--
`CallResolution model locals temps memory functionExpression arguments argumentTypes resultType
convention argumentValues calledFunction` is the caller side of the Clight call
`functionExpression(arguments)` in the state `locals`, `temps`, `memory`: the type of
`functionExpression` classifies as the function type with `argumentTypes`, `resultType` and
`convention`; `functionExpression` evaluates to `functionValue`, which finds `calledFunction`, a
function definition of that type; and `arguments` evaluate to `argumentValues` at
`argumentTypes`. These are the premises of the `call` step (`Step.call`); the callee's execution
is not part of it.
-/
structure CallResolution
    (model : Model)
    (locals : LocalEnvironment model)
    (temps : TempEnvironment model)
    (memory : model.Memory)
    (functionExpression : Clight.Expr)
    (arguments : List Clight.Expr)
    (argumentTypes : List Clight.CType)
    (resultType : Clight.CType)
    (convention : Clight.CallingConvention)
    (argumentValues : List model.Value)
    (calledFunction : Clight.Fundef) : Type where
  /-- The value of the function expression. -/
  functionValue : model.Value
  /-- The type of the function expression classifies as the call's function type. -/
  classify :
    model.classifyFunction functionExpression.typeOf =
      some (argumentTypes, resultType, convention)
  /-- The function expression evaluates to `functionValue`. -/
  evaluateFunction :
    EvalExpr model locals temps memory functionExpression functionValue
  /-- The arguments evaluate to `argumentValues` at `argumentTypes`. -/
  evaluateArguments :
    EvalExprList model locals temps memory arguments argumentTypes argumentValues
  /-- `functionValue` finds `calledFunction`. -/
  findFunction : model.findFunction functionValue = some calledFunction
  /-- `calledFunction` has the call's function type. -/
  functionType :
    fundefType calledFunction = .function argumentTypes resultType convention

/--
Execute a resolved call after a `skip`, into the temporary `destination` or with no result: the
three caller-side administrative transitions followed by every callee execution from the calling
state, internal or external, to every state `target`.
-/
theorem Steps.sequence_skip_resolved_call
    {model : Model}
    {functionEntry : FunctionEntry model}
    {function : Clight.Function}
    {destination : Option Clight.Ident}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {calledFunction : Clight.Fundef}
    {continuation : Continuation model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory : model.Memory}
    {argumentValues : List model.Value}
    {calleeTraces : List model.Trace}
    {target : State model}
    (call :
      CallResolution model locals temps memory functionExpression arguments
        argumentTypes resultType convention argumentValues calledFunction)
    (hcallee :
      Steps model functionEntry
        (.calling calledFunction argumentValues
          (.call destination function locals temps continuation)
          memory)
        calleeTraces target) :
    Steps model functionEntry
      (.executing function
        (.sequence .skip (.call destination functionExpression arguments))
        continuation locals temps memory)
      ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        calleeTraces)
      target :=
  .cons .sequence <|
    .cons .skipSequence <|
      .cons
        (.call call.classify call.evaluateFunction call.evaluateArguments
          call.findFunction call.functionType)
        hcallee

/--
Execute a resolved non-void call into a temporary.

The supplied callee execution may be either an internal Clight function or an
external function. This factors the three caller-side administrative
transitions from the callee-specific execution and return transition.
-/
theorem Steps.sequence_skip_resolved_call_result
    {model : Model}
    {functionEntry : FunctionEntry model}
    {function : Clight.Function}
    {result : Clight.Ident}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {calledFunction : Clight.Fundef}
    {continuation : Continuation model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory memory' : model.Memory}
    {resultValue : model.Value}
    {argumentValues : List model.Value}
    {calleeTraces : List model.Trace}
    (call :
      CallResolution model locals temps memory functionExpression arguments
        argumentTypes resultType convention argumentValues calledFunction)
    (hcallee :
      Steps model functionEntry
        (.calling calledFunction argumentValues
          (.call (some result) function locals temps continuation)
          memory)
        calleeTraces
        (.executing function .skip continuation locals
          (temps.set result resultValue) memory')) :
    Steps model functionEntry
      (.executing function
        (Clight.Statement.makeSeq
          [.call (some result) functionExpression arguments])
        continuation locals temps memory)
      ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        calleeTraces)
      (.executing function .skip continuation locals
        (temps.set result resultValue) memory') :=
  Steps.sequence_skip_resolved_call call hcallee

/--
Execute a resolved void call with no expression setup statements.

The callee may be either an internal
Clight function or an external function. `call` holds the premises of the
`call` step; the supplied callee execution includes its return to the caller's
`skip` state.
-/
theorem Steps.sequence_skip_resolved_void_call
    {model : Model}
    {functionEntry : FunctionEntry model}
    {function : Clight.Function}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {calledFunction : Clight.Fundef}
    {continuation : Continuation model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory memory' : model.Memory}
    {argumentValues : List model.Value}
    {calleeTraces : List model.Trace}
    (call :
      CallResolution model locals temps memory functionExpression arguments
        argumentTypes resultType convention argumentValues calledFunction)
    (hcallee :
      Steps model functionEntry
        (.calling calledFunction argumentValues
          (.call none function locals temps continuation)
          memory)
        calleeTraces
        (.executing function .skip continuation
          locals temps memory')) :
    Steps model functionEntry
      (.executing function
        (.sequence .skip
          (.call none functionExpression arguments))
        continuation locals temps memory)
      ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        calleeTraces)
      (.executing function .skip continuation
        locals temps memory') :=
  Steps.sequence_skip_resolved_call call hcallee

/--
Execute a resolved non-void call into a temporary and continue with the next
Clight statement.

The callee may be internal or external. The theorem exposes the exact nested
sequence produced when `SimplExpr` extracts a call from the expression that
precedes `statement`.
-/
theorem Steps.sequence_skip_resolved_call_result_then
    {model : Model}
    {functionEntry : FunctionEntry model}
    {function : Clight.Function}
    {result : Clight.Ident}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {calledFunction : Clight.Fundef}
    {statement : Clight.Statement}
    {continuation : Continuation model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory memory' : model.Memory}
    {resultValue : model.Value}
    {argumentValues : List model.Value}
    {calleeTraces statementTraces : List model.Trace}
    {target : State model}
    (call :
      CallResolution model locals temps memory functionExpression arguments
        argumentTypes resultType convention argumentValues calledFunction)
    (hcallee :
      Steps model functionEntry
        (.calling calledFunction argumentValues
          (.call (some result) function locals temps
            (.sequence statement continuation))
          memory)
        calleeTraces
        (.executing function .skip
          (.sequence statement continuation) locals
          (temps.set result resultValue) memory'))
    (hstatement :
      Steps model functionEntry
        (.executing function statement continuation locals
          (temps.set result resultValue) memory')
        statementTraces target) :
    Steps model functionEntry
      (.executing function
        (.sequence
          (Clight.Statement.makeSeq
            [.call (some result) functionExpression arguments])
          statement)
        continuation locals temps memory)
      (model.emptyTrace ::
        ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
          calleeTraces) ++
        model.emptyTrace :: statementTraces)
      target := by
  exact
    Steps.sequence_then function
      (Clight.Statement.makeSeq
        [.call (some result) functionExpression arguments])
      statement continuation locals locals temps
      (temps.set result resultValue) memory memory'
      ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        calleeTraces)
      statementTraces target
      (Steps.sequence_skip_resolved_call_result call hcallee)
      hstatement

/--
Execute a non-void external call into a temporary and then hand control to an
already verified statement. This is the exact nested-sequence shape produced
by CompCert's expression simplification for a call-valued assignment.
-/
theorem Steps.sequence_skip_external_call_result_then
    {model : Model}
    {functionEntry : FunctionEntry model}
    {function : Clight.Function}
    {result : Clight.Ident}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {statement : Clight.Statement}
    {continuation : Continuation model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory memory' : model.Memory}
    {resultValue : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    {statementTraces : List model.Trace}
    {target : State model}
    (call :
      CallResolution model locals temps memory functionExpression arguments
        argumentTypes resultType convention argumentValues
        (.external external argumentTypes resultType convention))
    (hexternal :
      model.externalCall external argumentValues memory
        trace resultValue memory')
    (hstatement :
      Steps model functionEntry
        (.executing function statement continuation
          locals (temps.set result resultValue) memory')
        statementTraces target) :
    Steps model functionEntry
      (.executing function
        (.sequence
          (.sequence .skip
            (.call (some result) functionExpression arguments))
          statement)
        continuation locals temps memory)
      ([model.emptyTrace, model.emptyTrace, model.emptyTrace,
          model.emptyTrace, trace, model.emptyTrace,
          model.emptyTrace] ++ statementTraces)
      target := by
  exact .cons .sequence <|
    .cons .sequence <|
      .cons .skipSequence <|
        .cons (.call call.classify call.evaluateFunction call.evaluateArguments
            call.findFunction call.functionType) <|
          .cons (.externalFunction hexternal) <|
            .cons .returnState <|
              .cons .skipSequence hstatement

/--
Execute a non-void external call into a fresh temporary and store that result
through a Clight l-value.
-/
theorem Steps.sequence_skip_external_call_result_assign
    {model : Model}
    {functionEntry : FunctionEntry model}
    {function : Clight.Function}
    {result : Clight.Ident}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {left : Clight.Expr}
    {continuation : Continuation model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory memory' memory'' : model.Memory}
    {resultValue converted : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (call :
      CallResolution model locals temps memory functionExpression arguments
        argumentTypes resultType convention argumentValues
        (.external external argumentTypes resultType convention))
    (hexternal :
      model.externalCall external argumentValues memory
        trace resultValue memory')
    (hlvalue :
      EvalLValue model locals (temps.set result resultValue)
        memory' left block offset bitfield)
    (hcast :
      model.cast resultValue resultType left.typeOf memory' =
        some converted)
    (hassign :
      model.assign left.typeOf memory'
        block offset bitfield converted memory'') :
    Steps model functionEntry
      (.executing function
        (.sequence
          (.sequence .skip
            (.call (some result) functionExpression arguments))
          (.assign left (.tempVariable result resultType)))
        continuation locals temps memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace,
        model.emptyTrace, trace, model.emptyTrace,
        model.emptyTrace, model.emptyTrace]
      (.executing function .skip continuation
        locals (temps.set result resultValue) memory'') := by
  apply Steps.sequence_skip_external_call_result_then
    (statement := .assign left (.tempVariable result resultType))
    (statementTraces := [model.emptyTrace])
    (target := .executing function .skip continuation
      locals (temps.set result resultValue) memory'')
    call hexternal
  exact .single <| .assign hlvalue
    (.temp (by simp [TempEnvironment.set]))
    hcast hassign

/--
Execute a resolved non-void call into a fresh temporary and store that result
through a Clight l-value. The callee may be internal or external; `call` holds
the premises of the `call` step.
-/
theorem Steps.sequence_skip_resolved_call_result_assign
    {model : Model}
    {functionEntry : FunctionEntry model}
    {function : Clight.Function}
    {result : Clight.Ident}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {calledFunction : Clight.Fundef}
    {left : Clight.Expr}
    {continuation : Continuation model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory memory' memory'' : model.Memory}
    {resultValue converted : model.Value}
    {argumentValues : List model.Value}
    {calleeTraces : List model.Trace}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (call :
      CallResolution model locals temps memory functionExpression arguments
        argumentTypes resultType convention argumentValues calledFunction)
    (hcallee :
      Steps model functionEntry
        (.calling calledFunction argumentValues
          (.call (some result) function locals temps
            (.sequence
              (.assign left
                (.tempVariable result resultType))
              continuation))
          memory)
        calleeTraces
        (.executing function .skip
          (.sequence
            (.assign left
              (.tempVariable result resultType))
            continuation)
          locals (temps.set result resultValue) memory'))
    (hlvalue :
      EvalLValue model locals (temps.set result resultValue)
        memory' left block offset bitfield)
    (hcast :
      model.cast resultValue resultType left.typeOf memory' =
        some converted)
    (hassign :
      model.assign left.typeOf memory'
        block offset bitfield converted memory'') :
    Steps model functionEntry
      (.executing function
        (.sequence
          (.sequence .skip
            (.call (some result) functionExpression arguments))
          (.assign left
            (.tempVariable result resultType)))
        continuation locals temps memory)
      (model.emptyTrace ::
        ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
          calleeTraces) ++
        [model.emptyTrace, model.emptyTrace])
      (.executing function .skip continuation
        locals (temps.set result resultValue) memory'') := by
  simpa [Clight.Statement.makeSeq,
    Clight.Statement.makeSeqFrom] using
    Steps.sequence_skip_resolved_call_result_then
      (function := function) (result := result)
      (statement := .assign left (.tempVariable result resultType))
      (continuation := continuation) (memory' := memory')
      (resultValue := resultValue) (calleeTraces := calleeTraces)
      (statementTraces := [model.emptyTrace])
      (target := .executing function .skip continuation
        locals (temps.set result resultValue) memory'')
      call hcallee
      (.single <| .assign hlvalue
        (.temp (by simp [TempEnvironment.set]))
        hcast hassign)

theorem Steps.sequence_skip_return_some
    {model : Model}
    {functionEntry : FunctionEntry model}
    (function : Clight.Function)
    (expression : Clight.Expr)
    (continuation : Continuation model)
    (locals : LocalEnvironment model)
    (temps : TempEnvironment model)
    (memory memory' : model.Memory)
    (value converted : model.Value)
    (heval :
      EvalExpr model locals temps memory expression value)
    (hcast :
      model.cast value expression.typeOf
          function.returnType memory =
        some converted)
    (hfree :
      model.freeLocals
        (model.blocksOfLocals locals) memory memory') :
    Steps model functionEntry
      (.executing function
        (.sequence .skip (.return (some expression)))
        continuation locals temps memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace]
      (.returning converted
        continuation.callContinuation memory') := by
  exact .cons .sequence <|
    .cons .skipSequence <|
      .cons (.returnSome heval hcast hfree) <|
        .refl _

/-- Initial invocation of the checked program's `main` function. -/
inductive InitialState
    (model : Model)
    (program : Clight.ProgramInput) :
    State model → Prop where
  | main
      (hmemory :
        model.initialMemory program = some memory)
      (hsymbol :
        model.findSymbol program.main = some block)
      (hfunction :
        model.findFunctionPointer block = some function)
      (htype :
        fundefType function =
          Clight.CType.function []
            (.int .i32 .signed Clight.noAttr)
            Clight.defaultCallingConvention) :
      InitialState model program
        (.calling function [] .stop memory)

/-- Normal whole-program termination with a 32-bit integer result. -/
inductive FinalState
    (model : Model) :
    State model → UInt32 → Prop where
  | main (bits : UInt32) (memory : model.Memory) :
      FinalState model
        (.returning (model.intValue bits) .stop memory) bits

end CertiLean.CompCert.V318.ClightSemantics
