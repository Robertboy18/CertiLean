/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Semantics.StepTactic

/-!
# Tests for `clight_steps`

Each example states a Clight execution with its exact traces and proves it
with `clight_steps`. Three examples check that a missing witness (an
external call, a function entry, or a proof that the head of a source
sequence is not `skip`) stops the tactic in front of that transition and
leaves the state open.
-/

namespace CertiLean.Tactic.ClightTests

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics

section Tests

variable {model : Model} {functionEntry : FunctionEntry model}
  {function : Clight.Function} {continuation : Continuation model}
  {locals : LocalEnvironment model} {temps : TempEnvironment model}
  {memory memory' memory'' : model.Memory}

/-- Sequences, skips and a temporary assignment from a supplied evaluation. -/
example (identifier : Clight.Ident) (expression : Clight.Expr) (value : model.Value)
    (heval : EvalExpr model locals temps memory expression value) :
    Steps model functionEntry
      (.executing function
        (.sequence .skip (.setTemp identifier expression))
        continuation locals temps memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace]
      (.executing function .skip continuation locals
        (temps.set identifier value) memory) := by
  clight_steps [heval]

/--
The read of the temporary that the first assignment set is proved by the
`@[clight_step]` fact `EvalExpr.temp_set_self`, which is not supplied.
-/
example (first second : Clight.Ident) (expression : Clight.Expr)
    (type : Clight.CType) (value : model.Value)
    (heval : EvalExpr model locals temps memory expression value) :
    Steps model functionEntry
      (.executing function
        (.sequence (.setTemp first expression)
          (.setTemp second (.tempVariable first type)))
        continuation locals temps memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace, model.emptyTrace]
      (.executing function .skip continuation locals
        ((temps.set first value).set second value) memory) := by
  clight_steps [heval]

/-- A void external call with every witness runs to the caller's `skip`. -/
example (functionExpression : Clight.Expr) (arguments : List Clight.Expr)
    (argumentTypes : List Clight.CType) (resultType : Clight.CType)
    (convention : Clight.CallingConvention)
    (external : Clight.ExternalFunction)
    (functionValue resultValue : model.Value)
    (argumentValues : List model.Value) (trace : model.Trace)
    (hclassify :
      model.classifyFunction functionExpression.typeOf =
        some (argumentTypes, resultType, convention))
    (hfunction :
      EvalExpr model locals temps memory functionExpression functionValue)
    (harguments :
      EvalExprList model locals temps memory
        arguments argumentTypes argumentValues)
    (hfind :
      model.findFunction functionValue =
        some (.external external argumentTypes resultType convention))
    (hexternal :
      model.externalCall external argumentValues memory
        trace resultValue memory') :
    Steps model functionEntry
      (.executing function
        (.sequence .skip (.call none functionExpression arguments))
        continuation locals temps memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace,
        trace, model.emptyTrace]
      (.executing function .skip continuation locals temps memory') := by
  clight_steps [hclassify, hfunction, harguments, hfind, hexternal]

/--
Without the external-call witness the tactic stops in front of the external
call. The open goal is that call state, and the caller finishes it.
-/
example (functionExpression : Clight.Expr) (arguments : List Clight.Expr)
    (argumentTypes : List Clight.CType) (resultType : Clight.CType)
    (convention : Clight.CallingConvention)
    (external : Clight.ExternalFunction)
    (functionValue : model.Value)
    (argumentValues : List model.Value) (trace : model.Trace)
    (hclassify :
      model.classifyFunction functionExpression.typeOf =
        some (argumentTypes, resultType, convention))
    (hfunction :
      EvalExpr model locals temps memory functionExpression functionValue)
    (harguments :
      EvalExprList model locals temps memory
        arguments argumentTypes argumentValues)
    (hfind :
      model.findFunction functionValue =
        some (.external external argumentTypes resultType convention))
    (hrest :
      Steps model functionEntry
        (.calling (.external external argumentTypes resultType convention)
          argumentValues (.call none function locals temps continuation)
          memory)
        [trace, model.emptyTrace]
        (.executing function .skip continuation locals temps memory')) :
    Steps model functionEntry
      (.executing function
        (.sequence .skip (.call none functionExpression arguments))
        continuation locals temps memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace,
        trace, model.emptyTrace]
      (.executing function .skip continuation locals temps memory') := by
  fail_if_success (clight_steps [hclassify, hfunction, harguments, hfind]; done)
  clight_steps [hclassify, hfunction, harguments, hfind]
  · show Steps model functionEntry
      (.calling (.external external argumentTypes resultType convention)
        argumentValues (.call none function locals temps continuation)
        memory) _ _
    exact hrest
  · rfl

/-- A known branch of an `if`, then a label, then a return into the caller. -/
example (condition : Clight.Expr) (conditionValue : model.Value)
    (label : Clight.Ident) (elseBranch : Clight.Statement)
    (result : Clight.Ident) (caller : Clight.Function)
    (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
    (expression : Clight.Expr) (value converted : model.Value)
    (heval : EvalExpr model locals temps memory condition conditionValue)
    (hbool : model.boolValue conditionValue condition.typeOf memory = some true)
    (hreturn : EvalExpr model locals temps memory expression value)
    (hcast : model.cast value expression.typeOf function.returnType memory = some converted)
    (hfree : model.freeLocals (model.blocksOfLocals locals) memory memory') :
    Steps model functionEntry
      (.executing function
        (.ifThenElse condition
          (.label label (.return (some expression))) elseBranch)
        (.call (some result) caller callerLocals callerTemps continuation)
        locals temps memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace, model.emptyTrace]
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result converted) memory') := by
  clight_steps [heval, hbool, hreturn, hcast, hfree]

/-- A callee execution proved elsewhere is spliced in after the call. -/
example (functionExpression : Clight.Expr) (arguments : List Clight.Expr)
    (argumentTypes : List Clight.CType) (resultType : Clight.CType)
    (convention : Clight.CallingConvention) (callee : Clight.Function)
    (functionValue resultValue : model.Value)
    (argumentValues : List model.Value) (result : Clight.Ident)
    (calleeTraces : List model.Trace)
    (hclassify :
      model.classifyFunction functionExpression.typeOf =
        some (argumentTypes, resultType, convention))
    (hfunction :
      EvalExpr model locals temps memory functionExpression functionValue)
    (harguments :
      EvalExprList model locals temps memory
        arguments argumentTypes argumentValues)
    (hfind : model.findFunction functionValue = some (.internal callee))
    (htype : fundefType (.internal callee) =
      Clight.CType.function argumentTypes resultType convention)
    (hcallee :
      Steps model functionEntry
        (.calling (.internal callee) argumentValues
          (.call (some result) function locals temps continuation) memory)
        calleeTraces
        (.executing function .skip continuation locals
          (temps.set result resultValue) memory')) :
    Steps model functionEntry
      (.executing function
        (Clight.Statement.makeSeq [.call (some result) functionExpression arguments])
        continuation locals temps memory)
      ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++ calleeTraces)
      (.executing function .skip continuation locals
        (temps.set result resultValue) memory') := by
  clight_steps [hclassify, hfunction, harguments, hfind, htype, hcallee]

/--
Function entry with an allocation witness, the callee's body equation, and
the return into the caller.
-/
example (callee caller : Clight.Function)
    (argument value converted : model.Value) (result : Clight.Ident)
    (expression : Clight.Expr) (calleeLocals : LocalEnvironment model)
    (calleeTemps : TempEnvironment model)
    (hentry :
      functionEntry callee [argument] memory calleeLocals calleeTemps memory')
    (body : callee.body = .return (some expression))
    (heval : EvalExpr model calleeLocals calleeTemps memory' expression value)
    (hcast :
      model.cast value expression.typeOf callee.returnType memory' =
        some converted)
    (hfree :
      model.freeLocals (model.blocksOfLocals calleeLocals) memory' memory'') :
    Steps model functionEntry
      (.calling (.internal callee) [argument]
        (.call (some result) caller locals temps continuation) memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace]
      (.executing caller .skip continuation locals
        (temps.set result converted) memory'') := by
  clight_steps [hentry, body, heval, hcast, hfree]

/--
An entry fact stated with the inductive `FunctionEntry1` serves the function
entry of `functionEntry1`, the definition that abbreviates it.
-/
example (allocator : LocalAllocator model) (callee caller : Clight.Function)
    (argument value converted : model.Value) (result : Clight.Ident)
    (expression : Clight.Expr) (calleeLocals : LocalEnvironment model)
    (calleeTemps : TempEnvironment model)
    (hentry :
      FunctionEntry1 model allocator callee [argument] memory calleeLocals
        calleeTemps memory')
    (body : callee.body = .return (some expression))
    (heval : EvalExpr model calleeLocals calleeTemps memory' expression value)
    (hcast :
      model.cast value expression.typeOf callee.returnType memory' =
        some converted)
    (hfree :
      model.freeLocals (model.blocksOfLocals calleeLocals) memory' memory'') :
    Steps model (functionEntry1 model allocator)
      (.calling (.internal callee) [argument]
        (.call (some result) caller locals temps continuation) memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace]
      (.executing caller .skip continuation locals
        (temps.set result converted) memory'') := by
  clight_steps [hentry, body, heval, hcast, hfree]

/--
Without an allocation witness the tactic stops at the function entry and
leaves that state open.
-/
example (callee caller : Clight.Function) (argument : model.Value)
    (result : Clight.Ident) (calleeLocals : LocalEnvironment model)
    (calleeTemps : TempEnvironment model)
    (entries : ∀ _ : Unit,
      functionEntry callee [argument] memory calleeLocals calleeTemps memory')
    (hbody :
      Steps model functionEntry
        (.executing callee callee.body
          (.call (some result) caller locals temps continuation)
          calleeLocals calleeTemps memory')
        [] (.executing callee callee.body
          (.call (some result) caller locals temps continuation)
          calleeLocals calleeTemps memory')) :
    Steps model functionEntry
      (.calling (.internal callee) [argument]
        (.call (some result) caller locals temps continuation) memory)
      [model.emptyTrace]
      (.executing callee callee.body
        (.call (some result) caller locals temps continuation)
        calleeLocals calleeTemps memory') := by
  fail_if_success (clight_steps; done)
  clight_steps
  · show Steps model functionEntry
      (.calling (.internal callee) [argument]
        (.call (some result) caller locals temps continuation) memory) _ _
    exact .cons (.internalFunction (entries ())) hbody
  · rfl

/--
A source sequence is entered as a sequence: its head is not `skip` by a local
hypothesis, and its labelled singleton tail by constructor discrimination.
The singleton tail is then entered as its only statement.
-/
example (first second : Clight.Statement) (label : Clight.Ident)
    (firstTraces secondTraces : List model.Trace)
    (hfirst : first ≠ .skip)
    (firstSteps :
      Steps model functionEntry
        (.executing function first
          (.sequence (Clight.Statement.sourceSeq [.label label second])
            continuation)
          locals temps memory)
        firstTraces
        (.executing function .skip
          (.sequence (Clight.Statement.sourceSeq [.label label second])
            continuation)
          locals temps memory'))
    (secondSteps :
      ∀ continuation : Continuation model,
        Steps model functionEntry
          (.executing function second continuation locals temps memory')
          secondTraces
          (.executing function .skip continuation locals temps memory'')) :
    Steps model functionEntry
      (.executing function
        (Clight.Statement.sourceSeq [first, .label label second])
        continuation locals temps memory)
      (model.emptyTrace :: firstTraces ++
        model.emptyTrace :: model.emptyTrace :: secondTraces)
      (.executing function .skip continuation locals temps memory'') := by
  clight_steps [firstSteps, secondSteps]

/--
Without a proof that the head of a source sequence is not `skip`, the tactic
does not unfold it and leaves that state open.
-/
example (first second : Clight.Statement)
    (secondTraces : List model.Trace)
    (rest :
      Steps model functionEntry
        (.executing function (Clight.Statement.sourceSeq [first, second])
          continuation locals temps memory)
        (model.emptyTrace :: secondTraces)
        (.executing function .skip continuation locals temps memory')) :
    Steps model functionEntry
      (.executing function (Clight.Statement.sourceSeq [first, second])
        continuation locals temps memory)
      (model.emptyTrace :: secondTraces)
      (.executing function .skip continuation locals temps memory') := by
  fail_if_success (clight_steps; done)
  clight_steps
  · show Steps model functionEntry
      (.executing function (Clight.Statement.sourceSeq [first, second])
        continuation locals temps memory) _ _
    exact rest
  · rfl

/-- An open trace list is computed by the tactic. -/
example (statement : Clight.Statement) :
    ∃ traces, Steps model functionEntry
      (.executing function (.sequence .skip statement) continuation locals temps memory)
      traces
      (.executing function statement continuation locals temps memory) := by
  exact ⟨_, by clight_steps⟩

end Tests

end CertiLean.Tactic.ClightTests
