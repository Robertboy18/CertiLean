/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Inversion
import LeanCodegen.Tactic.ClightSteps
import LeanCodegen.ToClight.Decl

/-!
# Checked statement-prefix executions

`StatementPrefixExecution` certifies the checked lowering and Clight execution of a
Surface-C statement prefix in front of an arbitrary Clight suffix, exposing every
intermediate state so that multi-statement emitter output can be verified one statement
at a time. Its constructors cover the empty prefix, prepending a statement, blocks,
statements lowered to `skip`, code declarations and `declareVariables` output (which
leave the machine state unchanged), scalar stores, plain assignments and initialized
declarations.

Per-statement resources come next: `ScalarStoreStep` for a generated scalar store, and
`GeneratedStatementStep` for a statement that may also change temporaries, such as an
external-call assignment or declaration. Lists of these are collected in
`GeneratedStatementListResources` and `ScalarStoreListResources`, in their nonempty
variants (whose last statement runs with no suffix), and in
`FilterMapGeneratedStatementResources`, indexed by a successful
`filterMapM`. `TailCallPrefixExecutionResources` and
`FilteredTailCallPrefixExecutionResources` build the parameter-update prefix chosen by
`Direct.emitTailCall`.
-/

namespace LeanCodegen.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

/--
Checked lowering and execution of a Surface C statement prefix before an
arbitrary Clight suffix. The certificate exposes every resulting state so
multi-statement emitters can be verified one statement at a time.
-/
structure StatementPrefixExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (initialLoweringState finalLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (initialLocals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory)
    (finalLocals : ClightSemantics.LocalEnvironment model)
    (finalTemps : ClightSemantics.TempEnvironment model)
    (finalMemory : model.Memory)
    (surfaceStatements : List Surface.Statement)
    (clightSuffix : List Clight.Statement) : Type where
  clightStatements : List Clight.Statement
  traces : List model.Trace
  lowering :
    (ToClight.lowerStatements clightContext surfaceStatements).run
        initialLoweringState =
      .ok (clightStatements, finalLoweringState)
  execution :
    ClightSemantics.Steps model functionEntry
      (.executing function
        (Clight.Statement.sourceSeq
          (clightStatements ++ clightSuffix))
        continuation initialLocals initialTemps initialMemory)
      traces
      (.executing function
        (Clight.Statement.sourceSeq clightSuffix)
        continuation finalLocals finalTemps finalMemory)

/-- The empty statement prefix: it lowers to no Clight statement and leaves the lowering state,
the environments and the memory unchanged. -/
def StatementPrefixExecution.nil
    {model : ClightSemantics.Model}
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightSuffix : List Clight.Statement) :
    StatementPrefixExecution model clightContext
      loweringState loweringState
      functionEntry function continuation locals temps memory
      locals temps memory
      [] clightSuffix where
  clightStatements := []
  traces := []
  lowering := by
    rw [ToClight.lowerStatements]
    change Except.ok ([], loweringState) = _
    rfl
  execution := by
    simpa using
      (ClightSemantics.Steps.refl
        (functionEntry := functionEntry)
        (.executing function
          (Clight.Statement.sourceSeq clightSuffix)
          continuation locals temps memory))

/--
Prepend one checked statement execution to a certified statement-list tail.
The non-skip hypotheses select the exact `Cutil.sseq` branch used by
`Clight.Statement.sourceSeq`.
-/
def StatementPrefixExecution.cons
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState
      finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals middleLocals :
      ClightSemantics.LocalEnvironment model}
    {finalLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps middleTemps :
      ClightSemantics.TempEnvironment model}
    {finalTemps : ClightSemantics.TempEnvironment model}
    {initialMemory middleMemory : model.Memory}
    {finalMemory : model.Memory}
    {surfaceStatement : Surface.Statement}
    {surfaceStatements : List Surface.Statement}
    {clightStatement : Clight.Statement}
    {clightSuffix : List Clight.Statement}
    {statementTraces : List model.Trace}
    (tail :
      StatementPrefixExecution model clightContext
        middleLoweringState finalLoweringState
        functionEntry function continuation
        middleLocals middleTemps middleMemory
        finalLocals finalTemps finalMemory
        surfaceStatements clightSuffix)
    (hlowering :
      (ToClight.lowerStatement clightContext surfaceStatement).run
          initialLoweringState =
        .ok (clightStatement, middleLoweringState))
    (hexecution :
      ClightSemantics.Steps model functionEntry
        (.executing function clightStatement
          (.sequence
            (Clight.Statement.sourceSeq
              (tail.clightStatements ++ clightSuffix))
            continuation)
          initialLocals initialTemps initialMemory)
        statementTraces
        (.executing function .skip
          (.sequence
            (Clight.Statement.sourceSeq
              (tail.clightStatements ++ clightSuffix))
            continuation)
          middleLocals middleTemps middleMemory))
    (hstatement : clightStatement ≠ .skip)
    (htail :
      Clight.Statement.sourceSeq
        (tail.clightStatements ++ clightSuffix) ≠ .skip) :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      initialLocals initialTemps initialMemory
      finalLocals finalTemps finalMemory
      (surfaceStatement :: surfaceStatements) clightSuffix where
  clightStatements :=
    clightStatement :: tail.clightStatements
  traces :=
    model.emptyTrace ::
      statementTraces ++ model.emptyTrace :: tail.traces
  lowering :=
    ToClight.lowerStatements_cons clightContext
      surfaceStatement surfaceStatements
      initialLoweringState middleLoweringState
      finalLoweringState clightStatement tail.clightStatements
      hlowering tail.lowering
  execution := by
    clight_steps [hexecution, tail.execution]

/--
Lift an independently checked execution of a Surface C block body through
the singleton block statement produced at the outer statement-list level.
The inner execution runs to `skip` under the continuation for the outer
Clight suffix; checked lowering restores the pre-block Surface local scope.
-/
def StatementPrefixExecution.block
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState bodyLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceBody : List Surface.Statement}
    {clightSuffix : List Clight.Statement}
    (body :
      StatementPrefixExecution model clightContext
        initialLoweringState bodyLoweringState
        functionEntry function
        (.sequence
          (Clight.Statement.sourceSeq clightSuffix)
          continuation)
        initialLocals initialTemps initialMemory
        finalLocals finalTemps finalMemory
        surfaceBody [])
    (hbody :
      Clight.Statement.sourceSeq body.clightStatements ≠ .skip)
    (hsuffix :
      Clight.Statement.sourceSeq clightSuffix ≠ .skip) :
    StatementPrefixExecution model clightContext
      initialLoweringState
      { bodyLoweringState with
        locals := initialLoweringState.locals }
      functionEntry function continuation
      initialLocals initialTemps initialMemory
      finalLocals finalTemps finalMemory
      [.block surfaceBody] clightSuffix := by
  let tail :=
    StatementPrefixExecution.nil clightContext
      { bodyLoweringState with
        locals := initialLoweringState.locals }
      functionEntry function continuation
      finalLocals finalTemps finalMemory clightSuffix
  exact
    StatementPrefixExecution.cons tail
      (ToClight.lower_block body.lowering)
      (by
        dsimp only [tail, StatementPrefixExecution.nil]
        simpa only [List.append_nil, List.nil_append,
          Clight.Statement.sourceSeq] using body.execution)
      hbody
      (by
        dsimp only [tail, StatementPrefixExecution.nil]
        simpa only [List.nil_append] using hsuffix)

/--
Prepend one Surface statement whose checked Clight lowering is `skip`.
Lowering state advances, while the executable target prefix and machine state
remain unchanged.
-/
def StatementPrefixExecution.prependSkip
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState
      finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {targetTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory finalMemory : model.Memory}
    {surfaceStatement : Surface.Statement}
    {surfaceStatements : List Surface.Statement}
    {clightSuffix : List Clight.Statement}
    (tail :
      StatementPrefixExecution model clightContext
        middleLoweringState finalLoweringState
        functionEntry function continuation
        targetLocals targetTemps targetMemory
        finalLocals finalTemps finalMemory
        surfaceStatements clightSuffix)
    (hlowering :
      (ToClight.lowerStatement clightContext surfaceStatement).run
          initialLoweringState =
        .ok (.skip, middleLoweringState)) :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      targetLocals targetTemps targetMemory
      finalLocals finalTemps finalMemory
      (surfaceStatement :: surfaceStatements) clightSuffix where
  clightStatements := .skip :: tail.clightStatements
  traces := tail.traces
  lowering :=
    ToClight.lowerStatements_cons clightContext
      surfaceStatement surfaceStatements
      initialLoweringState middleLoweringState
      finalLoweringState .skip tail.clightStatements
      hlowering tail.lowering
  execution := by
    simpa [Clight.Statement.sourceSeq,
      Clight.Statement.sourceSequence] using tail.execution

/--
Prepend any Surface statement whose exact checked lowering is one scalar
Clight store with no extracted setup statements. This covers both ordinary
assignments and scalar automatic declarations with an initializer.
-/
def StatementPrefixExecution.prependScalarStore
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState
      finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {finalLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {finalTemps : ClightSemantics.TempEnvironment model}
    {targetMemory assignmentMemory finalMemory : model.Memory}
    {surfaceStatement : Surface.Statement}
    {surfaceStatements : List Surface.Statement}
    {clightLeft clightRight : Clight.Expr}
    {clightSuffix : List Clight.Statement}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    {rightValue converted : model.Value}
    (tail :
      StatementPrefixExecution model clightContext
        middleLoweringState finalLoweringState
        functionEntry function continuation
        targetLocals targetTemps assignmentMemory
        finalLocals finalTemps finalMemory
        surfaceStatements clightSuffix)
    (hlowering :
      (ToClight.lowerStatement clightContext surfaceStatement).run
          initialLoweringState =
        .ok
          (.sequence .skip (.assign clightLeft clightRight),
            middleLoweringState))
    (hlvalue :
      ClightSemantics.EvalLValue model targetLocals targetTemps
        targetMemory clightLeft block offset bitfield)
    (hrvalue :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightRight rightValue)
    (hcast :
      model.cast rightValue clightRight.typeOf
          clightLeft.typeOf targetMemory =
        some converted)
    (hassign :
      model.assign clightLeft.typeOf targetMemory
        block offset bitfield converted assignmentMemory)
    (htail :
      Clight.Statement.sourceSeq
        (tail.clightStatements ++ clightSuffix) ≠ .skip) :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      targetLocals targetTemps targetMemory
      finalLocals finalTemps finalMemory
      (surfaceStatement :: surfaceStatements)
      clightSuffix :=
  StatementPrefixExecution.cons tail
    hlowering
    (by clight_steps [hlvalue, hrvalue, hcast, hassign])
    (by
      intro equality
      cases equality)
    htail

/--
Execute one scalar-store statement as the terminal statement of a checked
prefix. This is the exact no-suffix form needed for the final declaration or
copy inside a lowered Surface C block.
-/
def StatementPrefixExecution.scalarStore
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory finalMemory : model.Memory}
    {surfaceStatement : Surface.Statement}
    {clightLeft clightRight : Clight.Expr}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    {rightValue converted : model.Value}
    (hlowering :
      (ToClight.lowerStatement clightContext surfaceStatement).run
          initialLoweringState =
        .ok
          (.sequence .skip (.assign clightLeft clightRight),
            finalLoweringState))
    (hlvalue :
      ClightSemantics.EvalLValue model targetLocals targetTemps
        targetMemory clightLeft block offset bitfield)
    (hrvalue :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightRight rightValue)
    (hcast :
      model.cast rightValue clightRight.typeOf
          clightLeft.typeOf targetMemory =
        some converted)
    (hassign :
      model.assign clightLeft.typeOf targetMemory
        block offset bitfield converted finalMemory) :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      targetLocals targetTemps targetMemory
      targetLocals targetTemps finalMemory
      [surfaceStatement] [] where
  clightStatements :=
    [.sequence .skip (.assign clightLeft clightRight)]
  traces :=
    [model.emptyTrace, model.emptyTrace, model.emptyTrace]
  lowering := by
    rw [ToClight.lowerStatements, StateT.run_bind, hlowering]
    rw [ToClight.lowerStatements]
    rfl
  execution := by
    clight_steps [hlvalue, hrvalue, hcast, hassign]

/--
The checked lowering and concrete Clight memory transition for one generated
scalar-store statement. This is the per-statement resource used to construct
assignment and initialized-declaration lists recursively.
-/
structure ScalarStoreStep
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (initialLoweringState finalLoweringState : ToClight.State)
    (initialMemory finalMemory : model.Memory)
    (surfaceStatement : Surface.Statement) : Type where
  clightLeft : Clight.Expr
  clightRight : Clight.Expr
  block : model.Block
  offset : model.Offset
  bitfield : model.Bitfield
  rightValue : model.Value
  converted : model.Value
  lowering :
    (ToClight.lowerStatement clightContext surfaceStatement).run
        initialLoweringState =
      .ok
        (.sequence .skip (.assign clightLeft clightRight),
          finalLoweringState)
  lvalue :
    ClightSemantics.EvalLValue model targetLocals targetTemps
      initialMemory clightLeft block offset bitfield
  rvalue :
    ClightSemantics.EvalExpr model targetLocals targetTemps
      initialMemory clightRight rightValue
  cast :
    model.cast rightValue clightRight.typeOf
        clightLeft.typeOf initialMemory =
      some converted
  assign :
    model.assign clightLeft.typeOf initialMemory
      block offset bitfield converted finalMemory

/--
Construct one scalar-store resource from the exact no-setup lowering and
CompCert execution premises for a generated Surface assignment.
-/
def ScalarStoreStep.assignment
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialLoweringState leftLoweringState
      finalLoweringState : ToClight.State}
    {initialMemory finalMemory : model.Memory}
    {surfaceLeft surfaceRight : Surface.Expr}
    {clightLeft clightRight : Clight.Expr}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    {rightValue converted : model.Value}
    (lowerLeft :
      (ToClight.lowerLValue clightContext surfaceLeft).run
          initialLoweringState =
        .ok
          (([], .variable clightLeft), leftLoweringState))
    (lowerRight :
      (ToClight.lowerExpr clightContext surfaceRight).run
          leftLoweringState =
        .ok
          ({ setup := [], value := clightRight },
            finalLoweringState))
    (lvalue :
      ClightSemantics.EvalLValue model targetLocals targetTemps
        initialMemory clightLeft block offset bitfield)
    (rvalue :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        initialMemory clightRight rightValue)
    (cast :
      model.cast rightValue clightRight.typeOf
          clightLeft.typeOf initialMemory =
        some converted)
    (assign :
      model.assign clightLeft.typeOf initialMemory
        block offset bitfield converted finalMemory) :
    ScalarStoreStep model clightContext targetLocals targetTemps
      initialLoweringState finalLoweringState
      initialMemory finalMemory
      (.assign surfaceLeft surfaceRight) where
  clightLeft := clightLeft
  clightRight := clightRight
  block := block
  offset := offset
  bitfield := bitfield
  rightValue := rightValue
  converted := converted
  lowering :=
    ToClight.lower_assignment_no_setup clightContext
      initialLoweringState leftLoweringState finalLoweringState
      surfaceLeft surfaceRight (.variable clightLeft) clightRight
      lowerLeft lowerRight
  lvalue := lvalue
  rvalue := rvalue
  cast := cast
  assign := assign

/--
One exact generated statement, including checked lowering and a continuation-
polymorphic Clight execution. Unlike `ScalarStoreStep`, this resource may
change the temporary environment and therefore also covers call-valued
assignments such as the representation of an erased argument.
-/
structure GeneratedStatementStep
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (initialLoweringState finalLoweringState : ToClight.State)
    (initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model)
    (initialTemps finalTemps :
      ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (surfaceStatement : Surface.Statement) : Type where
  clightStatement : Clight.Statement
  traces : List model.Trace
  lowering :
    (ToClight.lowerStatement clightContext surfaceStatement).run
        initialLoweringState =
      .ok (clightStatement, finalLoweringState)
  nonSkip :
    clightStatement ≠ .skip
  execution :
    ∀ (functionEntry : ClightSemantics.FunctionEntry model)
      (function : Clight.Function)
      (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.executing function clightStatement continuation
          initialLocals initialTemps initialMemory)
        traces
        (.executing function .skip continuation
          finalLocals finalTemps finalMemory)

/--
Every scalar-store resource is an exact generated-statement resource that
preserves the local and temporary environments.
-/
def ScalarStoreStep.toGeneratedStatementStep
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatement : Surface.Statement}
    (step :
      ScalarStoreStep model clightContext targetLocals targetTemps
        initialLoweringState finalLoweringState
        initialMemory finalMemory surfaceStatement) :
    GeneratedStatementStep model clightContext
      initialLoweringState finalLoweringState
      targetLocals targetLocals targetTemps targetTemps
      initialMemory finalMemory surfaceStatement where
  clightStatement :=
    .sequence .skip (.assign step.clightLeft step.clightRight)
  traces :=
    [model.emptyTrace, model.emptyTrace, model.emptyTrace]
  lowering := step.lowering
  nonSkip := by
    intro hequality
    cases hequality
  execution := fun _ _ _ => by
    clight_steps [step.lvalue, step.rvalue, step.cast, step.assign]

/--
The exact generated-statement resource for an automatic declaration
initialized by a nonvoid external call. Lowering inserts the declaration's
stack binding before the call and retains the fresh result temporary.
-/
def GeneratedStatementStep.externalCallDeclaration
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState identifierLoweringState
      addedLoweringState functionLoweringState argumentLoweringState
      finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory callMemory finalMemory : model.Memory}
    {surfaceType completeType : Surface.CType}
    {declarationName : String}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {surfaceResult : Surface.CType}
    {declarationType : Clight.CType}
    {identifier : Clight.Ident}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {result : Clight.Ident}
    {argumentTypes : List Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue resultValue converted : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (resultNonvoid :
      surfaceResult ≠ .void)
    (lowerDeclarationType :
      ToClight.declarationType clightContext surfaceType
          (some
            (.expression
              (.call surfaceFunction surfaceArguments surfaceResult))) =
        .ok (completeType, declarationType, .variable))
    (lowerIdentifier :
      (ToClight.resolveIdentifier clightContext declarationName).run
          initialLoweringState =
        .ok (identifier, identifierLoweringState))
    (addLocal :
      (ToClight.addDeclaredLocal {
        sourceName := declarationName
        identifier := identifier
        type := declarationType
        kind := .variable
      }).run identifierLoweringState =
        .ok ((), addedLoweringState))
    (lowerFunction :
      (ToClight.lowerExpr clightContext surfaceFunction).run
          addedLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (lowerArguments :
      (ToClight.lowerExprList clightContext surfaceArguments).run
          functionLoweringState =
        .ok (([], clightArguments), argumentLoweringState))
    (lowerResult :
      ToClight.ofType clightContext surfaceResult =
        .ok clightResult)
    (fresh :
      (ToClight.freshTemporary clightContext clightResult).run
          argumentLoweringState =
        .ok (result, finalLoweringState))
    (classify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, clightResult, convention))
    (evalFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightFunction functionValue)
    (evalArguments :
      ClightSemantics.EvalExprList model targetLocals targetTemps
        targetMemory clightArguments argumentTypes argumentValues)
    (findFunction :
      model.findFunction functionValue =
        some
          (.external external argumentTypes clightResult convention))
    (externalCall :
      model.externalCall external argumentValues targetMemory
        trace resultValue callMemory)
    (evalLeft :
      ClightSemantics.EvalLValue model targetLocals
        (targetTemps.set result resultValue)
        callMemory
        (ToClight.localExpr {
          sourceName := declarationName
          identifier := identifier
          type := declarationType
          kind := .variable
        })
        block offset bitfield)
    (cast :
      model.cast resultValue clightResult declarationType
          callMemory =
        some converted)
    (assign :
      model.assign declarationType callMemory
        block offset bitfield converted finalMemory) :
    GeneratedStatementStep model clightContext
      initialLoweringState finalLoweringState
      targetLocals targetLocals targetTemps
      (targetTemps.set result resultValue)
      targetMemory finalMemory
      (.declare .automatic surfaceType declarationName
        (some
          (.expression
            (.call surfaceFunction surfaceArguments surfaceResult)))) where
  clightStatement :=
    .sequence
      (.sequence .skip
        (.call (some result) clightFunction clightArguments))
      (.assign
        (ToClight.localExpr {
          sourceName := declarationName
          identifier := identifier
          type := declarationType
          kind := .variable
        })
        (.tempVariable result clightResult))
  traces :=
    [model.emptyTrace, model.emptyTrace, model.emptyTrace,
      model.emptyTrace, trace, model.emptyTrace,
      model.emptyTrace, model.emptyTrace]
  lowering :=
    ToClight.lower_declaration_call_no_setup
      clightContext initialLoweringState identifierLoweringState
      addedLoweringState functionLoweringState argumentLoweringState
      finalLoweringState surfaceType completeType declarationName
      surfaceFunction surfaceArguments surfaceResult declarationType
      identifier clightFunction clightArguments clightResult result
      resultNonvoid lowerDeclarationType lowerIdentifier addLocal
      lowerFunction lowerArguments lowerResult fresh
  nonSkip := by
    intro hequality
    cases hequality
  execution := fun _ _ _ => by
    clight_steps [classify, evalFunction, evalArguments, findFunction,
      externalCall, evalLeft, cast, assign]

/--
A generated statement list that threads every checked lowering state and
every target environment, memory, and trace transition.
-/
inductive GeneratedStatementListResources
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) :
    ToClight.State → ToClight.State →
      ClightSemantics.LocalEnvironment model →
      ClightSemantics.LocalEnvironment model →
      ClightSemantics.TempEnvironment model →
      ClightSemantics.TempEnvironment model →
      model.Memory → model.Memory →
      List Surface.Statement → Type where
  | nil
      (loweringState : ToClight.State)
      (locals : ClightSemantics.LocalEnvironment model)
      (temps : ClightSemantics.TempEnvironment model)
      (memory : model.Memory) :
      GeneratedStatementListResources model clightContext
        loweringState loweringState locals locals temps temps
        memory memory []
  | cons
      {initialLoweringState middleLoweringState
        finalLoweringState : ToClight.State}
      {initialLocals middleLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps middleTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory middleMemory finalMemory : model.Memory}
      {surfaceStatement : Surface.Statement}
      {surfaceStatements : List Surface.Statement}
      (head :
        GeneratedStatementStep model clightContext
          initialLoweringState middleLoweringState
          initialLocals middleLocals initialTemps middleTemps
          initialMemory middleMemory surfaceStatement)
      (tail :
        GeneratedStatementListResources model clightContext
          middleLoweringState finalLoweringState
          middleLocals finalLocals middleTemps finalTemps
          middleMemory finalMemory surfaceStatements) :
      GeneratedStatementListResources model clightContext
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory
        (surfaceStatement :: surfaceStatements)

/--
Construct the exact checked execution of a generated statement list before a
known non-skip Clight suffix.
-/
noncomputable def GeneratedStatementListResources.toPrefix
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    (resources :
      GeneratedStatementListResources model clightContext
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfaceStatements)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (clightSuffix : List Clight.Statement)
    (suffixNonSkip :
      Clight.Statement.sourceSeq clightSuffix ≠ .skip) :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      initialLocals initialTemps initialMemory
      finalLocals finalTemps finalMemory
      surfaceStatements clightSuffix := by
  induction resources with
  | nil loweringState locals temps memory =>
      exact
        StatementPrefixExecution.nil clightContext loweringState
          functionEntry function continuation locals temps memory
          clightSuffix
  | cons head tail inductionHypothesis =>
      let tailExecution := inductionHypothesis
      exact
        StatementPrefixExecution.cons tailExecution
          head.lowering
          (head.execution functionEntry function
            (.sequence
              (Clight.Statement.sourceSeq
                (tailExecution.clightStatements ++ clightSuffix))
              continuation))
          head.nonSkip
          (Clight.Statement.sourceSeq_append_ne_skip_of_right
            tailExecution.clightStatements clightSuffix
            suffixNonSkip)

/--
Concatenate two generated statement resource lists whose lowering and target
state boundaries meet exactly.
-/
noncomputable def GeneratedStatementListResources.append
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState
      finalLoweringState : ToClight.State}
    {initialLocals middleLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps middleTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory middleMemory finalMemory : model.Memory}
    {leftStatements rightStatements : List Surface.Statement}
    (left :
      GeneratedStatementListResources model clightContext
        initialLoweringState middleLoweringState
        initialLocals middleLocals initialTemps middleTemps
        initialMemory middleMemory leftStatements)
    (right :
      GeneratedStatementListResources model clightContext
        middleLoweringState finalLoweringState
        middleLocals finalLocals middleTemps finalTemps
        middleMemory finalMemory rightStatements) :
    GeneratedStatementListResources model clightContext
      initialLoweringState finalLoweringState
      initialLocals finalLocals initialTemps finalTemps
      initialMemory finalMemory
      (leftStatements ++ rightStatements) := by
  induction left with
  | nil =>
      simpa only [List.nil_append] using right
  | cons head tail inductionHypothesis =>
      simpa only [List.cons_append] using
        GeneratedStatementListResources.cons head
          (inductionHypothesis right)

/--
A nonempty generated statement list. Nonemptiness allows its final statement
to execute with no Clight suffix, as required inside a lowered Surface block.
-/
inductive NonemptyGeneratedStatementListResources
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) :
    ToClight.State → ToClight.State →
      ClightSemantics.LocalEnvironment model →
      ClightSemantics.LocalEnvironment model →
      ClightSemantics.TempEnvironment model →
      ClightSemantics.TempEnvironment model →
      model.Memory → model.Memory →
      List Surface.Statement → Type where
  | single
      {initialLoweringState finalLoweringState : ToClight.State}
      {initialLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory finalMemory : model.Memory}
      {surfaceStatement : Surface.Statement}
      (step :
        GeneratedStatementStep model clightContext
          initialLoweringState finalLoweringState
          initialLocals finalLocals initialTemps finalTemps
          initialMemory finalMemory surfaceStatement) :
      NonemptyGeneratedStatementListResources model clightContext
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory [surfaceStatement]
  | cons
      {initialLoweringState middleLoweringState
        finalLoweringState : ToClight.State}
      {initialLocals middleLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps middleTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory middleMemory finalMemory : model.Memory}
      {surfaceStatement : Surface.Statement}
      {surfaceStatements : List Surface.Statement}
      (head :
        GeneratedStatementStep model clightContext
          initialLoweringState middleLoweringState
          initialLocals middleLocals initialTemps middleTemps
          initialMemory middleMemory surfaceStatement)
      (tail :
        NonemptyGeneratedStatementListResources model clightContext
          middleLoweringState finalLoweringState
          middleLocals finalLocals middleTemps finalTemps
          middleMemory finalMemory surfaceStatements) :
      NonemptyGeneratedStatementListResources model clightContext
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory
        (surfaceStatement :: surfaceStatements)

/--
Use a proof of list nonemptiness to expose the terminal generated statement.
-/
noncomputable def GeneratedStatementListResources.toNonempty
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    (resources :
      GeneratedStatementListResources model clightContext
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfaceStatements)
    (nonempty : surfaceStatements ≠ []) :
    NonemptyGeneratedStatementListResources model clightContext
      initialLoweringState finalLoweringState
      initialLocals finalLocals initialTemps finalTemps
      initialMemory finalMemory surfaceStatements := by
  induction resources with
  | nil =>
      exact (nonempty rfl).elim
  | cons head tail inductionHypothesis =>
      cases tail with
      | nil =>
          exact .single head
      | cons next rest =>
          exact
            .cons head
              (inductionHypothesis
                (by
                  intro hequality
                  cases hequality))

/--
Terminal execution of a nonempty generated statement list, including the
fact that its lowered Clight source sequence is non-skip.
-/
structure NonemptyGeneratedStatementPrefixExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (initialLoweringState finalLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model)
    (initialTemps finalTemps :
      ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (surfaceStatements : List Surface.Statement) : Type where
  execution :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      initialLocals initialTemps initialMemory
      finalLocals finalTemps finalMemory
      surfaceStatements []
  nonSkip :
    Clight.Statement.sourceSeq execution.clightStatements ≠ .skip

/--
Construct the exact terminal execution of a nonempty generated statement
list.
-/
noncomputable def NonemptyGeneratedStatementListResources.toPrefix
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    (resources :
      NonemptyGeneratedStatementListResources model clightContext
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfaceStatements)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model) :
    NonemptyGeneratedStatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      initialLocals finalLocals initialTemps finalTemps
      initialMemory finalMemory surfaceStatements := by
  induction resources with
  | single step =>
      let execution :
          StatementPrefixExecution model clightContext
            _ _ functionEntry function continuation
            _ _ _ _ _ _ [_] [] :=
        { clightStatements := [step.clightStatement]
          traces := step.traces
          lowering := by
            rw [ToClight.lowerStatements, StateT.run_bind,
              step.lowering, ToClight.lowerStatements]
            rfl
          execution := by
            simpa only [List.append_nil,
              Clight.Statement.sourceSeq_singleton,
              Clight.Statement.sourceSeq, step.nonSkip,
              ite_false] using
                step.execution functionEntry function continuation }
      exact
        { execution := execution
          nonSkip := by
            dsimp only [execution]
            apply
              Clight.Statement.sourceSeq_cons_ne_skip_of_head
            exact step.nonSkip }
  | cons head tail inductionHypothesis =>
      let tailExecution := inductionHypothesis
      let execution :=
        StatementPrefixExecution.cons
          tailExecution.execution head.lowering
          (head.execution functionEntry function
            (.sequence
              (Clight.Statement.sourceSeq
                (tailExecution.execution.clightStatements ++ []))
              continuation))
          head.nonSkip
          (by
            simpa only [List.append_nil] using
              tailExecution.nonSkip)
      exact
        { execution := execution
          nonSkip := by
            dsimp only [execution,
              StatementPrefixExecution.cons]
            apply
              Clight.Statement.sourceSeq_cons_ne_skip_of_head
            exact head.nonSkip }

/--
Generated-statement resources indexed by the exact successful result of a
`filterMapM`. Filtered entries preserve every state, while emitted
entries may perform arbitrary certified Clight transitions.
-/
inductive FilterMapGeneratedStatementResources
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    {α : Type}
    (emit :
      α → Direct.EmitResult (Option Surface.Statement)) :
    List α →
      ToClight.State → ToClight.State →
      ClightSemantics.LocalEnvironment model →
      ClightSemantics.LocalEnvironment model →
      ClightSemantics.TempEnvironment model →
      ClightSemantics.TempEnvironment model →
      model.Memory → model.Memory →
      List Surface.Statement → Type where
  | nil
      (loweringState : ToClight.State)
      (locals : ClightSemantics.LocalEnvironment model)
      (temps : ClightSemantics.TempEnvironment model)
      (memory : model.Memory) :
      FilterMapGeneratedStatementResources model clightContext emit []
        loweringState loweringState locals locals temps temps memory memory []
  | skip
      {entry : α}
      {entries : List α}
      {initialLoweringState finalLoweringState : ToClight.State}
      {initialLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory finalMemory : model.Memory}
      {surfaceStatements : List Surface.Statement}
      (headEmission : emit entry = .ok none)
      (tail :
        FilterMapGeneratedStatementResources model clightContext emit entries
          initialLoweringState finalLoweringState
          initialLocals finalLocals initialTemps finalTemps
          initialMemory finalMemory surfaceStatements) :
      FilterMapGeneratedStatementResources model clightContext emit
        (entry :: entries)
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfaceStatements
  | statement
      {entry : α}
      {entries : List α}
      {initialLoweringState middleLoweringState
        finalLoweringState : ToClight.State}
      {initialLocals middleLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps middleTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory middleMemory finalMemory : model.Memory}
      {surfaceStatement : Surface.Statement}
      {surfaceStatements : List Surface.Statement}
      (headEmission : emit entry = .ok (some surfaceStatement))
      (head :
        GeneratedStatementStep model clightContext
          initialLoweringState middleLoweringState
          initialLocals middleLocals initialTemps middleTemps
          initialMemory middleMemory surfaceStatement)
      (tail :
        FilterMapGeneratedStatementResources model clightContext emit entries
          middleLoweringState finalLoweringState
          middleLocals finalLocals middleTemps finalTemps
          middleMemory finalMemory surfaceStatements) :
      FilterMapGeneratedStatementResources model clightContext emit
        (entry :: entries)
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory
        (surfaceStatement :: surfaceStatements)

/--
The generalized resource index determines the exact statement list returned
by the underlying `filterMapM`.
-/
theorem FilterMapGeneratedStatementResources.emission
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {α : Type}
    {emit :
      α → Direct.EmitResult (Option Surface.Statement)}
    {entries : List α}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    (resources :
      FilterMapGeneratedStatementResources model clightContext emit entries
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfaceStatements) :
    entries.filterMapM emit = .ok surfaceStatements := by
  induction resources with
  | nil =>
      rfl
  | skip headEmission tail inductionHypothesis =>
      simpa only [List.filterMapM_cons, headEmission, Bind.bind,
        Except.bind, Pure.pure, Except.pure] using
        inductionHypothesis
  | statement headEmission head tail inductionHypothesis =>
      simp only [List.filterMapM_cons, headEmission, Bind.bind,
        Except.bind, Pure.pure, Except.pure]
      rw [inductionHypothesis]

/--
Forget which input entries were filtered while retaining the exact emitted
statement list and all checked target transitions.
-/
noncomputable def FilterMapGeneratedStatementResources.toStatements
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {α : Type}
    {emit :
      α → Direct.EmitResult (Option Surface.Statement)}
    {entries : List α}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    (resources :
      FilterMapGeneratedStatementResources model clightContext emit entries
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfaceStatements) :
    GeneratedStatementListResources model clightContext
      initialLoweringState finalLoweringState
      initialLocals finalLocals initialTemps finalTemps
      initialMemory finalMemory surfaceStatements := by
  induction resources with
  | nil loweringState locals temps memory =>
      exact .nil loweringState locals temps memory
  | skip headEmission tail inductionHypothesis =>
      exact inductionHypothesis
  | statement headEmission head tail inductionHypothesis =>
      exact .cons head inductionHypothesis

/--
A possibly empty generated scalar-store list, retaining every checked
lowering-state handoff and concrete memory handoff.
-/
inductive ScalarStoreListResources
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model) :
    ToClight.State → ToClight.State →
      model.Memory → model.Memory →
      List Surface.Statement → Type where
  | nil
      (loweringState : ToClight.State)
      (memory : model.Memory) :
      ScalarStoreListResources model clightContext
        targetLocals targetTemps loweringState loweringState
        memory memory []
  | cons
      {initialLoweringState middleLoweringState
        finalLoweringState : ToClight.State}
      {initialMemory middleMemory finalMemory : model.Memory}
      {surfaceStatement : Surface.Statement}
      {surfaceStatements : List Surface.Statement}
      (head :
        ScalarStoreStep model clightContext targetLocals targetTemps
          initialLoweringState middleLoweringState
          initialMemory middleMemory surfaceStatement)
      (tail :
        ScalarStoreListResources model clightContext
          targetLocals targetTemps
          middleLoweringState finalLoweringState
          middleMemory finalMemory surfaceStatements) :
      ScalarStoreListResources model clightContext
        targetLocals targetTemps
        initialLoweringState finalLoweringState
        initialMemory finalMemory
        (surfaceStatement :: surfaceStatements)

/--
Construct a checked execution of a generated scalar-store list before any
known non-skip Clight suffix.
-/
noncomputable def ScalarStoreListResources.toPrefix
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    (resources :
      ScalarStoreListResources model clightContext
        targetLocals targetTemps
        initialLoweringState finalLoweringState
        initialMemory finalMemory surfaceStatements)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (clightSuffix : List Clight.Statement)
    (hsuffix :
      Clight.Statement.sourceSeq clightSuffix ≠ .skip) :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      targetLocals targetTemps initialMemory
      targetLocals targetTemps finalMemory
      surfaceStatements clightSuffix := by
  induction resources with
  | nil loweringState memory =>
      exact
        StatementPrefixExecution.nil clightContext loweringState
          functionEntry function continuation
          targetLocals targetTemps memory clightSuffix
  | cons head tail inductionHypothesis =>
      let tailExecution := inductionHypothesis
      exact
        StatementPrefixExecution.prependScalarStore tailExecution
          head.lowering head.lvalue head.rvalue head.cast head.assign
          (Clight.Statement.sourceSeq_append_ne_skip_of_right
            tailExecution.clightStatements clightSuffix hsuffix)

/--
A nonempty generated scalar-store list. The separate type reflects the fact
that a terminal store can execute with no Clight suffix, while an empty list
cannot provide a non-skip lowered block body.
-/
inductive NonemptyScalarStoreListResources
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model) :
    ToClight.State → ToClight.State →
      model.Memory → model.Memory →
      List Surface.Statement → Type where
  | single
      {initialLoweringState finalLoweringState : ToClight.State}
      {initialMemory finalMemory : model.Memory}
      {surfaceStatement : Surface.Statement}
      (step :
        ScalarStoreStep model clightContext targetLocals targetTemps
          initialLoweringState finalLoweringState
          initialMemory finalMemory surfaceStatement) :
      NonemptyScalarStoreListResources model clightContext
        targetLocals targetTemps
        initialLoweringState finalLoweringState
        initialMemory finalMemory [surfaceStatement]
  | cons
      {initialLoweringState middleLoweringState
        finalLoweringState : ToClight.State}
      {initialMemory middleMemory finalMemory : model.Memory}
      {surfaceStatement : Surface.Statement}
      {surfaceStatements : List Surface.Statement}
      (head :
        ScalarStoreStep model clightContext targetLocals targetTemps
          initialLoweringState middleLoweringState
          initialMemory middleMemory surfaceStatement)
      (tail :
        NonemptyScalarStoreListResources model clightContext
          targetLocals targetTemps
          middleLoweringState finalLoweringState
          middleMemory finalMemory surfaceStatements) :
      NonemptyScalarStoreListResources model clightContext
        targetLocals targetTemps
        initialLoweringState finalLoweringState
        initialMemory finalMemory
        (surfaceStatement :: surfaceStatements)

/--
An executable nonempty scalar-store list with no Clight suffix, together with
the fact that its lowered statement sequence is not erased by `Cutil.sseq`.
-/
structure NonemptyScalarStorePrefixExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (initialLoweringState finalLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (surfaceStatements : List Surface.Statement) : Type where
  execution :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      targetLocals targetTemps initialMemory
      targetLocals targetTemps finalMemory
      surfaceStatements []
  nonSkip :
    Clight.Statement.sourceSeq execution.clightStatements ≠ .skip

/--
Construct the terminal execution of a nonempty generated scalar-store list.
-/
noncomputable def NonemptyScalarStoreListResources.toPrefix
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialMemory finalMemory : model.Memory}
    {surfaceStatements : List Surface.Statement}
    (resources :
      NonemptyScalarStoreListResources model clightContext
        targetLocals targetTemps
        initialLoweringState finalLoweringState
        initialMemory finalMemory surfaceStatements)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model) :
    NonemptyScalarStorePrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation targetLocals targetTemps
      initialMemory finalMemory surfaceStatements := by
  induction resources with
  | single step =>
      let execution :=
        StatementPrefixExecution.scalarStore
          (functionEntry := functionEntry)
          (function := function)
          (continuation := continuation)
          step.lowering step.lvalue step.rvalue step.cast step.assign
      exact
        { execution := execution
          nonSkip := by
            dsimp only [execution,
              StatementPrefixExecution.scalarStore]
            apply
              Clight.Statement.sourceSeq_cons_ne_skip_of_head
            intro hequality
            cases hequality }
  | cons head tail inductionHypothesis =>
      let tailExecution := inductionHypothesis
      let execution :=
        StatementPrefixExecution.prependScalarStore
          tailExecution.execution
          head.lowering head.lvalue head.rvalue head.cast head.assign
          (by
            simpa only [List.append_nil] using
              tailExecution.nonSkip)
      exact
        { execution := execution
          nonSkip := by
            dsimp only [execution,
              StatementPrefixExecution.prependScalarStore,
              StatementPrefixExecution.cons]
            apply
              Clight.Statement.sourceSeq_cons_ne_skip_of_head
            intro hequality
            cases hequality }

/--
Concrete scalar-store resources for exactly one branch selected by the
self-tail-call emitter.
-/
inductive TailCallPrefixExecutionResources
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    {triples : List ConstructorCorrespondence.TailCallTriple}
    {assignments : List Surface.Statement} :
    (prefixStatements : List Surface.Statement) →
      TailCallPrefixEmission parameters arguments triples assignments
        prefixStatements →
      ToClight.State → ToClight.State →
      model.Memory → model.Memory → Type where
  | direct
      {hoverwrite :
        Direct.overwritesLaterParameter parameters arguments = false}
      {initialLoweringState finalLoweringState : ToClight.State}
      {initialMemory finalMemory : model.Memory}
      (stores :
        ScalarStoreListResources model clightContext
          targetLocals targetTemps
          initialLoweringState finalLoweringState
          initialMemory finalMemory assignments) :
      TailCallPrefixExecutionResources model clightContext
        targetLocals targetTemps
        assignments
        (.direct hoverwrite)
        initialLoweringState finalLoweringState
        initialMemory finalMemory
  | buffered
      (declarations copies : List Surface.Statement)
      {hoverwrite :
        Direct.overwritesLaterParameter parameters arguments = true}
      {hdeclarations :
        triples.zipIdx.filterMapM
            ConstructorCorrespondence.emitTailDeclaration =
          .ok declarations}
      {hcopies :
        triples.zipIdx.filterMapM
            ConstructorCorrespondence.emitTailCopy =
          .ok copies}
      {initialLoweringState bodyFinalLoweringState : ToClight.State}
      {initialMemory finalMemory : model.Memory}
      (stores :
        NonemptyScalarStoreListResources model clightContext
          targetLocals targetTemps
          initialLoweringState bodyFinalLoweringState
          initialMemory finalMemory (declarations ++ copies)) :
      TailCallPrefixExecutionResources model clightContext
        targetLocals targetTemps
        [.block (declarations ++ copies)]
        (.buffered declarations copies hoverwrite
          hdeclarations hcopies)
        initialLoweringState
        { bodyFinalLoweringState with
          locals := initialLoweringState.locals }
        initialMemory finalMemory

/--
Construct the exact checked execution of the parameter-update prefix selected
by `Direct.emitTailCall`.
-/
noncomputable def TailCallPrefixExecutionResources.toPrefix
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    {triples : List ConstructorCorrespondence.TailCallTriple}
    {assignments prefixStatements : List Surface.Statement}
    {prefixEmission :
      TailCallPrefixEmission parameters arguments triples assignments
        prefixStatements}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialMemory finalMemory : model.Memory}
    (resources :
      TailCallPrefixExecutionResources model clightContext
        targetLocals targetTemps prefixStatements prefixEmission
        initialLoweringState finalLoweringState
        initialMemory finalMemory)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (clightSuffix : List Clight.Statement)
    (hsuffix :
      Clight.Statement.sourceSeq clightSuffix ≠ .skip) :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      targetLocals targetTemps initialMemory
      targetLocals targetTemps finalMemory
      prefixStatements clightSuffix := by
  cases resources with
  | direct stores =>
      exact
        stores.toPrefix functionEntry function continuation
          clightSuffix hsuffix
  | buffered declarations copies stores =>
      let body :=
        stores.toPrefix functionEntry function
          (.sequence
            (Clight.Statement.sourceSeq clightSuffix)
            continuation)
      exact
        StatementPrefixExecution.block body.execution
          body.nonSkip hsuffix

/--
Generated-statement resources indexed directly by the `filterMapM`
passes used in each self-tail-call branch. The target environments are
threaded explicitly because an emitted runtime call may introduce a fresh
Clight temporary before the following parameter updates.
-/
inductive FilteredTailCallPrefixExecutionResources
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    {triples : List ConstructorCorrespondence.TailCallTriple}
    {assignments : List Surface.Statement} :
    (prefixStatements : List Surface.Statement) →
      TailCallPrefixEmission parameters arguments triples assignments
        prefixStatements →
      ToClight.State → ToClight.State →
      ClightSemantics.LocalEnvironment model →
      ClightSemantics.LocalEnvironment model →
      ClightSemantics.TempEnvironment model →
      ClightSemantics.TempEnvironment model →
      model.Memory → model.Memory → Type where
  | direct
      (hoverwrite :
        Direct.overwritesLaterParameter parameters arguments = false)
      {initialLoweringState finalLoweringState : ToClight.State}
      {initialLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory finalMemory : model.Memory}
      (statements :
        FilterMapGeneratedStatementResources model clightContext
          ConstructorCorrespondence.emitTailAssignment triples
          initialLoweringState finalLoweringState
          initialLocals finalLocals initialTemps finalTemps
          initialMemory finalMemory assignments) :
      FilteredTailCallPrefixExecutionResources model clightContext
        assignments
        (.direct hoverwrite)
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory
  | buffered
      (declarations copies : List Surface.Statement)
      (hoverwrite :
        Direct.overwritesLaterParameter parameters arguments = true)
      {initialLoweringState declarationFinalLoweringState
        bodyFinalLoweringState : ToClight.State}
      {initialLocals declarationFinalLocals finalLocals :
        ClightSemantics.LocalEnvironment model}
      {initialTemps declarationFinalTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory declarationFinalMemory finalMemory : model.Memory}
      (declarationStatements :
        FilterMapGeneratedStatementResources model clightContext
          ConstructorCorrespondence.emitTailDeclaration triples.zipIdx
          initialLoweringState declarationFinalLoweringState
          initialLocals declarationFinalLocals
          initialTemps declarationFinalTemps
          initialMemory declarationFinalMemory declarations)
      (copyStatements :
        FilterMapGeneratedStatementResources model clightContext
          ConstructorCorrespondence.emitTailCopy triples.zipIdx
          declarationFinalLoweringState bodyFinalLoweringState
          declarationFinalLocals finalLocals
          declarationFinalTemps finalTemps
          declarationFinalMemory finalMemory copies)
      (hnonempty : declarations ++ copies ≠ []) :
      FilteredTailCallPrefixExecutionResources model clightContext
        [.block (declarations ++ copies)]
        (.buffered declarations copies hoverwrite
          declarationStatements.emission copyStatements.emission)
        initialLoweringState
        { bodyFinalLoweringState with
          locals := initialLoweringState.locals }
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory

/--
Construct the exact checked execution of the filtered self-tail
prefix, including runtime-call temporaries and the buffered block boundary.
-/
noncomputable def
    FilteredTailCallPrefixExecutionResources.toPrefix
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    {triples : List ConstructorCorrespondence.TailCallTriple}
    {assignments prefixStatements : List Surface.Statement}
    {prefixEmission :
      TailCallPrefixEmission parameters arguments triples assignments
        prefixStatements}
    {initialLoweringState finalLoweringState : ToClight.State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    (resources :
      FilteredTailCallPrefixExecutionResources model clightContext
        prefixStatements prefixEmission
        initialLoweringState finalLoweringState
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory) :
    (functionEntry : ClightSemantics.FunctionEntry model) →
    (function : Clight.Function) →
    (continuation : ClightSemantics.Continuation model) →
    (clightSuffix : List Clight.Statement) →
    Clight.Statement.sourceSeq clightSuffix ≠ .skip →
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      initialLocals initialTemps initialMemory
      finalLocals finalTemps finalMemory
      prefixStatements clightSuffix := by
  intro functionEntry function continuation clightSuffix hsuffix
  cases resources with
  | direct hoverwrite statements =>
      exact
        statements.toStatements.toPrefix functionEntry function continuation
          clightSuffix hsuffix
  | buffered declarations copies hoverwrite declarationStatements
      copyStatements
      hnonempty =>
      let bodyResources :=
        declarationStatements.toStatements.append
          copyStatements.toStatements
      let body :=
        (bodyResources.toNonempty hnonempty).toPrefix
          functionEntry function
          (.sequence
            (Clight.Statement.sourceSeq clightSuffix)
            continuation)
      exact
        StatementPrefixExecution.block body.execution
          body.nonSkip hsuffix

/--
Prepend an exact variable assignment whose l-value and r-value lower without
setup statements.
-/
def StatementPrefixExecution.prependAssignment
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState leftLoweringState
      middleLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {finalLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {finalTemps : ClightSemantics.TempEnvironment model}
    {targetMemory assignmentMemory finalMemory : model.Memory}
    {surfaceLeft surfaceRight : Surface.Expr}
    {surfaceStatements : List Surface.Statement}
    {clightLeft clightRight : Clight.Expr}
    {clightSuffix : List Clight.Statement}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    {rightValue converted : model.Value}
    (tail :
      StatementPrefixExecution model clightContext
        middleLoweringState finalLoweringState
        functionEntry function continuation
        targetLocals targetTemps assignmentMemory
        finalLocals finalTemps finalMemory
        surfaceStatements clightSuffix)
    (hlowerLeft :
      (ToClight.lowerLValue clightContext surfaceLeft).run
          initialLoweringState =
        .ok (([], .variable clightLeft), leftLoweringState))
    (hlowerRight :
      (ToClight.lowerExpr clightContext surfaceRight).run
          leftLoweringState =
        .ok
          ({ setup := [], value := clightRight },
            middleLoweringState))
    (hlvalue :
      ClightSemantics.EvalLValue model targetLocals targetTemps
        targetMemory clightLeft block offset bitfield)
    (hrvalue :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightRight rightValue)
    (hcast :
      model.cast rightValue clightRight.typeOf
          clightLeft.typeOf targetMemory =
        some converted)
    (hassign :
      model.assign clightLeft.typeOf targetMemory
        block offset bitfield converted assignmentMemory)
    (htail :
      Clight.Statement.sourceSeq
        (tail.clightStatements ++ clightSuffix) ≠ .skip) :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      targetLocals targetTemps targetMemory
      finalLocals finalTemps finalMemory
      (.assign surfaceLeft surfaceRight :: surfaceStatements)
      clightSuffix :=
  StatementPrefixExecution.prependScalarStore tail
    (ToClight.lower_assignment_no_setup clightContext
      initialLoweringState leftLoweringState middleLoweringState
      surfaceLeft surfaceRight (.variable clightLeft) clightRight
      hlowerLeft hlowerRight)
    hlvalue hrvalue hcast hassign htail

end LeanCodegen.EmitC.SemanticBridge
