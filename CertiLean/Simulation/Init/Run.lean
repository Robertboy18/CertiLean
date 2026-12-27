/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Block.Cases
public import CertiLean.Simulation.Init.Terminal

/-!
# Execution of the generated initializer remainder

This module composes the exact checked lowering and execution of imported
initializer calls and local initialization actions with the successful
terminal expression emitted by Lean's initializer.
`StatementPrefixExecution.prependGenerated` prepends the imported calls, whose
steps hold under every function-entry relation, to the local declaration
actions, which may call generated internal functions and so execute under the
function-entry relation of the run.
-/

@[expose] public section

namespace CertiLean.EmitC.SemanticBridge

open CertiLean.CompCert.V318

/--
Prepend a generated statement list, each of whose steps runs under every
function-entry relation, to a statement prefix execution under one
function-entry relation, before a non-skip Clight suffix.
-/
noncomputable def StatementPrefixExecution.prependGenerated
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState
      finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals middleLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps middleTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory middleMemory finalMemory : model.Memory}
    {leftStatements rightStatements : List Surface.Statement}
    {clightSuffix : List Clight.Statement}
    (left :
      GeneratedStatementListResources model clightContext
        initialLoweringState middleLoweringState
        initialLocals middleLocals initialTemps middleTemps
        initialMemory middleMemory leftStatements)
    (right :
      StatementPrefixExecution model clightContext
        middleLoweringState finalLoweringState
        functionEntry function continuation
        middleLocals middleTemps middleMemory
        finalLocals finalTemps finalMemory
        rightStatements clightSuffix)
    (suffixNonSkip :
      Clight.Statement.sourceSeq clightSuffix ≠ .skip) :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      initialLocals initialTemps initialMemory
      finalLocals finalTemps finalMemory
      (leftStatements ++ rightStatements) clightSuffix := by
  induction left with
  | nil =>
      simpa only [List.nil_append] using right
  | cons head tail inductionHypothesis =>
      let tailExecution := inductionHypothesis right
      simpa only [List.cons_append] using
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

end CertiLean.EmitC.SemanticBridge

namespace CertiLean.EmitC.InitializationRemainderExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC
open InitializationSimulation
open InitializationTerminalExecution

/--
Semantic resources for the exact call-valued assignment emitted at the head
of one imported initializer group. The imported initializer itself is a
separate-linking boundary, while its generated call expression, argument,
result temporary, destination, and surrounding Clight transitions are fixed by
the lowering certificate.
-/
structure ImportedAssignmentExecutionResources
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    {name : String}
    {initialLoweringState finalLoweringState : ToClight.State}
    (lowering :
      ImportedCallLoweringData context name initialLoweringState
        finalLoweringState)
    (shape : ImportedAssignmentLoweringData data lowering)
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory callMemory finalMemory : model.Memory) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      initialMemory shape.functionIdentifier
      [ScalarClight.uint8Type]
      (InitializationHeaderClight.objectPointerType context)
      Clight.defaultCallingConvention
  builtinValue : model.Value
  builtinArgument : model.Value
  resultValue : model.Value
  convertedResult : model.Value
  calleeTraces : List model.Trace
  resultBlock : model.Block
  resultOffset : model.Offset
  resultBitfield : model.Bitfield
  evaluateBuiltin :
    ClightSemantics.EvalExpr model locals temps initialMemory
      (builtinExpression data) builtinValue
  castBuiltin :
    model.cast builtinValue ScalarClight.uint8Type
        ScalarClight.uint8Type initialMemory =
      some builtinArgument
  executeCallee :
    ∀ (functionEntry : ClightSemantics.FunctionEntry model)
      (caller : Clight.Function)
      (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling target.calledFunction [builtinArgument]
          (.call (some shape.resultTemporary) caller locals temps
            (.sequence
              (.assign
                (GeneratedMain.resultExpression context
                  data.body.resultIdentifier)
                (.tempVariable shape.resultTemporary
                  (InitializationHeaderClight.objectPointerType context)))
              continuation))
          initialMemory)
        calleeTraces
        (.executing caller .skip
          (.sequence
            (.assign
              (GeneratedMain.resultExpression context
                data.body.resultIdentifier)
              (.tempVariable shape.resultTemporary
                (InitializationHeaderClight.objectPointerType context)))
            continuation)
          locals (temps.set shape.resultTemporary resultValue) callMemory)
  evaluateResult :
    ClightSemantics.EvalLValue model locals
      (temps.set shape.resultTemporary resultValue) callMemory
      (GeneratedMain.resultExpression context data.body.resultIdentifier)
      resultBlock resultOffset resultBitfield
  castResult :
    model.cast resultValue (InitializationHeaderClight.objectPointerType context)
        (GeneratedMain.resultExpression context
          data.body.resultIdentifier).typeOf callMemory =
      some convertedResult
  assignResult :
    model.assign
      (GeneratedMain.resultExpression context
        data.body.resultIdentifier).typeOf
      callMemory resultBlock resultOffset resultBitfield
      convertedResult finalMemory

/--
The exact imported-initializer assignment resources execute the literal
generated Surface-C statement and leave precisely the compiler-selected result
temporary in the target temporary environment.
-/
noncomputable def ImportedAssignmentExecutionResources.toGenerated
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {name : String}
    {initialLoweringState finalLoweringState : ToClight.State}
    {lowering :
      ImportedCallLoweringData context name initialLoweringState
        finalLoweringState}
    {shape : ImportedAssignmentLoweringData data lowering}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory callMemory finalMemory : model.Memory}
    (resources :
      ImportedAssignmentExecutionResources data lowering shape model locals
        temps initialMemory callMemory finalMemory) :
    SemanticBridge.GeneratedStatementStep model context
      initialLoweringState lowering.afterAssignment
      locals locals temps
      (temps.set shape.resultTemporary resources.resultValue)
      initialMemory finalMemory
      (InitializationClight.Statement.assign
        InitializationClight.resultValue
        (Direct.runtimeCall name
          InitializationClight.objectPointer
          [InitializationClight.builtinValue])).toSurface where
  clightStatement :=
    .sequence
      (.sequence .skip
        (.call (some shape.resultTemporary)
          (GeneratedMain.initializationFunction context
            shape.functionIdentifier)
          [builtinExpression data]))
      (.assign
        (GeneratedMain.resultExpression context data.body.resultIdentifier)
        (.tempVariable shape.resultTemporary
          (InitializationHeaderClight.objectPointerType context)))
  traces :=
    model.emptyTrace ::
      ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        resources.calleeTraces) ++
      [model.emptyTrace, model.emptyTrace]
  lowering := by
    simpa only [shape.statement_eq] using lowering.assignmentLowering
  nonSkip := by
    intro equality
    cases equality
  execution := by
    intro functionEntry caller continuation
    let callResources :
        GeneratedMainSimulation.ResolvedCallAssignmentResources model
          functionEntry caller continuation locals temps
          initialMemory callMemory finalMemory shape.resultTemporary
          (GeneratedMain.initializationFunction context
            shape.functionIdentifier)
          [builtinExpression data]
          [ScalarClight.uint8Type]
          (InitializationHeaderClight.objectPointerType context)
          Clight.defaultCallingConvention
          (GeneratedMain.resultExpression context
            data.body.resultIdentifier) := by
      simpa only [GeneratedMain.initializationFunction,
        GeneratedMain.initializationFunctionType] using
        (GeneratedMainSimulation.ResolvedCallAssignmentResources.ofGlobalTarget
          resources.target resources.resultValue resources.convertedResult
          [resources.builtinArgument] resources.calleeTraces
          resources.resultBlock resources.resultOffset
          resources.resultBitfield
          (.cons resources.evaluateBuiltin resources.castBuiltin .nil)
          (resources.executeCallee functionEntry caller continuation)
          resources.evaluateResult resources.castResult
          resources.assignResult)
    exact callResources.steps

/--
Semantic resources for the exact error-test guard emitted after one imported
initializer assignment. The false result is the continuing path.
-/
structure ImportedGuardExecutionResources
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    {name : String}
    {initialLoweringState finalLoweringState : ToClight.State}
    (lowering :
      ImportedCallLoweringData context name initialLoweringState
        finalLoweringState)
    (shape : ImportedGuardLoweringData data lowering)
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      initialMemory shape.functionIdentifier
      [InitializationHeaderClight.objectPointerType context]
      ScalarClight.boolType Clight.defaultCallingConvention
  argumentValue : model.Value
  conditionValue : model.Value
  calleeTraces : List model.Trace
  evaluateArgument :
    ClightSemantics.EvalExpr model locals temps initialMemory
      (GeneratedMain.resultExpression context data.body.resultIdentifier)
      argumentValue
  castArgument :
    model.cast argumentValue
        (GeneratedMain.resultExpression context
          data.body.resultIdentifier).typeOf
        (InitializationHeaderClight.objectPointerType context) initialMemory =
      some argumentValue
  executeCallee :
    ∀ (functionEntry : ClightSemantics.FunctionEntry model)
      (caller : Clight.Function)
      (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling target.calledFunction [argumentValue]
          (.call (some shape.conditionTemporary) caller locals temps
            (.sequence
              (.ifThenElse
                (.tempVariable shape.conditionTemporary
                  ScalarClight.boolType)
                (.sequence .skip
                  (.return
                    (some
                      (GeneratedMain.resultExpression context
                        data.body.resultIdentifier))))
                .skip)
              continuation))
          initialMemory)
        calleeTraces
        (.executing caller .skip
          (.sequence
            (.ifThenElse
              (.tempVariable shape.conditionTemporary
                ScalarClight.boolType)
              (.sequence .skip
                (.return
                  (some
                    (GeneratedMain.resultExpression context
                      data.body.resultIdentifier))))
              .skip)
            continuation)
          locals (temps.set shape.conditionTemporary conditionValue)
          finalMemory)
  conditionFalse :
    model.boolValue conditionValue ScalarClight.boolType finalMemory =
      some false

/--
The exact guard resources execute the literal generated conditional and expose
the precise fresh condition temporary selected by checked lowering.
-/
noncomputable def ImportedGuardExecutionResources.toGenerated
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {name : String}
    {initialLoweringState finalLoweringState : ToClight.State}
    {lowering :
      ImportedCallLoweringData context name initialLoweringState
        finalLoweringState}
    {shape : ImportedGuardLoweringData data lowering}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    (resources :
      ImportedGuardExecutionResources data lowering shape model locals
        temps initialMemory finalMemory) :
    SemanticBridge.GeneratedStatementStep model context
      lowering.afterAssignment lowering.afterGuard
      locals locals temps
      (temps.set shape.conditionTemporary resources.conditionValue)
      initialMemory finalMemory
      (InitializationClight.Statement.returnIf
        InitializationClight.ioResultIsError
        InitializationClight.resultValue).toSurface where
  clightStatement :=
    .sequence
      (.sequence .skip
        (.call (some shape.conditionTemporary)
          (GeneratedMainSimulation.resultIsOkFunction context shape.functionIdentifier)
          [GeneratedMain.resultExpression context
            data.body.resultIdentifier]))
      (.ifThenElse
        (.tempVariable shape.conditionTemporary ScalarClight.boolType)
        (.sequence .skip
          (.return
            (some
              (GeneratedMain.resultExpression context
                data.body.resultIdentifier))))
        .skip)
  traces :=
    model.emptyTrace ::
      ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        resources.calleeTraces) ++
      [model.emptyTrace, model.emptyTrace]
  lowering := by
    simpa only [shape.statement_eq] using lowering.guardLowering
  nonSkip := by
    intro equality
    cases equality
  execution := by
    intro functionEntry caller continuation
    let condition :
        GeneratedMainSimulation.ResolvedCallResultResources model
          functionEntry caller
          (.sequence
            (.ifThenElse
              (.tempVariable shape.conditionTemporary
                ScalarClight.boolType)
              (.sequence .skip
                (.return
                  (some
                    (GeneratedMain.resultExpression context
                      data.body.resultIdentifier))))
              .skip)
            continuation)
          locals temps initialMemory finalMemory
          shape.conditionTemporary
          (GeneratedMainSimulation.resultIsOkFunction context shape.functionIdentifier)
          [GeneratedMain.resultExpression context
            data.body.resultIdentifier]
          [InitializationHeaderClight.objectPointerType context]
          ScalarClight.boolType Clight.defaultCallingConvention := {
      calledFunction := resources.target.calledFunction
      functionValue := resources.target.functionValue
      resultValue := resources.conditionValue
      argumentValues := [resources.argumentValue]
      calleeTraces := resources.calleeTraces
      classify := by
        simpa [GeneratedMainSimulation.resultIsOkFunction,
          GeneratedMainSimulation.resultIsOkFunctionType, Clight.Expr.typeOf] using
          resources.target.classify
      evaluateFunction := by
        simpa [GeneratedMainSimulation.resultIsOkFunction,
          GeneratedMainSimulation.resultIsOkFunctionType] using
          resources.target.evaluateFunction
      evaluateArguments :=
        .cons resources.evaluateArgument resources.castArgument .nil
      findFunction := resources.target.findFunction
      functionType := resources.target.functionType
      executeCallee :=
        resources.executeCallee functionEntry caller continuation
    }
    simpa [Clight.Statement.makeSeq,
      Clight.Statement.makeSeqFrom] using
      (SemanticBridge.optimizedIfExecution
        caller
        (.sequence .skip
          (.call (some shape.conditionTemporary)
            (GeneratedMainSimulation.resultIsOkFunction context shape.functionIdentifier)
            [GeneratedMain.resultExpression context
              data.body.resultIdentifier]))
        (.tempVariable shape.conditionTemporary ScalarClight.boolType)
        (.sequence .skip
          (.return
            (some
              (GeneratedMain.resultExpression context
                data.body.resultIdentifier))))
        .skip continuation locals locals temps
        (temps.set shape.conditionTemporary resources.conditionValue)
        initialMemory finalMemory
        ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
          resources.calleeTraces)
        [] resources.conditionValue false
        (.executing caller .skip continuation locals
          (temps.set shape.conditionTemporary resources.conditionValue)
          finalMemory)
        condition.steps
        (.temp (by
          simp [ClightSemantics.TempEnvironment.set]))
        resources.conditionFalse (.refl _))

/--
Semantic resources for the exact `lean_dec_ref(res)` statement terminating one
imported initializer group.
-/
structure ImportedDecrementExecutionResources
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    {name : String}
    {initialLoweringState finalLoweringState : ToClight.State}
    (lowering :
      ImportedCallLoweringData context name initialLoweringState
        finalLoweringState)
    (shape : ImportedDecrementLoweringData data lowering)
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      initialMemory shape.functionIdentifier
      [InitializationHeaderClight.objectPointerType context]
      .void Clight.defaultCallingConvention
  argumentValue : model.Value
  calleeTraces : List model.Trace
  evaluateArgument :
    ClightSemantics.EvalExpr model locals temps initialMemory
      (GeneratedMain.resultExpression context data.body.resultIdentifier)
      argumentValue
  castArgument :
    model.cast argumentValue
        (GeneratedMain.resultExpression context
          data.body.resultIdentifier).typeOf
        (InitializationHeaderClight.objectPointerType context) initialMemory =
      some argumentValue
  executeCallee :
    ∀ (functionEntry : ClightSemantics.FunctionEntry model)
      (caller : Clight.Function)
      (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling target.calledFunction [argumentValue]
          (.call none caller locals temps continuation)
          initialMemory)
        calleeTraces
        (.executing caller .skip continuation locals temps finalMemory)

/--
The exact decrement resources execute the statement while
preserving the temporary environment.
-/
noncomputable def ImportedDecrementExecutionResources.toGenerated
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {name : String}
    {initialLoweringState finalLoweringState : ToClight.State}
    {lowering :
      ImportedCallLoweringData context name initialLoweringState
        finalLoweringState}
    {shape : ImportedDecrementLoweringData data lowering}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    (resources :
      ImportedDecrementExecutionResources data lowering shape model locals
        temps initialMemory finalMemory) :
    SemanticBridge.GeneratedStatementStep model context
      lowering.afterGuard finalLoweringState
      locals locals temps temps initialMemory finalMemory
      InitializationClight.decrementResult.toSurface where
  clightStatement :=
    .sequence .skip
      (.call none
        (GeneratedMainSimulation.voidObjectArgumentFunction context shape.functionIdentifier)
        [GeneratedMain.resultExpression context data.body.resultIdentifier])
  traces :=
    [model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
      resources.calleeTraces
  lowering := by
    simpa only [shape.statement_eq] using lowering.decrementLowering
  nonSkip := by
    intro equality
    cases equality
  execution := by
    intro functionEntry caller continuation
    let callResources :
        GeneratedMainSimulation.ResolvedVoidCallResources model
          functionEntry caller continuation locals temps
          initialMemory finalMemory
          (GeneratedMainSimulation.voidObjectArgumentFunction context shape.functionIdentifier)
          [GeneratedMain.resultExpression context data.body.resultIdentifier]
          [InitializationHeaderClight.objectPointerType context]
          .void Clight.defaultCallingConvention := by
      simpa only [GeneratedMainSimulation.voidObjectArgumentFunction,
        GeneratedMainSimulation.voidObjectArgumentFunctionType] using
        (GeneratedMainSimulation.ResolvedVoidCallResources.ofGlobalTarget
          resources.target [resources.argumentValue]
          resources.calleeTraces
          (.cons resources.evaluateArgument resources.castArgument .nil)
          (resources.executeCallee functionEntry caller continuation))
    exact callResources.steps

/--
Recursive operational certificate for the exact three-statement group emitted
for each imported initializer. Every node executes

* `res = imported(builtin);`
* `if (lean_io_result_is_error(res)) return res;` on its continuing branch,
* `lean_dec_ref(res);`

and threads the resulting lowering state, temporary environment, and memory
into the remaining imported initializer groups.
-/
inductive ImportedInitializationResources
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    (data : LoweringData occurrence)
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model) :
    {initialLoweringState finalLoweringState : ToClight.State} →
      {names : List String} →
      (lowering :
        ImportedCallsLoweringData context initialLoweringState names
          finalLoweringState) →
      InitializerLocalBindings data initialLoweringState →
      ClightSemantics.TempEnvironment model →
      ClightSemantics.TempEnvironment model →
      model.Memory → model.Memory → Type where
  | nil
      (loweringState : ToClight.State)
      (bindings : InitializerLocalBindings data loweringState)
      (temps : ClightSemantics.TempEnvironment model)
      (memory : model.Memory) :
      ImportedInitializationResources data model locals
        (.nil loweringState) bindings temps temps memory memory
  | cons
      {name : String}
      {names : List String}
      {initialLoweringState middleLoweringState
        finalLoweringState : ToClight.State}
      {head :
        ImportedCallLoweringData context name initialLoweringState
          middleLoweringState}
      {tailLowering :
        ImportedCallsLoweringData context middleLoweringState names
          finalLoweringState}
      {initialTemps finalTemps :
        ClightSemantics.TempEnvironment model}
      {initialMemory assignmentCallMemory afterAssignmentMemory
        afterGuardMemory afterDecrementMemory finalMemory : model.Memory}
      (bindings :
        InitializerLocalBindings data initialLoweringState)
      (assignmentShape :
        ImportedAssignmentLoweringData data head)
      (assignment :
        ImportedAssignmentExecutionResources data head assignmentShape
          model locals initialTemps initialMemory
          assignmentCallMemory afterAssignmentMemory)
      (guardShape :
        ImportedGuardLoweringData data head)
      (guard :
        ImportedGuardExecutionResources data head guardShape model locals
          (initialTemps.set assignmentShape.resultTemporary
            assignment.resultValue)
          afterAssignmentMemory afterGuardMemory)
      (decrementShape :
        ImportedDecrementLoweringData data head)
      (decrement :
        ImportedDecrementExecutionResources data head decrementShape
          model locals
          ((initialTemps.set assignmentShape.resultTemporary
              assignment.resultValue).set guardShape.conditionTemporary
            guard.conditionValue)
          afterGuardMemory afterDecrementMemory)
      (tail :
        ImportedInitializationResources data model locals
          tailLowering
          (head.preserveInitializerBindings bindings)
          ((initialTemps.set assignmentShape.resultTemporary
              assignment.resultValue).set guardShape.conditionTemporary
            guard.conditionValue)
          finalTemps
          afterDecrementMemory finalMemory) :
      ImportedInitializationResources data model locals
        (.cons head tailLowering)
        bindings
        initialTemps finalTemps initialMemory finalMemory

/--
Forget only the imported-group packaging. The result is the ordinary exact
generated-statement resource list for the literal source list.
-/
noncomputable def ImportedInitializationResources.toGenerated
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialLoweringState finalLoweringState : ToClight.State}
    {names : List String}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {lowering :
      ImportedCallsLoweringData context initialLoweringState names
        finalLoweringState}
    {bindings :
      InitializerLocalBindings data initialLoweringState}
    (resources :
      ImportedInitializationResources data model locals
        lowering bindings
        initialTemps finalTemps initialMemory finalMemory) :
    SemanticBridge.GeneratedStatementListResources model context
      initialLoweringState finalLoweringState locals locals
      initialTemps finalTemps initialMemory finalMemory
      (InitializationClight.statementsToSurface
        (names.flatMap InitializationClight.importedCall)) := by
  induction resources with
  | nil loweringState bindings temps memory =>
      exact .nil loweringState locals temps memory
  | @cons name names initialLoweringState
      afterAssignmentLoweringState afterGuardLoweringState
      afterDecrementLoweringState finalLoweringState initialTemps
      finalTemps initialMemory
      assignmentCallMemory afterAssignmentMemory afterGuardMemory
      afterDecrementMemory finalMemory bindings assignmentShape
      assignment guardShape guard decrementShape decrement tail
      inductionHypothesis =>
      simpa [InitializationClight.statementsToSurface,
        InitializationClight.importedCall,
        InitializationClight.withErrRet,
        InitializationClight.decrementResult] using
        (SemanticBridge.GeneratedStatementListResources.cons
          assignment.toGenerated
          (SemanticBridge.GeneratedStatementListResources.cons
            guard.toGenerated
            (SemanticBridge.GeneratedStatementListResources.cons
              decrement.toGenerated inductionHypothesis)))

/--
Operational resources for every generated statement between the
runtime-initializer call and the successful terminal return. The two lists
remain separated at the boundary: one comes from imported module
initializers and the other from local impure declarations.
-/
structure PhaseBodyRemainderExecutionResources
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    (okZero : OkZeroFinalReturnLoweringData data shape)
    (ids : InitializationHeaderClight.Identifiers)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (allocator : ClightSemantics.LocalAllocator model)
    {allocationInitialMemory : model.Memory}
    (allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory)
    (initialTemps afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment model)
    (initialMemory afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory : model.Memory) : Type where
  imported :
    ImportedInitializationResources data model allocation.locals
      (data.phaseBodyRemainder shape).importedCalls
      (data.initializerBindingsAfterRuntimeInitialization shape)
      initialTemps afterImportedTemps
      initialMemory afterImportedMemory
  /--
  The local declaration actions, executed for every continuation under this
  record's function-entry relation before the terminal return statement. They
  may call generated internal functions (the `_init_` function of a closed
  constant), whose execution enters through `functionEntry`.
  -/
  localStatements :
    ∀ continuation : ClightSemantics.Continuation model,
      SemanticBridge.StatementPrefixExecution model context
        (data.phaseBodyRemainder shape).afterImports
        (data.phaseBodyRemainder shape).afterLocals
        functionEntry occurrence.loweredFunction.function continuation
        allocation.locals afterImportedTemps afterImportedMemory
        allocation.locals afterLocalTemps afterLocalMemory
        (InitializationClight.statementsToSurface shape.localStatements)
        [(data.phaseBodyRemainder shape).returnStatement]
  terminal :
    FinalReturnExecutionResources okZero ids model functionEntry
      allocator allocation afterLocalTemps afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory

/--
Execute the generated imported and local statement prefix before the exact
terminal return selected from the lowering.
-/
noncomputable def PhaseBodyRemainderExecutionResources.statementPrefix
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {okZero : OkZeroFinalReturnLoweringData data shape}
    {ids : InitializationHeaderClight.Identifiers}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {allocationInitialMemory : model.Memory}
    {allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory}
    {initialTemps afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory : model.Memory}
    (resources :
      PhaseBodyRemainderExecutionResources okZero ids model functionEntry
        allocator allocation initialTemps afterImportedTemps
        afterLocalTemps initialMemory afterImportedMemory afterLocalMemory
        terminalBoxMemory
        terminalSecondMemory finalMemory)
    (continuation : ClightSemantics.Continuation model) :
    SemanticBridge.StatementPrefixExecution model context
      (data.phaseBody shape).afterRuntimeInitialization
      (data.phaseBodyRemainder shape).afterLocals
      functionEntry occurrence.loweredFunction.function continuation
      allocation.locals initialTemps initialMemory
      allocation.locals afterLocalTemps afterLocalMemory
      (InitializationClight.statementsToSurface
          (shape.importedFunctions.flatMap
            InitializationClight.importedCall) ++
        InitializationClight.statementsToSurface
          shape.localStatements)
      [(data.phaseBodyRemainder shape).returnStatement] := by
  exact
    SemanticBridge.StatementPrefixExecution.prependGenerated
      resources.imported.toGenerated (resources.localStatements continuation)
      (by
        simpa only [Clight.Statement.sourceSeq_singleton] using
          _root_.CertiLean.EmitC.InitializationTerminalExecution.OkZeroFinalReturnLoweringData.statement_ne_skip
            okZero)

/--
The Clight statements carried by the operational prefix are definitionally
the same targets exposed by the selected lowering decomposition.
-/
theorem PhaseBodyRemainderExecutionResources.statementPrefix_clightStatements
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {okZero : OkZeroFinalReturnLoweringData data shape}
    {ids : InitializationHeaderClight.Identifiers}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {allocationInitialMemory : model.Memory}
    {allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory}
    {initialTemps afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory : model.Memory}
    (resources :
      PhaseBodyRemainderExecutionResources okZero ids model functionEntry
        allocator allocation initialTemps afterImportedTemps
        afterLocalTemps initialMemory afterImportedMemory afterLocalMemory
        terminalBoxMemory
        terminalSecondMemory finalMemory)
    (continuation : ClightSemantics.Continuation model) :
    (resources.statementPrefix continuation).clightStatements =
      (data.phaseBodyRemainder shape).importedStatements ++
        (data.phaseBodyRemainder shape).localClightStatements := by
  let remainder := data.phaseBodyRemainder shape
  let executionPrefix := resources.statementPrefix continuation
  have expectedLowering :=
    ToClight.lowerStatements_append context
      (InitializationClight.statementsToSurface
        (shape.importedFunctions.flatMap
          InitializationClight.importedCall))
      (InitializationClight.statementsToSurface shape.localStatements)
      (data.phaseBody shape).afterRuntimeInitialization
      remainder.afterImports remainder.afterLocals
      remainder.importedStatements remainder.localClightStatements
      remainder.importedChain.lowering
      remainder.localChain.lowering
  have actualLowering := executionPrefix.lowering
  rw [expectedLowering] at actualLowering
  have outputEquality := Except.ok.inj actualLowering
  exact (congrArg Prod.fst outputEquality).symm

/-- Traces of the exact generated prefix followed by the terminal return. -/
noncomputable def PhaseBodyRemainderExecutionResources.traces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {okZero : OkZeroFinalReturnLoweringData data shape}
    {adapter : EntryAdapter.Certificate executable}
    {ids : InitializationHeaderClight.Identifiers}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {allocationInitialMemory : model.Memory}
    {allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory}
    {initialTemps afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory : model.Memory}
    (resources :
      PhaseBodyRemainderExecutionResources okZero ids model functionEntry
        allocator allocation initialTemps afterImportedTemps
        afterLocalTemps initialMemory afterImportedMemory afterLocalMemory
        terminalBoxMemory
        terminalSecondMemory finalMemory)
    (continuation : ClightSemantics.Continuation model)
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model) :
    List model.Trace :=
  (resources.statementPrefix continuation).traces ++
    (resources.terminal.toSequential (continuation := continuation)
      headerCertificate globalLaws classification).traces

/--
Execute the literal initializer remainder selected from Lean's
IR-to-C path: all imported calls, all local declaration actions, and the
successful result construction.
-/
theorem PhaseBodyRemainderExecutionResources.steps
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {okZero : OkZeroFinalReturnLoweringData data shape}
    {adapter : EntryAdapter.Certificate executable}
    {ids : InitializationHeaderClight.Identifiers}
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {allocationInitialMemory : model.Memory}
    {allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory}
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    {initialTemps afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory : model.Memory}
    (resources :
      PhaseBodyRemainderExecutionResources okZero ids model functionEntry
        allocator allocation initialTemps afterImportedTemps
        afterLocalTemps initialMemory afterImportedMemory afterLocalMemory
        terminalBoxMemory
        terminalSecondMemory finalMemory)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.executing occurrence.loweredFunction.function
        (Clight.Statement.sourceSeq
          (data.phaseBody shape).remainingStatements)
        continuation allocation.locals initialTemps initialMemory)
      (resources.traces continuation headerCertificate globalLaws
        classification)
      (.returning resources.terminal.returnedValue
        continuation.callContinuation finalMemory) := by
  let executionPrefix := resources.statementPrefix continuation
  have prefixTargets :=
    resources.statementPrefix_clightStatements continuation
  have prefixSteps := executionPrefix.execution
  have terminalSteps :=
    resources.terminal.steps (continuation := continuation)
      headerCertificate globalLaws classification
  have terminalSequenceSteps :
      ClightSemantics.Steps model functionEntry
        (.executing occurrence.loweredFunction.function
          (Clight.Statement.sourceSeq
            [(data.phaseBodyRemainder shape).returnStatement])
          continuation allocation.locals afterLocalTemps
          afterLocalMemory)
        (resources.terminal.toSequential
          (continuation := continuation)
          headerCertificate globalLaws classification).traces
        (.returning resources.terminal.returnedValue
          continuation.callContinuation finalMemory) := by
    simpa only [Clight.Statement.sourceSeq_singleton] using
      terminalSteps
  rw [(data.phaseBodyRemainder shape).remainingStatements_eq,
    ← prefixTargets]
  simpa only [traces, executionPrefix,
    Clight.Statement.sourceSeq_singleton] using
      prefixSteps.trans terminalSequenceSteps

/--
All resources needed to execute the selected initializer from its exact
CompCert function-entry state through the successful terminal return. In
Lean 4.37, as since Lean 4.34, this includes the runtime-initializer external
call, executed right after the initialization flag is set; earlier Lean
versions emitted that call in generated `main` before calling the module
initializer.
-/
structure InitializerBodyExecutionResources
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    (okZero : OkZeroFinalReturnLoweringData data shape)
    (ids : InitializationHeaderClight.Identifiers)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (allocator : ClightSemantics.LocalAllocator model)
    (callMemory : model.Memory)
    (afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment model)
    (afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory : model.Memory) : Type where
  entry :
    InitializationFunctionEntryResources data model allocator callMemory
  flag : SelectedFlagOccurrence occurrence
  flagResolution :
    LeanObjectTagClight.GlobalVariableResolution model
      entry.allocationResources.locals
      flag.loweringData.identifier
      flag.loweringData.globalDefinition
  flagRead :
    InitializationFlagFalseReadResources flag model
      entry.allocationResources.locals entry.entryMemory flagResolution
  flagWrite :
    InitializationFlagWriteResources flag model
      entry.allocationResources.locals entry.entryMemory flagResolution
  /--
  The runtime-initializer external call that Lean 4.37 emits in the module
  initializer, not in generated `main`, threaded from the memory after the flag
  write to the memory in which the imported initializers run.
  -/
  runtimeInitialization :
    RuntimeInitializationExecutionResources data shape model
      entry.allocationResources.locals
      (ClightSemantics.createUndefinedTemps model
        occurrence.loweredFunction.function.temporaries)
      flagWrite.finalMemory
  remainder :
    PhaseBodyRemainderExecutionResources okZero ids model functionEntry
      allocator entry.allocationResources
      (ClightSemantics.createUndefinedTemps model
        occurrence.loweredFunction.function.temporaries)
      afterImportedTemps afterLocalTemps
      runtimeInitialization.finalMemory afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory

/--
Traces of the exact flag prefix, the runtime-initializer call, and the
generated remainder.
-/
noncomputable def InitializerBodyExecutionResources.traces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {okZero : OkZeroFinalReturnLoweringData data shape}
    {adapter : EntryAdapter.Certificate executable}
    {ids : InitializationHeaderClight.Identifiers}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {callMemory : model.Memory}
    {afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment model}
    {afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory : model.Memory}
    (resources :
      InitializerBodyExecutionResources okZero ids model functionEntry
        allocator callMemory afterImportedTemps afterLocalTemps
        afterImportedMemory afterLocalMemory terminalBoxMemory terminalSecondMemory
        finalMemory)
    (continuation : ClightSemantics.Continuation model)
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model) :
    List model.Trace :=
  guardAndSetSourceSeqTraces model
      (data.phaseBody shape).setInitializedStatement
      ((data.phaseBody shape).runtimeInitializationStatement ::
        (data.phaseBody shape).remainingStatements) ++
    runtimeInitializationSourceSeqTraces model
      resources.runtimeInitialization.calleeTraces
      (data.phaseBody shape).remainingStatements ++
    resources.remainder.traces continuation headerCertificate globalLaws
      classification

/--
Execute the literal selected initializer body emitted by the
IR-to-C path, starting at the exact state produced by `function_entry1`.
-/
theorem InitializerBodyExecutionResources.steps
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {okZero : OkZeroFinalReturnLoweringData data shape}
    {adapter : EntryAdapter.Certificate executable}
    {ids : InitializationHeaderClight.Identifiers}
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {callMemory : model.Memory}
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    {afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment model}
    {afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory : model.Memory}
    (resources :
      InitializerBodyExecutionResources okZero ids model functionEntry
        allocator callMemory afterImportedTemps afterLocalTemps
        afterImportedMemory afterLocalMemory terminalBoxMemory terminalSecondMemory
        finalMemory)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.executing occurrence.loweredFunction.function
        occurrence.loweredFunction.function.body continuation
        resources.entry.allocationResources.locals
        (ClightSemantics.createUndefinedTemps model
          occurrence.loweredFunction.function.temporaries)
        resources.entry.entryMemory)
      (resources.traces continuation headerCertificate globalLaws
        classification)
      (.returning resources.remainder.terminal.returnedValue
        continuation.callContinuation finalMemory) := by
  have prefixSteps :=
    executeFunctionBodyFlagPrefix (functionEntry := functionEntry)
      data shape resources.flag continuation
      resources.entry.allocationResources.locals
      (ClightSemantics.createUndefinedTemps model
        occurrence.loweredFunction.function.temporaries)
      resources.entry.entryMemory resources.flagResolution
      resources.flagRead resources.flagWrite
  have runtimeSteps :=
    resources.runtimeInitialization.steps (functionEntry := functionEntry)
      continuation
  have remainderSteps :=
    resources.remainder.steps headerCertificate globalLaws classification
      continuation
  simpa only [traces] using
    (prefixSteps.trans runtimeSteps).trans remainderSteps

/--
Trace sequence for entering the selected internal initializer, executing its
body, and returning its value to the caller.
-/
noncomputable def InitializerBodyExecutionResources.internalCallTraces
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {okZero : OkZeroFinalReturnLoweringData data shape}
    {adapter : EntryAdapter.Certificate executable}
    {ids : InitializationHeaderClight.Identifiers}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {callMemory : model.Memory}
    {afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment model}
    {afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory : model.Memory}
    (resources :
      InitializerBodyExecutionResources okZero ids model
        (ClightSemantics.functionEntry1 model allocator)
        allocator callMemory afterImportedTemps afterLocalTemps
        afterImportedMemory afterLocalMemory terminalBoxMemory terminalSecondMemory
        finalMemory)
    (continuation : ClightSemantics.Continuation model)
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model) :
    List model.Trace :=
  model.emptyTrace ::
    resources.traces continuation headerCertificate globalLaws
      classification ++
    [model.emptyTrace]

/--
Invoke the selected generated initializer as a real CompCert internal call and
return its object result into the caller's optional result temporary.
-/
theorem InitializerBodyExecutionResources.internalCallSteps
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {okZero : OkZeroFinalReturnLoweringData data shape}
    {adapter : EntryAdapter.Certificate executable}
    {ids : InitializationHeaderClight.Identifiers}
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {callMemory : model.Memory}
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    {afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment model}
    {afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory finalMemory : model.Memory}
    (resources :
      InitializerBodyExecutionResources okZero ids model
        (ClightSemantics.functionEntry1 model allocator)
        allocator callMemory afterImportedTemps afterLocalTemps
        afterImportedMemory afterLocalMemory terminalBoxMemory terminalSecondMemory
        finalMemory)
    (result : Option Clight.Ident)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model
      (ClightSemantics.functionEntry1 model allocator)
      (.calling (.internal occurrence.loweredFunction.function)
        [model.intValue 1]
        (.call result caller callerLocals callerTemps continuation)
        callMemory)
      (resources.internalCallTraces
        (.call result caller callerLocals callerTemps continuation)
        headerCertificate globalLaws classification)
      (.executing caller .skip continuation callerLocals
        (ClightSemantics.setOptionalTemp result
          resources.remainder.terminal.returnedValue callerTemps)
        finalMemory) := by
  clight_steps [resources.entry.entry,
    resources.steps headerCertificate globalLaws classification]

/--
Construct generated `main`'s module-initializer call from the exact selected
internal function and its complete body execution. The callee result, trace,
and call memory are fixed by the initializer certificate.
-/
noncomputable def initializeSelectedModuleCallInAdapter
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {mainData :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {okZero : OkZeroFinalReturnLoweringData data shape}
    {ids : InitializationHeaderClight.Identifiers}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory setupMemory moduleCallMemory
      moduleAssignmentMemory : model.Memory}
    (resources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources mainData
        model allocator (model.longValue 0) initialMemory)
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    (parameterLaws :
      GeneratedMainSimulation.CompCertV318GeneratedMainParameterLaws
        model allocator)
    {afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment model}
    {afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory : model.Memory}
    (initializer :
      InitializerBodyExecutionResources okZero ids model
        (ClightSemantics.functionEntry1 model allocator)
        allocator setupMemory afterImportedTemps afterLocalTemps
        afterImportedMemory afterLocalMemory terminalBoxMemory terminalSecondMemory
        moduleCallMemory)
    (continuation : ClightSemantics.Continuation model)
    (setupResult : model.Value)
    (resultCasted :
      ClightSemantics.CastedValue model
        (InitializationHeaderClight.objectPointerType context)
        initializer.remainder.terminal.returnedValue)
    (assignResult :
      model.assign
        (InitializationHeaderClight.objectPointerType context)
        moduleCallMemory resources.allocationResources.resultBlock
        model.zeroOffset model.fullBitfield
        initializer.remainder.terminal.returnedValue
        moduleAssignmentMemory) :
    GeneratedMainSimulation.ResolvedCallAssignmentResources model
      (ClightSemantics.functionEntry1 model allocator)
      adapter.occurrence.loweredFunction.function
      (.sequence
        (Clight.Statement.sourceSeq mainData.afterModule)
        continuation)
      resources.allocationResources.locals
      ((ClightSemantics.createUndefinedTemps model
        adapter.occurrence.loweredFunction.function.temporaries).set
        mainData.setupResultTemporary setupResult)
      setupMemory moduleCallMemory moduleAssignmentMemory
      mainData.moduleResultTemporary
      (GeneratedMain.initializationFunction context
        mainData.moduleFunctionIdentifier)
      [ScalarClight.one]
      [ScalarClight.uint8Type]
      (InitializationHeaderClight.objectPointerType context)
      Clight.defaultCallingConvention
      (GeneratedMain.resultExpression context
        mainData.resultIdentifier) := by
  let callerTemps :=
    (ClightSemantics.createUndefinedTemps model
      adapter.occurrence.loweredFunction.function.temporaries).set
      mainData.setupResultTemporary setupResult
  let afterCall :=
    ClightSemantics.Continuation.sequence
      (.assign
        (GeneratedMain.resultExpression context mainData.resultIdentifier)
        (.tempVariable mainData.moduleResultTemporary
          (InitializationHeaderClight.objectPointerType context)))
      (.sequence
        (Clight.Statement.sourceSeq mainData.afterModule)
        continuation)
  let target :=
    occurrence.targetInAdapter resources.allocationResources globalLaws
      classification callerTemps setupMemory
  let callContinuation :=
    ClightSemantics.Continuation.call
      (some mainData.moduleResultTemporary)
      adapter.occurrence.loweredFunction.function
      resources.allocationResources.locals callerTemps afterCall
  have executeCallee :=
    initializer.internalCallSteps headerCertificate globalLaws
      classification (some mainData.moduleResultTemporary)
      adapter.occurrence.loweredFunction.function
      resources.allocationResources.locals callerTemps afterCall
  exact
    GeneratedMainSimulation.ResolvedCallAssignmentResources.ofGlobalTarget
      target initializer.remainder.terminal.returnedValue
      initializer.remainder.terminal.returnedValue
      [model.intValue 1]
      (initializer.internalCallTraces callContinuation headerCertificate
        globalLaws classification)
      resources.allocationResources.resultBlock model.zeroOffset
      model.fullBitfield
      (resources.evaluateModuleInitializationArgument parameterLaws
        callerTemps setupMemory)
      (by
        simpa only [target, callerTemps, afterCall, callContinuation,
          SelectedOccurrence.targetInAdapter,
          GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution,
          ClightSemantics.setOptionalTemp] using executeCallee)
      (.local resources.allocationResources.resultLookup)
      (resultCasted.cast moduleCallMemory) assignResult

/--
Assemble generated `main`'s initialization prefix with the exact selected
module initializer execution. The module result and its complete callee trace,
including the runtime-initializer call that Lean 4.37 emits in the module
initializer, are derived from `initializer`; only the two runtime-boundary
callees of `main` and the two generated local assignments remain explicit
premises.
-/
noncomputable def initializationPrefixWithSelectedModuleInAdapter
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {mainData :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {okZero : OkZeroFinalReturnLoweringData data shape}
    {ids : InitializationHeaderClight.Identifiers}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources mainData
        model allocator (model.longValue 0) initialMemory)
    (initializerHeader :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    (headerLaws :
      GeneratedMainSimulation.CompCertV318GeneratedMainHeaderLaws
        context header mainData.markFunctionIdentifier)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (declarationSeparation :
      Program.ExecutableRuntimeDeclarationSeparation executable)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (parameterLaws :
      GeneratedMainSimulation.CompCertV318GeneratedMainParameterLaws
        model allocator)
    (continuation : ClightSemantics.Continuation model)
    {afterImportedTemps afterLocalTemps :
      ClightSemantics.TempEnvironment model}
    {afterImportedMemory afterLocalMemory
      terminalBoxMemory
      terminalSecondMemory : model.Memory}
    (setupCallMemory setupAssignmentMemory
      moduleCallMemory moduleAssignmentMemory finalMemory : model.Memory)
    (initializer :
      InitializerBodyExecutionResources okZero ids model
        (ClightSemantics.functionEntry1 model allocator)
        allocator setupAssignmentMemory afterImportedTemps afterLocalTemps
        afterImportedMemory afterLocalMemory terminalBoxMemory terminalSecondMemory
        moduleCallMemory)
    (setupResult : model.Value)
    (setupTraces markTraces : List model.Trace)
    (executeSetup :
      ClightSemantics.Steps model
        (ClightSemantics.functionEntry1 model allocator)
        (.calling
          (resources.setupArgumentsTargetInAdapter
            globalLaws declarationSeparation classification).calledFunction
          [model.intValue 0, model.longValue 0]
          (.call (some mainData.setupResultTemporary)
            adapter.occurrence.loweredFunction.function
            resources.allocationResources.locals
            (ClightSemantics.createUndefinedTemps model
              adapter.occurrence.loweredFunction.function.temporaries)
            (.sequence
              (.assign
                (GeneratedMain.argvExpression
                  context.target.charSignedness mainData.argvIdentifier)
                (.tempVariable mainData.setupResultTemporary
                  (GeneratedMain.argumentVectorType
                    context.target.charSignedness)))
              (.sequence
                (Clight.Statement.sourceSeq mainData.afterSetup)
                continuation)))
          resources.entryMemory)
        setupTraces
        (.executing adapter.occurrence.loweredFunction.function .skip
          (.sequence
            (.assign
              (GeneratedMain.argvExpression
                context.target.charSignedness mainData.argvIdentifier)
              (.tempVariable mainData.setupResultTemporary
                (GeneratedMain.argumentVectorType
                  context.target.charSignedness)))
            (.sequence
              (Clight.Statement.sourceSeq mainData.afterSetup)
              continuation))
          resources.allocationResources.locals
          ((ClightSemantics.createUndefinedTemps model
              adapter.occurrence.loweredFunction.function.temporaries).set
            mainData.setupResultTemporary setupResult)
          setupCallMemory))
    (setupResultCasted :
      ClightSemantics.CastedValue model
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        setupResult)
    (assignSetupResult :
      model.assign
        (GeneratedMain.argumentVectorType context.target.charSignedness)
        setupCallMemory resources.allocationResources.argvBlock
        model.zeroOffset model.fullBitfield setupResult
        setupAssignmentMemory)
    (moduleResultCasted :
      ClightSemantics.CastedValue model
        (InitializationHeaderClight.objectPointerType context)
        initializer.remainder.terminal.returnedValue)
    (assignModuleResult :
      model.assign
        (InitializationHeaderClight.objectPointerType context)
        moduleCallMemory resources.allocationResources.resultBlock
        model.zeroOffset model.fullBitfield
        initializer.remainder.terminal.returnedValue
        moduleAssignmentMemory)
    (executeMark :
      ClightSemantics.Steps model
        (ClightSemantics.functionEntry1 model allocator)
        (.calling
          (resources.markEndInitializationTargetInAdapter
            headerLaws globalLaws classification setupResult
            initializer.remainder.terminal.returnedValue
            moduleAssignmentMemory).calledFunction
          []
          (.call none adapter.occurrence.loweredFunction.function
            resources.allocationResources.locals
            (((ClightSemantics.createUndefinedTemps model
              adapter.occurrence.loweredFunction.function.temporaries).set
              mainData.setupResultTemporary setupResult).set
              mainData.moduleResultTemporary
                initializer.remainder.terminal.returnedValue)
            (.sequence
              (Clight.Statement.sourceSeq mainData.suffix)
              continuation))
          moduleAssignmentMemory)
        markTraces
        (.executing adapter.occurrence.loweredFunction.function .skip
          (.sequence
            (Clight.Statement.sourceSeq mainData.suffix)
            continuation)
          resources.allocationResources.locals
          (((ClightSemantics.createUndefinedTemps model
            adapter.occurrence.loweredFunction.function.temporaries).set
            mainData.setupResultTemporary setupResult).set
            mainData.moduleResultTemporary
              initializer.remainder.terminal.returnedValue)
          finalMemory)) :
    GeneratedMainSimulation.InitializationPrefixExecutionResources
      mainData model (ClightSemantics.functionEntry1 model allocator)
      adapter.occurrence.loweredFunction.function continuation
      resources.allocationResources.locals
      (ClightSemantics.createUndefinedTemps model
        adapter.occurrence.loweredFunction.function.temporaries)
      resources.entryMemory := by
  let setup :=
    resources.setupArgumentsCallInAdapter
      globalLaws declarationSeparation classification parameterLaws
      continuation setupCallMemory setupAssignmentMemory setupResult
      setupTraces executeSetup setupResultCasted assignSetupResult
  let initializeModule :=
    initializeSelectedModuleCallInAdapter resources initializerHeader
      globalLaws classification parameterLaws initializer continuation
      setupResult moduleResultCasted assignModuleResult
  let markEndInitialization :=
    resources.markEndInitializationCallInAdapter
      headerLaws globalLaws classification continuation setupResult
      initializer.remainder.terminal.returnedValue moduleAssignmentMemory
      finalMemory markTraces executeMark
  exact {
    setupCallMemory
    setupAssignmentMemory
    moduleCallMemory
    moduleAssignmentMemory
    finalMemory
    setup
    initializeModule
    markEndInitialization
  }

end CertiLean.EmitC.InitializationRemainderExecution
