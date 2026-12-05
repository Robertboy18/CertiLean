/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Init.Calls
import LeanCodegen.Simulation.Main.Entry

/-!
# Execution of the module-initializer prefix

The first-entry execution of a generated module initializer up to its recursively
lowered remainder. `ResolvedSequentialCallReturnResources` executes a pair of non-void
calls followed by a return. The guard on the selected initialization flag
(`InitializationGuardLoweringData`) and the assignment of `1` to the `_Bool` flag
(`SetInitializedLoweringData`) are extracted from the lowering. The allocation of the
`builtin` parameter and the `res` automatic, the parameter store of `function_entry1`,
and the flag read and write are supplied as concrete memory resources, and
`executeFunctionBodyFlagPrefix` runs the guard on a false flag and the flag write from the
real function body.

`RuntimeInitializationExecutionResources` covers the call to
`lean_initialize_runtime_module` or `lean_initialize` that Lean 4.35 emits in the module
initializer rather than in `main`: its traces and steps, the resolution of the
initializer and of the runtime initializer in the final adapted program, and the
construction of the call resources from the retained external declaration.
-/

namespace LeanCodegen.EmitC.InitializationSimulation

open Lean

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

open GeneratedMainSimulation

/--
Semantic resources for a left-associated pair of non-void calls followed by
returning the second result temporary.
-/
structure ResolvedSequentialCallReturnResources
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory firstMemory secondMemory finalMemory : model.Memory)
    (firstResult : Clight.Ident)
    (firstFunction : Clight.Expr)
    (firstArguments : List Clight.Expr)
    (firstArgumentTypes : List Clight.CType)
    (firstResultType : Clight.CType)
    (firstConvention : Clight.CallingConvention)
    (secondResult : Clight.Ident)
    (secondFunction : Clight.Expr)
    (secondArguments : List Clight.Expr)
    (secondArgumentTypes : List Clight.CType)
    (secondResultType : Clight.CType)
    (secondConvention : Clight.CallingConvention) where
  first :
    ResolvedCallResultResources model functionEntry caller
      (.sequence
        (.call (some secondResult)
          secondFunction secondArguments)
        (.sequence
          (.return
            (some
              (.tempVariable secondResult secondResultType)))
          continuation))
      locals temps initialMemory firstMemory firstResult
      firstFunction firstArguments firstArgumentTypes firstResultType
      firstConvention
  second :
    ResolvedCallResultResources model functionEntry caller
      (.sequence
        (.return
          (some
            (.tempVariable secondResult secondResultType)))
        continuation)
      locals (temps.set firstResult first.resultValue)
      firstMemory secondMemory secondResult
      secondFunction secondArguments secondArgumentTypes secondResultType
      secondConvention
  returnedValue : model.Value
  returnCast :
    model.cast second.resultValue secondResultType
        caller.returnType secondMemory =
      some returnedValue
  freeLocals :
    model.freeLocals
      (model.blocksOfLocals locals)
      secondMemory finalMemory

/-- The trace list of the two-call setup and terminal return: the empty setup traces around the callee traces of the
first and of the second call. -/
def ResolvedSequentialCallReturnResources.traces
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory firstMemory secondMemory finalMemory : model.Memory}
    {firstResult : Clight.Ident}
    {firstFunction : Clight.Expr}
    {firstArguments : List Clight.Expr}
    {firstArgumentTypes : List Clight.CType}
    {firstResultType : Clight.CType}
    {firstConvention : Clight.CallingConvention}
    {secondResult : Clight.Ident}
    {secondFunction : Clight.Expr}
    {secondArguments : List Clight.Expr}
    {secondArgumentTypes : List Clight.CType}
    {secondResultType : Clight.CType}
    {secondConvention : Clight.CallingConvention}
    (resources :
      ResolvedSequentialCallReturnResources model functionEntry caller
        continuation locals temps initialMemory firstMemory secondMemory
        finalMemory firstResult firstFunction firstArguments
        firstArgumentTypes firstResultType firstConvention secondResult
        secondFunction secondArguments secondArgumentTypes secondResultType
        secondConvention) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace] ++
    ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
      resources.first.calleeTraces) ++
    [model.emptyTrace, model.emptyTrace] ++
      resources.second.calleeTraces ++
    [model.emptyTrace, model.emptyTrace]

/--
Execute the exact two-call setup and terminal return generated by expression
lowering.
-/
theorem ResolvedSequentialCallReturnResources.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory firstMemory secondMemory finalMemory : model.Memory}
    {firstResult : Clight.Ident}
    {firstFunction : Clight.Expr}
    {firstArguments : List Clight.Expr}
    {firstArgumentTypes : List Clight.CType}
    {firstResultType : Clight.CType}
    {firstConvention : Clight.CallingConvention}
    {secondResult : Clight.Ident}
    {secondFunction : Clight.Expr}
    {secondArguments : List Clight.Expr}
    {secondArgumentTypes : List Clight.CType}
    {secondResultType : Clight.CType}
    {secondConvention : Clight.CallingConvention}
    (resources :
      ResolvedSequentialCallReturnResources model functionEntry caller
        continuation locals temps initialMemory firstMemory secondMemory
        finalMemory firstResult firstFunction firstArguments
        firstArgumentTypes firstResultType firstConvention secondResult
        secondFunction secondArguments secondArgumentTypes secondResultType
        secondConvention) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence
          (Clight.Statement.makeSeq [
            .call (some firstResult)
              firstFunction firstArguments,
            .call (some secondResult)
              secondFunction secondArguments
          ])
          (.return
            (some
              (.tempVariable secondResult secondResultType))))
        continuation locals temps initialMemory)
      resources.traces
      (.returning resources.returnedValue
        continuation.callContinuation finalMemory) := by
  clight_steps [resources.first.steps, resources.second.classify,
    resources.second.evaluateFunction, resources.second.evaluateArguments,
    resources.second.findFunction, resources.second.functionType,
    resources.second.executeCallee, resources.returnCast,
    resources.freeLocals]

/-- The exact checked-Clight expression naming the selected initialization flag. -/
def SelectedFlagLoweringData.expression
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
    {flag : SelectedFlagOccurrence occurrence}
    (data : SelectedFlagLoweringData flag) :
    Clight.Expr :=
  .variable data.identifier ScalarClight.boolType

/--
The first action in every generated initializer is the exact Clight guard on
the selected flag, with the successful lowering of its early return retained.
-/
structure InitializationGuardLoweringData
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
    (shape : PhaseBodyShape occurrence)
    (flag : SelectedFlagOccurrence occurrence) where
  returnStatement : Clight.Statement
  afterReturn : ToClight.State
  returnLowering :
    (ToClight.lowerStatement context
      (.return (some InitializationClight.okZero))).run
        data.body.afterDeclaration =
      .ok (returnStatement, afterReturn)
  statement_eq :
    (data.phaseBody shape).guardStatement =
      .sequence .skip
        (.ifThenElse flag.loweringData.expression
          returnStatement .skip)
  finalState_eq :
    (data.phaseBody shape).afterGuard = afterReturn

/-- Extract the exact generated initialization guard. -/
theorem InitializationGuardLoweringData.nonempty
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
    (shape : PhaseBodyShape occurrence)
    (flag : SelectedFlagOccurrence occurrence) :
    Nonempty (InitializationGuardLoweringData data shape flag) := by
  let phase := data.phaseBody shape
  let flagData := flag.loweringData
  have conditionLowering :
      (ToClight.lowerExpr context
        (.global occurrence.initializer.initialized .bool)).run
          data.body.afterDeclaration =
        .ok
          ({
            setup := []
            value := flagData.expression
          }, data.body.afterDeclaration) := by
    simpa [ToClight.decayArray, Clight.Expr.typeOf,
      SelectedFlagLoweringData.expression, ScalarClight.boolType] using
      ToClight.lower_global_expression context
        data.body.afterDeclaration
        occurrence.initializer.initialized .bool
        flagData.identifier ScalarClight.boolType
        flagData.identifier_eq (by
          simp [ToClight.ofType, ScalarClight.boolType,
            Pure.pure, Except.pure])
  let split :
      ReturnSkipIfLowering context data.body.afterDeclaration
        phase.afterGuard
        (.global occurrence.initializer.initialized .bool)
        InitializationClight.okZero phase.guardStatement :=
    ReturnSkipIfLowering.ofLowering (by
      simpa [phase, InitializationClight.Statement.toSurface,
        InitializationClight.global] using phase.guardLowering)
  have actualCondition := split.conditionLowering
  rw [conditionLowering] at actualCondition
  have conditionPair_eq := Except.ok.inj actualCondition
  have conditionResult_eq :
      ({
        setup := []
        value := flagData.expression
      } : ToClight.LoweredExpr) = split.conditionResult :=
    congrArg Prod.fst conditionPair_eq
  have conditionState_eq :
      data.body.afterDeclaration = split.conditionState :=
    congrArg Prod.snd conditionPair_eq
  have returnLowering := split.returnLowering
  rw [← conditionState_eq] at returnLowering
  have statement_eq := split.statement_eq
  rw [← conditionResult_eq,
    split.elseStatement_eq_skip] at statement_eq
  have finalState_eq := split.finalState_eq_returnState
  exact ⟨{
    returnStatement := split.returnStatement
    afterReturn := split.returnState
    returnLowering
    statement_eq := by
      simpa [phase, flagData, Clight.Statement.makeSeq,
        Clight.Statement.makeSeqFrom] using statement_eq
    finalState_eq
  }⟩

/-- The guard lowering data of the selected initializer, chosen from `InitializationGuardLoweringData.nonempty`. -/
noncomputable def LoweringData.initializationGuard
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
    (shape : PhaseBodyShape occurrence)
    (flag : SelectedFlagOccurrence occurrence) :
    InitializationGuardLoweringData data shape flag :=
  Classical.choice
    (InitializationGuardLoweringData.nonempty data shape flag)

/--
The second action in every generated initializer is the exact Clight
assignment of signed integer `1` to the selected `_Bool` global.
-/
structure SetInitializedLoweringData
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
    (shape : PhaseBodyShape occurrence)
    (flag : SelectedFlagOccurrence occurrence) where
  statement_eq :
    (data.phaseBody shape).setInitializedStatement =
      .sequence .skip
        (.assign flag.loweringData.expression
          ScalarClight.one)
  finalState_eq :
    (data.phaseBody shape).afterSetInitialized =
      (data.phaseBody shape).afterGuard

/--
Extract the exact initialization-flag assignment from the successful
lowering.
-/
theorem SetInitializedLoweringData.nonempty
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
    (shape : PhaseBodyShape occurrence)
    (flag : SelectedFlagOccurrence occurrence) :
    Nonempty (SetInitializedLoweringData data shape flag) := by
  let phase := data.phaseBody shape
  let flagData := flag.loweringData
  have leftLowering :
      (ToClight.lowerLValue context
        (.global occurrence.initializer.initialized .bool)).run
          phase.afterGuard =
        .ok
          (([], .variable flagData.expression),
            phase.afterGuard) := by
    exact
      ToClight.lower_global_lvalue context phase.afterGuard
        occurrence.initializer.initialized .bool
        flagData.identifier ScalarClight.boolType
        flagData.identifier_eq (by
          simp [ToClight.ofType, ScalarClight.boolType,
            Pure.pure, Except.pure])
  cases result_eq :
      ToClight.integerExprResult context 1 .none
        InitializationClight.signedInt with
  | error error =>
      have rightLowering :
          (ToClight.lowerExpr context
            (InitializationClight.integer 1)).run phase.afterGuard =
            .error error := by
        simp only [InitializationClight.integer, ToClight.lowerExpr,
          ToClight.integerExpr]
        rw [result_eq]
        simp only [StateT.run_bind, StateT.run_lift,
          StateT.run_pure]
        rfl
      have lowering := phase.setInitializedLowering
      change
        (ToClight.lowerStatement context
          (.assign
            (.global occurrence.initializer.initialized .bool)
            (InitializationClight.integer 1))).run phase.afterGuard =
          .ok
            (phase.setInitializedStatement,
              phase.afterSetInitialized) at lowering
      rw [ToClight.lowerStatement, StateT.run_bind,
        leftLowering] at lowering
      change
        (do
          let right' ← ToClight.lowerExpr context
            (InitializationClight.integer 1)
          pure <| Clight.Statement.makeSeq
            ([] ++ right'.setup ++
              [ToClight.assignLValue
                (.variable flagData.expression)
                right'.value])).run phase.afterGuard =
          .ok
            (phase.setInitializedStatement,
              phase.afterSetInitialized) at lowering
      rw [StateT.run_bind, rightLowering] at lowering
      cases lowering
  | ok expression =>
      have rightLowering :
          (ToClight.lowerExpr context
            (InitializationClight.integer 1)).run phase.afterGuard =
            .ok
              ({ setup := [], value := expression },
                phase.afterGuard) := by
        simp only [InitializationClight.integer, ToClight.lowerExpr,
          ToClight.integerExpr]
        rw [result_eq]
        simp only [StateT.run_bind, StateT.run_lift,
          StateT.run_pure]
        rfl
      have right :=
        lowerIntegerOneExpression_ofLowering (by
          simpa [InitializationClight.integer,
            InitializationClight.signedInt] using rightLowering)
      have expression_eq :
          expression = ScalarClight.one := by
        have value_eq :=
          congrArg ToClight.LoweredExpr.value right.1
        simpa using value_eq
      subst expression
      have expectedLowering :
          (ToClight.lowerStatement context
            (InitializationClight.Statement.setTrue
              (InitializationClight.global
                occurrence.initializer.initialized .bool)).toSurface).run
              phase.afterGuard =
            .ok
              (.sequence .skip
                (.assign flagData.expression
                  ScalarClight.one),
                phase.afterGuard) := by
        simpa [InitializationClight.Statement.toSurface,
          InitializationClight.global, InitializationClight.integer,
          ToClight.assignLValue] using
          ToClight.lower_assignment_no_setup context
            phase.afterGuard phase.afterGuard phase.afterGuard
            (.global occurrence.initializer.initialized .bool)
            (InitializationClight.integer 1)
            (.variable flagData.expression)
            ScalarClight.one
            leftLowering rightLowering
      have actualLowering := phase.setInitializedLowering
      rw [expectedLowering] at actualLowering
      have pair_eq := Except.ok.inj actualLowering
      have statement_eq := congrArg Prod.fst pair_eq
      have finalState_eq := congrArg Prod.snd pair_eq
      exact ⟨{
        statement_eq := statement_eq.symm
        finalState_eq := finalState_eq.symm
      }⟩

/-- The lowering data of the selected initializer has `SetInitializedLoweringData` for every phase-body shape and
selected flag occurrence. -/
theorem LoweringData.setInitialized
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
    (shape : PhaseBodyShape occurrence)
    (flag : SelectedFlagOccurrence occurrence) :
    SetInitializedLoweringData data shape flag :=
  Classical.choice
    (SetInitializedLoweringData.nonempty data shape flag)

/--
The initializer's two allocated source names are distinct because the checked
identifier table maps the distinct spellings `builtin` and `res`
injectively.
-/
theorem BodyLoweringData.allocationNamesNodup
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
    (body : BodyLoweringData data)
    (sourceIdentifiersInjective :
      context.SourceIdentifiersInjective) :
    ((occurrence.loweredFunction.function.parameters ++
        occurrence.loweredFunction.function.variables).map
      Prod.fst).Nodup := by
  have builtin_ne_result :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      sourceIdentifiersInjective (by decide)
      data.builtinIdentifier_eq body.resultIdentifier_eq
  rw [data.parameters_eq, body.functionVariables_eq]
  simp [List.nodup_cons, builtin_ne_result]

/--
The exact CompCert allocation traversal for the selected initializer's
`builtin` parameter and `res` automatic.
-/
structure InitializationAllocationResources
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
    (allocator : ClightSemantics.LocalAllocator model)
    (initialMemory : model.Memory) where
  locals : ClightSemantics.LocalEnvironment model
  allocatedMemory : model.Memory
  sourceIdentifiersInjective :
    context.SourceIdentifiersInjective
  allocation :
    ClightSemantics.AllocateVariables model allocator
      (ClightSemantics.emptyLocalEnvironment model) initialMemory
      (occurrence.loweredFunction.function.parameters ++
        occurrence.loweredFunction.function.variables)
      locals allocatedMemory

/-- The parameter and variable names of the selected initializer's lowered function have no duplicates. -/
theorem InitializationAllocationResources.namesNodup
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
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      InitializationAllocationResources data model allocator
        initialMemory) :
    ((occurrence.loweredFunction.function.parameters ++
        occurrence.loweredFunction.function.variables).map
      Prod.fst).Nodup :=
  data.body.allocationNamesNodup
    resources.sourceIdentifiersInjective

/--
Any checked source identifier distinct from the initializer's `builtin` and
`res` locals is absent from its allocated local environment.
-/
theorem InitializationAllocationResources.localAbsentOfSourceName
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
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      InitializationAllocationResources data model allocator
        initialMemory)
    {name : String}
    {identifier : Clight.Ident}
    (identifier_eq :
      context.identifier name = some identifier)
    (name_ne_builtin : name ≠ "builtin")
    (name_ne_result : name ≠ "res") :
    resources.locals identifier = none := by
  have identifier_ne_builtin :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      resources.sourceIdentifiersInjective name_ne_builtin
      identifier_eq data.builtinIdentifier_eq
  have identifier_ne_result :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      resources.sourceIdentifiersInjective name_ne_result
      identifier_eq data.body.resultIdentifier_eq
  apply resources.allocation.preservesLookup (result := none) rfl
  rw [data.parameters_eq, data.body.functionVariables_eq]
  simp [identifier_ne_builtin, identifier_ne_result]

/--
The selected initialization flag cannot be shadowed by either local allocated
for the generated initializer.
-/
theorem SelectedFlagOccurrence.localAbsentFromInitializerLocals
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
    (flag : SelectedFlagOccurrence occurrence)
    {data : LoweringData occurrence}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      InitializationAllocationResources data model allocator
        initialMemory) :
    resources.locals flag.loweringData.identifier = none := by
  apply resources.localAbsentOfSourceName
    flag.loweringData.identifier_eq
  · rw [occurrence.phaseBody.initialized_eq]
    intro equality
    have characters := congrArg String.toList equality
    simp at characters
  · rw [occurrence.phaseBody.initialized_eq]
    intro equality
    have characters := congrArg String.toList equality
    simp at characters

/--
Resolve the exact selected initialization flag in the final adapted program,
including both its symbol block and exact CompCert variable metadata.
-/
noncomputable def SelectedFlagOccurrence.resolveInAdapter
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
    (flag : SelectedFlagOccurrence occurrence)
    (adapter : EntryAdapter.Certificate executable)
    {data : LoweringData occurrence}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      InitializationAllocationResources data model allocator
        initialMemory)
    (laws :
      LeanObjectTagClight.ProgramGlobalVariableEnvironmentLaws
        model adapter.program) :
    LeanObjectTagClight.GlobalVariableResolution model
      resources.locals flag.loweringData.identifier
      flag.loweringData.globalDefinition := by
  have adaptedMember :
      flag.loweredDefinition ∈ adapter.program.definitions :=
    adapter.originalDefinition_mem flag.definitionMember
  have member :
      (flag.loweringData.identifier,
        .variable flag.loweringData.globalDefinition) ∈
          adapter.program.definitions := by
    rw [←
      flag.loweringData.loweredDefinition_eq_globalDefinition]
    exact adaptedMember
  exact
    laws.resolveVariableMember adapter.definitionNamesNodup
      member resources.locals
      (flag.localAbsentFromInitializerLocals resources)

/--
Concrete CompCert memory laws allocate both initializer locals from any
incoming memory.
-/
theorem InitializationAllocationResources.nonempty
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
    (allocator : ClightSemantics.LocalAllocator model)
    (initialMemory : model.Memory)
    (sourceIdentifiersInjective :
      context.SourceIdentifiersInjective)
    (memoryLaws :
      ClightSemantics.FunctionEntry1MemoryLaws model allocator) :
    Nonempty
      (InitializationAllocationResources data model allocator
        initialMemory) := by
  obtain ⟨locals, allocatedMemory, allocation⟩ :=
    ClightSemantics.AllocateVariables.nonempty
      memoryLaws.allocatorTotal
      (ClightSemantics.emptyLocalEnvironment model)
      initialMemory
      (occurrence.loweredFunction.function.parameters ++
        occurrence.loweredFunction.function.variables)
  exact ⟨{
    locals
    allocatedMemory
    sourceIdentifiersInjective
    allocation
  }⟩

/-- The allocation resources of the selected initializer, chosen from their existence under injective source identifiers
and the `function_entry1` memory laws. -/
noncomputable def InitializationAllocationResources.ofMemoryLaws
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
    (allocator : ClightSemantics.LocalAllocator model)
    (initialMemory : model.Memory)
    (sourceIdentifiersInjective :
      context.SourceIdentifiersInjective)
    (memoryLaws :
      ClightSemantics.FunctionEntry1MemoryLaws model allocator) :
    InitializationAllocationResources data model allocator initialMemory :=
  Classical.choice <|
    InitializationAllocationResources.nonempty data model allocator
      initialMemory sourceIdentifiersInjective memoryLaws

/-- The allocated locals bind the initializer's `builtin` identifier to some block of type `uint8_t`. -/
theorem InitializationAllocationResources.builtinBlock_nonempty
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
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      InitializationAllocationResources data model allocator
        initialMemory) :
    ∃ block,
      resources.locals data.builtinIdentifier =
        some (block, ScalarClight.uint8Type) :=
  resources.allocation.lookupOfMember resources.namesNodup <| by
    simp [data.parameters_eq]

/-- The block of the initializer's `builtin` parameter in the allocated locals. -/
noncomputable def InitializationAllocationResources.builtinBlock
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
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      InitializationAllocationResources data model allocator
        initialMemory) :
    model.Block :=
  Classical.choose resources.builtinBlock_nonempty

/-- The allocated locals bind the initializer's `builtin` identifier to `builtinBlock` with type `uint8_t`. -/
theorem InitializationAllocationResources.builtinLookup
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
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      InitializationAllocationResources data model allocator
        initialMemory) :
    resources.locals data.builtinIdentifier =
      some
        (resources.builtinBlock,
          ScalarClight.uint8Type) :=
  Classical.choose_spec resources.builtinBlock_nonempty

/-- The allocated locals bind the initializer's result identifier to some block of the object-pointer type. -/
theorem InitializationAllocationResources.resultBlock_nonempty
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
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      InitializationAllocationResources data model allocator
        initialMemory) :
    ∃ block,
      resources.locals data.body.resultIdentifier =
        some
          (block, GeneratedMain.objectPointerType context) :=
  resources.allocation.lookupOfMember resources.namesNodup <| by
    rw [data.parameters_eq, data.body.functionVariables_eq]
    simp

/-- The block of the initializer's `res` automatic in the allocated locals. -/
noncomputable def InitializationAllocationResources.resultBlock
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
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      InitializationAllocationResources data model allocator
        initialMemory) :
    model.Block :=
  Classical.choose resources.resultBlock_nonempty

/-- The allocated locals bind the initializer's result identifier to `resultBlock` with the object-pointer type. -/
theorem InitializationAllocationResources.resultLookup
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
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      InitializationAllocationResources data model allocator
        initialMemory) :
    resources.locals data.body.resultIdentifier =
      some
        (resources.resultBlock,
          GeneratedMain.objectPointerType context) :=
  Classical.choose_spec resources.resultBlock_nonempty

/--
The exact single parameter store performed by CompCert `function_entry1`
after allocating the initializer's parameter and automatic.
-/
structure InitializationFunctionEntryResources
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
    (allocator : ClightSemantics.LocalAllocator model)
    (initialMemory : model.Memory) where
  allocationResources :
    InitializationAllocationResources data model allocator initialMemory
  entryMemory : model.Memory
  builtinAssignment :
    model.assign ScalarClight.uint8Type
      allocationResources.allocatedMemory
      allocationResources.builtinBlock model.zeroOffset
      model.fullBitfield (model.intValue 1) entryMemory

/-- Function-entry resources of the selected initializer exist under injective source identifiers and the
`function_entry1` memory laws. -/
theorem InitializationFunctionEntryResources.nonempty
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
    (allocator : ClightSemantics.LocalAllocator model)
    (initialMemory : model.Memory)
    (sourceIdentifiersInjective :
      context.SourceIdentifiersInjective)
    (memoryLaws :
      ClightSemantics.FunctionEntry1MemoryLaws model allocator) :
    Nonempty
      (InitializationFunctionEntryResources data model allocator
        initialMemory) := by
  let allocation :=
    InitializationAllocationResources.ofMemoryLaws
      data model allocator initialMemory sourceIdentifiersInjective
      memoryLaws
  have storesAvailable :
      ClightSemantics.ByValueLocalStoreAvailable model
        allocation.locals allocation.allocatedMemory :=
    memoryLaws.allocatedStoresAvailable allocation.allocation
  obtain ⟨entryMemory, builtinAssignment⟩ :=
    storesAvailable.scalar
      (type := ScalarClight.uint8Type)
      (value := model.intValue 1)
      (by
        exact .int .i8 .unsigned Clight.noAttr)
      allocation.builtinLookup
  exact ⟨{
    allocationResources := allocation
    entryMemory
    builtinAssignment
  }⟩

/-- The function-entry resources of the selected initializer, chosen from
`InitializationFunctionEntryResources.nonempty`. -/
noncomputable def InitializationFunctionEntryResources.ofMemoryLaws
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
    (allocator : ClightSemantics.LocalAllocator model)
    (initialMemory : model.Memory)
    (sourceIdentifiersInjective :
      context.SourceIdentifiersInjective)
    (memoryLaws :
      ClightSemantics.FunctionEntry1MemoryLaws model allocator) :
    InitializationFunctionEntryResources data model allocator
      initialMemory :=
  Classical.choice <|
    InitializationFunctionEntryResources.nonempty
      data model allocator initialMemory sourceIdentifiersInjective
      memoryLaws

/-- CompCert `function_entry1` of the initializer's lowered function on the argument `1` goes from `initialMemory` to
the resources' entry memory, with the allocated locals and undefined temporaries. -/
theorem InitializationFunctionEntryResources.entry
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
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      InitializationFunctionEntryResources data model allocator
        initialMemory) :
    ClightSemantics.FunctionEntry1 model allocator
      occurrence.loweredFunction.function
      [model.intValue 1] initialMemory
      resources.allocationResources.locals
      (ClightSemantics.createUndefinedTemps model
        occurrence.loweredFunction.function.temporaries)
      resources.entryMemory := by
  refine .intro resources.allocationResources.allocatedMemory
    resources.allocationResources.namesNodup
    resources.allocationResources.allocation ?_ rfl
  rw [data.parameters_eq]
  exact .cons
    resources.allocationResources.allocatedMemory
    data.builtinIdentifier
    ScalarClight.uint8Type
    [] (model.intValue 1) []
    resources.allocationResources.builtinBlock
    resources.entryMemory resources.entryMemory
    resources.allocationResources.builtinLookup
    resources.builtinAssignment
    (.nil resources.entryMemory)

/--
The selected initialization-flag expression denotes the exact global block
resolved from the final adapted program.
-/
theorem SelectedFlagOccurrence.resolvedLValue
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
    (flag : SelectedFlagOccurrence occurrence)
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    (resolution :
      LeanObjectTagClight.GlobalVariableResolution model locals
        flag.loweringData.identifier
        flag.loweringData.globalDefinition)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    ClightSemantics.EvalLValue model locals temps memory
      flag.loweringData.expression resolution.block
      model.zeroOffset model.fullBitfield := by
  simpa [SelectedFlagLoweringData.expression,
    SelectedFlagLoweringData.globalDefinition,
    ScalarClight.boolType] using
      resolution.lvalue temps memory

/--
Concrete memory resources for reading the selected initialization flag on the
first-entry path.
-/
structure InitializationFlagFalseReadResources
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
    (flag : SelectedFlagOccurrence occurrence)
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (memory : model.Memory)
    (resolution :
      LeanObjectTagClight.GlobalVariableResolution model locals
        flag.loweringData.identifier
        flag.loweringData.globalDefinition) where
  value : model.Value
  dereference :
    model.dereference ScalarClight.boolType memory resolution.block
      model.zeroOffset model.fullBitfield value
  falseDecision :
    model.boolValue value ScalarClight.boolType memory = some false

/-- The selected flag's lowered expression evaluates to the value read from its resolved global block. -/
theorem InitializationFlagFalseReadResources.evaluation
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
    {flag : SelectedFlagOccurrence occurrence}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {memory : model.Memory}
    {resolution :
      LeanObjectTagClight.GlobalVariableResolution model locals
        flag.loweringData.identifier
        flag.loweringData.globalDefinition}
    (resources :
      InitializationFlagFalseReadResources flag model locals memory
        resolution)
    (temps : ClightSemantics.TempEnvironment model) :
    ClightSemantics.EvalExpr model locals temps memory
      flag.loweringData.expression resources.value := by
  exact .lvalue
    (flag.resolvedLValue resolution temps memory)
    (by
      simpa [SelectedFlagLoweringData.expression,
        ScalarClight.boolType, Clight.Expr.typeOf] using
          resources.dereference)

/--
On a false flag read, the exact generated guard takes its `skip` branch and
leaves locals, temporaries, and memory unchanged.
-/
theorem InitializationGuardLoweringData.executeFalse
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
    {flag : SelectedFlagOccurrence occurrence}
    (guard : InitializationGuardLoweringData data shape flag)
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (resolution :
      LeanObjectTagClight.GlobalVariableResolution model locals
        flag.loweringData.identifier
        flag.loweringData.globalDefinition)
    (resources :
      InitializationFlagFalseReadResources flag model locals memory
        resolution) :
    ClightSemantics.Steps model functionEntry
      (.executing occurrence.loweredFunction.function
        (data.phaseBody shape).guardStatement continuation
        locals temps memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace]
      (.executing occurrence.loweredFunction.function .skip continuation
        locals temps memory) := by
  have falseDecision :
      model.boolValue resources.value
          flag.loweringData.expression.typeOf memory =
        some false := by
    simpa [SelectedFlagLoweringData.expression,
      ScalarClight.boolType, Clight.Expr.typeOf] using
        resources.falseDecision
  clight_steps [guard.statement_eq, resources.evaluation temps,
    falseDecision]

/--
Concrete memory resources for converting generated signed integer `1` to the
flag's `_Bool` type and storing it in the resolved global block.
-/
structure InitializationFlagWriteResources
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
    (flag : SelectedFlagOccurrence occurrence)
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (memory : model.Memory)
    (resolution :
      LeanObjectTagClight.GlobalVariableResolution model locals
        flag.loweringData.identifier
        flag.loweringData.globalDefinition) where
  converted : model.Value
  finalMemory : model.Memory
  cast :
    model.cast (model.intValue (UInt32.ofNat 1))
        EntryAdapter.signedIntType ScalarClight.boolType memory =
      some converted
  assign :
    model.assign ScalarClight.boolType memory resolution.block
      model.zeroOffset model.fullBitfield converted finalMemory

/--
Execute the exact generated `initialized = 1` Clight statement.
-/
theorem SetInitializedLoweringData.execute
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
    {flag : SelectedFlagOccurrence occurrence}
    (setInitialized : SetInitializedLoweringData data shape flag)
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (resolution :
      LeanObjectTagClight.GlobalVariableResolution model locals
        flag.loweringData.identifier
        flag.loweringData.globalDefinition)
    (resources :
      InitializationFlagWriteResources flag model locals memory resolution) :
    ClightSemantics.Steps model functionEntry
      (.executing occurrence.loweredFunction.function
        (data.phaseBody shape).setInitializedStatement continuation
        locals temps memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace]
      (.executing occurrence.loweredFunction.function .skip continuation
        locals temps resources.finalMemory) := by
  have cast :
      model.cast (model.intValue (UInt32.ofNat 1))
          ScalarClight.one.typeOf
          flag.loweringData.expression.typeOf memory =
        some resources.converted := by
    simpa [ScalarClight.one,
      SelectedFlagLoweringData.expression,
      ScalarClight.boolType, Clight.Expr.typeOf] using resources.cast
  have assign :
      model.assign flag.loweringData.expression.typeOf memory
        resolution.block model.zeroOffset model.fullBitfield
        resources.converted resources.finalMemory := by
    simpa [SelectedFlagLoweringData.expression,
      ScalarClight.boolType, Clight.Expr.typeOf] using resources.assign
  clight_steps [setInitialized.statement_eq,
    flag.resolvedLValue resolution temps memory, cast, assign]

/--
The selected initializer's actual Clight body is the exact source sequence of
the declaration `skip`, guard, flag write, runtime-initializer call, and
recursively lowered remainder.
-/
theorem LoweringData.functionBody_eq_phaseBody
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
    (shape : PhaseBodyShape occurrence) :
    occurrence.loweredFunction.function.body =
      Clight.Statement.sourceSeq
        (.skip ::
          (data.phaseBody shape).guardStatement ::
          (data.phaseBody shape).setInitializedStatement ::
          (data.phaseBody shape).runtimeInitializationStatement ::
          (data.phaseBody shape).remainingStatements) := by
  rw [data.functionBody_eq, data.body.bodyStatements_eq,
    (data.phaseBody shape).actionStatements_eq,
    data.body.declarationStatement_eq]

/--
`sourceSeq` discards the initializer's declaration-only leading `skip`.
-/
theorem LoweringData.functionBody_eq_actionSourceSeq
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
    (shape : PhaseBodyShape occurrence) :
    occurrence.loweredFunction.function.body =
      Clight.Statement.sourceSeq
        ((data.phaseBody shape).guardStatement ::
          (data.phaseBody shape).setInitializedStatement ::
          (data.phaseBody shape).runtimeInitializationStatement ::
          (data.phaseBody shape).remainingStatements) := by
  rw [data.functionBody_eq_phaseBody shape]
  rfl

/-- Under guard lowering data, the guard statement of the phase body is not `skip`. -/
theorem InitializationGuardLoweringData.statement_ne_skip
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
    {flag : SelectedFlagOccurrence occurrence}
    (guard : InitializationGuardLoweringData data shape flag) :
    (data.phaseBody shape).guardStatement ≠ .skip := by
  rw [guard.statement_eq]
  intro equality
  cases equality

/-- Under set-initialized lowering data, the set-initialized statement of the phase body is not `skip`. -/
theorem SetInitializedLoweringData.statement_ne_skip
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
    {flag : SelectedFlagOccurrence occurrence}
    (setInitialized : SetInitializedLoweringData data shape flag) :
    (data.phaseBody shape).setInitializedStatement ≠ .skip := by
  rw [setInitialized.statement_eq]
  intro equality
  cases equality

/-- Traces for one generated flag statement and entry into its source suffix. -/
def flagStatementSourceSeqTraces
    (model : ClightSemantics.Model)
    (tail : List Clight.Statement) :
    List model.Trace :=
  ClightSemantics.sourceSeqHeadTraces model tail
    ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
      ClightSemantics.sourceSeqHeadTraces model tail [])

/--
Traces for the generated guard and flag write as heads of the initializer's
actual right-associated source sequence.
-/
def guardAndSetSourceSeqTraces
    (model : ClightSemantics.Model)
    (setInitializedStatement : Clight.Statement)
    (remainingStatements : List Clight.Statement) :
    List model.Trace :=
  ClightSemantics.sourceSeqHeadTraces model
    (setInitializedStatement :: remainingStatements)
    (([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        ClightSemantics.sourceSeqHeadTraces model
          (setInitializedStatement :: remainingStatements) []) ++
      flagStatementSourceSeqTraces model remainingStatements)

/--
Execute the first-entry guard and flag write from the selected initializer's
real function body, landing at the runtime-initializer call that starts its
exact recursively lowered remainder.
-/
theorem executeFunctionBodyFlagPrefix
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
    (shape : PhaseBodyShape occurrence)
    (flag : SelectedFlagOccurrence occurrence)
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (resolution :
      LeanObjectTagClight.GlobalVariableResolution model locals
        flag.loweringData.identifier
        flag.loweringData.globalDefinition)
    (read :
      InitializationFlagFalseReadResources flag model locals memory
        resolution)
    (write :
      InitializationFlagWriteResources flag model locals memory resolution) :
    ClightSemantics.Steps model functionEntry
      (.executing occurrence.loweredFunction.function
        occurrence.loweredFunction.function.body continuation
        locals temps memory)
      (guardAndSetSourceSeqTraces model
        (data.phaseBody shape).setInitializedStatement
        ((data.phaseBody shape).runtimeInitializationStatement ::
          (data.phaseBody shape).remainingStatements))
      (.executing occurrence.loweredFunction.function
        (Clight.Statement.sourceSeq
          ((data.phaseBody shape).runtimeInitializationStatement ::
            (data.phaseBody shape).remainingStatements))
        continuation locals temps write.finalMemory) := by
  let phase := data.phaseBody shape
  let rest :=
    phase.runtimeInitializationStatement :: phase.remainingStatements
  let guard := data.initializationGuard shape flag
  let setInitialized := data.setInitialized shape flag
  have setSteps :=
    setInitialized.execute (functionEntry := functionEntry)
      (ClightSemantics.Continuation.afterSourceSeq
        rest continuation)
      locals temps memory resolution write
  have setAdvance :=
    ClightSemantics.Steps.skip_afterSourceSeq
      (functionEntry := functionEntry)
      occurrence.loweredFunction.function
      rest continuation
      locals temps write.finalMemory
  have setAndAdvance := setSteps.trans setAdvance
  have setSourceExecution :=
    ClightSemantics.Steps.sourceSeq_head
      occurrence.loweredFunction.function
      phase.setInitializedStatement rest
      continuation locals temps memory
      ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        ClightSemantics.sourceSeqHeadTraces model
          rest [])
      (.executing occurrence.loweredFunction.function
        (Clight.Statement.sourceSeq rest)
        continuation locals temps write.finalMemory)
      setInitialized.statement_ne_skip setAndAdvance
  have guardSteps :=
    guard.executeFalse (functionEntry := functionEntry)
      (ClightSemantics.Continuation.afterSourceSeq
        (phase.setInitializedStatement :: rest)
        continuation)
      locals temps memory resolution read
  have guardAdvance :=
    ClightSemantics.Steps.skip_afterSourceSeq
      (functionEntry := functionEntry)
      occurrence.loweredFunction.function
      (phase.setInitializedStatement :: rest)
      continuation locals temps memory
  have guardAndAdvance := guardSteps.trans guardAdvance
  have guardSetAndAdvance :=
    guardAndAdvance.trans setSourceExecution
  have actionExecution :=
    ClightSemantics.Steps.sourceSeq_head
      occurrence.loweredFunction.function phase.guardStatement
      (phase.setInitializedStatement :: rest)
      continuation locals temps memory
      (([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
          ClightSemantics.sourceSeqHeadTraces model
            (phase.setInitializedStatement :: rest)
            []) ++
        flagStatementSourceSeqTraces model rest)
      (.executing occurrence.loweredFunction.function
        (Clight.Statement.sourceSeq rest)
        continuation locals temps write.finalMemory)
      guard.statement_ne_skip guardSetAndAdvance
  rw [data.functionBody_eq_actionSourceSeq shape]
  simpa [phase, rest, flagStatementSourceSeqTraces,
    guardAndSetSourceSeqTraces, List.append_assoc] using
      actionExecution

/--
Semantic resources for the runtime-initializer external call that Lean 4.35
moved from generated `main` into the module initializer: the no-argument call
to `lean_initialize_runtime_module`, or to `lean_initialize` for modules that
use the `Lean` package, emitted right after the initialization flag is set.
The call is modeled exactly as generated `main` modeled it before Lean 4.35:
a resolved no-argument void call whose callee execution is a runtime-boundary
premise, threaded from the memory after the flag write to `finalMemory`.
-/
structure RuntimeInitializationExecutionResources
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
    (shape : PhaseBodyShape occurrence)
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) : Type where
  finalMemory : model.Memory
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      initialMemory (data.runtimeInitialization shape).functionIdentifier
      [] .void ToClight.unprototypedCallingConvention
  calleeTraces : List model.Trace
  executeCallee :
    ∀ (functionEntry : ClightSemantics.FunctionEntry model)
      (caller : Clight.Function)
      (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling target.calledFunction []
          (.call none caller locals temps continuation)
          initialMemory)
        calleeTraces
        (.executing caller .skip continuation locals temps finalMemory)

/--
The runtime-initializer resources supply, at every continuation, the exact
void-call package that generated `main` used for the same call before Lean
4.35.
-/
noncomputable def RuntimeInitializationExecutionResources.voidCall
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
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RuntimeInitializationExecutionResources data shape model locals temps
        initialMemory)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model) :
    GeneratedMainSimulation.ResolvedVoidCallResources model functionEntry
      caller continuation locals temps initialMemory resources.finalMemory
      (GeneratedMain.unprototypedVoidFunction
        (data.runtimeInitialization shape).functionIdentifier)
      [] [] .void ToClight.unprototypedCallingConvention :=
  GeneratedMainSimulation.ResolvedVoidCallResources.ofGlobalTarget
    resources.target [] resources.calleeTraces .nil
    (resources.executeCallee functionEntry caller continuation)

/--
Traces for the runtime-initializer call as the head of the initializer's
actual right-associated source sequence.
-/
def runtimeInitializationSourceSeqTraces
    (model : ClightSemantics.Model)
    (calleeTraces : List model.Trace)
    (remainingStatements : List Clight.Statement) :
    List model.Trace :=
  ClightSemantics.sourceSeqHeadTraces model remainingStatements
    (([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        calleeTraces) ++
      ClightSemantics.sourceSeqHeadTraces model remainingStatements [])

/--
Execute the runtime-initializer call that Lean 4.35 moved into the selected
initializer, from the source sequence it heads to the exact recursively
lowered remainder of imported calls, local actions, and final return.
-/
theorem RuntimeInitializationExecutionResources.steps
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
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      RuntimeInitializationExecutionResources data shape model locals temps
        initialMemory)
    {functionEntry : ClightSemantics.FunctionEntry model}
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.executing occurrence.loweredFunction.function
        (Clight.Statement.sourceSeq
          ((data.phaseBody shape).runtimeInitializationStatement ::
            (data.phaseBody shape).remainingStatements))
        continuation locals temps initialMemory)
      (runtimeInitializationSourceSeqTraces model resources.calleeTraces
        (data.phaseBody shape).remainingStatements)
      (.executing occurrence.loweredFunction.function
        (Clight.Statement.sourceSeq
          (data.phaseBody shape).remainingStatements)
        continuation locals temps resources.finalMemory) := by
  have callSteps :=
    (resources.voidCall functionEntry occurrence.loweredFunction.function
      (ClightSemantics.Continuation.afterSourceSeq
        (data.phaseBody shape).remainingStatements continuation)).steps
  have advance :=
    ClightSemantics.Steps.skip_afterSourceSeq
      (functionEntry := functionEntry)
      occurrence.loweredFunction.function
      (data.phaseBody shape).remainingStatements continuation
      locals temps resources.finalMemory
  have headSteps :
      ClightSemantics.Steps model functionEntry
        (.executing occurrence.loweredFunction.function
          (data.phaseBody shape).runtimeInitializationStatement
          (ClightSemantics.Continuation.afterSourceSeq
            (data.phaseBody shape).remainingStatements continuation)
          locals temps initialMemory)
        (([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
            resources.calleeTraces) ++
          ClightSemantics.sourceSeqHeadTraces model
            (data.phaseBody shape).remainingStatements [])
        (.executing occurrence.loweredFunction.function
          (Clight.Statement.sourceSeq
            (data.phaseBody shape).remainingStatements)
          continuation locals temps resources.finalMemory) := by
    rw [(data.runtimeInitialization shape).statement_eq]
    exact callSteps.trans advance
  exact
    ClightSemantics.Steps.sourceSeq_head
      occurrence.loweredFunction.function
      (data.phaseBody shape).runtimeInitializationStatement
      (data.phaseBody shape).remainingStatements
      continuation locals temps initialMemory
      (([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
          resources.calleeTraces) ++
        ClightSemantics.sourceSeqHeadTraces model
          (data.phaseBody shape).remainingStatements [])
      (.executing occurrence.loweredFunction.function
        (Clight.Statement.sourceSeq
          (data.phaseBody shape).remainingStatements)
        continuation locals temps resources.finalMemory)
      (data.runtimeInitialization shape).statement_ne_skip headSteps

/--
The selected occurrence and generated-main lowering data name the same
phase-specific initializer atom.
-/
theorem SelectedOccurrence.identifier_eq_moduleIdentifier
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
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    (occurrence : SelectedOccurrence executable) :
    occurrence.identifier = data.moduleFunctionIdentifier := by
  have selectedLookup :
      context.identifier occurrence.initializer.functionName =
        some data.moduleFunctionIdentifier := by
    rw [occurrence.functionName_eq]
    exact data.moduleFunctionIdentifier_eq
  rw [occurrence.identifier_eq] at selectedLookup
  exact Option.some.inj selectedLookup

/--
Resolve the exact selected internal initializer in the final adapted program
without hiding its lowered function behind existential choice.
-/
noncomputable def SelectedOccurrence.targetInAdapter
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
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (occurrence : SelectedOccurrence executable)
    (resources :
      GeneratedMainSimulation.GeneratedMainAllocationResources
        data model allocator initialMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model
      resources.locals temps memory data.moduleFunctionIdentifier
      [ScalarClight.uint8Type]
      (GeneratedMain.objectPointerType context)
      Clight.defaultCallingConvention := by
  have adaptedMember :
      (occurrence.identifier,
        .function (.internal occurrence.loweredFunction.function)) ∈
          adapter.program.definitions :=
    adapter.originalDefinition_mem occurrence.definitionMember
  let rawResolution :
      LeanObjectTagClight.ProgramFundefResolution model memory
        occurrence.identifier
        (.internal occurrence.loweredFunction.function) :=
    (globalLaws.atMemory memory).resolveFunctionMemberWithoutLocals
      adapter.definitionNamesNodup adaptedMember
  have identifier_eq :
      occurrence.identifier = data.moduleFunctionIdentifier :=
    occurrence.identifier_eq_moduleIdentifier
  let programResolution :
      LeanObjectTagClight.ProgramFundefResolution model memory
        data.moduleFunctionIdentifier
        (.internal occurrence.loweredFunction.function) :=
    identifier_eq ▸ rawResolution
  have nameSeparation :=
    GeneratedMainSimulation.executableInitializationFunction_ne_generatedMainLocals
      executable
  exact
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      programResolution
      (resources.localAbsentOfSourceName
        data.moduleFunctionIdentifier_eq nameSeparation.1
        nameSeparation.2.1 nameSeparation.2.2.1
        nameSeparation.2.2.2)
      occurrence.functionType
      (classification.classifyFunctionType _ _ _)

/--
Both runtime initializers that Lean 4.35 can select are distinct from the two
locals allocated by a generated module initializer.
-/
theorem runtimeInitializationFunction_ne_initializerLocals
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment) :
    Initialization.runtimeInitializationFunction moduleName environment ≠
        "builtin" ∧
      Initialization.runtimeInitializationFunction moduleName environment ≠
        "res" := by
  unfold Initialization.runtimeInitializationFunction
  split <;> simp

/--
Resolve the runtime initializer called by the selected module initializer to
the exact external function declared by the same initialization section, of the
unprototyped type `void ()`, in the final adapted program and under the
initializer's own locals.
-/
noncomputable def RuntimeInitializationLoweringData.targetInAdapter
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
    (runtimeInitialization :
      RuntimeInitializationLoweringData data shape)
    (adapter : EntryAdapter.Certificate executable)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {allocationInitialMemory : model.Memory}
    (allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (declarationSeparation :
      Program.ExecutableRuntimeDeclarationSeparation executable)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model
      allocation.locals temps memory runtimeInitialization.functionIdentifier
      [] .void ToClight.unprototypedCallingConvention := by
  let declarationResolution :=
    adapter.originalFunctionDeclarationResolution
      (globalLaws.atMemory memory)
      (executable.initializationAssembledDeclaration_mem
        declarationSeparation)
  have arguments_eq :
      (InitializationClight.runtimeInitializationDeclaration
          executable.runtimeInitialization).parameters.mapM
          (fun parameter => ToClight.ofType context parameter.type) =
        .ok [] := by
    rfl
  have result_eq :
      ToClight.ofType context
          (InitializationClight.runtimeInitializationDeclaration
            executable.runtimeInitialization).result =
        .ok .void := by
    simp [InitializationClight.runtimeInitializationDeclaration,
      ToClight.ofType, Pure.pure, Except.pure]
  have callShape :=
    declarationResolution.callShape
      runtimeInitialization.functionIdentifier_eq arguments_eq result_eq
  let programResolution :
      LeanObjectTagClight.ProgramFundefResolution model memory
        runtimeInitialization.functionIdentifier
        declarationResolution.function :=
    callShape.1 ▸ declarationResolution.resolution
  have nameSeparation :=
    runtimeInitializationFunction_ne_initializerLocals moduleName
      resolved.environment
  exact
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      programResolution
      (allocation.localAbsentOfSourceName
        runtimeInitialization.functionIdentifier_eq
        nameSeparation.1 nameSeparation.2)
      callShape.2
      (classification.classifyFunctionType _ _ _)

/--
Construct the runtime-initializer call resources from the external declaration
retained by the assembled program. Target resolution and call typing are
derived; as for generated `main` before Lean 4.35, the remaining premise is
precisely the callee's execution.
-/
noncomputable def RuntimeInitializationExecutionResources.inAdapter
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
    (adapter : EntryAdapter.Certificate executable)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {allocationInitialMemory : model.Memory}
    (allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (declarationSeparation :
      Program.ExecutableRuntimeDeclarationSeparation executable)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (calleeTraces : List model.Trace)
    (executeCallee :
      ∀ (functionEntry : ClightSemantics.FunctionEntry model)
        (caller : Clight.Function)
        (continuation : ClightSemantics.Continuation model),
        ClightSemantics.Steps model functionEntry
          (.calling
            ((data.runtimeInitialization shape).targetInAdapter adapter
              allocation globalLaws declarationSeparation classification
              temps initialMemory).calledFunction
            []
            (.call none caller allocation.locals temps continuation)
            initialMemory)
          calleeTraces
          (.executing caller .skip continuation allocation.locals temps
            finalMemory)) :
    RuntimeInitializationExecutionResources data shape model
      allocation.locals temps initialMemory where
  finalMemory := finalMemory
  target :=
    (data.runtimeInitialization shape).targetInAdapter adapter allocation
      globalLaws declarationSeparation classification temps initialMemory
  calleeTraces := calleeTraces
  executeCallee := executeCallee

end LeanCodegen.EmitC.InitializationSimulation
