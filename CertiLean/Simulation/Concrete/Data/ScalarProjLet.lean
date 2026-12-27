/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ObjTag
public import CertiLean.Simulation.Concrete.Data.ProjLet
public import CertiLean.Simulation.Concrete.Data.ScalarProjCall
public import CertiLean.Simulation.Concrete.Heap.Run
public import CertiLean.Simulation.Concrete.Heap.Shape

/-!
# Scalar and `size_t` projections in recursive generated-body simulations

`LocatedEntryRelation.scalarProjectionLetSimulation` extends a recursive generated-body
simulation, for every result relation and lexical root, of a continuation `next` to
`let y := sproj[n, k] x; next` at a scalar field type, and
`LocatedEntryRelation.usizeProjectionLetSimulation` to `let y := uproj[i] x; next`, at the
projection identifiers of the generated-main inline header, for every checked program with the
members of `EmittedProgram.Certificate`, the scalar getters of the header (`GetterMembers`) and
the composite environment `Layout.composites`, from a state whose constructor objects have their
scalar areas related (`EmbeddedConstructorScalarHeapRelation`).

The step has three parts:

* `indexCallLowering`: a `let` emitted as the one assignment `y = f(x, e)` of a runtime call at the
  prototype `(lean_object *, unsigned)` lowers at the LP64 context to `{ ; t = g(x, e'); } y = t;`;
* `scalarProjectionArguments`: the arguments of a scalar read evaluate to the object read from `x`
  and to the byte offset as a `uint32_t`;
* `GeneratedFunctionStateRelation.scalarProjectionAssignment` and `usizeProjectionAssignment`
  (`Data/ScalarProjCall.lean`) run the statement.

`LocatedRecursiveWith.scalarProjectionLet` and `usizeProjectionLet` give the same steps for
`LocatedRecursiveWith` at a root frame and an invariant, with the scalar areas as the entry premise
`ScalarHeapReady` among premises that survive the step (`KeepsLetAssign`: `ScalarHeapReady` and
`CountsReady` do).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
A `let` whose real emission is the one assignment `y = f(x, e)` of the runtime function `f` of
result type `surfaceResult` at the prototype `(lean_object *, unsigned)`, on the captured read of
`x`, lowers at the LP64 context to `{ ; t = g(x, e'); } y = t;` when `f` lowers without setup to
`g`, `e` to `e'`, and `surfaceResult` to `clightResult`.
-/
theorem indexCallLowering
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {objectId : FVarId}
    {sourceObject : CertiLean.Runtime.Value}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    (objectRead :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory objectId sourceObject)
    {name : String}
    {surfaceResult : Surface.CType}
    {indexExpression : Surface.Expr}
    {clightFunction clightIndex : Clight.Expr}
    {clightResult : Clight.CType}
    (emission :
      Direct.emitLet directContext declaration =
        .ok
          [.assign
            (.local (Direct.binderName declaration.binderName)
              destination.destinationSurfaceType)
            (Direct.runtimeCallWithPrototype name surfaceResult
              Direct.objectIndexParameterTypes
              [.local objectRead.sourceName objectRead.sourceSurfaceType, indexExpression])])
    (functionLowering :
      (ToClight.lowerExpr LP64ClightContext.context
        (Direct.runtimeFunctionWithPrototype name surfaceResult
          Direct.objectIndexParameterTypes)).run loweringState =
        .ok ({ setup := [], value := clightFunction }, loweringState))
    (indexLowering :
      (ToClight.lowerExpr LP64ClightContext.context indexExpression).run loweringState =
        .ok ({ setup := [], value := clightIndex }, loweringState))
    (resultLowering :
      ToClight.ofType LP64ClightContext.context surfaceResult = .ok clightResult)
    (nonvoid : surfaceResult ≠ .void)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
        clightResult) :
    Nonempty
      (ProjectionLetLowering destination
        (Direct.runtimeFunctionWithPrototype name surfaceResult
          Direct.objectIndexParameterTypes)
        [.local objectRead.sourceName objectRead.sourceSurfaceType, indexExpression]
        surfaceResult clightFunction
        [ToClight.decayArray (ToClight.localExpr objectRead.sourceBinding), clightIndex]
        clightResult fresh) := by
  have leftLowering :=
    SemanticBridge.lower_local_lvalue LP64ClightContext.context
      loweringState destination.generatedLocal.binding
      (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType
      destination.generatedLocal.resolves destination.generatedLocal.kind
  have argumentLowering :=
    OwnershipIncrement.lower_two_expression_list
      LP64ClightContext.context loweringState
      (.local objectRead.sourceName objectRead.sourceSurfaceType) indexExpression
      (ToClight.decayArray (ToClight.localExpr objectRead.sourceBinding)) clightIndex
      objectRead.toTargetRead.lowerExpression indexLowering
  have assignmentLowering :=
    ToClight.lower_assignment_call_no_setup
      LP64ClightContext.context loweringState loweringState loweringState
      loweringState fresh.finalState
      (.local (Direct.binderName declaration.binderName)
        destination.destinationSurfaceType)
      (Direct.runtimeFunctionWithPrototype name surfaceResult
        Direct.objectIndexParameterTypes)
      [.local objectRead.sourceName objectRead.sourceSurfaceType, indexExpression]
      surfaceResult
      (.variable (ToClight.localExpr destination.generatedLocal.binding))
      clightFunction
      [ToClight.decayArray (ToClight.localExpr objectRead.sourceBinding), clightIndex]
      clightResult fresh.identifier nonvoid leftLowering functionLowering
      argumentLowering resultLowering fresh.lower
  exact ⟨{
    prefixEmission := by
      simpa [projectionSurfaceStatement, Direct.runtimeCallWithPrototype] using emission
    statementLowering := by
      simpa [projectionSurfaceStatement, projectionClightStatement,
        ToClight.assignLValue] using assignmentLowering
  }⟩

/--
The LP64 context lowers the surface type of a scalar field type to the checked result type of its
projection.
-/
theorem ofType_clightValueType (fieldType : ScalarFieldType) :
    ToClight.ofType LP64ClightContext.context fieldType.supported.surface =
      .ok (ScalarSetHeaderClight.clightValueType fieldType) := by
  cases fieldType <;>
    simp [ScalarFieldType.supported, SupportedType.surface, ToClight.ofType,
      ToClight.intType, Pure.pure, Except.pure] <;>
    rfl

/--
The LP64 context lowers the emitted `lean_ctor_get_<T>` designator of a scalar field type, without
setup, to the generated-main designator of its getter.
-/
theorem lowerScalarFunction_generatedMain
    (fieldType : ScalarFieldType)
    (state : ToClight.State) :
    (ToClight.lowerExpr LP64ClightContext.context
      (Direct.runtimeFunctionWithPrototype
        fieldType.projection fieldType.supported.surface
        Direct.objectIndexParameterTypes)).run state =
      .ok
        ({ setup := []
           value :=
             Projection.scalarFunctionExpression
               Program.GeneratedMainInlineHeader.identifiers.projection fieldType },
          state) := by
  have typeLowering :
      ToClight.ofType LP64ClightContext.context
          (.function fieldType.supported.surface Direct.objectIndexParameterTypes) =
        .ok
          (Projection.functionType
            Program.GeneratedMainInlineHeader.identifiers.projection
            (ScalarSetHeaderClight.clightValueType fieldType)) := by
    simp [Projection.functionType, ProjectionHeaderClight.getterFunctionType,
      ToClight.ofType, ofType_clightValueType,
      Direct.objectIndexParameterTypes, ToClight.ofTypes,
      ofType_objectPointer_generatedMain,
      Bind.bind, Pure.pure, Except.bind, Except.pure]
    rfl
  simpa [Direct.runtimeFunctionWithPrototype,
    Projection.scalarFunctionExpression, Projection.functionType,
    ProjectionHeaderClight.getterFunctionType,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression LP64ClightContext.context state
      fieldType.projection
      (.function fieldType.supported.surface Direct.objectIndexParameterTypes)
      (Projection.scalarIdentifier
        Program.GeneratedMainInlineHeader.identifiers.projection fieldType)
      (Projection.functionType
        Program.GeneratedMainInlineHeader.identifiers.projection
        (ScalarSetHeaderClight.clightValueType fieldType))
      (by cases fieldType <;> rfl) typeLowering)

/-- The LP64 context lowers `size_t` to the `size_t` type of the projection header. -/
theorem ofType_usize_generatedMain :
    ToClight.ofType LP64ClightContext.context .size = .ok ProjectionHeaderClight.uint64Type := by
  rw [InitializationHeaderClight.ofType_size]
  rfl

/--
The LP64 context lowers the emitted `lean_ctor_get_usize` designator, without setup, to the
generated-main `lean_ctor_get_usize` designator.
-/
theorem lowerUSizeFunction_generatedMain
    (state : ToClight.State) :
    (ToClight.lowerExpr LP64ClightContext.context
      (Direct.runtimeFunctionWithPrototype
        "lean_ctor_get_usize" .size Direct.objectIndexParameterTypes)).run state =
      .ok
        ({ setup := []
           value :=
             Projection.usizeFunctionExpression
               Program.GeneratedMainInlineHeader.identifiers.projection },
          state) := by
  have typeLowering :
      ToClight.ofType LP64ClightContext.context
          (.function .size Direct.objectIndexParameterTypes) =
        .ok
          (Projection.functionType
            Program.GeneratedMainInlineHeader.identifiers.projection
            ProjectionHeaderClight.uint64Type) := by
    simp [Projection.functionType, ProjectionHeaderClight.getterFunctionType,
      ToClight.ofType, ofType_usize_generatedMain,
      Direct.objectIndexParameterTypes, ToClight.ofTypes,
      ofType_objectPointer_generatedMain,
      Bind.bind, Pure.pure, Except.bind, Except.pure]
    rfl
  simpa [Direct.runtimeFunctionWithPrototype,
    Projection.usizeFunctionExpression, Projection.functionType,
    ProjectionHeaderClight.getterFunctionType,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression LP64ClightContext.context state
      "lean_ctor_get_usize"
      (.function .size Direct.objectIndexParameterTypes)
      Program.GeneratedMainInlineHeader.identifiers.projection.usizeGet
      (Projection.functionType
        Program.GeneratedMainInlineHeader.identifiers.projection
        ProjectionHeaderClight.uint64Type)
      rfl typeLowering)

/--
The arguments `(x, sizeof(void *) * n + k)` of a generated `lean_ctor_get_<T>` call evaluate, at
its parameter types, to the target value read from the object-typed local `x` and to
`8 * n + k` as a `uint32_t`, for `8 * n + k < 2 ^ 32`.
-/
theorem scalarProjectionArguments
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {objectId : FVarId}
    {sourceObject : CertiLean.Runtime.Value}
    (objectRead :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory objectId sourceObject)
    (sourceType : objectRead.sourceSurfaceType = .leanObjectPointer)
    {wordIndex offset : Nat}
    (fit : 8 * wordIndex + offset < UInt32.size) :
    ClightSemantics.EvalExprList (clightModel program runtime) targetLocals
      targetTemps memory
      [ToClight.decayArray (ToClight.localExpr objectRead.sourceBinding),
        ScalarSet.clightOffsetExpression LP64ClightContext.context wordIndex offset]
      (Projection.clightParameters
        Program.GeneratedMainInlineHeader.identifiers.projection)
      [objectRead.targetValue, constructorNaturalValue (8 * wordIndex + offset)] := by
  obtain ⟨_, evaluation, cast⟩ :=
    evalScalarSetOffset program runtime targetLocals targetTemps memory fit
  exact
    .cons objectRead.evaluation (objectRead.toTargetRead.objectPointerCast sourceType)
      (.cons evaluation cast .nil)

namespace LocatedEntryRelation

section ScalarProjectionLetSimulation

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {declaration : LetDecl .impure}
    {next : Code .impure}

/--
The `sproj` step for every result relation: a `let y := sproj[n, k] x` whose result type is the
expression of the scalar field type `fieldType` (`typed`), with `k` a multiple of the field's width
(`aligned`) and `8 * n + k < 2 ^ 32` (`fit`), from a located entry of the `let` at lexical root
`root` followed by the Clight statements `clightTail`, at little-endian primitives (`littleEndian`)
and the projection identifiers of the generated-main inline header, whose constructor objects have
their scalar areas related (`scalarHeap`), a source state typed by `directContext` and a source
execution of the `let`, has a recursive generated-body simulation under `resultRelation` and
`executionContinuation` when its continuation `next` has one from the entry after the call
(`nextSimulation`). `nextSimulation` receives the call outcome, the source step of the `let`, the
preservation of every existing block by the call memory, the located entry of `next`, the typed
written source state and the execution of `next`. `certificate` gives the generated-main definitions
of the program, `getters` its scalar getters and `composites_eq` its composite environment;
`functionNames` the function's emitted names, and `compatibility` the LP64 literal target of the
direct context. The step calls `lean_ctor_get_<T>` and assigns its result to the destination local.
-/
theorem scalarProjectionLetSimulation
    {wordIndex offset : Nat}
    {objectId : FVarId}
    {fieldType : ScalarFieldType}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (valueShape : declaration.value = .sproj wordIndex offset objectId)
    (typed : fieldType.supported.expr = declaration.type)
    (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
    (fit : 8 * wordIndex + offset < UInt32.size)
    (littleEndian : primitives.byteOrder = .little)
    (located :
      LocatedEntryRelation program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap targetMemory)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (nextSimulation :
      ∀ {value : Runtime.Value} {childLowering : ToClight.State}
        {childTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration}
        (outcome :
          LetCallOutcome program runtime Program.GeneratedMainInlineHeader.identifiers.projection
            targetLocals allocation sourceState sourceState targetMemory destination value),
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          sourceState value →
        targetMemory.PreservesExistingBlocks outcome.callMemory →
        LocatedEntryRelation program runtime
          Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered.function
          lowered.stringTable functionContinuation childLowering targetLocals childTemps
          outcome.laterAllocation outcome.finalMemory sourceJoins
          (sourceState.write declaration.fvarId value) next clightTail root →
        SourceStateTyped directContext (sourceState.write declaration.fvarId value) →
        Exec (Runtime.model primitives) sourceJoins (sourceState.write declaration.fvarId value)
          next sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
            LP64ClightContext.context childLowering (Clight1FunctionEntry program runtime)
            lowered.function executionContinuation targetLocals childTemps outcome.finalMemory
            sourceJoins (sourceState.write declaration.fvarId value) next sourceResult
            clightTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        LP64ClightContext.context loweringState (Clight1FunctionEntry program runtime)
        lowered.function executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.let declaration next) sourceResult clightTail) := by
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false := by
    cases next <;> simp [Direct.isTailCall, valueShape]
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have projectionStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.sproj wordIndex offset objectId) evaluatedState value := by
    simpa only [valueShape] using valueStep
  obtain ⟨object, sourceRead, projection⟩ :=
    (EvalLet.scalarProjection_iff _ _ _ _ _ _ _ _).mp projectionStep
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    have letReady := CertiLean.CodeReady.letDecl_value lexicalEntry.ready
    rw [valueShape] at letReady
    exact letReady.1
  let read := lexicalEntry.capturedReads.capture inScope sourceRead
  have objectReady : ObjectRepresentationReadiness.ObjectLocalReady directContext objectId := by
    have letReady :=
      ObjectRepresentationReadiness.CodeReady.letDecl_value
        lexicalEntry.objectRepresentationsReady
    simpa [ObjectRepresentationReadiness.LetReady, valueShape] using letReady
  obtain ⟨_, objectTypeLookup, objectSourceObject⟩ := objectReady
  have sourceSurfaceType :
      read.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType read.argumentEmission
      objectTypeLookup objectSourceObject
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨_, destinationLookup⟩ := located.letTargetLookup destination
  have surfaceType : destination.destinationSurfaceType = fieldType.supported.surface := by
    have emitted : Direct.ofImpureType declaration.type = .ok fieldType.supported.surface := by
      rw [← typed]
      exact SupportedType.ofImpureType_eq_ok _
    exact Except.ok.inj (destination.typeEmission.symm.trans emitted)
  have destinationType :
      destination.generatedLocal.binding.type = ScalarSetHeaderClight.clightValueType fieldType := by
    have translated :
        ToClight.ofType LP64ClightContext.context destination.destinationSurfaceType =
          .ok (ScalarSetHeaderClight.clightValueType fieldType) := by
      rw [surfaceType]
      exact ofType_clightValueType fieldType
    exact Except.ok.inj (destination.generatedLocal.typeTranslation.symm.trans translated)
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate loweringState
      (ScalarSetHeaderClight.clightValueType fieldType)
  obtain ⟨surfacePrefix, _, prefixEmission, _, _⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  have projectionName :
      Direct.scalarProjectionName? declaration.type = some fieldType.projection :=
    typed ▸ ScalarFieldType.projectionName_eq fieldType
  obtain ⟨offsetExpression, offsetEmission⟩ :
      ∃ expression, Direct.offsetExpression directContext wordIndex offset = .ok expression := by
    cases emitted : Direct.offsetExpression directContext wordIndex offset with
    | error error =>
        simp [Direct.emitLet, valueShape, destination.typeEmission, read.argumentEmission,
          projectionName, emitted, Bind.bind, Except.bind] at prefixEmission <;>
          cases prefixEmission
    | ok expression => exact ⟨expression, rfl⟩
  have emission :
      Direct.emitLet directContext declaration =
        .ok
          [.assign
            (.local (Direct.binderName declaration.binderName)
              destination.destinationSurfaceType)
            (Direct.runtimeCallWithPrototype fieldType.projection
              destination.destinationSurfaceType Direct.objectIndexParameterTypes
              [.local read.sourceName read.sourceSurfaceType, offsetExpression])] := by
    simp only [Direct.emitLet, destination.typeEmission, valueShape, read.argumentEmission,
      projectionName, offsetEmission, Bind.bind, Pure.pure, Except.bind, Except.pure,
      Direct.assignment]
  obtain ⟨lowering⟩ :=
    indexCallLowering destination read emission
      (by rw [surfaceType]; exact lowerScalarFunction_generatedMain fieldType loweringState)
      (ScalarSet.lowerOffsetExpression directContext LP64ClightContext.context compatibility
        wordIndex offset offsetExpression loweringState offsetEmission)
      (by rw [surfaceType]; exact ofType_clightValueType fieldType)
      (by rw [surfaceType]; exact SupportedType.surface_ne_void _)
      fresh
  have getterAbsent :
      targetLocals
          (Projection.scalarIdentifier
            Program.GeneratedMainInlineHeader.identifiers.projection fieldType) =
        none :=
    ClightSemantics.FunctionEntry1LocalAllocation.elim
      located.entry.invariant.localEntry.functionAllocation (·.localAbsent
      (functionNames.runtimeIdentifierAbsent fieldType.projection _
        (RuntimeFunctionNames.generatedNameSeparation fieldType.projection
          (by cases fieldType <;> decide))
        (by cases fieldType <;> rfl)))
  have littleProjection :
      Runtime.ScalarProjection .little wordIndex offset declaration.type object sourceState
        evaluatedState value := by
    rw [← littleEndian]
    exact projection
  obtain ⟨evaluated_eq, outcome, preservation, outcomeSteps⟩ :=
    GeneratedFunctionStateRelation.scalarProjectionAssignment program runtime certificate
      composites_eq getters (caller := lowered.function) located.entry.invariant.state
      scalarHeap littleProjection typed aligned fit read.valueRelated
      (scalarProjectionArguments read sourceSurfaceType fit) getterAbsent destination fresh
      destinationType destinationLookup
  subst evaluated_eq
  have generated : GeneratedValueType value declaration.type := by
    cases projection with
    | constructor _ _ _ typeMatch =>
        rw [← (typeMatch : CertiLean.Runtime.Scalar.impureType _ = declaration.type)]
        exact .scalar _
  have childTyped :
      SourceStateTyped directContext
        (evaluatedState.write declaration.fvarId value) :=
    sourceTyped.writeEmitted destination.localEmission destination.typeEmission generated
  obtain ⟨child⟩ :=
    nextSimulation outcome valueStep preservation
      (located.afterLetCall notTail lowering.prefixEmission
        lowering.statementLowering
        (by simp [projectionClightStatement,
          Clight.StatementList.declaredLabels,
          Clight.Statement.declaredLabels])
        outcome)
      childTyped nextExecution
  obtain ⟨_, steps⟩ :=
    outcomeSteps
      (.sequence
        (Clight.Statement.sourceSeq
          (child.simulation.clightStatements ++ clightTail))
        executionContinuation)
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail lowering.prefixEmission
        child.simulation.emission)
      lowering.statementLowering steps (by simp [projectionClightStatement])⟩

/--
The `uproj` step for every result relation: a `let y := uproj[i] x` whose result type is `usize`
(`typed`), with `i < 2 ^ 31` (`bound`), from a located entry of the `let` at lexical root `root`
followed by the Clight statements `clightTail`, at the projection identifiers of the generated-main
inline header, whose constructor objects have their `size_t` areas related (`scalarHeap`), a source
state typed by `directContext` and a source execution of the `let`, has a recursive generated-body
simulation under `resultRelation` and `executionContinuation` when its continuation `next` has one
from the entry after the call (`nextSimulation`). `nextSimulation` receives the call outcome, the
source step of the `let`, the preservation of every existing block by the call memory, the located
entry of `next`, the typed written source state and the execution of `next`. `certificate` gives the
generated-main definitions of the program, `getters` its scalar getters and `composites_eq` its
composite environment; `functionNames` the function's emitted names, and `compatibility` the LP64
literal target of the direct context. The step calls `lean_ctor_get_usize` and assigns its result to
the destination local.
-/
theorem usizeProjectionLetSimulation
    {index : Nat}
    {objectId : FVarId}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (valueShape : declaration.value = .uproj index objectId)
    (typed : SupportedType.usize.expr = declaration.type)
    (bound : index < 2 ^ 31)
    (located :
      LocatedEntryRelation program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap targetMemory)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (nextSimulation :
      ∀ {value : Runtime.Value} {childLowering : ToClight.State}
        {childTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration}
        (outcome :
          LetCallOutcome program runtime Program.GeneratedMainInlineHeader.identifiers.projection
            targetLocals allocation sourceState sourceState targetMemory destination value),
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          sourceState value →
        targetMemory.PreservesExistingBlocks outcome.callMemory →
        LocatedEntryRelation program runtime
          Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered.function
          lowered.stringTable functionContinuation childLowering targetLocals childTemps
          outcome.laterAllocation outcome.finalMemory sourceJoins
          (sourceState.write declaration.fvarId value) next clightTail root →
        SourceStateTyped directContext (sourceState.write declaration.fvarId value) →
        Exec (Runtime.model primitives) sourceJoins (sourceState.write declaration.fvarId value)
          next sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
            LP64ClightContext.context childLowering (Clight1FunctionEntry program runtime)
            lowered.function executionContinuation targetLocals childTemps outcome.finalMemory
            sourceJoins (sourceState.write declaration.fvarId value) next sourceResult
            clightTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation directContext
        LP64ClightContext.context loweringState (Clight1FunctionEntry program runtime)
        lowered.function executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState (.let declaration next) sourceResult clightTail) := by
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false := by
    cases next <;> simp [Direct.isTailCall, valueShape]
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have projectionStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.uproj index objectId) evaluatedState value := by
    simpa only [valueShape] using valueStep
  obtain ⟨object, sourceRead, projection⟩ :=
    (EvalLet.usizeProjection_iff _ _ _ _ _ _ _).mp projectionStep
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    have letReady := CertiLean.CodeReady.letDecl_value lexicalEntry.ready
    rw [valueShape] at letReady
    exact letReady
  let read := lexicalEntry.capturedReads.capture inScope sourceRead
  have objectReady : ObjectRepresentationReadiness.ObjectLocalReady directContext objectId := by
    have letReady :=
      ObjectRepresentationReadiness.CodeReady.letDecl_value
        lexicalEntry.objectRepresentationsReady
    simpa [ObjectRepresentationReadiness.LetReady, valueShape] using letReady
  obtain ⟨_, objectTypeLookup, objectSourceObject⟩ := objectReady
  have sourceSurfaceType :
      read.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType read.argumentEmission
      objectTypeLookup objectSourceObject
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨_, destinationLookup⟩ := located.letTargetLookup destination
  have surfaceType : destination.destinationSurfaceType = .size := by
    have emitted : Direct.ofImpureType declaration.type = .ok SupportedType.usize.surface := by
      rw [← typed]
      exact SupportedType.ofImpureType_eq_ok _
    exact Except.ok.inj (destination.typeEmission.symm.trans emitted)
  have destinationType :
      destination.generatedLocal.binding.type = ProjectionHeaderClight.uint64Type := by
    have translated :
        ToClight.ofType LP64ClightContext.context destination.destinationSurfaceType =
          .ok ProjectionHeaderClight.uint64Type := by
      rw [surfaceType]
      exact ofType_usize_generatedMain
    exact Except.ok.inj (destination.generatedLocal.typeTranslation.symm.trans translated)
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate loweringState
      ProjectionHeaderClight.uint64Type
  obtain ⟨surfacePrefix, _, prefixEmission, _, _⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  obtain ⟨indexExpression, indexEmission⟩ :
      ∃ expression, Direct.natLiteral directContext index = .ok expression := by
    cases emitted : Direct.natLiteral directContext index with
    | error error =>
        simp [Direct.emitLet, valueShape, destination.typeEmission, read.argumentEmission,
          emitted, Bind.bind, Except.bind] at prefixEmission <;>
          cases prefixEmission
    | ok expression => exact ⟨expression, rfl⟩
  have emission :
      Direct.emitLet directContext declaration =
        .ok
          [.assign
            (.local (Direct.binderName declaration.binderName)
              destination.destinationSurfaceType)
            (Direct.runtimeCallWithPrototype "lean_ctor_get_usize" .size
              Direct.objectIndexParameterTypes
              [.local read.sourceName read.sourceSurfaceType, indexExpression])] := by
    simp only [Direct.emitLet, destination.typeEmission, valueShape, read.argumentEmission,
      indexEmission, Bind.bind, Pure.pure, Except.bind, Except.pure, Direct.assignment]
  obtain ⟨lowering⟩ :=
    indexCallLowering destination read emission
      (lowerUSizeFunction_generatedMain loweringState)
      (lowerEmittedNatLiteral directContext LP64ClightContext.context compatibility index
        indexExpression loweringState indexEmission)
      ofType_usize_generatedMain (by intro equality; cases equality) fresh
  have getterAbsent :
      targetLocals Program.GeneratedMainInlineHeader.identifiers.projection.usizeGet = none :=
    ClightSemantics.FunctionEntry1LocalAllocation.elim
      located.entry.invariant.localEntry.functionAllocation (·.localAbsent
      (functionNames.runtimeIdentifierAbsent "lean_ctor_get_usize"
        Program.GeneratedMainInlineHeader.identifiers.projection.usizeGet
        (RuntimeFunctionNames.generatedNameSeparation "lean_ctor_get_usize" (by decide))
        rfl))
  obtain ⟨evaluated_eq, outcome, preservation, outcomeSteps⟩ :=
    GeneratedFunctionStateRelation.usizeProjectionAssignment program runtime certificate
      composites_eq getters (caller := lowered.function) located.entry.invariant.state
      scalarHeap projection (Nat.lt_trans bound (by decide)) read.valueRelated
      (objectProjectionArguments read sourceSurfaceType bound) getterAbsent destination fresh
      destinationType destinationLookup
  subst evaluated_eq
  have generated : GeneratedValueType value declaration.type := by
    cases projection
    rw [← typed]
    exact .scalar _
  have childTyped :
      SourceStateTyped directContext
        (evaluatedState.write declaration.fvarId value) :=
    sourceTyped.writeEmitted destination.localEmission destination.typeEmission generated
  obtain ⟨child⟩ :=
    nextSimulation outcome valueStep preservation
      (located.afterLetCall notTail lowering.prefixEmission
        lowering.statementLowering
        (by simp [projectionClightStatement,
          Clight.StatementList.declaredLabels,
          Clight.Statement.declaredLabels])
        outcome)
      childTyped nextExecution
  obtain ⟨_, steps⟩ :=
    outcomeSteps
      (.sequence
        (Clight.Statement.sourceSeq
          (child.simulation.clightStatements ++ clightTail))
        executionContinuation)
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail lowering.prefixEmission
        child.simulation.emission)
      lowering.statementLowering steps (by simp [projectionClightStatement])⟩

end ScalarProjectionLetSimulation

end LocatedEntryRelation

/--
`KeepsLetAssign premise`: the entry premise `premise` (on a world, a source state and a target
memory) survives a `let` run as a call that preserves every existing block, into a world that
extends the earlier one, followed by an assignment into the block of a local of `targetLocals`,
from a state with the allocation state relation, to a later source state with the same heap and the
allocation state relation, with the local blocks reserved at both ends.
-/
def KeepsLetAssign
    (premise : BlockAllocation → Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation laterAllocation : BlockAllocation} {source later : Runtime.State}
    {memory callMemory assigned : Memory.State} {identifier : Clight.Ident} {block : Block}
    {type localType : Clight.CType} {value : (clightModel program runtime).Value}
    {offset : (clightModel program runtime).Offset}
    {bitfield : (clightModel program runtime).Bitfield},
    AllocationStateRelation ids (LocalBlock targetLocals) allocation source memory →
    AllocationStateRelation ids (LocalBlock targetLocals) laterAllocation later assigned →
    later.heap = source.heap →
    allocation.Extends laterAllocation →
    memory.PreservesExistingBlocks callMemory →
    targetLocals identifier = some (block, localType) →
    Memory.assign program.composites type callMemory block offset bitfield value assigned →
    premise allocation source memory → premise laterAllocation later assigned

/-- `ScalarHeapReady allocation state memory`: every constructor object of the source heap has its
`size_t` and scalar areas related in the block its address maps to
(`EmbeddedConstructorScalarHeapRelation`). -/
def ScalarHeapReady (allocation : BlockAllocation) (state : Runtime.State)
    (memory : Memory.State) : Prop :=
  EmbeddedConstructorScalarHeapRelation allocation.embedding state.heap memory

/-- `ScalarHeapReady` survives target-only activity that preserves every existing block. -/
theorem ScalarHeapReady.keepsPreserveTarget : KeepsPreserveTarget ScalarHeapReady :=
  fun relation extension preservation scalarHeap =>
    EmbeddedConstructorScalarHeapRelation.transport scalarHeap
      (fun _ _ lookup => relation.heapAddressBelow lookup)
      (fun _ _ lookup => relation.heapBlockValid lookup) extension preservation

/-- `ScalarHeapReady` survives a `let` run as a call and an assignment into a local block. -/
theorem ScalarHeapReady.keepsLetAssign : KeepsLetAssign ScalarHeapReady := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ relation _ heap_eq extension preservation lookup
    assignment scalarHeap
  unfold ScalarHeapReady
  rw [heap_eq]
  exact EmbeddedConstructorScalarHeapRelation.callAssignLocal scalarHeap relation extension
    preservation ⟨_, _, lookup⟩ assignment

/-- `CountsReady headroom` survives a `let` run as a call and an assignment into a local block. -/
theorem CountsReady.keepsLetAssign (headroom : Nat) : KeepsLetAssign (CountsReady headroom) :=
  fun relation laterRelation heap_eq extension preservation lookup assignment counts =>
    (counts.preserveTarget relation extension preservation).assign heap_eq laterRelation lookup
      assignment

namespace LocatedRecursiveWith

section LetCall

variable
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/-- A call and assignment may establish a new invariant for the remaining code. In particular,
a successful projection can reveal a constructor even when the invariant before the call did
not require one. The simulation uses the source evaluation supplied by the call step. -/
theorem letCallTo {after : Runtime.State → Prop}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {ready : BlockAllocation → Runtime.State → Memory.State → Prop}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (readyMember : ready ∈ premises)
    (keeps : ∀ premise ∈ premises, KeepsLetAssign premise)
    (preserves :
      ∀ (state evaluated : Runtime.State) (value : Runtime.Value), invariant state →
        EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluated value →
        after ((Runtime.model primitives).write evaluated declaration.fvarId value))
    (step :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : Runtime.State},
        LocatedEntryRelation program runtime projectionIds directContext lowered.function
          lowered.stringTable functionContinuation loweringState targetLocals targetTemps
          allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail root →
        ready allocation sourceState targetMemory →
        SourceStateTyped directContext sourceState →
        Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
          sourceResult →
        (∀ {value : Runtime.Value} {childLowering : ToClight.State}
          {childTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
          {destination :
            LetLocal directContext LP64ClightContext.context loweringState declaration}
          (outcome :
            LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
              sourceState targetMemory destination value),
          EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
            sourceState value →
          targetMemory.PreservesExistingBlocks outcome.callMemory →
          LocatedEntryRelation program runtime projectionIds directContext lowered.function
            lowered.stringTable functionContinuation childLowering targetLocals childTemps
            outcome.laterAllocation outcome.finalMemory sourceJoins
            (sourceState.write declaration.fvarId value) next clightTail root →
          SourceStateTyped directContext (sourceState.write declaration.fvarId value) →
          Exec (Runtime.model primitives) sourceJoins (sourceState.write declaration.fvarId value)
            next sourceResult →
          Nonempty
            (RecursiveSimulation.RecursiveBasicBlockSimulation
              (PinnedResultRelation resultRelation sourceResult) directContext
              LP64ClightContext.context childLowering (Clight1FunctionEntry program runtime)
              lowered.function executionContinuation targetLocals childTemps outcome.finalMemory
              sourceJoins (sourceState.write declaration.fvarId value) next sourceResult
              clightTail)) →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation
            (PinnedResultRelation resultRelation sourceResult) directContext
            LP64ClightContext.context loweringState (Clight1FunctionEntry program runtime)
            lowered.function executionContinuation targetLocals targetTemps targetMemory
            sourceJoins sourceState (.let declaration next) sourceResult clightTail))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some after) program
        runtime primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root (entryPremises := premises)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let declaration next) clightTail root (entryPremises := premises) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located
  refine withEntryPremises_iff.mpr fun held => ?_
  intro sourceTyped sourceInvariant rootExtension rootFrame sourceExecution
  have frame : RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
      rootAllocation := ⟨reservedValid, rootAvoids, rootBelow, localsUnreserved⟩
  exact
    step located (held _ readyMember) sourceTyped sourceExecution
      fun outcome valueStep preservation childLocated childTyped nextExecution =>
        withEntryPremises_iff.mp
          (nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated)
          (fun premise member =>
            keeps premise member outcome.initialRelation.runtime outcome.finalRelation.runtime
              rfl outcome.allocationExtension preservation outcome.destinationLookup
              outcome.assignment (held premise member))
          childTyped (preserves _ _ _ sourceInvariant valueStep)
          (rootExtension.trans outcome.allocationExtension)
          ((RootFrame.Preserves.existing frame rootFrame preservation).assignLocation frame
            outcome.destinationLookup outcome.assignment)
          nextExecution

/--
A `let` run as a call and an assignment into its destination local extends a recursive simulation
`LocatedRecursiveWith` of its continuation code `next` at the root frame of `reserved`, `rootMemory`
and `returnType`, the invariant `invariant` and every result relation to the `let`, under the same
execution continuation, Clight tail `clightTail`, lexical root `root` and entry premises `premises`,
when one of the premises is `ready` (`readyMember`), every premise survives the step (`keeps`,
`KeepsLetAssign`), the `let` preserves the invariant (`preserves`), and every located entry of the
`let` with `ready`, a typed source state and a source execution has a simulation when `next` has one
from the entry after the call (`step`), in the form of
`LocatedEntryRelation.scalarProjectionLetSimulation`.
-/
theorem letCall
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {ready : BlockAllocation → Runtime.State → Memory.State → Prop}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (readyMember : ready ∈ premises)
    (keeps : ∀ premise ∈ premises, KeepsLetAssign premise)
    (preserves : LetPreserves invariant primitives declaration)
    (step :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : Runtime.State},
        LocatedEntryRelation program runtime projectionIds directContext lowered.function
          lowered.stringTable functionContinuation loweringState targetLocals targetTemps
          allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail root →
        ready allocation sourceState targetMemory →
        SourceStateTyped directContext sourceState →
        Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
          sourceResult →
        (∀ {value : Runtime.Value} {childLowering : ToClight.State}
          {childTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
          {destination :
            LetLocal directContext LP64ClightContext.context loweringState declaration}
          (outcome :
            LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
              sourceState targetMemory destination value),
          EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
            sourceState value →
          targetMemory.PreservesExistingBlocks outcome.callMemory →
          LocatedEntryRelation program runtime projectionIds directContext lowered.function
            lowered.stringTable functionContinuation childLowering targetLocals childTemps
            outcome.laterAllocation outcome.finalMemory sourceJoins
            (sourceState.write declaration.fvarId value) next clightTail root →
          SourceStateTyped directContext (sourceState.write declaration.fvarId value) →
          Exec (Runtime.model primitives) sourceJoins (sourceState.write declaration.fvarId value)
            next sourceResult →
          Nonempty
            (RecursiveSimulation.RecursiveBasicBlockSimulation
              (PinnedResultRelation resultRelation sourceResult) directContext
              LP64ClightContext.context childLowering (Clight1FunctionEntry program runtime)
              lowered.function executionContinuation targetLocals childTemps outcome.finalMemory
              sourceJoins (sourceState.write declaration.fvarId value) next sourceResult
              clightTail)) →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation
            (PinnedResultRelation resultRelation sourceResult) directContext
            LP64ClightContext.context loweringState (Clight1FunctionEntry program runtime)
            lowered.function executionContinuation targetLocals targetTemps targetMemory
            sourceJoins sourceState (.let declaration next) sourceResult clightTail))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
        runtime primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root (entryPremises := premises)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let declaration next) clightTail root (entryPremises := premises) :=
  letCallTo readyMember keeps preserves step nextRecursive

/--
A `let y := sproj[n, k] x` at a scalar field type `fieldType` (`typed`), with `k` a multiple of the
field's width (`aligned`) and `8 * n + k < 2 ^ 32` (`fit`), extends a recursive simulation
`LocatedRecursiveWith` of its continuation code at the root frame of `reserved`, `rootMemory` and
`returnType`, the invariant `invariant` and every result relation to the `let`, under the same
execution continuation and the same entry premises `premises`, at little-endian primitives
(`littleEndian`) and the projection identifiers of the generated-main inline header, when
`ScalarHeapReady` is one of the premises (`scalarReady`), every premise survives the step
(`keeps`, `KeepsLetAssign`) and the `let` preserves the invariant (`preserves`). `certificate`
gives the generated-main definitions of the program, `getters` its scalar getters and
`composites_eq` its composite environment; `functionNames` the function's emitted names, and
`compatibility` the LP64 literal target of the direct context.
-/
theorem scalarProjectionLet
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {wordIndex offset : Nat}
    {objectId : FVarId}
    {fieldType : ScalarFieldType}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (valueShape : declaration.value = .sproj wordIndex offset objectId)
    (typed : fieldType.supported.expr = declaration.type)
    (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
    (fit : 8 * wordIndex + offset < UInt32.size)
    (littleEndian : primitives.byteOrder = .little)
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (scalarReady : ScalarHeapReady ∈ premises)
    (keeps : ∀ premise ∈ premises, KeepsLetAssign premise)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
        runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next (entryPremises := premises)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next)
      (entryPremises := premises) :=
  letCall scalarReady keeps preserves
    (fun located => LocatedEntryRelation.scalarProjectionLetSimulation certificate composites_eq
      getters functionNames compatibility valueShape typed aligned fit littleEndian located)
    nextRecursive

/--
A `let y := uproj[i] x` at the type `usize` (`typed`) with `i < 2 ^ 31` (`bound`) extends a
recursive simulation `LocatedRecursiveWith` of its continuation code to the `let`, at the same
root frame, invariant, result relation, execution continuation and entry premises, under the
premises of `scalarProjectionLet` other than the byte order and the field layout.
-/
theorem usizeProjectionLet
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    {objectId : FVarId}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (valueShape : declaration.value = .uproj index objectId)
    (typed : SupportedType.usize.expr = declaration.type)
    (bound : index < 2 ^ 31)
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (scalarReady : ScalarHeapReady ∈ premises)
    (keeps : ∀ premise ∈ premises, KeepsLetAssign premise)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
        runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next (entryPremises := premises)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next)
      (entryPremises := premises) :=
  letCall scalarReady keeps preserves
    (fun located => LocatedEntryRelation.usizeProjectionLetSimulation certificate composites_eq
      getters functionNames compatibility valueShape typed bound located)
    nextRecursive

end LetCall

end LocatedRecursiveWith

/-- A `let y := sproj[n, k] x` whose destination has no claim (`unclaimed`) preserves the
heap-shape invariant: the projection keeps the state. -/
theorem heapInvariant_letPreserves_scalarProjection {primitives : Runtime.Primitives}
    {shapes : CertiLean.Simulation.Concrete.Heap.ShapeContext} {declaration : LetDecl .impure}
    {wordIndex offset : Nat} {objectId : FVarId}
    (valueShape : declaration.value = .sproj wordIndex offset objectId)
    (unclaimed : shapes declaration.fvarId = none) :
    LetPreserves (CertiLean.Simulation.Concrete.Heap.HeapInvariant shapes) primitives
      declaration := by
  intro state evaluatedState value holds evaluation
  rw [valueShape] at evaluation
  obtain ⟨_, _, projection⟩ := (EvalLet.scalarProjection_iff _ _ _ _ _ _ _ _).mp evaluation
  have same := CertiLean.Runtime.ScalarProjection.preservesState projection
  subst same
  exact holds.write (by
    rw [unclaimed]
    exact CertiLean.Simulation.Concrete.Heap.Shaped.none _ _)

/-- A `let y := uproj[i] x` whose destination has no claim (`unclaimed`) preserves the
heap-shape invariant: the projection keeps the state. -/
theorem heapInvariant_letPreserves_usizeProjection {primitives : Runtime.Primitives}
    {shapes : CertiLean.Simulation.Concrete.Heap.ShapeContext} {declaration : LetDecl .impure}
    {index : Nat} {objectId : FVarId}
    (valueShape : declaration.value = .uproj index objectId)
    (unclaimed : shapes declaration.fvarId = none) :
    LetPreserves (CertiLean.Simulation.Concrete.Heap.HeapInvariant shapes) primitives
      declaration := by
  intro state evaluatedState value holds evaluation
  rw [valueShape] at evaluation
  obtain ⟨_, _, projection⟩ := (EvalLet.usizeProjection_iff _ _ _ _ _ _ _).mp evaluation
  have same := CertiLean.Runtime.USizeProjection.preservesState projection
  subst same
  exact holds.write (by
    rw [unclaimed]
    exact CertiLean.Simulation.Concrete.Heap.Shaped.none _ _)

end CertiLean.CompCert.V318.Concrete.Runtime
