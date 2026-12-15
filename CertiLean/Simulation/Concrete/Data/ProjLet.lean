/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Data.Proj
import CertiLean.Simulation.Concrete.StraightLine

/-!
# Object projection in recursive generated-body simulations

`LocatedEntryRelation.projectionLetSimulation` extends a recursive generated-body simulation,
for every result relation and lexical root, of a continuation `next` to `let y := x.i; next`
(`oproj`) whose result type is an object type, at the projection identifiers of the
generated-main inline header, for every checked program with the members of
`EmittedProgram.Certificate` and the composite environment `Layout.composites`; the simulation of
`next` is taken from the located entry after the call. `LocatedRecursiveWith.projectionLet` is
its instance for `LocatedRecursiveWith` at every root frame and invariant, which includes
`LocatedRecursive` and `FramedLocatedRecursiveOn`, and `projectionLetFactRecursive`
(`Data/ProjLetFact.lean`) for `FactLocatedRecursive`.

The step has three parts:

* `objectProjectionLowering`: the real emission of the `let` and its
  lowering at the LP64 context give the statement
  `{ ; t = lean_ctor_get(x, i); } y = t;` with the generated-main
  `lean_ctor_get` designator;
* `objectProjectionArguments`: its arguments evaluate to the object read from
  `x` and to the index as a `uint32_t`;
* `GeneratedFunctionStateRelation.objectProjectionAssignment` runs the
  statement and returns the `LetCallOutcome` that
  `LocatedEntryRelation.afterLetCall` turns into a located
  entry of `next`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A `let` of an object projection is never selected as a self tail call. -/
theorem isTailCall_let_oproj
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    {objectId : FVarId}
    (value : declaration.value = .oproj index objectId) :
    Direct.isTailCall context (.let declaration next) = false := by
  cases next <;> simp [Direct.isTailCall, value]

/--
The LP64 context lowers the Surface-C object pointer to the object-pointer
type of the generated-main projection identifiers.
-/
theorem ofType_objectPointer_generatedMain :
    ToClight.ofType LP64ClightContext.context .leanObjectPointer =
      .ok
        (ProjectionHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers.projection) := by
  simp [Surface.CType.leanObjectPointer, ToClight.ofType,
    ToClight.pointerType, ProjectionHeaderClight.objectPointerType,
    Bind.bind, Pure.pure, Except.bind, Except.pure]
  rfl

/--
The LP64 context lowers the emitted `lean_ctor_get` designator, without
setup, to the generated-main `lean_ctor_get` designator.
-/
theorem lowerObjectFunction_generatedMain
    (state : ToClight.State) :
    (ToClight.lowerExpr LP64ClightContext.context
      (Direct.runtimeFunctionWithPrototype
        "lean_ctor_get" .leanObjectPointer
        Direct.objectIndexParameterTypes)).run state =
      .ok
        ({ setup := []
           value :=
             Projection.objectFunctionExpression
               Program.GeneratedMainInlineHeader.identifiers.projection },
          state) := by
  have typeLowering :
      ToClight.ofType LP64ClightContext.context
          (.function .leanObjectPointer Direct.objectIndexParameterTypes) =
        .ok
          (Projection.functionType
            Program.GeneratedMainInlineHeader.identifiers.projection
            (ProjectionHeaderClight.objectPointerType
              Program.GeneratedMainInlineHeader.identifiers.projection)) := by
    simp [Projection.functionType, ProjectionHeaderClight.getterFunctionType,
      ToClight.ofType,
      Direct.objectIndexParameterTypes, ToClight.ofTypes,
      ofType_objectPointer_generatedMain,
      Bind.bind, Pure.pure, Except.bind, Except.pure]
    rfl
  simpa [Direct.runtimeFunctionWithPrototype,
    Projection.objectFunctionExpression, Projection.functionType,
    ProjectionHeaderClight.getterFunctionType,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression LP64ClightContext.context state
      "lean_ctor_get"
      (.function .leanObjectPointer Direct.objectIndexParameterTypes)
      Program.GeneratedMainInlineHeader.identifiers.projection.objectGet
      (Projection.functionType
        Program.GeneratedMainInlineHeader.identifiers.projection
        (ProjectionHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers.projection))
      rfl typeLowering)

/--
The real emission of `let y := x.index` (`oproj`) is one assignment whose
LP64 lowering is `{ ; t = lean_ctor_get(x, i); } y = t;`, with the
generated-main `lean_ctor_get` designator, the generated local read of `x`,
and the emitted literal of `index`.
-/
theorem objectProjectionLowering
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
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (objectRead :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory objectId sourceObject)
    {index : Nat}
    (valueShape : declaration.value = .oproj index objectId)
    {surfacePrefix : List Surface.Statement}
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (ProjectionHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers.projection)) :
    ∃ indexExpression,
      Nonempty
        (ProjectionLetLowering destination
          (Direct.runtimeFunctionWithPrototype
            "lean_ctor_get" .leanObjectPointer
            Direct.objectIndexParameterTypes)
          [.local objectRead.sourceName objectRead.sourceSurfaceType,
            indexExpression]
          .leanObjectPointer
          (Projection.objectFunctionExpression
            Program.GeneratedMainInlineHeader.identifiers.projection)
          [ToClight.decayArray
              (ToClight.localExpr objectRead.sourceBinding),
            emittedNatLiteralClightExpr LP64ClightContext.context index]
          (ProjectionHeaderClight.objectPointerType
            Program.GeneratedMainInlineHeader.identifiers.projection)
          fresh) := by
  cases indexEmission :
      Direct.natLiteral directContext index with
  | error error =>
      simp [Direct.emitLet, valueShape, destination.typeEmission,
        objectRead.argumentEmission, indexEmission] at emission
      cases emission
  | ok indexExpression =>
      refine ⟨indexExpression, ?_⟩
      have emissionEq :
          Direct.emitLet directContext declaration =
            .ok
              [projectionSurfaceStatement destination
                (Direct.runtimeFunctionWithPrototype
                  "lean_ctor_get" .leanObjectPointer
                  Direct.objectIndexParameterTypes)
                [.local objectRead.sourceName objectRead.sourceSurfaceType,
                  indexExpression]
                .leanObjectPointer] := by
        simpa [projectionSurfaceStatement,
          Direct.runtimeCallWithPrototype] using
          (SemanticBridge.emitLet_oproj_assignment valueShape
            destination.typeEmission objectRead.argumentEmission
            indexEmission)
      have leftLowering :=
        SemanticBridge.lower_local_lvalue LP64ClightContext.context
          loweringState destination.generatedLocal.binding
          (Direct.binderName declaration.binderName)
          destination.destinationSurfaceType
          destination.generatedLocal.resolves destination.generatedLocal.kind
      have argumentLowering :=
        OwnershipIncrement.lower_two_expression_list
          LP64ClightContext.context loweringState
          (.local objectRead.sourceName objectRead.sourceSurfaceType)
          indexExpression
          (ToClight.decayArray
            (ToClight.localExpr objectRead.sourceBinding))
          (emittedNatLiteralClightExpr LP64ClightContext.context index)
          objectRead.lowerExpression
          (lowerEmittedNatLiteral directContext LP64ClightContext.context
            compatibility index indexExpression loweringState indexEmission)
      have assignmentLowering :=
        ToClight.lower_assignment_call_no_setup
          LP64ClightContext.context loweringState loweringState loweringState
          loweringState fresh.finalState
          (.local (Direct.binderName declaration.binderName)
            destination.destinationSurfaceType)
          (Direct.runtimeFunctionWithPrototype
            "lean_ctor_get" .leanObjectPointer Direct.objectIndexParameterTypes)
          [.local objectRead.sourceName objectRead.sourceSurfaceType,
            indexExpression]
          .leanObjectPointer
          (.variable
            (ToClight.localExpr destination.generatedLocal.binding))
          (Projection.objectFunctionExpression
            Program.GeneratedMainInlineHeader.identifiers.projection)
          [ToClight.decayArray
              (ToClight.localExpr objectRead.sourceBinding),
            emittedNatLiteralClightExpr LP64ClightContext.context index]
          (ProjectionHeaderClight.objectPointerType
            Program.GeneratedMainInlineHeader.identifiers.projection)
          fresh.identifier
          (by intro equality; cases equality)
          leftLowering (lowerObjectFunction_generatedMain loweringState)
          argumentLowering ofType_objectPointer_generatedMain
          fresh.lower
      exact ⟨{
        prefixEmission := emissionEq
        statementLowering := by
          simpa [projectionSurfaceStatement,
            projectionClightStatement,
            ToClight.assignLValue] using assignmentLowering
      }⟩

/--
The arguments `(x, i)` of the generated `lean_ctor_get` call evaluate, at
its parameter types, to the target value read from the object-typed local
`x` and to `i` as a `uint32_t`, for `i < 2 ^ 31`.
-/
theorem objectProjectionArguments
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
    {index : Nat}
    (bound : index < 2 ^ 31) :
    ClightSemantics.EvalExprList (clightModel program runtime) targetLocals
      targetTemps memory
      [ToClight.decayArray (ToClight.localExpr objectRead.sourceBinding),
        emittedNatLiteralClightExpr LP64ClightContext.context index]
      (Projection.clightParameters
        Program.GeneratedMainInlineHeader.identifiers.projection)
      [objectRead.targetValue, .int (UInt32.ofNat index)] := by
  have objectCast :
      (clightModel program runtime).cast objectRead.targetValue
          (ToClight.decayArray
            (ToClight.localExpr objectRead.sourceBinding)).typeOf
          (ProjectionHeaderClight.objectPointerType
            Program.GeneratedMainInlineHeader.identifiers.projection)
          memory =
        some objectRead.targetValue :=
    objectRead.toTargetRead.objectPointerCast sourceType
  have literal :=
    evalEmittedNatLiteral (clightModel program runtime)
      LP64ClightContext.context targetLocals targetTemps memory index
  have expression_eq :=
    emittedNatLiteralClightExpr_lp64 LP64ClightContext.context index rfl
      (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by decide)))
  have value_eq :=
    emittedNatLiteralValue_lp64 (clightModel program runtime)
      LP64ClightContext.context index rfl
      (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by decide)))
  simp only [bound, ↓reduceIte] at expression_eq value_eq
  rw [expression_eq, value_eq] at literal
  rw [expression_eq]
  have indexCast :
      (clightModel program runtime).cast (.int (UInt32.ofNat index))
          (Clight.Expr.constInt (UInt32.ofNat index)
            (ToClight.intType .signed)).typeOf
          ProjectionHeaderClight.uint32Type memory =
        some (.int (UInt32.ofNat index)) := by
    simp [clightModel, Scalar.cast, classifyCast, Clight.Expr.typeOf,
      ProjectionHeaderClight.uint32Type, ToClight.intType]
  exact
    .cons objectRead.evaluation objectCast
      (.cons literal indexCast .nil)

/-- An object value has the generated type of every object-emitted type. -/
theorem GeneratedValueType.of_isObject
    {value : CertiLean.Runtime.Value}
    {type : Expr}
    (isObject : value.IsObject)
    (emission :
      Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer) :
    GeneratedValueType value type := by
  cases value with
  | tagged payload => exact .tagged payload type emission
  | heap address => exact .heap address type emission
  | scalar _ => exact isObject.elim

namespace LocatedEntryRelation

/--
The `oproj` step for every result relation: a `let y := x.i` (`oproj`) whose result type is an
object type, from a located entry of the `let` at lexical root `root` followed by the Clight
statements `clightTail`, at the projection identifiers of the generated-main inline header, a
source state typed by `directContext` and a source execution of the `let`, has a recursive
generated-body simulation followed by `clightTail` under `resultRelation` and
`executionContinuation` when its continuation `next` has one from the entry after the call, at
the same tail and root (`nextSimulation`). `nextSimulation` receives the call outcome, the read
of `x`, its projection, the source step of the `let`, the preservation of every existing block
by the call memory, the located entry of `next`, the typed written source state and the
execution of `next`.
`certificate` gives the generated-main definitions of the program and `composites_eq` its
composite environment; `functionNames` the function's emitted names, and `compatibility` the
LP64 literal target of the direct context. The step calls `lean_ctor_get` and assigns its result
to the destination local.
-/
theorem projectionLetSimulation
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
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    (located :
      LocatedEntryRelation program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState (.let declaration next)
        sourceResult)
    (nextSimulation :
      ∀ {object value : Runtime.Value} {childLowering : ToClight.State}
        {childTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration}
        (outcome :
          LetCallOutcome program runtime Program.GeneratedMainInlineHeader.identifiers.projection
            targetLocals allocation sourceState sourceState targetMemory destination value),
        sourceState.read objectId = some object →
        CertiLean.Runtime.ObjectProjection index object sourceState sourceState value →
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
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_oproj valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have projectionStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.oproj index objectId) evaluatedState value := by
    simpa only [valueShape] using valueStep
  obtain ⟨object, sourceRead, projection⟩ :=
    (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp projectionStep
  obtain ⟨isObject, fieldBound⟩ :=
    projection.isObject_of_wellFormed
      located.entry.invariant.state.runtime.sourceWellFormed
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    have letReady := CertiLean.CodeReady.letDecl_value lexicalEntry.ready
    rw [valueShape] at letReady
    exact letReady
  let read := lexicalEntry.capturedReads.capture inScope sourceRead
  obtain ⟨objectSourceType, objectTypeLookup, objectSourceObject⟩ :=
    ObjectRepresentationReadiness.LetReady.objectProjectionObject
      (ObjectRepresentationReadiness.CodeReady.letDecl_value
        lexicalEntry.objectRepresentationsReady)
      valueShape
  have sourceSurfaceType :
      read.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType read.argumentEmission
      objectTypeLookup objectSourceObject
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨destinationBlock, destinationLookup⟩ :=
    located.letTargetLookup destination
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate loweringState
      (ProjectionHeaderClight.objectPointerType
        Program.GeneratedMainInlineHeader.identifiers.projection)
  obtain ⟨surfacePrefix, _, prefixEmission, _, _⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  obtain ⟨indexExpression, ⟨lowering⟩⟩ :=
    objectProjectionLowering compatibility destination read valueShape
      prefixEmission fresh
  have objectGetAbsent :
      targetLocals
          Program.GeneratedMainInlineHeader.identifiers.projection.objectGet =
        none :=
    ClightSemantics.FunctionEntry1LocalAllocation.elim
      located.entry.invariant.localEntry.functionAllocation (·.localAbsent
      (functionNames.runtimeIdentifierAbsent "lean_ctor_get"
        Program.GeneratedMainInlineHeader.identifiers.projection.objectGet
        (RuntimeFunctionNames.generatedNameSeparation "lean_ctor_get"
          (by decide))
        rfl))
  have destinationType :
      destination.generatedLocal.binding.type =
        ProjectionHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers.projection :=
    letObjectDestinationType destination objectType
  obtain ⟨evaluated_eq, outcome, preservation, outcomeSteps⟩ :=
    GeneratedFunctionStateRelation.objectProjectionAssignment program
      runtime certificate composites_eq
      (caller := lowered.function)
      located.entry.invariant.state projection read.valueRelated
      (objectProjectionArguments read sourceSurfaceType
        (Nat.lt_of_lt_of_le fieldBound (by decide)))
      objectGetAbsent destination fresh destinationType destinationLookup
  subst evaluated_eq
  have objectEmission :
      Direct.ofImpureType declaration.type =
        .ok Surface.CType.leanObjectPointer :=
    Direct.ofImpureType_of_isObjectType declaration.type objectType
  have childTyped :
      SourceStateTyped directContext
        (evaluatedState.write declaration.fvarId value) :=
    sourceTyped.writeEmitted destination.localEmission
      destination.typeEmission
      (GeneratedValueType.of_isObject isObject objectEmission)
  obtain ⟨child⟩ :=
    nextSimulation outcome sourceRead projection valueStep preservation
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
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail lowering.prefixEmission
        child.simulation.emission)
      lowering.statementLowering steps
      (by simp [projectionClightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

end LocatedEntryRelation

namespace LocatedRecursiveWith

/--
A `let y := x.i` (`oproj`) whose result type is an object type extends a recursive simulation
`LocatedRecursiveWith` of its continuation code at every root frame, invariant and result relation
to the `let`, under the same execution continuation, Clight tail and lexical root, at the
projection identifiers of the generated-main inline header, when the `let` preserves the
invariant (`preserves`, `LetPreservesWith`, `True` at `none`). `certificate` gives the
generated-main definitions of the program and `composites_eq` its composite environment;
`functionNames` the function's emitted names, and `compatibility` the LP64 literal target of the
direct context. The step calls
`lean_ctor_get`, which preserves every existing block, and assigns its result to the destination
local, whose block is not reserved.
-/
theorem projectionLet
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail
      root :=
  intro fun premises located sourceTyped holds rootExtension preserved sourceExecution =>
    LocatedEntryRelation.projectionLetSimulation certificate composites_eq functionNames
      compatibility valueShape objectType located sourceTyped sourceExecution
      fun outcome _ _ valueStep preservation childLocated childTyped nextExecution =>
        nextRecursive.elim premises childLocated childTyped (preserves.holds holds valueStep)
          (rootExtension.trans outcome.allocationExtension)
          ((preserved.existing premises preservation).assignLocation
            (assignedMemory := outcome.finalMemory) premises outcome.destinationLookup
            outcome.assignment)
          nextExecution

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
