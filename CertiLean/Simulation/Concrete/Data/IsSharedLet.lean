/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Data.IsExclusive
import CertiLean.Simulation.Concrete.Data.ProjLetFact
import CertiLean.Simulation.Concrete.Heap.Counted
import CertiLean.Simulation.Let.IsSharedLowering

/-!
# The `isShared` let on the concrete model

`GeneratedFunctionStateRelation.isSharedAssignment` runs the generated statement
`{ ; t = lean_is_exclusive(x); } c = !t;` of `let c := isShared x` from the block-world
relation, for every checked program whose definitions contain the Clight1 exclusivity chain
of the generated runtime header and every object whose `m_rc` field encodes its count
(`CountsReady`). The source observation `IsShared` leaves the state unchanged and returns
the `UInt8` `sharedFlag` of the object's count; the target call returns
`RefCount.isExclusive` as a `_Bool` in `t`, and the store of `!t` at `uint8_t` writes the
word related to `sharedFlag`. The result is a `LetCallOutcome` that re-establishes the
block-world relation at the written source state.

`LocatedEntryRelation.isSharedLetSimulation` is the step of the generated body: a located
entry of `let c : UInt8 := isShared x`, a memory with `CountsReady` and a source run of the
`let` give a recursive basic-block simulation when the continuation has one from the entry
after the call. It holds for every program whose runtime header carries the exclusivity chain
(`ExclusiveBoundaryCertificate`) and for every function and `let` of that shape.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.Simulation
open Lean.Compiler.LCNF

namespace GeneratedFunctionStateRelation

/--
`let c := isShared x` on the concrete model, at the exclusivity identifiers of a data
runtime header whose `lean_internal_get_rc`, `lean_is_st` and `lean_is_exclusive` bodies
are definitions of `program`, in a caller whose locals do not shadow `lean_is_exclusive`.
If the argument expression evaluates to the target value related to `x`, every source
object's `m_rc` field encodes its count, and the destination of `c` is a `uint8_t` local,
then the source observation leaves the state unchanged and there is a `LetCallOutcome`,
whose call memory preserves every block of `memory`, and a value of `t` such that, under
every continuation, the generated statement runs under `function_entry1` to `skip`.
-/
theorem isSharedAssignment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {ids : DataRuntimeHeaderClight.Identifiers}
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.release.getRc,
          .function (.internal (DataRuntimeHeaderClight.getRcFunction ids.release))) ∈
        program.input.definitions)
    (isStMember :
      (ids.isSt,
          .function (.internal (DataRuntimeHeaderClight.isStFunction
            (DataRuntimeHeaderClight.exclusiveIdentifiers ids)))) ∈
        program.input.definitions)
    (isExclusiveMember :
      (ids.isExclusive,
          .function (.internal (DataRuntimeHeaderClight.isExclusiveFunction
            (DataRuntimeHeaderClight.exclusiveIdentifiers ids)))) ∈
        program.input.definitions)
    (secondDistinct :
      ids.release.secondCallTemporary ≠ ids.release.projection.objectParameter)
    (callDistinct :
      ids.release.projection.callTemporary ≠ ids.release.projection.objectParameter)
    (getRcDistinct : ids.release.getRc ≠ ids.release.projection.objectParameter)
    (isStDistinct : ids.isSt ≠ ids.release.projection.objectParameter)
    {caller : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source evaluated : CertiLean.Runtime.State}
    {memory : Memory.State}
    {headroom : Nat}
    (relation :
      GeneratedFunctionStateRelation ids.release.projection program.composites locals
        allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    {value result : SourceValue}
    {target : Value}
    (shared : CertiLean.Runtime.IsShared value source evaluated result)
    (related : allocation.ValueRelation value target)
    {argument : Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory
        [argument]
        [IsSharedHeaderClight.objectPointerType
          (DataRuntimeHeaderClight.exclusiveIdentifiers ids)]
        [target])
    (isExclusiveAbsent : locals ids.isExclusive = none)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
        ScalarClight.boolType)
    (destinationType :
      destination.generatedLocal.binding.type = ScalarClight.uint8Type)
    {destinationBlock : Block}
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (destinationBlock, destination.generatedLocal.binding.type)) :
    evaluated = source ∧
      ∃ outcome :
          LetCallOutcome program runtime ids.release.projection locals allocation source
            evaluated memory destination result,
        memory.PreservesExistingBlocks outcome.callMemory ∧
        ∃ temporaryValue : Value,
          ∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
          ∃ traces,
            ClightSemantics.Steps (clightModel program runtime)
              (Laws.Clight1FunctionEntry program runtime)
              (.executing caller
                (CertiLean.EmitC.IsShared.clightStatement
                  (DataRuntimeHeaderClight.exclusiveIdentifiers ids)
                  (.variable (ToClight.localExpr destination.generatedLocal.binding))
                  argument fresh.identifier)
                continuation locals temps memory)
              traces
              (.executing caller .skip continuation locals
                (temps.set fresh.identifier temporaryValue) outcome.finalMemory) := by
  obtain ⟨address, object, rfl, rfl, rfl, lookup⟩ :
      ∃ address object, value = .heap address ∧ evaluated = source ∧
        result = .scalar (.uint8 object.header.references.sharedFlag) ∧
        source.heap address = some object := by
    cases shared
    exact ⟨_, _, rfl, rfl, rfl, by assumption⟩
  have target_eq : target = .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp related).2
  subst target_eq
  obtain ⟨⟨rc, countAt, encodes⟩, _, _⟩ := counts address object lookup
  obtain ⟨calleeMemory, preservation, execution⟩ :=
    IsExclusive.exists_isExclusiveExecution_refCount program runtime objectLayout namesNodup
      getRcMember isStMember secondDistinct callDistinct getRcDistinct isStDistinct encodes
      (relation.runtime.heapBlockValid lookup) countAt
  obtain ⟨callee⟩ := execution fresh.identifier locals temps
  obtain ⟨laterAllocation, extension, _sourceNext, laterRelation⟩ :=
    relation.preserveTarget preservation
  let resolution :
      InternalFunctionExecution.Resolution (clightModel program runtime) locals memory
        ids.isExclusive
        (IsSharedHeaderClight.helperFunctionType
          (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
        (DataRuntimeHeaderClight.isExclusiveFunction
          (DataRuntimeHeaderClight.exclusiveIdentifiers ids)) :=
    InternalFunctionProgram.resolveInternal
      ((Laws.globalEnvironment program runtime memory).toProgramGlobalEnvironment namesNodup)
      rfl isExclusiveMember locals isExclusiveAbsent
  have destinationByValue :
      ClightSemantics.ByValueType destination.generatedLocal.binding.type := by
    rw [destinationType]
    exact .int _ _ _
  obtain ⟨finalMemory, assignResult⟩ :=
    laterRelation.callerLocals.toStoresAvailable.scalar
      (value := .int object.header.references.sharedFlag.toUInt32)
      destinationByValue destinationLookup
  have concreteAssignment :
      Memory.assign program.composites destination.generatedLocal.binding.type calleeMemory
        destinationBlock (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield
        (.int object.header.references.sharedFlag.toUInt32) finalMemory := by
    simpa [clightModel] using assignResult
  have notBoolValue :
      ∀ exclusive : Bool,
        (clightModel program runtime).unary .notBool (Scalar.valueOfBool exclusive)
            ScalarClight.boolType calleeMemory =
          some (Scalar.valueOfBool (!exclusive)) := by
    intro exclusive
    cases exclusive <;> rfl
  have castResult :
      (clightModel program runtime).cast
          (Scalar.valueOfBool (!object.header.references.isExclusive))
          ScalarClight.signedIntType destination.generatedLocal.binding.type calleeMemory =
        some (.int object.header.references.sharedFlag.toUInt32) := by
    rw [destinationType]
    unfold CertiLean.Runtime.RefCount.sharedFlag
    cases object.header.references.isExclusive <;> rfl
  have casted :
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type
        (.int object.header.references.sharedFlag.toUInt32) := by
    intro castMemory
    rw [destinationType]
    unfold CertiLean.Runtime.RefCount.sharedFlag
    cases object.header.references.isExclusive <;> rfl
  have destinationExprType :
      (ToClight.localExpr destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destination.generatedLocal.kind]
    rfl
  have targetSteps :=
    fun continuation : ClightSemantics.Continuation (clightModel program runtime) =>
    ClightSemantics.Steps.sequence_skip_resolved_call_result_then
      (function := caller)
      (result := fresh.identifier)
      (functionExpression :=
        CertiLean.EmitC.IsShared.functionExpression
          (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
      (arguments := [argument])
      (argumentTypes :=
        [IsSharedHeaderClight.objectPointerType
          (DataRuntimeHeaderClight.exclusiveIdentifiers ids)])
      (resultType := ScalarClight.boolType)
      (convention := Clight.defaultCallingConvention)
      (calledFunction :=
        .internal
          (DataRuntimeHeaderClight.isExclusiveFunction
            (DataRuntimeHeaderClight.exclusiveIdentifiers ids)))
      (statement :=
        .assign (ToClight.localExpr destination.generatedLocal.binding)
          (.unary .notBool (.tempVariable fresh.identifier ScalarClight.boolType)
            ScalarClight.signedIntType))
      (continuation := continuation)
      (resultValue := Scalar.valueOfBool object.header.references.isExclusive)
      (argumentValues := [.pointer (allocation.embedding address) Offset.zero])
      (calleeTraces := callee.traces)
      (statementTraces := [(clightModel program runtime).emptyTrace])
      (target :=
        .executing caller .skip continuation locals
          (temps.set fresh.identifier
            (Scalar.valueOfBool object.header.references.isExclusive))
          finalMemory)
      ⟨resolution.value, rfl, resolution.evaluation temps, argumentEvaluation,
        resolution.findFunction, rfl⟩
      (callee.execute caller _)
      (.single <|
        .assign
          (by
            simpa [ToClight.localExpr, destination.generatedLocal.kind] using
              (ClightSemantics.EvalLValue.local
                (temps :=
                  temps.set fresh.identifier
                    (Scalar.valueOfBool object.header.references.isExclusive))
                (memory := calleeMemory)
                destinationLookup))
          (.unary
            (.temp (value := Scalar.valueOfBool object.header.references.isExclusive)
              (by simp [ClightSemantics.TempEnvironment.set]))
            (notBoolValue object.header.references.isExclusive))
          (by
            rw [destinationExprType]
            exact castResult)
          (by
            simpa [ToClight.localExpr, destination.generatedLocal.kind,
              Clight.Expr.typeOf, clightModel] using assignResult))
  exact
    ⟨rfl,
      { resultValue := .int object.header.references.sharedFlag.toUInt32
        laterAllocation
        callMemory := calleeMemory
        finalMemory
        block := destinationBlock
        initialRelation := relation
        allocationExtension := extension
        frame := preservation.preservesReservedBlocks
          (fun _ ⟨_, _, lookup⟩ => relation.callerLocals.blockValid lookup)
        destinationLookup
        assignment := concreteAssignment
        valueRelated :=
          BlockAllocation.ValueRelation.transport extension ⟨.uint8 _, trivial⟩
        byValue := destinationByValue
        casted
        evaluatedRead_eq := fun _ => rfl
        finalRelation :=
          laterRelation.writeAssignLocal destinationLookup
            declaration.fvarId _ concreteAssignment },
      preservation, _, fun continuation => ⟨_, targetSteps continuation⟩⟩

end GeneratedFunctionStateRelation

namespace LocatedEntryRelation

open Lean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

/-- A `let` of `isShared x` is not a tail call. -/
theorem isTailCall_let_isShared
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    (value : declaration.value = .isShared valueId) :
    Direct.isTailCall context (.let declaration next) = false := by
  cases next <;> simp [Direct.isTailCall, value]

/--
Under the `lean_is_exclusive` chain of the runtime header, the context's object-pointer type
is the object-pointer type of the exclusivity identifiers.
-/
theorem objectPointerType_eq_exclusive {context : ToClight.Context}
    {header : Program.HeaderBoundary} {ids : IsSharedHeaderClight.Identifiers}
    (exclusive : DataRuntimeHeaderClight.ExclusiveBoundaryCertificate context header ids) :
    RuntimeHeaderClight.objectPointerType context =
      IsSharedHeaderClight.objectPointerType ids := by
  show ToClight.pointerType context.leanObjectType = _
  rw [exclusive.leanObjectType]
  rfl

/--
The `isShared` step for every result relation: a `let c : UInt8 := isShared x`, from a located
entry of the `let` at lexical root `root` and Clight tail `clightTail`, at the projection
identifiers of a data runtime header whose `lean_is_exclusive` chain is part of the checked program
(`exclusive`), a memory whose count words encode the counts of every source object
(`CountsReady`), a source state typed by `directContext` and a source execution of the `let`,
has a recursive generated-body simulation under `resultRelation` and `executionContinuation`
when its continuation `next` has one from the entry after the call (`nextSimulation`).
`nextSimulation` receives the call outcome, the source step of the `let`, the preservation of
every existing block by the call memory, the located entry of `next`, the typed written source
state and the execution of `next`. The source observation leaves the state unchanged; the step
calls `lean_is_exclusive` into a fresh `_Bool` temporary and stores its negation in the
destination local.
-/
theorem isSharedLetSimulation
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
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
    {headroom : Nat}
    (checkedProgramInput : program.input = certified.program)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    (valueShape : declaration.value = .isShared valueId)
    (declarationType : declaration.type = ImpureType.uint8)
    (located :
      LocatedEntryRelation program runtime ids.release.projection directContext
        lowered.function lowered.stringTable functionContinuation loweringState targetLocals
        targetTemps allocation targetMemory sourceJoins sourceState (.let declaration next)
        clightTail root)
    (counts : CountsReady headroom allocation sourceState targetMemory)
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
          LetCallOutcome program runtime ids.release.projection targetLocals allocation
            sourceState sourceState targetMemory destination value),
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          sourceState value →
        targetMemory.PreservesExistingBlocks outcome.callMemory →
        LocatedEntryRelation program runtime ids.release.projection directContext
          lowered.function lowered.stringTable functionContinuation childLowering targetLocals
          childTemps outcome.laterAllocation outcome.finalMemory sourceJoins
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
    isTailCall_let_isShared valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  have sharedStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.isShared valueId) evaluatedState value := by
    simpa only [valueShape] using valueStep
  obtain ⟨input, sourceRead, shared⟩ :=
    (EvalLet.isShared_iff _ _ _ _ _ _).mp sharedStep
  have shared : CertiLean.Runtime.IsShared input sourceState evaluatedState value := shared
  obtain ⟨address, flag, input_eq, value_eq⟩ :
      ∃ address flag, input = .heap address ∧ value = .scalar (.uint8 flag) := by
    cases shared
    exact ⟨_, _, rfl, rfl⟩
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables valueId := by
    have letReady := CertiLean.CodeReady.letDecl_value lexicalEntry.ready
    rw [valueShape] at letReady
    exact letReady
  let read := lexicalEntry.capturedReads.capture inScope sourceRead
  have sourceSurfaceType :
      read.sourceSurfaceType = .leanObjectPointer :=
    sourceTyped.surfaceType_of_object sourceRead
      (by intro _ equality; rw [input_eq] at equality; cases equality)
      read.argumentEmission
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨destinationBlock, destinationLookup⟩ :=
    located.letTargetLookup destination
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate loweringState ScalarClight.boolType
  let argument : ScalarBoxingArgument directContext LP64ClightContext.context
      loweringState valueId :=
    ⟨read.sourceName, read.sourceSurfaceType, read.generatedLocalBindingCertificate,
      read.argumentEmission⟩
  obtain ⟨surfaceStatement, prefixEmission, statementLowering⟩ :=
    CertiLean.EmitC.IsShared.prefixLowering exclusive destination argument valueShape fresh
  have isExclusiveAbsent : targetLocals ids.isExclusive = none :=
    ClightSemantics.FunctionEntry1LocalAllocation.elim
      located.entry.invariant.localEntry.functionAllocation (·.localAbsent
      (functionNames.runtimeIdentifierAbsent "lean_is_exclusive" ids.isExclusive
        (RuntimeFunctionNames.generatedNameSeparation "lean_is_exclusive" (by decide))
        exclusive.isExclusiveIdentifier_eq))
  have destinationSurfaceType :
      destination.destinationSurfaceType = .uint8 := by
    have emitted := destination.typeEmission
    rw [declarationType] at emitted
    exact (Except.ok.inj emitted).symm
  have destinationType :
      destination.generatedLocal.binding.type = ScalarClight.uint8Type := by
    have lowering :
        ToClight.ofType LP64ClightContext.context .uint8 = .ok ScalarClight.uint8Type := by
      simp [ToClight.ofType, ScalarClight.uint8Type, Pure.pure, Except.pure]
    rw [← destinationSurfaceType] at lowering
    exact
      Except.ok.inj
        (destination.generatedLocal.typeTranslation.symm.trans lowering)
  have argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) targetLocals targetTemps
        targetMemory [ToClight.decayArray (ToClight.localExpr read.sourceBinding)]
        [IsSharedHeaderClight.objectPointerType
          (DataRuntimeHeaderClight.exclusiveIdentifiers ids)]
        [read.targetValue] := by
    rw [← objectPointerType_eq_exclusive exclusive]
    exact .cons read.evaluation (read.toTargetRead.objectPointerCast sourceSurfaceType) .nil
  have getRcMember :
      (ids.release.getRc,
          .function (.internal (DataRuntimeHeaderClight.getRcFunction ids.release))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem exclusive.getRcMember
  have isStMember :
      (ids.isSt,
          .function (.internal (DataRuntimeHeaderClight.isStFunction
            (DataRuntimeHeaderClight.exclusiveIdentifiers ids)))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem exclusive.isStMember
  have isExclusiveMember :
      (ids.isExclusive,
          .function (.internal (DataRuntimeHeaderClight.isExclusiveFunction
            (DataRuntimeHeaderClight.exclusiveIdentifiers ids)))) ∈
        program.input.definitions := by
    rw [checkedProgramInput]
    exact certified.headerDefinition_mem exclusive.isExclusiveMember
  obtain ⟨evaluated_eq, outcome, preservation, temporaryValue, outcomeSteps⟩ :=
    GeneratedFunctionStateRelation.isSharedAssignment program runtime objectLayout namesNodup
      getRcMember isStMember isExclusiveMember
      (DecRef.freshIdentifier_ne_identifier exclusive.secondCallTemporaryIdentifier_eq
        exclusive.objectParameterIdentifier_eq)
      (DecRef.freshIdentifier_ne_identifier exclusive.callTemporaryIdentifier_eq
        exclusive.objectParameterIdentifier_eq)
      (LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
        exclusive.getRcIdentifier_eq exclusive.objectParameterIdentifier_eq)
      (LP64ClightContext.sourceIdentifiersInjective.identifiers_ne (by decide)
        exclusive.isStIdentifier_eq exclusive.objectParameterIdentifier_eq)
      (caller := lowered.function)
      located.entry.invariant.state counts shared read.valueRelated argumentEvaluation
      isExclusiveAbsent destination fresh destinationType destinationLookup
  subst evaluated_eq
  have childTyped :
      SourceStateTyped directContext
        (evaluatedState.write declaration.fvarId value) := by
    have valueTyped : GeneratedValueType value declaration.type := by
      rw [value_eq, declarationType]
      exact .scalar (.uint8 flag)
    intro localId sourceValue childRead
    exact
      sourceTyped.writeEmitted destination.localEmission
        destination.typeEmission valueTyped childRead
  obtain ⟨child⟩ :=
    nextSimulation outcome valueStep preservation
      (located.afterLetCall notTail prefixEmission statementLowering
        (by simp [CertiLean.EmitC.IsShared.clightStatement,
          Clight.StatementList.declaredLabels, Clight.Statement.declaredLabels,
          ToClight.assignLValue])
        outcome temporaryValue)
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
      (emitBasicBlock_let_singleton notTail prefixEmission
        child.simulation.emission)
      statementLowering steps
      (by simp [CertiLean.EmitC.IsShared.clightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

/--
`isSharedLetSimulation` for counted simulations: a `let c : UInt8 := isShared x` extends a
counted simulation `CountedLocatedRecursiveWith` of its continuation `next` at `headroom` and
the fact `nextFact` to one of the `let` at the same headroom and the fact `fact`, at every root
frame, lexical root, Clight tail and result relation, when every source observation of `x` from a
state with `fact` reaches, with `c` written, a state with `nextFact` (`transport`). The observation
leaves the heap unchanged and the call of `lean_is_exclusive` preserves every block, so the counts
carry over (`LetCallOutcome.countsReady`), and the store of the result writes a local block, which
the reserved blocks of the frame avoid. The other premises are those of `isSharedLetSimulation`.
-/
theorem countedIsSharedLetRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (checkedProgramInput : program.input = certified.program)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (valueShape : declaration.value = .isShared valueId)
    (declarationType : declaration.type = ImpureType.uint8)
    (transport :
      ∀ {source : Runtime.State} {object result : Runtime.Value},
        fact source → source.read valueId = some object →
          CertiLean.Runtime.IsShared object source source result →
            nextFact (source.write declaration.fvarId result))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives ids.release.projection
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation headroom
        nextFact next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.let declaration next) root clightTail := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  have premises :
      RootFrame.Premises (some ⟨reserved, rootMemory, default⟩) targetLocals rootAllocation :=
    ⟨reservedValid, rootAvoids, rootBelow, localsUnreserved⟩
  exact isSharedLetSimulation checkedProgramInput exclusive objectLayout namesNodup
    functionNames valueShape declarationType located counts sourceTyped sourceExecution
    fun outcome valueStep preservation childLocated childTyped nextExecution => by
      rw [valueShape] at valueStep
      obtain ⟨object, sourceRead, shared⟩ :=
        (EvalLet.isShared_iff _ _ _ _ _ _).mp valueStep
      exact
        nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
          (outcome.countsReady preservation counts rfl)
          (transport holds sourceRead shared) childTyped
          (rootExtension.trans outcome.allocationExtension)
          ((RootFrame.Preserves.existing (frame := some ⟨reserved, rootMemory, default⟩)
              premises rootFrame preservation).assignLocation
            (assignedMemory := outcome.finalMemory) premises outcome.destinationLookup
            outcome.assignment)
          nextExecution

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
