/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ScalarSet
public import CertiLean.Simulation.Concrete.Data.SetterHeader

/-!
# Scalar setters on their Clight1 bodies in recursive generated-body simulations

`LocatedEntryRelation.scalarSetInternalRecursive` is
`scalarSetRecursive` for a program whose header defines the integer setters as
Clight1 functions (`DataSetterRuntimeHeaderClight.SetterBoundaryCertificate`):
the generated call of `lean_ctor_set_<t>` runs the setter's body
(`scalarSetCall_steps`) instead of an external call of the scalar-setter
runtime layer. `ScalarAreaWritable.transport` carries the writable premise
across the body's block-preserving run. Both setters are corollaries of their
steps for every result relation, `exists_scalarSetInternalStep` and
`exists_usizeSetInternalStep`, which also give the frame of the call: it keeps
every block that the world avoids and that is valid at the call, and keeps
`CountsReady` at every headroom.

`ScalarSetters program runtimeHeader` records how the generated setter calls
run against a runtime header: all external (`ScalarSetters.ofBuild`, the
header of `Clight1.RuntimeHeader.build`), or with Clight1 bodies for the
integer and `size_t` setters and external float setters
(`ScalarSetters.ofSetterBuild`, the header of
`DataSetterRuntimeHeaderClight.build`). `ScalarSetChain.writableRecursive`
builds the writable recursive simulation of a chain of setters from a writable
simulation of its tail along either route, at every root frame.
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
open CertiLean.EmitC.GeneratedMain

/--
`ScalarAreaWritable` survives a world extension and a memory transition that
preserves the existing blocks, for a heap allocated below the earlier world's
source frontier whose blocks are valid before the transition.
-/
theorem ScalarAreaWritable.transport
    {allocation laterAllocation : BlockAllocation}
    {sourceState : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    {target : FVarId}
    (writable : ScalarAreaWritable allocation sourceState memory target)
    (heapBelow :
      ∀ address object, sourceState.heap address = some object →
        address < allocation.sourceNext)
    (valid :
      ∀ address object, sourceState.heap address = some object →
        memory.validBlock (allocation.embedding address))
    (extension : allocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks laterMemory) :
    ScalarAreaWritable laterAllocation sourceState laterMemory target := by
  intro address object objectFields usizeFields scalarBytes read lookup payload
  rw [extension.toBlock_eq (heapBelow address object lookup)]
  exact
    (writable read lookup payload).ofAgreesAt
      (preservation.agrees _ (valid address object lookup))

namespace LocatedEntryRelation

section ExistsScalarSetInternalStep

variable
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

include moduleName declarationNames output resolved runtimeBoundary runtimeHeader main certified

section InternalSetterSteps

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {sourceJoins : JoinEnv}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (emittedProgram :
      Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    (setters :
      DataSetterRuntimeHeaderClight.SetterBoundaryCertificate
        LP64ClightContext.context runtimeHeader
        Program.GeneratedMainInlineHeader.identifiers
        ConstructorSetter.identifiers)

include environment emittedProgram composites_eq setters

/--
The step of `sset objectId[wordIndex, offset] : type := valueId; next` for every result relation,
when the runtime header of the checked program defines the integer setters as Clight1 functions:
from a located entry of the `sset` at which the scalar area of the object `objectId` names is
writable, with a typed source state and a source step from `sourceState` to `laterState`, the
generated call of `lean_ctor_set_<type>` on the object, the byte offset `8 * wordIndex + offset`
and the value runs the setter's body, which stores the value at byte
`8 + 8 * wordIndex + offset` of the object's block and returns, from `targetMemory` to a memory
`laterMemory` in an extended world `laterAllocation` at which `next` has a located entry at
`laterState`. The step carries the scalar readback relation
`EmbeddedConstructorScalarHeapRelation`, keeps the scalar area writable and the source state
typed, and keeps every block set `reserved` that the world avoids and that is valid in
`targetMemory` (the store goes only into the object's block, and the call keeps every valid
block), and keeps `CountsReady` at every headroom (the store is past the count word); every
further entry premise kept by the store (`KeepsReplaceStore`) and by target-only activity
preserving every existing block (`KeepsPreserveTarget`) holds at `laterAllocation`, `laterState`
and `laterMemory` if it holds at the start; and every recursive simulation of `next` from that
entry, for any result relation, extends to one of the `sset` from the original entry.

`environment`, `emittedProgram`, `composites_eq`, `setters`, `integer`, `littleEndian`,
`offsetFit` and `aligned` are as in `scalarSetInternalRecursive`.

Both located entries are anchored at the same lexical root `root` and the same Clight tail
`clightTail`, both arbitrary.
-/
theorem exists_scalarSetInternalStepFilled
    (littleEndian : primitives.byteOrder = .little)
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {next : Code .impure}
    (integer :
      ∀ {fieldType : ScalarFieldType}, fieldType.supported.expr = type →
        (DataSetterRuntimeHeaderClight.scalarSetIdentifier?
          ConstructorSetter.identifiers fieldType).isSome)
    (offsetFit : 8 * wordIndex + offset < UInt32.size)
    (aligned :
      Int.ofNat (8 + 8 * wordIndex + offset) %
          ScalarSetRuntimeLayer.storeAlignment type =
        0)
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : Runtime.State}
    {sourceObject sourceValue : Runtime.Value}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.sset objectId wordIndex offset valueId type next) clightTail root)
    (writable : ScalarAreaWritable allocation sourceState targetMemory objectId)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (objectRead :
      (Runtime.model primitives).read sourceState objectId = some sourceObject)
    (valueRead :
      (Runtime.model primitives).read sourceState valueId = some sourceValue)
    (setStep :
      (Runtime.model primitives).scalarSet sourceObject wordIndex offset
        sourceValue type sourceState laterState) :
    ∃ laterAllocation laterMemory,
      allocation.Extends laterAllocation ∧
        LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps laterAllocation
          laterMemory sourceJoins laterState next clightTail root ∧
        FillsSlots objectId (ScalarMask.scalar offset type) allocation sourceState targetMemory
          laterAllocation laterState laterMemory ∧
        (EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
            targetMemory →
          EmbeddedConstructorScalarHeapRelation laterAllocation.embedding laterState.heap
            laterMemory) ∧
        ScalarAreaWritable laterAllocation laterState laterMemory objectId ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          (∀ block, reserved block → targetMemory.validBlock block) →
          targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
        (∀ {headroom : Nat}, CountsReady headroom allocation sourceState targetMemory →
          CountsReady headroom laterAllocation laterState laterMemory) ∧
        (∀ premise, KeepsReplaceStore premise → KeepsPreserveTarget premise →
          premise allocation sourceState targetMemory →
          premise laterAllocation laterState laterMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program runtime) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program runtime) lowered.function
              executionContinuation targetLocals targetTemps laterMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program runtime) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState
                (.sset objectId wordIndex offset valueId type next)
                sourceResult clightTail) := by
  have littleStep :
      CertiLean.Runtime.ScalarSet .little sourceObject wordIndex offset
        sourceValue type sourceState laterState := by
    rw [← littleEndian]
    exact setStep
  obtain ⟨address, object, objectFields, usizeFields, scalarBytes, scalar,
      bytes, rfl, rfl, lookup, payload, index, typeMatch, stored, bound,
      rfl⟩ := littleStep.exists_constructor
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have objectInScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  have valueInScope : lexicalEntry.scope.variables valueId := by
    cases lexicalEntry.ready
    assumption
  let objectCapture :=
    lexicalEntry.capturedReads.capture objectInScope objectRead
  let valueCapture :=
    lexicalEntry.capturedReads.capture valueInScope valueRead
  obtain ⟨supported, objectExpression, offsetExpression, valueExpression,
      childStatements, type_eq, objectEmission, offsetEmission,
      valueEmission, childEmission, updateEmission, parentEmission⟩ :=
    located.entry.emissionReady.scalarSet
  subst type_eq
  have objectExpression_eq :
      objectExpression =
        .local objectCapture.sourceName objectCapture.sourceSurfaceType :=
    Except.ok.inj (objectEmission.symm.trans objectCapture.argumentEmission)
  subst objectExpression
  have valueExpression_eq :
      valueExpression =
        .local valueCapture.sourceName valueCapture.sourceSurfaceType :=
    Except.ok.inj (valueEmission.symm.trans valueCapture.argumentEmission)
  subst valueExpression
  obtain ⟨identifier, resolvedIdentifier⟩ :=
    Option.isSome_iff_exists.mp (integer rfl)
  have identifier_eq :
      LP64ClightContext.context.identifier supported.update =
        some identifier :=
    setters.scalarSetIdentifier_eq resolvedIdentifier
  have compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  let objectLocal := objectCapture.toCapturedLocalRead (primitives := primitives)
  let valueLocal := valueCapture.toCapturedLocalRead (primitives := primitives)
  let lowering :=
    CertiLean.EmitC.ScalarSet.loweringCertificate_of_emission compatibility
      identifier_eq objectLocal valueLocal wordIndex offset offsetExpression
      offsetEmission
  have offsetExpression_eq :
      offsetExpression = lowering.offsetExpression :=
    Except.ok.inj (offsetEmission.symm.trans lowering.offsetEmission)
  rcases lexicalEntry.objectRepresentationsReady.scalarSet_object with
    ⟨sourceType, sourceTypeLookup, sourceObjectType⟩
  have objectType : objectLocal.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType objectCapture.argumentEmission
      sourceTypeLookup sourceObjectType
  have typed : scalar.impureType = supported.supported.expr := typeMatch
  have valueLocalType :
      directContext.localType valueId = some supported.supported.expr := by
    rw [sourceTyped.localType_of_scalar valueRead, typed]
  have valueEmbedded :
      EmbeddedValueRelation allocation.embedding (.scalar scalar)
        valueCapture.targetValue :=
    valueCapture.valueRelated
  have valueRelated := valueEmbedded.representation
  have canonical := ValueRelation.canonical_clightValueType valueRelated typed
  have evaluates :=
    scalarSetArguments_evaluate lowering objectType offsetFit
      (valueLocal.scalarFieldType_typeOf valueLocalType) canonical
  have objectRelated :
      EmbeddedValueRelation allocation.embedding (.heap address)
        objectCapture.targetValue :=
    objectCapture.valueRelated
  have objectTarget :
      objectCapture.targetValue =
        .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp objectRelated).2
  have size :
      Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk supported) =
        bytes.length := by
    rw [← Memory.encode_length _ valueCapture.targetValue,
      ValueRelation.encode_storedBytes valueRelated typed stored]
    simp [Memory.injectBytes]
  have access :
      targetMemory.validAccess (ScalarSetRuntimeLayer.valueChunk supported)
          (allocation.embedding address)
          (Int.ofNat (8 + (8 * wordIndex + offset))) .writable =
        true := by
    have position :
        8 + 8 * objectFields.length + (8 * usizeFields.length + offset) =
          8 + (8 * wordIndex + offset) := by
      omega
    have alignedAt :
        Int.ofNat (8 + (8 * wordIndex + offset)) %
            Memory.chunkAlignment
              (ScalarSetRuntimeLayer.valueChunk supported) =
          0 := by
      rw [← ScalarSetRuntimeLayer.storeAlignment_supported, ← Nat.add_assoc]
      exact aligned
    rw [← position]
    exact
      writable objectRead lookup payload _ _
        (by unfold constructorScalarBytes; omega)
        (by
          rw [position]
          unfold Memory.aligned
          exact decide_eq_true alignedAt)
  obtain ⟨assigned, assignment, storedRelation, notLocal, storedMemory⟩ :=
    GeneratedFunctionStateRelation.exists_scalarSetStore
      (fieldType := supported) (target := valueCapture.targetValue)
      located.entry.invariant.state littleStep offsetFit access
  have blockCall :
      Direct.emitBasicBlock directContext
          (.sset objectId wordIndex offset valueId supported.supported.expr
            next) =
        .ok
          (.expression
            (.call
              (Direct.runtimeFunctionWithPrototype supported.update
                .void (CertiLean.EmitC.ScalarSet.surfaceParameters supported))
              [.local objectCapture.sourceName objectCapture.sourceSurfaceType,
                lowering.offsetExpression,
                .local valueCapture.sourceName valueCapture.sourceSurfaceType]
              .void) ::
            childStatements) := by
    rw [← offsetExpression_eq]
    simpa [Direct.runtimeCallWithPrototype,
      CertiLean.EmitC.ScalarSet.surfaceParameters,
      ScalarSetHeaderClight.scalarUpdateParameterTypes_eq] using
      parentEmission
  have member :
      (identifier,
        .function (.internal (Clight1Header.scalarSetFunction
          ConstructorSetter.identifiers
          (ScalarSetHeaderClight.clightValueType supported)))) ∈
        program.input.definitions := by
    rw [environment.checkedProgramInput]
    exact certified.headerDefinition_mem
      (setters.scalarSetMember resolvedIdentifier)
  have localAbsent : targetLocals identifier = none :=
    located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
      (environment.functionNames.runtimeIdentifierAbsent
        supported.update identifier
        (ScalarSetFunctionNames.generatedNameSeparation supported)
        identifier_eq))
  have valid : targetMemory.validBlock (allocation.embedding address) :=
    located.entry.invariant.state.runtime.heapBlockValid lookup
  have argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) targetLocals
        targetTemps targetMemory lowering.clightArguments
        [ConstructorSetter.identifiers.projection.objectPointerType,
          ProjectionHeaderClight.uint32Type,
          ScalarSetHeaderClight.clightValueType supported]
        [.pointer (allocation.embedding address) Offset.zero,
          constructorNaturalValue (8 * wordIndex + offset),
          valueCapture.targetValue] := by
    rw [← objectTarget]
    exact evaluates
  have childLocatedOf :=
    fun {laterAllocation : BlockAllocation} {laterMemory : Memory.State}
        (extension : allocation.Extends laterAllocation)
        (preservation : assigned.PreservesExistingBlocks laterMemory)
        (laterRelation :
          GeneratedFunctionStateRelation projectionIds program.composites
            targetLocals laterAllocation
            (sourceState.replaceObject address
              (object.withScalarBytes offset bytes))
            laterMemory) =>
      located.afterSetter laterRelation
        (fun lexicalEntry =>
          lexicalEntry.scalarSetNext
            ((lexicalEntry.capturedReads.afterStore (by intro _; rfl) storedMemory
                notLocal).transport
              storedRelation.callerLocals extension preservation))
        (fun ready => ready.scalarSet_next)
        (fun ready => ready.mapCurrent fun ⟨ready⟩ => ⟨ready.scalarSet_next⟩)
        DeclaredLocals.scalarSetNext (by simp only [Direct.emitJoinPoints])
        blockCall childEmission lowering.lowerFunction lowering.lowerArguments
  obtain ⟨traces, finalMemory, callSteps, preservation⟩ :=
    scalarSetCall_steps program runtime emittedProgram composites_eq member
      (caller := lowered.function) localAbsent argumentEvaluation valid
      offsetFit canonical assignment
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
    storedRelation.preserveTarget preservation
  have heapBelow :
      ∀ laterAddress laterObject,
        (sourceState.replaceObject address
            (object.withScalarBytes offset bytes)).heap laterAddress =
          some laterObject →
        laterAddress < allocation.sourceNext :=
    fun _ _ laterLookup => storedRelation.runtime.heapAddressBelow laterLookup
  have heapValid :
      ∀ laterAddress laterObject,
        (sourceState.replaceObject address
            (object.withScalarBytes offset bytes)).heap laterAddress =
          some laterObject →
        assigned.validBlock (allocation.embedding laterAddress) :=
    fun _ _ laterLookup => storedRelation.runtime.heapBlockValid laterLookup
  have storeFrame :
      ∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
        targetMemory.PreservesReservedBlocks reserved assigned :=
    fun reserved avoids =>
      Memory.State.PreservesReservedBlocks.store
        (avoids address
          (located.entry.invariant.state.runtime.heapAddressBelow lookup))
        storedMemory
  refine
    ⟨laterAllocation, finalMemory, extension,
      childLocatedOf extension preservation laterRelation,
      fun _ _ partialReads =>
        (partialReads.scalarSet objectRead (fun _ _ otherLookup =>
              located.entry.invariant.state.runtime.heapAddressBelow otherLookup)
            littleStep rfl valueRelated offsetFit assignment).transport
          heapBelow heapValid extension preservation,
      fun scalars =>
        (EmbeddedConstructorScalarHeapRelation.ofScalarSet scalars
            (fun _ _ otherLookup =>
              located.entry.invariant.state.runtime.heapAddressBelow otherLookup)
            littleStep rfl valueRelated offsetFit assignment).transport
          heapBelow heapValid extension preservation,
      ScalarAreaWritable.transport
        (writable.replaceObject_withScalarBytes lookup payload bound
          storedMemory)
        heapBelow heapValid extension preservation,
      sourceTyped.ofReads fun _ => rfl,
      fun reserved avoids valid =>
        (storeFrame reserved avoids).trans
          (preservation.preservesReservedBlocks fun block member => by
            have frontier := (storeFrame reserved avoids).frontierMonotone
            have validBefore := valid block member
            unfold Memory.State.validBlock at validBefore ⊢
            omega),
      fun counts =>
        (counts.replaceObject_store located.entry.invariant.state.runtime lookup
            (by rw [withScalarBytes_header]) (by rw [Int.ofNat_eq_natCast]; omega)
            storedMemory).preserveTarget
          storedRelation.runtime extension preservation,
      fun _ keepsStore keepsPreserve holds =>
        keepsPreserve storedRelation.runtime extension preservation
          (keepsStore located.entry.invariant.state.runtime lookup
            (by rw [withScalarBytes_header]) ⟨_, _, _, withScalarBytes_payload object payload bound⟩
            (by rw [Int.ofNat_eq_natCast]; omega) storedMemory holds),
      ?_⟩
  intro resultRelation sourceResult child
  have childStatements_eq :
      childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have statementSteps :=
    callSteps
      (.sequence
        (Clight.Statement.sourceSeq (child.simulation.clightStatements ++ clightTail))
        executionContinuation)
  rw [← scalarSetFunctionType_lp64] at statementSteps
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.scalarSet objectRead valueRead setStep child.simulation.sourceExecution) blockCall
      (SemanticBridge.lower_void_call LP64ClightContext.context loweringState
        loweringState loweringState _ _ _ _ lowering.lowerFunction
        lowering.lowerArguments)
      statementSteps (by intro equality; cases equality)⟩

/-- Project the scalar setter step for callers that need only complete scalar heaps. -/
theorem exists_scalarSetInternalStep
    (littleEndian : primitives.byteOrder = .little)
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {next : Code .impure}
    (integer :
      ∀ {fieldType : ScalarFieldType}, fieldType.supported.expr = type →
        (DataSetterRuntimeHeaderClight.scalarSetIdentifier?
          ConstructorSetter.identifiers fieldType).isSome)
    (offsetFit : 8 * wordIndex + offset < UInt32.size)
    (aligned :
      Int.ofNat (8 + 8 * wordIndex + offset) %
          ScalarSetRuntimeLayer.storeAlignment type =
        0)
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : Runtime.State}
    {sourceObject sourceValue : Runtime.Value}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.sset objectId wordIndex offset valueId type next) clightTail root)
    (writable : ScalarAreaWritable allocation sourceState targetMemory objectId)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (objectRead :
      (Runtime.model primitives).read sourceState objectId = some sourceObject)
    (valueRead :
      (Runtime.model primitives).read sourceState valueId = some sourceValue)
    (setStep :
      (Runtime.model primitives).scalarSet sourceObject wordIndex offset
        sourceValue type sourceState laterState) :
    ∃ laterAllocation laterMemory,
      allocation.Extends laterAllocation ∧
        LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps laterAllocation
          laterMemory sourceJoins laterState next clightTail root ∧
        (EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
            targetMemory →
          EmbeddedConstructorScalarHeapRelation laterAllocation.embedding laterState.heap
            laterMemory) ∧
        ScalarAreaWritable laterAllocation laterState laterMemory objectId ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          (∀ block, reserved block → targetMemory.validBlock block) →
          targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
        (∀ {headroom : Nat}, CountsReady headroom allocation sourceState targetMemory →
          CountsReady headroom laterAllocation laterState laterMemory) ∧
        (∀ premise, KeepsReplaceStore premise → KeepsPreserveTarget premise →
          premise allocation sourceState targetMemory →
          premise laterAllocation laterState laterMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program runtime) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program runtime) lowered.function
              executionContinuation targetLocals targetTemps laterMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program runtime) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState
                (.sset objectId wordIndex offset valueId type next)
                sourceResult clightTail) := by
  obtain ⟨a, b, e, l, _, rest⟩ :=
    exists_scalarSetInternalStepFilled (executionContinuation := executionContinuation)
      environment emittedProgram composites_eq setters littleEndian integer offsetFit aligned located writable sourceTyped objectRead valueRead setStep
  exact ⟨a, b, e, l, rest⟩

/--
The step of `uset objectId[index] := valueId; next` for every result relation, when the runtime
header of the checked program defines the setters as Clight1 functions: from a located entry of
the `uset` at which the scalar area of the object `objectId` names is writable, with a typed
source state and a source step from `sourceState` to `laterState`, the generated call of
`lean_ctor_set_usize` on the object, the index and the value runs the setter's body, which
stores the value at byte `8 + 8 * index` of the object's block and returns, from `targetMemory`
to a memory `laterMemory` in an extended world `laterAllocation` at which `next` has a located entry
at `laterState`. The step carries the scalar readback relation
`EmbeddedConstructorScalarHeapRelation`, keeps the scalar area writable and the source state
typed, and keeps every block set `reserved` that the world avoids and that is valid in
`targetMemory`, and keeps `CountsReady` at every headroom (the store is past the count word);
every further entry premise kept by the store (`KeepsReplaceStore`) and by target-only activity
preserving every existing block (`KeepsPreserveTarget`) holds at `laterAllocation`, `laterState`
and `laterMemory` if it holds at the start; and every recursive simulation of `next` from that
entry, for any result relation, extends to one of the `uset` from the original entry.

`environment`, `emittedProgram`, `composites_eq`, `setters` and `indexFit` are as in
`usizeSetInternalRecursive`.

Both located entries are anchored at the same lexical root `root` and the same Clight tail
`clightTail`, both arbitrary.
-/
theorem exists_usizeSetInternalStepFilled
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    (indexFit : index < UInt32.size)
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : Runtime.State}
    {sourceObject sourceValue : Runtime.Value}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.uset objectId index valueId next) clightTail root)
    (writable : ScalarAreaWritable allocation sourceState targetMemory objectId)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (objectRead :
      (Runtime.model primitives).read sourceState objectId = some sourceObject)
    (valueRead :
      (Runtime.model primitives).read sourceState valueId = some sourceValue)
    (setStep :
      (Runtime.model primitives).usizeSet sourceObject index sourceValue
        sourceState laterState) :
    ∃ laterAllocation laterMemory,
      allocation.Extends laterAllocation ∧
        LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps laterAllocation
          laterMemory sourceJoins laterState next clightTail root ∧
        FillsSlots objectId (ScalarMask.usize index) allocation sourceState targetMemory
          laterAllocation laterState laterMemory ∧
        (EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
            targetMemory →
          EmbeddedConstructorScalarHeapRelation laterAllocation.embedding laterState.heap
            laterMemory) ∧
        ScalarAreaWritable laterAllocation laterState laterMemory objectId ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          (∀ block, reserved block → targetMemory.validBlock block) →
          targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
        (∀ {headroom : Nat}, CountsReady headroom allocation sourceState targetMemory →
          CountsReady headroom laterAllocation laterState laterMemory) ∧
        (∀ premise, KeepsReplaceStore premise → KeepsPreserveTarget premise →
          premise allocation sourceState targetMemory →
          premise laterAllocation laterState laterMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program runtime) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program runtime) lowered.function
              executionContinuation targetLocals targetTemps laterMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program runtime) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState (.uset objectId index valueId next)
                sourceResult clightTail) := by
  have runtimeStep :
      CertiLean.Runtime.USizeSet sourceObject index sourceValue sourceState
        laterState :=
    setStep
  obtain ⟨address, object, objectFields, usizeFields, scalarBytes, word,
      rfl, rfl, lookup, payload, base, inBounds, rfl⟩ :
      ∃ (address : CertiLean.Runtime.Address)
        (object : CertiLean.Runtime.HeapObject)
        (objectFields : List CertiLean.Runtime.Value)
        (usizeFields : List UInt64)
        (scalarBytes : List UInt8)
        (word : UInt64),
        sourceObject = .heap address ∧
          sourceValue = .scalar (.usize word) ∧
          sourceState.heap address = some object ∧
          object.payload =
            .constructor objectFields usizeFields scalarBytes ∧
          objectFields.length ≤ index ∧
          index - objectFields.length < usizeFields.length ∧
          laterState =
            sourceState.replaceObject address
              (object.withUSizeField (index - objectFields.length) word) := by
    cases runtimeStep with
    | constructor lookup payload base inBounds =>
        exact
          ⟨_, _, _, _, _, _, rfl, rfl, lookup, payload, base, inBounds, rfl⟩
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have objectInScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  have valueInScope : lexicalEntry.scope.variables valueId := by
    cases lexicalEntry.ready
    assumption
  let objectCapture :=
    lexicalEntry.capturedReads.capture objectInScope objectRead
  let valueCapture :=
    lexicalEntry.capturedReads.capture valueInScope valueRead
  obtain ⟨objectExpression, indexExpression, valueExpression, childStatements,
      objectEmission, indexEmission, valueEmission, childEmission,
      parentEmission⟩ :=
    located.entry.emissionReady.usizeSet
  have objectExpression_eq :
      objectExpression =
        .local objectCapture.sourceName objectCapture.sourceSurfaceType :=
    Except.ok.inj (objectEmission.symm.trans objectCapture.argumentEmission)
  subst objectExpression
  have valueExpression_eq :
      valueExpression =
        .local valueCapture.sourceName valueCapture.sourceSurfaceType :=
    Except.ok.inj (valueEmission.symm.trans valueCapture.argumentEmission)
  subst valueExpression
  have identifier_eq :
      LP64ClightContext.context.identifier USizeSetHeaderClight.name =
        some ConstructorSetter.identifiers.usizeSet :=
    setters.usizeSetIdentifier_eq
  have compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  let objectLocal := objectCapture.toCapturedLocalRead (primitives := primitives)
  let valueLocal := valueCapture.toCapturedLocalRead (primitives := primitives)
  let lowering :=
    CertiLean.EmitC.USizeSet.loweringCertificate_of_emission compatibility
      identifier_eq objectLocal valueLocal index indexExpression indexEmission
  have indexExpression_eq :
      indexExpression = lowering.indexExpression :=
    Except.ok.inj (indexEmission.symm.trans lowering.indexEmission)
  rcases lexicalEntry.objectRepresentationsReady.usizeSet_object with
    ⟨sourceType, sourceTypeLookup, sourceObjectType⟩
  have objectType : objectLocal.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType objectCapture.argumentEmission
      sourceTypeLookup sourceObjectType
  have valueLocalType :
      directContext.localType valueId = some SupportedType.usize.expr := by
    rw [sourceTyped.localType_of_scalar valueRead]
    rfl
  have valueEmbedded :
      EmbeddedValueRelation allocation.embedding (.scalar (.usize word))
        valueCapture.targetValue :=
    valueCapture.valueRelated
  have valueTarget : valueCapture.targetValue = .long word :=
    ValueRelation.target_unique valueEmbedded.representation
      (ValueRelation.usize word)
  have evaluates :=
    usizeSetArguments_evaluate lowering objectType
      (Nat.lt_of_lt_of_le
        (UInt32.toNat_ofNat_of_lt' indexFit ▸ (UInt32.ofNat index).toBitVec.isLt :
          index < 2 ^ 32)
        (Nat.pow_le_pow_right (by decide) (by decide)))
      (valueLocal.usizeType_typeOf valueLocalType) valueTarget
  have objectRelated :
      EmbeddedValueRelation allocation.embedding (.heap address)
        objectCapture.targetValue :=
    objectCapture.valueRelated
  have objectTarget :
      objectCapture.targetValue =
        .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp objectRelated).2
  have access :
      targetMemory.validAccess .int64 (allocation.embedding address)
          (Int.ofNat (8 + 8 * index)) .writable =
        true := by
    have position :
        8 + 8 * objectFields.length + 8 * (index - objectFields.length) =
          8 + 8 * index := by
      omega
    rw [← position]
    exact
      writable objectRead lookup payload .int64 _
        (by
          show 8 * (index - objectFields.length) + 8 ≤
            8 * usizeFields.length + scalarBytes.length
          omega)
        (by
          rw [position]
          unfold Memory.aligned
          have divisible : Int.ofNat (8 + 8 * index) % 8 = 0 := by
            rw [Int.ofNat_eq_natCast]
            omega
          exact decide_eq_true divisible)
  obtain ⟨assigned, assignment, storedRelation, notLocal, storedMemory⟩ :=
    GeneratedFunctionStateRelation.exists_usizeSetStore
      located.entry.invariant.state runtimeStep indexFit access
  have blockCall :
      Direct.emitBasicBlock directContext (.uset objectId index valueId next) =
        .ok
          (.expression
            (.call
              (Direct.runtimeFunctionWithPrototype USizeSetHeaderClight.name
                .void CertiLean.EmitC.USizeSet.surfaceParameters)
              [.local objectCapture.sourceName objectCapture.sourceSurfaceType,
                lowering.indexExpression,
                .local valueCapture.sourceName valueCapture.sourceSurfaceType]
              .void) ::
            childStatements) := by
    rw [← indexExpression_eq]
    simpa [Direct.runtimeCallWithPrototype, USizeSetHeaderClight.name,
      CertiLean.EmitC.USizeSet.surfaceParameters] using parentEmission
  have member :
      (ConstructorSetter.identifiers.usizeSet,
        .function (.internal
          (Clight1Header.usizeSetFunction ConstructorSetter.identifiers))) ∈
        program.input.definitions := by
    rw [environment.checkedProgramInput]
    exact certified.headerDefinition_mem setters.usizeSetMember
  have localAbsent :
      targetLocals ConstructorSetter.identifiers.usizeSet = none :=
    located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
      (environment.functionNames.runtimeIdentifierAbsent
        USizeSetHeaderClight.name ConstructorSetter.identifiers.usizeSet
        USizeSetFunctionNames.generatedNameSeparation identifier_eq))
  have valid : targetMemory.validBlock (allocation.embedding address) :=
    located.entry.invariant.state.runtime.heapBlockValid lookup
  have argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) targetLocals
        targetTemps targetMemory lowering.clightArguments
        [ConstructorSetter.identifiers.projection.objectPointerType,
          ProjectionHeaderClight.uint32Type,
          ProjectionHeaderClight.uint64Type]
        [.pointer (allocation.embedding address) Offset.zero,
          constructorNaturalValue index, .long word] := by
    rw [← objectTarget, ← valueTarget]
    exact evaluates
  have childLocatedOf :=
    fun {laterAllocation : BlockAllocation} {laterMemory : Memory.State}
        (extension : allocation.Extends laterAllocation)
        (preservation : assigned.PreservesExistingBlocks laterMemory)
        (laterRelation :
          GeneratedFunctionStateRelation projectionIds program.composites
            targetLocals laterAllocation
            (sourceState.replaceObject address
              (object.withUSizeField (index - objectFields.length) word))
            laterMemory) =>
      located.afterSetter laterRelation
        (fun lexicalEntry =>
          lexicalEntry.usizeSetNext
            ((lexicalEntry.capturedReads.afterStore (by intro _; rfl) storedMemory
                notLocal).transport
              storedRelation.callerLocals extension preservation))
        (fun ready => ready.usizeSet_next)
        (fun ready => ready.mapCurrent fun ⟨ready⟩ => ⟨ready.usizeSet_next⟩)
        DeclaredLocals.usizeSetNext (by simp only [Direct.emitJoinPoints])
        blockCall childEmission lowering.lowerFunction lowering.lowerArguments
  obtain ⟨traces, finalMemory, callSteps, preservation⟩ :=
    usizeSetCall_steps program runtime emittedProgram composites_eq member
      (caller := lowered.function) localAbsent argumentEvaluation valid
      indexFit trivial assignment
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
    storedRelation.preserveTarget preservation
  have heapBelow :
      ∀ laterAddress laterObject,
        (sourceState.replaceObject address
            (object.withUSizeField (index - objectFields.length) word)).heap
            laterAddress =
          some laterObject →
        laterAddress < allocation.sourceNext :=
    fun _ _ laterLookup => storedRelation.runtime.heapAddressBelow laterLookup
  have heapValid :
      ∀ laterAddress laterObject,
        (sourceState.replaceObject address
            (object.withUSizeField (index - objectFields.length) word)).heap
            laterAddress =
          some laterObject →
        assigned.validBlock (allocation.embedding laterAddress) :=
    fun _ _ laterLookup => storedRelation.runtime.heapBlockValid laterLookup
  have storeFrame :
      ∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
        targetMemory.PreservesReservedBlocks reserved assigned :=
    fun reserved avoids =>
      Memory.State.PreservesReservedBlocks.store
        (avoids address
          (located.entry.invariant.state.runtime.heapAddressBelow lookup))
        storedMemory
  refine
    ⟨laterAllocation, finalMemory, extension,
      childLocatedOf extension preservation laterRelation,
      fun _ _ partialReads =>
        (partialReads.usizeSet objectRead (fun _ _ otherLookup =>
              located.entry.invariant.state.runtime.heapAddressBelow otherLookup)
            runtimeStep indexFit assignment).transport
          heapBelow heapValid extension preservation,
      fun scalars =>
        (EmbeddedConstructorScalarHeapRelation.ofUSizeSet scalars
            (fun _ _ otherLookup =>
              located.entry.invariant.state.runtime.heapAddressBelow otherLookup)
            runtimeStep indexFit assignment).transport
          heapBelow heapValid extension preservation,
      ScalarAreaWritable.transport
        (writable.replaceObject_withUSizeField lookup payload storedMemory)
        heapBelow heapValid extension preservation,
      sourceTyped.ofReads fun _ => rfl,
      fun reserved avoids valid =>
        (storeFrame reserved avoids).trans
          (preservation.preservesReservedBlocks fun block member => by
            have frontier := (storeFrame reserved avoids).frontierMonotone
            have validBefore := valid block member
            unfold Memory.State.validBlock at validBefore ⊢
            omega),
      fun counts =>
        (counts.replaceObject_store located.entry.invariant.state.runtime lookup
            (by rw [withUSizeField_header])
            (by rw [Int.ofNat_eq_natCast]; omega) storedMemory).preserveTarget
          storedRelation.runtime extension preservation,
      fun _ keepsStore keepsPreserve holds =>
        keepsPreserve storedRelation.runtime extension preservation
          (keepsStore located.entry.invariant.state.runtime lookup
            (by rw [withUSizeField_header]) ⟨_, _, _, withUSizeField_payload object payload _ _⟩
            (by rw [Int.ofNat_eq_natCast]; omega) storedMemory holds),
      ?_⟩
  intro resultRelation sourceResult child
  have childStatements_eq :
      childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have statementSteps :=
    callSteps
      (.sequence
        (Clight.Statement.sourceSeq (child.simulation.clightStatements ++ clightTail))
        executionContinuation)
  rw [← usizeSetFunctionType_lp64] at statementSteps
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.usizeSet objectRead valueRead setStep child.simulation.sourceExecution) blockCall
      (SemanticBridge.lower_void_call LP64ClightContext.context loweringState
        loweringState loweringState _ _ _ _ lowering.lowerFunction
        lowering.lowerArguments)
      statementSteps (by intro equality; cases equality)⟩

/-- Project the `USize` setter step for callers that need only complete scalar heaps. -/
theorem exists_usizeSetInternalStep
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    (indexFit : index < UInt32.size)
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceState laterState : Runtime.State}
    {sourceObject sourceValue : Runtime.Value}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState
        (.uset objectId index valueId next) clightTail root)
    (writable : ScalarAreaWritable allocation sourceState targetMemory objectId)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (objectRead :
      (Runtime.model primitives).read sourceState objectId = some sourceObject)
    (valueRead :
      (Runtime.model primitives).read sourceState valueId = some sourceValue)
    (setStep :
      (Runtime.model primitives).usizeSet sourceObject index sourceValue
        sourceState laterState) :
    ∃ laterAllocation laterMemory,
      allocation.Extends laterAllocation ∧
        LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable
          functionContinuation loweringState targetLocals targetTemps laterAllocation
          laterMemory sourceJoins laterState next clightTail root ∧
        (EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
            targetMemory →
          EmbeddedConstructorScalarHeapRelation laterAllocation.embedding laterState.heap
            laterMemory) ∧
        ScalarAreaWritable laterAllocation laterState laterMemory objectId ∧
        SourceStateTyped directContext laterState ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          (∀ block, reserved block → targetMemory.validBlock block) →
          targetMemory.PreservesReservedBlocks reserved laterMemory) ∧
        (∀ {headroom : Nat}, CountsReady headroom allocation sourceState targetMemory →
          CountsReady headroom laterAllocation laterState laterMemory) ∧
        (∀ premise, KeepsReplaceStore premise → KeepsPreserveTarget premise →
          premise allocation sourceState targetMemory →
          premise laterAllocation laterState laterMemory) ∧
        ∀ {resultRelation :
            ExecResult (Runtime.model primitives) →
              ClightSemantics.State (clightModel program runtime) → Prop}
          {sourceResult : ExecResult (Runtime.model primitives)},
          RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
              directContext LP64ClightContext.context loweringState
              (Clight1FunctionEntry program runtime) lowered.function
              executionContinuation targetLocals targetTemps laterMemory
              sourceJoins laterState next sourceResult clightTail →
            Nonempty
              (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
                directContext LP64ClightContext.context loweringState
                (Clight1FunctionEntry program runtime) lowered.function
                executionContinuation targetLocals targetTemps targetMemory
                sourceJoins sourceState (.uset objectId index valueId next)
                sourceResult clightTail) := by
  obtain ⟨a, b, e, l, _, rest⟩ :=
    exists_usizeSetInternalStepFilled (executionContinuation := executionContinuation)
      environment emittedProgram composites_eq setters indexFit located writable sourceTyped objectRead valueRead setStep
  exact ⟨a, b, e, l, rest⟩

end InternalSetterSteps

/--
`sset objectId[wordIndex, offset] : type := valueId; next` extends a writable recursive simulation
(`WritableLocatedRecursiveWith frame readback`) of `next` for `objectId` to the `sset`, under the
same execution continuation and root frame, when the runtime header of the checked program defines
the integer setters as Clight1 functions. The step (`exists_scalarSetInternalStep`) is the
generated call of `lean_ctor_set_<type>` on the object, the byte offset `8 * wordIndex + offset`
and the value; the setter's body stores the value at byte `8 + 8 * wordIndex + offset` of the
object's block, which the `ScalarAreaWritable` premise makes writable, and returns. The call
keeps every block set that the world avoids and that is valid at the call, so it keeps the
reserved blocks of a root frame (`RootFrame.Preserves.ofAvoids`).


`environment` identifies the checked program, the function's compiler context
and its emitted names; `emittedProgram` and `composites_eq` are the premises of
`scalarSetCall_steps`; `setters` places the Clight1 setters in the runtime
header; `integer` states that every scalar field type whose Lean type is
`type` has a Clight1 setter there (an integer type: the float setters stay
external); `littleEndian` is the source byte order. `offsetFit`
and `aligned` are the conditions of `ScalarSetChain.scalarSet`.
-/
theorem scalarSetInternalRecursive
    {frame : Option RootFrame}
    {readback : Bool}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (emittedProgram :
      Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    (setters :
      DataSetterRuntimeHeaderClight.SetterBoundaryCertificate
        LP64ClightContext.context runtimeHeader
        Program.GeneratedMainInlineHeader.identifiers
        ConstructorSetter.identifiers)
    (littleEndian : primitives.byteOrder = .little)
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {next : Code .impure}
    (integer :
      ∀ {fieldType : ScalarFieldType}, fieldType.supported.expr = type →
        (DataSetterRuntimeHeaderClight.scalarSetIdentifier?
          ConstructorSetter.identifiers fieldType).isSome)
    (offsetFit : 8 * wordIndex + offset < UInt32.size)
    (aligned :
      Int.ofNat (8 + 8 * wordIndex + offset) %
          ScalarSetRuntimeLayer.storeAlignment type =
        0)
    (nextRecursive :
      WritableLocatedRecursiveWith frame readback program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult objectId next) :
    WritableLocatedRecursiveWith frame readback program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult objectId
      (.sset objectId wordIndex offset valueId type next) := by
  refine WritableLocatedRecursiveWith.intro ?_
  intro loweringState targetTemps allocation targetMemory sourceState premises located
    scalars writable sourceTyped rootExtension preserved sourceExecution
  obtain ⟨sourceObject, sourceValue, laterState, objectRead, valueRead,
      setStep, nextExecution⟩ :=
    (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  obtain ⟨_, _, extension, childLocated, laterScalars, laterWritable, laterTyped, callFrame, -, -,
      extend⟩ :=
    exists_scalarSetInternalStep (executionContinuation := executionContinuation)
      environment emittedProgram composites_eq setters littleEndian integer offsetFit
      aligned located writable sourceTyped objectRead valueRead setStep
  obtain ⟨child⟩ :=
    WritableLocatedRecursiveWith.elim nextRecursive premises childLocated
      (fun readback_eq => laterScalars (scalars readback_eq)) laterWritable laterTyped
      (rootExtension.trans extension)
      (RootFrame.Preserves.ofAvoids premises rootExtension preserved callFrame) nextExecution
  exact extend child

/--
`uset objectId[index] := valueId; next` extends a writable recursive simulation
(`WritableLocatedRecursiveWith frame readback`) of `next` for `objectId` to the `uset`, under the
same execution continuation and root frame, when the runtime header of the checked program defines
the setters as Clight1 functions. The step (`exists_usizeSetInternalStep`) is the generated call
of `lean_ctor_set_usize` on the object, the index and the value; the setter's body stores the
value at byte `8 + 8 * index` of the object's block, which the `ScalarAreaWritable` premise makes
writable, and returns. The call keeps every block set that the world avoids and that is valid at
the call, so it keeps the reserved blocks of a root frame (`RootFrame.Preserves.ofAvoids`).


`environment` identifies the checked program, the function's compiler context
and its emitted names; `emittedProgram` and `composites_eq` are the premises of
`usizeSetCall_steps`; `setters` places the Clight1 setters in the runtime
header. `indexFit` is the condition of `ScalarSetChain.usizeSet`.
-/
theorem usizeSetInternalRecursive
    {frame : Option RootFrame}
    {readback : Bool}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (emittedProgram :
      Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    (setters :
      DataSetterRuntimeHeaderClight.SetterBoundaryCertificate
        LP64ClightContext.context runtimeHeader
        Program.GeneratedMainInlineHeader.identifiers
        ConstructorSetter.identifiers)
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    (indexFit : index < UInt32.size)
    (nextRecursive :
      WritableLocatedRecursiveWith frame readback program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult objectId next) :
    WritableLocatedRecursiveWith frame readback program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult objectId
      (.uset objectId index valueId next) := by
  refine WritableLocatedRecursiveWith.intro ?_
  intro loweringState targetTemps allocation targetMemory sourceState premises located
    scalars writable sourceTyped rootExtension preserved sourceExecution
  obtain ⟨sourceObject, sourceValue, laterState, objectRead, valueRead,
      setStep, nextExecution⟩ :=
    (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp sourceExecution
  obtain ⟨_, _, extension, childLocated, laterScalars, laterWritable, laterTyped, callFrame, -, -,
      extend⟩ :=
    exists_usizeSetInternalStep (executionContinuation := executionContinuation)
      environment emittedProgram composites_eq setters indexFit located writable
      sourceTyped objectRead valueRead setStep
  obtain ⟨child⟩ :=
    WritableLocatedRecursiveWith.elim nextRecursive premises childLocated
      (fun readback_eq => laterScalars (scalars readback_eq)) laterWritable laterTyped
      (rootExtension.trans extension)
      (RootFrame.Preserves.ofAvoids premises rootExtension preserved callFrame) nextExecution
  exact extend child

end ExistsScalarSetInternalStep

end LocatedEntryRelation

/-- Two scalar field types with the same Lean type are equal. -/
theorem _root_.CertiLean.EmitC.Correspondence.ScalarFieldType.supported_expr_injective
    {first second : ScalarFieldType}
    (expr_eq : first.supported.expr = second.supported.expr) :
    first = second := by
  have names :
      some first.projection = some second.projection := by
    rw [← ScalarFieldType.projectionName_eq, ← ScalarFieldType.projectionName_eq,
      expr_eq]
  cases first <;> cases second <;>
    first
    | rfl
    | simp [ScalarFieldType.projection] at names

/--
`ScalarSetters program runtimeHeader`: how the generated calls of
`lean_ctor_set_<t>` and `lean_ctor_set_usize` of `program` run against
`runtimeHeader`.
-/
inductive ScalarSetters (program : CheckedProgram)
    (runtimeHeader : Program.HeaderBoundary) : Type where
  /--
  The header declares every scalar setter (`scalar`) and `lean_ctor_set_usize`
  (`usize`) as an external function.
  -/
  | external
      (scalar :
        ∀ fieldType : ScalarFieldType,
          ScalarSetHeaderClight.HeaderBoundaryCertificate
            LP64ClightContext.context runtimeHeader fieldType)
      (usize :
        USizeSetHeaderClight.HeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader)
  /--
  The header defines the integer setters and `lean_ctor_set_usize` as Clight1
  bodies at `ConstructorSetter.identifiers` (`setters`) and declares every
  scalar setter without a body there, `lean_ctor_set_float` and
  `lean_ctor_set_float32`, as an external function (`float`); the program
  keeps the transparent generated-main helpers (`emittedProgram`) and has the
  composites of the generated-main inline header (`composites_eq`).
  -/
  | internal
      (emittedProgram :
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites =
          Program.GeneratedMainInlineHeader.compositeEnvironment)
      (setters :
        DataSetterRuntimeHeaderClight.SetterBoundaryCertificate
          LP64ClightContext.context runtimeHeader
          Program.GeneratedMainInlineHeader.identifiers
          ConstructorSetter.identifiers)
      (float :
        ∀ fieldType : ScalarFieldType,
          DataSetterRuntimeHeaderClight.scalarSetIdentifier?
              ConstructorSetter.identifiers fieldType = none →
            ScalarSetHeaderClight.HeaderBoundaryCertificate
              LP64ClightContext.context runtimeHeader fieldType)

/--
The setter routes of a header built by `Clight1.RuntimeHeader.build`, which
declares every setter as an external function.
-/
noncomputable def ScalarSetters.ofBuild
    {program : CheckedProgram}
    {importedInitializationFunctions : List String}
    {runtimeHeader : Program.HeaderBoundary}
    (runtimeHeaderBuild :
      Clight1.RuntimeHeader.build LP64ClightContext.context
          importedInitializationFunctions =
        .ok runtimeHeader) :
    ScalarSetters program runtimeHeader :=
  .external
    (fun fieldType =>
      Classical.choice
        (Clight1.RuntimeHeader.externalBoundaryCertificate_of_build
          LP64ClightContext.context importedInitializationFunctions
          runtimeHeader (ScalarSetHeaderClight.spec _ fieldType)
          (ScalarSetHeaderClight.spec_mem_externalSpecs _ fieldType)
          runtimeHeaderBuild))
    (Classical.choice
      (Clight1.RuntimeHeader.externalBoundaryCertificate_of_build
        LP64ClightContext.context importedInitializationFunctions
        runtimeHeader (USizeSetHeaderClight.spec _)
        (USizeSetHeaderClight.spec_mem_externalSpecs _)
        runtimeHeaderBuild))

/--
The setter routes of a header built by `DataSetterRuntimeHeaderClight.build`,
which defines the integer and `size_t` setters as Clight1 bodies and declares
the float setters as external functions, for a program that keeps the
transparent generated-main helpers and has the composites of the
generated-main inline header.
-/
noncomputable def ScalarSetters.ofSetterBuild
    {program : CheckedProgram}
    {importedInitializationFunctions : List String}
    {runtimeHeader : Program.HeaderBoundary}
    (emittedProgram :
      Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    (runtimeHeaderBuild :
      DataSetterRuntimeHeaderClight.build LP64ClightContext.context
          importedInitializationFunctions =
        .ok runtimeHeader) :
    ScalarSetters program runtimeHeader :=
  .internal emittedProgram composites_eq
    (DataSetterRuntimeHeaderClight.setterBoundaryCertificate_of_build _ _ _ _ _
      Program.GeneratedMainInlineHeader.identifiers_eq
      ConstructorSetter.identifiers_eq runtimeHeaderBuild)
    (fun fieldType none_eq =>
      Classical.choice
        (DataSetterRuntimeHeaderClight.externalBoundaryCertificate_of_build
          LP64ClightContext.context importedInitializationFunctions
          runtimeHeader (ScalarSetHeaderClight.spec _ fieldType)
          (DataSetterRuntimeHeaderClight.floatSetSpec_mem_externalSpecs _
            (by
              cases fieldType <;>
                simp_all [DataSetterRuntimeHeaderClight.scalarSetIdentifier?]))
          runtimeHeaderBuild))

/--
At every root frame `frame` and readback flag `readback`, a writable recursive
simulation for `target` of `tail` (`WritableLocatedRecursiveWith frame readback`)
extends to one of every chain `code` of scalar setters on `target` followed by
`tail` (`ScalarSetChain`), under the same execution continuation, along the
setter routes `setters` of the runtime header: an external setter is run by the
scalar-setter layer that `runtime` includes
(`LocatedEntryRelation.scalarSetRecursive`, `.usizeSetRecursive`), a Clight1
setter by its body (`.scalarSetInternalRecursive`,
`.usizeSetInternalRecursive`). `ScalarSetters.ofBuild` supplies the routes of a
header built by `Clight1.RuntimeHeader.build`, `ScalarSetters.ofSetterBuild`
those of one built by `DataSetterRuntimeHeaderClight.build`. `environment` and
`littleEndian` are the premises of those steps. A `DataLocatedRecursive` tail
enters through `WritableLocatedRecursive.of_dataLocatedRecursive` (frame
`none`), a framed one through `WritableFramedLocatedRecursive.of_framed`
(`Heap/ScalarSet.lean`).
-/
theorem ScalarSetChain.writableRecursive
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
    {frame : Option RootFrame}
    {readback : Bool}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {target : FVarId}
    {tail code : Code .impure}
    (chain : ScalarSetChain target tail code)
    (tailRecursive :
      WritableLocatedRecursiveWith frame readback program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult target tail) :
    WritableLocatedRecursiveWith frame readback program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult target code := by
  induction chain with
  | nil => exact tailRecursive
  | @scalarSet wordIndex offset valueId type next offsetFit aligned _
      restRecursive =>
      cases setters with
      | external scalar _ =>
          exact
            LocatedEntryRelation.scalarSetRecursive (frame := frame) includes
              environment littleEndian (fun _ => scalar _) offsetFit aligned
              restRecursive
      | internal emittedProgram composites_eq certificate float =>
          by_cases integer :
              ∀ {fieldType : ScalarFieldType}, fieldType.supported.expr = type →
                (DataSetterRuntimeHeaderClight.scalarSetIdentifier?
                  ConstructorSetter.identifiers fieldType).isSome
          · exact
              LocatedEntryRelation.scalarSetInternalRecursive (frame := frame)
                environment emittedProgram composites_eq certificate littleEndian
                integer offsetFit aligned restRecursive
          · obtain ⟨floatType, floatType_eq, notInteger⟩ :
                ∃ fieldType : ScalarFieldType,
                  fieldType.supported.expr = type ∧
                    ¬ (DataSetterRuntimeHeaderClight.scalarSetIdentifier?
                      ConstructorSetter.identifiers fieldType).isSome := by
              apply Classical.byContradiction
              intro noFloat
              exact integer fun {fieldType} type_eq =>
                Classical.byContradiction fun notSome =>
                  noFloat ⟨fieldType, type_eq, notSome⟩
            exact
              LocatedEntryRelation.scalarSetRecursive (frame := frame) includes
                environment littleEndian
                (fun {fieldType} type_eq => by
                  obtain rfl :=
                    ScalarFieldType.supported_expr_injective
                      (type_eq.trans floatType_eq.symm)
                  exact
                    float fieldType
                      (Option.not_isSome_iff_eq_none.mp notInteger))
                offsetFit aligned restRecursive
  | usizeSet indexFit _ restRecursive =>
      cases setters with
      | external _ usize =>
          exact
            LocatedEntryRelation.usizeSetRecursive (frame := frame) includes
              environment usize indexFit restRecursive
      | internal emittedProgram composites_eq certificate _ =>
          exact
            LocatedEntryRelation.usizeSetInternalRecursive (frame := frame)
              environment emittedProgram composites_eq certificate indexFit
              restRecursive

end CertiLean.CompCert.V318.Concrete.Runtime
