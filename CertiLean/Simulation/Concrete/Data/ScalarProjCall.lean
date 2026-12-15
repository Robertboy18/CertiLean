/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Data.ScalarGet
import CertiLean.Simulation.Concrete.Data.ScalarSetCall
import CertiLean.Simulation.Concrete.Data.Proj

/-!
# The calls of the scalar getters on the concrete model

The emitter lowers `let y := sproj[n, k] x` to `y = lean_ctor_get_<T>(x, sizeof(void *) * n + k)`
and `let y := uproj[i] x` to `y = lean_ctor_get_usize(x, i)`. This module proves, on the concrete
LP64 CompCert 3.18 model and for every checked program:

* `GetterMembers`: the program contains the Clight1 getters of the generated-main inline header,
  and `GetterMembers.ofHeaderBoundary` derives it from the same certificates as
  `EmittedProgram.Certificate.ofHeaderBoundary`;
* `exists_scalarGetExecution`: on the object pointer `(block, 0)` of a valid block whose
  dereference at the field's Clight type at byte `8 + offset` is a value canonical for that type,
  `lean_ctor_get_<T>(o, offset)` has a complete execution returning that value, which preserves
  every existing block.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.Clight1.InternalExecution
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution (ids)

/--
`GetterMembers program`: the checked program `program` contains the Clight1 form of
`lean_ctor_get_<T>` at the identifier of every scalar field type and of `lean_ctor_get_usize`, at
the identifiers of the generated-main inline header.
-/
structure GetterMembers (program : CheckedProgram) : Prop where
  scalarGetMember :
    ∀ type : ScalarFieldType,
      (Projection.scalarIdentifier ids.projection type,
        .function
          (.internal
            (Clight1Header.scalarGetFunction ConstructorSetter.identifiers
              (ScalarSetHeaderClight.clightValueType type)))) ∈
        program.input.definitions
  usizeGetMember :
    (ids.projection.usizeGet,
      .function (.internal (Clight1Header.usizeGetFunction ConstructorSetter.identifiers))) ∈
        program.input.definitions

/--
A checked program whose input is the program of a complete LP64 certificate contains the Clight1
scalar getters when the certificate's header retains the transparent generated-main inline slice
at `ids`: the premises of `EmittedProgram.Certificate.ofHeaderBoundary`.
-/
theorem GetterMembers.ofHeaderBoundary
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      CertiLean.EmitC.Program.Certificate
        moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    {program : CheckedProgram}
    (input_eq : program.input = certificate.program)
    (boundary :
      Clight1Header.HeaderBoundaryCertificate LP64ClightContext.context header ids) :
    GetterMembers program := by
  have member :
      ∀ {identifier : Clight.Ident} {function : Clight.Function},
        (identifier, .function (.internal function)) ∈ InlineHeaderClight.definitions ids →
          (identifier,
            .function (.internal (Clight1.RestoreLiftedBindings.function [] function))) ∈
            program.input.definitions := by
    intro identifier function inlineMember
    have restored :=
      Clight1.RestoreLiftedBindings.definition_mem_definitionsWithoutLiftedLocals inlineMember
    rw [input_eq]
    exact certificate.headerDefinition_mem
      (boundary.definitionsMember _
        (by
          simpa [Clight1Header.inlineDefinitions, Clight1.RestoreLiftedBindings.definition,
            Clight1.RestoreLiftedBindings.globDef, Clight1.RestoreLiftedBindings.fundef]
            using restored))
  refine ⟨fun type => ?_, ?_⟩
  · cases type <;>
      exact member
        (by
          simp [InlineHeaderClight.definitions, ProjectionHeaderClight.definitions,
            ConstructorSetter.identifiers, Projection.scalarIdentifier, ScalarSetHeaderClight.clightValueType,
            ProjectionHeaderClight.uint8GetFunction, ProjectionHeaderClight.uint16GetFunction,
            ProjectionHeaderClight.uint32GetFunction, ProjectionHeaderClight.uint64GetFunction,
            ProjectionHeaderClight.floatGetFunction, ProjectionHeaderClight.float32GetFunction])
  · exact member
      (by
        simp [InlineHeaderClight.definitions, ProjectionHeaderClight.definitions,
          ConstructorSetter.identifiers])

namespace ConstructorSetter

open CertiLean.EmitC.GeneratedMain.Clight1Execution

/--
For an exact helper program with the pinned composites, a valid object block `block`, an `offset`
below `2 ^ 32` and a `value` canonical for the Clight type of the field type `type` that the
dereference at that type at byte `8 + offset` of `block` gives, the Clight1
`lean_ctor_get_<type>(o, offset)` on `o = (block, 0)` has a complete execution over
`Laws.Clight1FunctionEntry` returning `value`, and its final memory preserves every existing block.
-/
theorem exists_scalarGetExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    {type : ScalarFieldType}
    {memory : Memory.State}
    {block : Block}
    {offset : Nat}
    {value : Value}
    (valid : memory.validBlock block)
    (fit : offset < UInt32.size)
    (load :
      Memory.dereference (ScalarSetHeaderClight.clightValueType type) memory block
        (ScalarSetRuntimeLayer.scalarOffset offset) .full value)
    (canonical : Scalar.CanonicalFor (ScalarSetHeaderClight.clightValueType type) value) :
    ∃ bodyMemory callMemory finalMemory,
      Nonempty
          (Getter.ScalarGetExecution (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime) identifiers
            (ScalarSetHeaderClight.clightValueType type)
            (.pointer block Offset.zero) (constructorNaturalValue offset)
            (.pointer block (Offset.ofInt 8)) value value
            memory bodyMemory callMemory finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.binary_nonempty program runtime
      (Clight1Header.scalarGetFunction identifiers (ScalarSetHeaderClight.clightValueType type))
      identifiers.projection.objectParameter identifiers.projection.offsetParameter
      (ProjectionHeaderClight.objectPointerType identifiers.projection)
      ProjectionHeaderClight.uint32Type
      (.pointer block Offset.zero) (constructorNaturalValue offset) memory
      rfl rfl
      (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
      (.pointer _ _) (.int _ _ _)
  have entryPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let objectRead :=
    Laws.GeneratedMain.Clight1Execution.Parameters.selected entry (.head _ _)
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block
        Offset.zero)
  let offsetRead :=
    Laws.GeneratedMain.Clight1Execution.Parameters.selected entry
      (.tail _ _ _ (.head _ _))
      (Laws.GeneratedMain.Clight1Execution.Parameters.uint32Readback program runtime
        (UInt32.ofNat offset))
  have dataAbsent : locals identifiers.projection.objectPointerData = none := by
    apply entry.localAbsent
    show LP64ClightContext.sourceIdentifier "lean_ctor_obj_cptr" ∉
      [LP64ClightContext.sourceIdentifier "o",
        LP64ClightContext.sourceIdentifier "offset"]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_⟩ <;>
      exact Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide)
  obtain ⟨_, _, callMemory, ⟨dataExecution⟩, dataPreservation⟩ :=
    Laws.GeneratedMain.Clight1Execution.Represented.Projection.objectPointerData
      program runtime certificate composites_eq block Offset.zero bodyMemory
  have dataOffset_eq :
      Offset.add Offset.zero Runtime.Layout.constructorObjectsOffset =
        Offset.ofInt 8 :=
    Offset.zero_add _
  have callee := dataExecution.callee objectParameter_ne_temporary
    identifiers.projection.callTemporary locals temps
  rw [dataOffset_eq] at callee
  have callPreservation : memory.PreservesExistingBlocks callMemory :=
    entryPreservation.trans dataPreservation
  have loadLater :
      Memory.dereference (ScalarSetHeaderClight.clightValueType type) callMemory block
        (ScalarSetRuntimeLayer.scalarOffset offset) .full value := by
    unfold Memory.dereference at load ⊢
    rw [← callPreservation.dereferenceLocation valid
      (ScalarSetHeaderClight.clightValueType type) (ScalarSetRuntimeLayer.scalarOffset offset)
      .full]
    exact load
  have callInvariant :=
    (Memory.functionEntry_localAllocationInvariant program runtime entry).ofPreservesExistingBlocks
      dataPreservation
  obtain ⟨finalMemory, freed⟩ :=
    callInvariant.freeLocalsExists
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have fresh := Memory.functionEntry_blocksOfLocalsFresh program runtime entry
  have preservation : memory.PreservesExistingBlocks finalMemory := by
    apply callPreservation.freeList _ freed
    intro range member initialValid
    exact fresh range member initialValid
  refine ⟨bodyMemory, callMemory, finalMemory, ⟨?_⟩, preservation⟩
  exact
    Getter.ScalarGetExecution.of locals temps entry objectRead rfl rfl
      (certificate.resolveInternal runtime rfl certificate.objectPointerDataMember dataAbsent)
      callee
      (scalarGetRead (ScalarSetHeaderClight.clightValueType type) fit
        (Laws.LocalRead.afterEntryPreservation entry offsetRead dataPreservation) loadLater)
      (Scalar.cast_canonical (Memory.scalarContext program.composites) canonical)
      freed

/--
For an exact helper program with the pinned composites, a valid object block `block`, an index
`index` below `2 ^ 32` and a `value` canonical for `size_t` that the dereference at `size_t` at
byte `8 + 8 * index` of `block` gives, the Clight1 `lean_ctor_get_usize(o, i)` on `o = (block, 0)`
has a complete execution over `Laws.Clight1FunctionEntry` returning `value`, and its final memory
preserves every existing block.
-/
theorem exists_usizeGetExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    {memory : Memory.State}
    {block : Block}
    {index : Nat}
    {value : Value}
    (valid : memory.validBlock block)
    (fit : index < UInt32.size)
    (load :
      Memory.dereference ProjectionHeaderClight.uint64Type memory block
        (Layout.constructorObjectFieldOffset index) .full value)
    (canonical : Scalar.CanonicalFor ProjectionHeaderClight.uint64Type value) :
    ∃ bodyMemory callMemory finalMemory,
      Nonempty
          (Getter.USizeGetExecution (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime) identifiers
            (.pointer block Offset.zero) (constructorNaturalValue index)
            (.pointer block (Offset.ofInt 8)) value value
            memory bodyMemory callMemory finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.binary_nonempty program runtime
      (Clight1Header.usizeGetFunction identifiers)
      identifiers.projection.objectParameter identifiers.projection.indexParameter
      (ProjectionHeaderClight.objectPointerType identifiers.projection)
      ProjectionHeaderClight.uint32Type
      (.pointer block Offset.zero) (constructorNaturalValue index) memory
      rfl rfl
      (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
      (.pointer _ _) (.int _ _ _)
  have entryPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let objectRead :=
    Laws.GeneratedMain.Clight1Execution.Parameters.selected entry (.head _ _)
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block
        Offset.zero)
  let indexRead :=
    Laws.GeneratedMain.Clight1Execution.Parameters.selected entry
      (.tail _ _ _ (.head _ _))
      (Laws.GeneratedMain.Clight1Execution.Parameters.uint32Readback program runtime
        (UInt32.ofNat index))
  have dataAbsent : locals identifiers.projection.objectPointerData = none := by
    apply entry.localAbsent
    show LP64ClightContext.sourceIdentifier "lean_ctor_obj_cptr" ∉
      [LP64ClightContext.sourceIdentifier "o",
        LP64ClightContext.sourceIdentifier "i"]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_⟩ <;>
      exact Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide)
  obtain ⟨_, _, callMemory, ⟨dataExecution⟩, dataPreservation⟩ :=
    Laws.GeneratedMain.Clight1Execution.Represented.Projection.objectPointerData
      program runtime certificate composites_eq block Offset.zero bodyMemory
  have dataOffset_eq :
      Offset.add Offset.zero Runtime.Layout.constructorObjectsOffset =
        Offset.ofInt 8 :=
    Offset.zero_add _
  have callee := dataExecution.callee objectParameter_ne_temporary
    identifiers.projection.callTemporary locals temps
  rw [dataOffset_eq] at callee
  have callPreservation : memory.PreservesExistingBlocks callMemory :=
    entryPreservation.trans dataPreservation
  have loadLater :
      Memory.dereference ProjectionHeaderClight.uint64Type callMemory block
        (Layout.constructorObjectFieldOffset index) .full value := by
    unfold Memory.dereference at load ⊢
    rw [← callPreservation.dereferenceLocation valid ProjectionHeaderClight.uint64Type
      (Layout.constructorObjectFieldOffset index) .full]
    exact load
  have callInvariant :=
    (Memory.functionEntry_localAllocationInvariant program runtime entry).ofPreservesExistingBlocks
      dataPreservation
  obtain ⟨finalMemory, freed⟩ :=
    callInvariant.freeLocalsExists
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have fresh := Memory.functionEntry_blocksOfLocalsFresh program runtime entry
  have preservation : memory.PreservesExistingBlocks finalMemory := by
    apply callPreservation.freeList _ freed
    intro range member initialValid
    exact fresh range member initialValid
  refine ⟨bodyMemory, callMemory, finalMemory, ⟨?_⟩, preservation⟩
  exact
    Getter.USizeGetExecution.of locals temps entry objectRead rfl rfl
      (certificate.resolveInternal runtime rfl certificate.objectPointerDataMember dataAbsent)
      callee
      (usizeGetRead fit
        (Laws.LocalRead.afterEntryPreservation entry indexRead dataPreservation) loadLater)
      (Scalar.cast_canonical (memory := callMemory) (Memory.scalarContext program.composites)
        canonical)
      freed

end ConstructorSetter

/-- The checked result type of a scalar projection is the Clight value type of its field type. -/
theorem scalarResultType_eq (type : ScalarFieldType) :
    Projection.scalarResultType type = ScalarSetHeaderClight.clightValueType type := by
  cases type <;> rfl

namespace GeneratedFunctionStateRelation

/--
A source `let y := sproj[wordIndex, offset] x` at the field type `fieldType`, under the projection
identifiers of the generated-main inline header, in a caller whose locals do not shadow the getter
`lean_ctor_get_<T>` of `fieldType`, from a state whose constructor objects have their scalar areas
related (`scalarHeap`). If the argument expressions evaluate to the target object related to `x`
and to `8 * wordIndex + offset`, below `2 ^ 32` with `offset` a multiple of the field's width,
then the evaluated state is the source state and there is a `LetCallOutcome` whose call memory
preserves every block of the calling memory such that, under every continuation, the generated
statement `{ ; t = lean_ctor_get_<T>(arguments); } y = t;` runs under `function_entry1` to `skip`
with `t` holding the outcome's assigned value.
-/
theorem scalarProjectionAssignment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    (getters : GetterMembers program)
    {caller : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source evaluated : CertiLean.Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids.projection program.composites locals allocation source
        memory)
    (scalarHeap : EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap memory)
    {wordIndex offset : Nat}
    {resultType : Lean.Expr}
    {fieldType : ScalarFieldType}
    {object result : SourceValue}
    {targetObject : Value}
    (projection :
      CertiLean.Runtime.ScalarProjection .little wordIndex offset resultType object source
        evaluated result)
    (typed : fieldType.supported.expr = resultType)
    (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
    (fit : 8 * wordIndex + offset < UInt32.size)
    (objectRelated : allocation.ValueRelation object targetObject)
    {arguments : List Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory arguments
        (Projection.clightParameters ids.projection)
        [targetObject, constructorNaturalValue (8 * wordIndex + offset)])
    (getterAbsent : locals (Projection.scalarIdentifier ids.projection fieldType) = none)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    (destination :
      CertiLean.EmitC.Simulation.LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
        (Projection.scalarResultType fieldType))
    (destinationType :
      destination.generatedLocal.binding.type = Projection.scalarResultType fieldType)
    {destinationBlock : Block}
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (destinationBlock, destination.generatedLocal.binding.type)) :
    evaluated = source ∧
      ∃ outcome :
          LetCallOutcome program runtime ids.projection locals allocation source evaluated memory
            destination result,
        memory.PreservesExistingBlocks outcome.callMemory ∧
        ∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
        ∃ traces,
          ClightSemantics.Steps (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime)
            (.executing caller
              (CertiLean.EmitC.Simulation.projectionClightStatement destination
                (Projection.scalarFunctionExpression ids.projection fieldType) arguments
                (Projection.scalarResultType fieldType) fresh)
              continuation locals temps memory)
            traces
            (.executing caller .skip continuation locals
              (temps.set fresh.identifier outcome.resultValue)
              outcome.finalMemory) := by
  obtain ⟨address, scalar, rfl, evaluated_eq, rfl, typeMatches⟩ :
      ∃ address scalar, object = .heap address ∧ source = evaluated ∧
        result = .scalar scalar ∧ scalar.MatchesType resultType := by
    cases projection with
    | constructor _ _ _ typeMatch => exact ⟨_, _, rfl, rfl, rfl, typeMatch⟩
  subst evaluated_eq
  have fieldTyped : scalar.impureType = fieldType.supported.expr := typeMatches.trans typed.symm
  obtain ⟨target, related⟩ :
      ∃ target, allocation.ValueRelation (.scalar scalar) target := by
    cases scalar <;> exact ⟨_, ⟨by constructor, trivial⟩⟩
  have objectBlock : targetObject = .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp objectRelated).2
  subst objectBlock
  have lookup : ∃ heapObject, source.heap address = some heapObject := by
    cases projection with
    | constructor heapLookup => exact ⟨_, heapLookup⟩
  obtain ⟨_, heapLookup⟩ := lookup
  have load :=
    scalarHeap.scalarProjectionDereference (fieldOffset :=
      ScalarSetRuntimeLayer.scalarOffset (8 * wordIndex + offset))
      projection typed related.representation aligned
      (by
        have value := ScalarSetRuntimeLayer.scalarOffset_intOfNat _ fit
        have equal := Int.ofNat.inj value
        omega)
      (by
        have chunk :
            Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) ≤ 8 := by
          cases fieldType <;> decide
        have size : UInt32.size = 4294967296 := rfl
        have power : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        omega)
  have canonical := related.representation.canonical_clightValueType fieldTyped
  obtain ⟨bodyMemory, callMemory, calleeMemory, ⟨execution⟩, preservation⟩ :=
    ConstructorSetter.exists_scalarGetExecution program runtime certificate composites_eq
      (relation.runtime.heapBlockValid heapLookup) fit load canonical
  obtain ⟨laterAllocation, extension, _sourceNext, laterRelation⟩ :=
    relation.preserveTarget preservation
  let callee :=
    execution.callee
      (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
      ConstructorSetter.objectParameter_ne_temporary
      (LP64ClightContext.sourceIdentifier_ne_freshIdentifier "offset" 0)
      fresh.identifier locals temps
  have functionType_eq :
      ClightSemantics.functionType
          (Clight1Header.scalarGetFunction ConstructorSetter.identifiers
            (ScalarSetHeaderClight.clightValueType fieldType)) =
        Projection.functionType ids.projection (Projection.scalarResultType fieldType) := by
    rw [scalarResultType_eq]
    rfl
  let resolution :=
    certificate.resolveInternal runtime (memory := memory) functionType_eq
      (getters.scalarGetMember fieldType) getterAbsent
  have destinationByValue :
      ClightSemantics.ByValueType destination.generatedLocal.binding.type := by
    rw [destinationType, scalarResultType_eq]
    exact ConstructorSetter.valueType_byValue fieldType
  obtain ⟨finalMemory, assignResult⟩ :=
    laterRelation.callerLocals.toStoresAvailable.scalar
      (value := target)
      destinationByValue destinationLookup
  have concreteAssignment :
      Memory.assign program.composites destination.generatedLocal.binding.type calleeMemory
        destinationBlock (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield target finalMemory := by
    simpa [clightModel] using assignResult
  have canonicalDestination :
      Scalar.CanonicalFor destination.generatedLocal.binding.type target := by
    rw [destinationType, scalarResultType_eq]
    exact canonical
  have castResult :
      (clightModel program runtime).cast target (Projection.scalarResultType fieldType)
          destination.generatedLocal.binding.type calleeMemory =
        some target := by
    rw [destinationType]
    have canonicalResult : Scalar.CanonicalFor (Projection.scalarResultType fieldType) target := by
      rw [scalarResultType_eq]
      exact canonical
    simpa [clightModel] using
      (Scalar.cast_canonical (memory := calleeMemory) (Memory.scalarContext program.composites)
        canonicalResult)
  have destinationExprType :
      (ToClight.localExpr destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destination.generatedLocal.kind]
    rfl
  have targetSteps :=
    fun continuation : ClightSemantics.Continuation (clightModel program runtime) =>
    ClightSemantics.Steps.sequence_skip_resolved_call_result_assign
      (function := caller)
      (result := fresh.identifier)
      (functionExpression := Projection.scalarFunctionExpression ids.projection fieldType)
      (arguments := arguments)
      (argumentTypes := Projection.clightParameters ids.projection)
      (resultType := Projection.scalarResultType fieldType)
      (convention := Clight.defaultCallingConvention)
      (calledFunction :=
        .internal
          (Clight1Header.scalarGetFunction ConstructorSetter.identifiers
            (ScalarSetHeaderClight.clightValueType fieldType)))
      (left := ToClight.localExpr destination.generatedLocal.binding)
      (continuation := continuation)
      (locals := locals)
      (temps := temps)
      (memory := memory)
      (memory' := calleeMemory)
      (memory'' := finalMemory)
      (resultValue := target)
      (converted := target)
      (argumentValues :=
        [.pointer (allocation.embedding address) Offset.zero,
          constructorNaturalValue (8 * wordIndex + offset)])
      (calleeTraces := callee.traces)
      (block := destinationBlock)
      (offset := (clightModel program runtime).zeroOffset)
      (bitfield := (clightModel program runtime).fullBitfield)
      ⟨resolution.value, rfl, resolution.evaluation temps, argumentEvaluation,
       resolution.findFunction, rfl⟩
      (callee.execute caller _)
      (by
        simpa [ToClight.localExpr, destination.generatedLocal.kind] using
          (ClightSemantics.EvalLValue.local
            (temps := temps.set fresh.identifier target)
            (memory := calleeMemory)
            destinationLookup))
      (by
        rw [destinationExprType]
        exact castResult)
      (by
        simpa [ToClight.localExpr, destination.generatedLocal.kind,
          Clight.Expr.typeOf, clightModel] using assignResult)
  have casted :
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type target := by
    intro castMemory
    simpa [clightModel] using
      (Scalar.cast_canonical (Memory.scalarContext program.composites) canonicalDestination)
  exact
    ⟨rfl,
      { resultValue := target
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
        valueRelated := BlockAllocation.ValueRelation.transport extension related
        byValue := destinationByValue
        casted
        evaluatedRead_eq := fun _ => rfl
        finalRelation :=
          laterRelation.writeAssignLocal destinationLookup
            declaration.fvarId (.scalar scalar) concreteAssignment },
      preservation,
      fun continuation => ⟨_, targetSteps continuation⟩⟩

/--
A source `let y := uproj[index] x` under the projection identifiers of the generated-main inline
header, in a caller whose locals do not shadow `lean_ctor_get_usize`, from a state whose
constructor objects have their `size_t` areas related (`scalarHeap`). If the argument expressions
evaluate to the target object related to `x` and to `index`, below `2 ^ 32`, then the evaluated
state is the source state and there is a `LetCallOutcome` whose call memory preserves every block
of the calling memory such that, under every continuation, the generated statement
`{ ; t = lean_ctor_get_usize(arguments); } y = t;` runs under `function_entry1` to `skip` with `t`
holding the outcome's assigned value.
-/
theorem usizeProjectionAssignment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    (getters : GetterMembers program)
    {caller : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source evaluated : CertiLean.Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids.projection program.composites locals allocation source
        memory)
    (scalarHeap : EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap memory)
    {index : Nat}
    {object result : SourceValue}
    {targetObject : Value}
    (projection : CertiLean.Runtime.USizeProjection index object source evaluated result)
    (fit : index < UInt32.size)
    (objectRelated : allocation.ValueRelation object targetObject)
    {arguments : List Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory arguments
        (Projection.clightParameters ids.projection)
        [targetObject, constructorNaturalValue index])
    (getterAbsent : locals ids.projection.usizeGet = none)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    (destination :
      CertiLean.EmitC.Simulation.LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
        ProjectionHeaderClight.uint64Type)
    (destinationType :
      destination.generatedLocal.binding.type = ProjectionHeaderClight.uint64Type)
    {destinationBlock : Block}
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (destinationBlock, destination.generatedLocal.binding.type)) :
    evaluated = source ∧
      ∃ outcome :
          LetCallOutcome program runtime ids.projection locals allocation source evaluated memory
            destination result,
        memory.PreservesExistingBlocks outcome.callMemory ∧
        ∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
        ∃ traces,
          ClightSemantics.Steps (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime)
            (.executing caller
              (CertiLean.EmitC.Simulation.projectionClightStatement destination
                (Projection.usizeFunctionExpression ids.projection) arguments
                ProjectionHeaderClight.uint64Type fresh)
              continuation locals temps memory)
            traces
            (.executing caller .skip continuation locals
              (temps.set fresh.identifier outcome.resultValue)
              outcome.finalMemory) := by
  obtain ⟨address, word, rfl, evaluated_eq, rfl⟩ :
      ∃ address word, object = .heap address ∧ source = evaluated ∧
        result = .scalar (.usize word) := by
    cases projection with
    | constructor => exact ⟨_, _, rfl, rfl, rfl⟩
  subst evaluated_eq
  have related : allocation.ValueRelation (.scalar (.usize word)) (.long word) :=
    ⟨.usize word, trivial⟩
  have objectBlock : targetObject = .pointer (allocation.embedding address) Offset.zero :=
    (EmbeddedValueRelation.heap_iff.mp objectRelated).2
  subst objectBlock
  have lookup : ∃ heapObject, source.heap address = some heapObject := by
    cases projection with
    | constructor heapLookup => exact ⟨_, heapLookup⟩
  obtain ⟨_, heapLookup⟩ := lookup
  have load :=
    scalarHeap.usizeProjectionDereference
      (fieldOffset := Layout.constructorObjectFieldOffset index) projection
      (by
        have value := ScalarSetRuntimeLayer.usizeOffset_intOfNat _ fit
        have equal := Int.ofNat.inj value
        omega)
      (by
        have size : UInt32.size = 4294967296 := rfl
        have power : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        omega)
  have canonical : Scalar.CanonicalFor ProjectionHeaderClight.uint64Type (.long word) :=
    trivial
  obtain ⟨bodyMemory, callMemory, calleeMemory, ⟨execution⟩, preservation⟩ :=
    ConstructorSetter.exists_usizeGetExecution program runtime certificate composites_eq
      (relation.runtime.heapBlockValid heapLookup) fit load canonical
  obtain ⟨laterAllocation, extension, _sourceNext, laterRelation⟩ :=
    relation.preserveTarget preservation
  let callee :=
    execution.callee
      (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
      ConstructorSetter.objectParameter_ne_temporary
      (LP64ClightContext.sourceIdentifier_ne_freshIdentifier "i" 0)
      fresh.identifier locals temps
  let resolution :=
    certificate.resolveInternal runtime (memory := memory)
      (type := Projection.functionType ids.projection ProjectionHeaderClight.uint64Type) rfl
      getters.usizeGetMember getterAbsent
  have destinationByValue :
      ClightSemantics.ByValueType destination.generatedLocal.binding.type := by
    rw [destinationType]
    exact .long _ _
  obtain ⟨finalMemory, assignResult⟩ :=
    laterRelation.callerLocals.toStoresAvailable.scalar
      (value := .long word)
      destinationByValue destinationLookup
  have concreteAssignment :
      Memory.assign program.composites destination.generatedLocal.binding.type calleeMemory
        destinationBlock (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield (.long word) finalMemory := by
    simpa [clightModel] using assignResult
  have canonicalDestination :
      Scalar.CanonicalFor destination.generatedLocal.binding.type (.long word) := by
    rw [destinationType]
    exact canonical
  have castResult :
      (clightModel program runtime).cast (.long word) ProjectionHeaderClight.uint64Type
          destination.generatedLocal.binding.type calleeMemory =
        some (.long word) := by
    rw [destinationType]
    simpa [clightModel] using
      (Scalar.cast_canonical (memory := calleeMemory) (Memory.scalarContext program.composites)
        canonical)
  have destinationExprType :
      (ToClight.localExpr destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destination.generatedLocal.kind]
    rfl
  have targetSteps :=
    fun continuation : ClightSemantics.Continuation (clightModel program runtime) =>
    ClightSemantics.Steps.sequence_skip_resolved_call_result_assign
      (function := caller)
      (result := fresh.identifier)
      (functionExpression := Projection.usizeFunctionExpression ids.projection)
      (arguments := arguments)
      (argumentTypes := Projection.clightParameters ids.projection)
      (resultType := ProjectionHeaderClight.uint64Type)
      (convention := Clight.defaultCallingConvention)
      (calledFunction := .internal (Clight1Header.usizeGetFunction ConstructorSetter.identifiers))
      (left := ToClight.localExpr destination.generatedLocal.binding)
      (continuation := continuation)
      (locals := locals)
      (temps := temps)
      (memory := memory)
      (memory' := calleeMemory)
      (memory'' := finalMemory)
      (resultValue := .long word)
      (converted := .long word)
      (argumentValues :=
        [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index])
      (calleeTraces := callee.traces)
      (block := destinationBlock)
      (offset := (clightModel program runtime).zeroOffset)
      (bitfield := (clightModel program runtime).fullBitfield)
      ⟨resolution.value, rfl, resolution.evaluation temps, argumentEvaluation,
       resolution.findFunction, rfl⟩
      (callee.execute caller _)
      (by
        simpa [ToClight.localExpr, destination.generatedLocal.kind] using
          (ClightSemantics.EvalLValue.local
            (temps := temps.set fresh.identifier (.long word))
            (memory := calleeMemory)
            destinationLookup))
      (by
        rw [destinationExprType]
        exact castResult)
      (by
        simpa [ToClight.localExpr, destination.generatedLocal.kind,
          Clight.Expr.typeOf, clightModel] using assignResult)
  have casted :
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type (.long word) := by
    intro castMemory
    simpa [clightModel] using
      (Scalar.cast_canonical (Memory.scalarContext program.composites) canonicalDestination)
  exact
    ⟨rfl,
      { resultValue := .long word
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
        valueRelated := BlockAllocation.ValueRelation.transport extension related
        byValue := destinationByValue
        casted
        evaluatedRead_eq := fun _ => rfl
        finalRelation :=
          laterRelation.writeAssignLocal destinationLookup
            declaration.fvarId (.scalar (.usize word)) concreteAssignment },
      preservation,
      fun continuation => ⟨_, targetSteps continuation⟩⟩

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime
