/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Relation

/-!
# Object-tag dispatch through `lean_obj_tag`

The complete execution of the transparent `lean_obj_tag` header function. Global
resolutions of `lean_is_scalar`, `lean_unbox` and `lean_ptr_tag` come first, then the
primitive helper facts of the two branches (`ConcreteScalarHelperExecutions`,
`TaggedScalarExecutionFrames`, `ConcreteHeapHelperExecutions`) and the theorems
`scalarExecution` and `heapExecution`: the external `lean_is_scalar` call, its truth
test, the internal `lean_unbox` or `lean_ptr_tag` call, and the return. The `callee`
definitions package each branch as an internal-callee certificate, and
`lowerObjectTagFunction` lowers the generated `lean_obj_tag` call expression to the
pinned global. `Simulation.Concrete.IsScalar` and `Simulation.Concrete.Cases.ObjTag`
use them for the object-tag `if`.
-/

@[expose] public section

namespace CertiLean.EmitC.LeanObjectTagClight

open CertiLean.CompCert.V318

open CertiLean.EmitC

/-- Resolve the global `lean_is_scalar` (`ids.isScalar`) of the certified program to `isScalarFundef ids`, when the
identifier is absent from `locals`. -/
def ProgramGlobalEnvironment.isScalarResolution
    {model : ClightSemantics.Model}
    {program : Clight.ProgramInput}
    {memory : model.Memory}
    {ids : Identifiers}
    (environment : ProgramGlobalEnvironment model program memory)
    (programCertificate : ProgramInputCertificate program ids)
    (locals : ClightSemantics.LocalEnvironment model)
    (localAbsent : locals ids.isScalar = none) :
    GlobalFundefResolution model locals memory ids.isScalar
      (isScalarFundef ids) :=
  environment.resolveFunction locals ids.isScalar (isScalarFundef ids)
    localAbsent programCertificate.isScalarMember

/-- Resolve the global `lean_unbox` (`ids.unbox`) of the certified program to `unboxFunction ids`, when the identifier
is absent from `locals`. -/
def ProgramGlobalEnvironment.unboxResolution
    {model : ClightSemantics.Model}
    {program : Clight.ProgramInput}
    {memory : model.Memory}
    {ids : Identifiers}
    (environment : ProgramGlobalEnvironment model program memory)
    (programCertificate : ProgramInputCertificate program ids)
    (locals : ClightSemantics.LocalEnvironment model)
    (localAbsent : locals ids.unbox = none) :
    InternalFunctionExecution.Resolution model locals memory ids.unbox
      (ids.unaryFunctionType uint64Type) (unboxFunction ids) :=
  environment.resolveInternal locals ids.unbox
    (ids.unaryFunctionType uint64Type) (unboxFunction ids)
    localAbsent (unboxFunction_type ids)
      programCertificate.unboxMember

/-- Resolve the global `lean_ptr_tag` (`ids.pointerTag`) of the certified program to `pointerTagFunction ids`, when the
identifier is absent from `locals`. -/
def ProgramGlobalEnvironment.pointerTagResolution
    {model : ClightSemantics.Model}
    {program : Clight.ProgramInput}
    {memory : model.Memory}
    {ids : Identifiers}
    (environment : ProgramGlobalEnvironment model program memory)
    (programCertificate : ProgramInputCertificate program ids)
    (locals : ClightSemantics.LocalEnvironment model)
    (localAbsent : locals ids.pointerTag = none) :
    InternalFunctionExecution.Resolution model locals memory ids.pointerTag
      (ids.unaryFunctionType uint8Type) (pointerTagFunction ids) :=
  environment.resolveInternal locals ids.pointerTag
    (ids.unaryFunctionType uint8Type) (pointerTagFunction ids)
    localAbsent (pointerTagFunction_type ids)
      programCertificate.pointerTagMember

/--
Primitive facts for the scalar branch: one external transition of the
adapted `lean_is_scalar` and the transparent `lean_unbox` body. No heap-field
evaluation is required.
-/
structure ConcreteScalarHelperExecutions
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (objectValue isScalarValue unboxValue : model.Value) : Type where
  objectParameter :
    temps ids.objectParameter = some objectValue
  isScalarTemporary_ne_parameter :
    ids.isScalarTemporary ≠ ids.objectParameter
  argumentCast :
    model.cast objectValue ids.objectPointerType
        ids.objectPointerType memory =
      some objectValue
  classifyIsScalar :
    model.classifyFunction
        (ids.unaryFunctionType uint8Type) =
      some ([ids.objectPointerType], uint8Type,
        Clight.defaultCallingConvention)
  classifyUnbox :
    model.classifyFunction
        (ids.unaryFunctionType uint64Type) =
      some ([ids.objectPointerType], uint64Type,
        Clight.defaultCallingConvention)
  isScalarResolution :
    GlobalFundefResolution model locals memory ids.isScalar
      (isScalarFundef ids)
  unboxResolution :
    InternalFunctionExecution.Resolution model locals memory ids.unbox
      (ids.unaryFunctionType uint64Type) (unboxFunction ids)
  scalarTest :
    model.externalCall AdaptedHeader.isScalar [objectValue] memory
      model.emptyTrace isScalarValue memory
  unboxBody :
    UnboxBodyExecution model functionEntry ids objectValue
      unboxValue memory

/-- The scalar-branch helper executions `ScalarHelperExecutions` given by concrete scalar-branch helper facts, with the
same object, `lean_is_scalar` and `lean_unbox` values. -/
def ConcreteScalarHelperExecutions.toScalarHelperExecutions
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectValue isScalarValue unboxValue : model.Value}
    (execution :
      ConcreteScalarHelperExecutions model functionEntry ids locals
        temps memory objectValue isScalarValue unboxValue) :
    ScalarHelperExecutions model functionEntry ids locals temps memory
      objectValue isScalarValue unboxValue where
  objectParameter := execution.objectParameter
  objectParameter_after_isScalar := by
    have parameter_ne_temporary :
        ids.objectParameter ≠ ids.isScalarTemporary :=
      Ne.symm execution.isScalarTemporary_ne_parameter
    simp [ClightSemantics.TempEnvironment.set,
      parameter_ne_temporary, execution.objectParameter]
  argumentCast := execution.argumentCast
  isScalarFunctionValue := execution.isScalarResolution.value
  unboxFunctionValue := execution.unboxResolution.value
  classifyIsScalar := execution.classifyIsScalar
  classifyUnbox := execution.classifyUnbox
  evalIsScalar := fun currentTemps =>
    execution.isScalarResolution.evaluation currentTemps
  evalUnbox := fun currentTemps =>
    execution.unboxResolution.evaluation currentTemps
  findIsScalar := execution.isScalarResolution.findFunction
  findUnbox := execution.unboxResolution.findFunction
  isScalarTraces := AdaptedHeader.isScalarTraces model
  unboxTraces :=
    [model.emptyTrace, model.emptyTrace, model.emptyTrace]
  executeIsScalar := fun continuation =>
    AdaptedHeader.isScalar_steps execution.scalarTest
      (objectTagFunction ids) ids.isScalarTemporary locals temps
      continuation
  executeUnbox := fun continuation =>
    execution.unboxBody.toUnaryReturn.steps rfl
      (objectTagFunction ids) ids.unboxTemporary locals
      (temps.set ids.isScalarTemporary isScalarValue) continuation

/--
Function-entry, global-resolution, and local-lifetime data for an exact
tagged-scalar execution of the header slice. The adapted `lean_is_scalar` is
external, so only `lean_obj_tag` and `lean_unbox` have frames.
-/
structure TaggedScalarExecutionFrames
    (model : ClightSemantics.Model)
    (program : Clight.ProgramInput)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (payload : Nat)
    (memory : model.Memory) : Type where
  programCertificate :
    ProgramInputCertificate program ids
  globalEnvironment :
    ProgramGlobalEnvironment model program memory
  objectTagLocals : ClightSemantics.LocalEnvironment model
  objectTagTemps : ClightSemantics.TempEnvironment model
  objectTagEntry :
    functionEntry (objectTagFunction ids)
      [taggedScalarObjectValue model payload] memory
      objectTagLocals objectTagTemps memory
  objectTagParameter :
    objectTagTemps ids.objectParameter =
      some (taggedScalarObjectValue model payload)
  isScalarTemporary_ne_parameter :
    ids.isScalarTemporary ≠ ids.objectParameter
  objectArgumentCast :
    model.cast (taggedScalarObjectValue model payload)
        ids.objectPointerType ids.objectPointerType memory =
      some (taggedScalarObjectValue model payload)
  objectTagFreeLocals :
    model.freeLocals (model.blocksOfLocals objectTagLocals)
      memory memory
  classifyIsScalar :
    model.classifyFunction
        (ids.unaryFunctionType uint8Type) =
      some ([ids.objectPointerType], uint8Type,
        Clight.defaultCallingConvention)
  classifyUnbox :
    model.classifyFunction
        (ids.unaryFunctionType uint64Type) =
      some ([ids.objectPointerType], uint64Type,
        Clight.defaultCallingConvention)
  isScalarLocalAbsent :
    objectTagLocals ids.isScalar = none
  unboxLocalAbsent :
    objectTagLocals ids.unbox = none
  unboxLocals : ClightSemantics.LocalEnvironment model
  unboxTemps : ClightSemantics.TempEnvironment model
  unboxEntry :
    functionEntry (unboxFunction ids)
      [taggedScalarObjectValue model payload] memory
      unboxLocals unboxTemps memory
  unboxParameter :
    unboxTemps ids.objectParameter =
      some (taggedScalarObjectValue model payload)
  unboxFreeLocals :
    model.freeLocals (model.blocksOfLocals unboxLocals)
      memory memory

/-- The concrete scalar-branch helper facts of the tagged scalar `payload`, built from its execution frames and operator
executions, in the frames' `lean_obj_tag` locals and temporaries. -/
def TaggedScalarExecutionFrames.toConcreteHelpers
    {model : ClightSemantics.Model}
    {program : Clight.ProgramInput}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {payload : Nat}
    {memory : model.Memory}
    (frames :
      TaggedScalarExecutionFrames model program functionEntry ids payload
        memory)
    (operators :
      TaggedScalarOperatorExecution model ids payload memory) :
    ConcreteScalarHelperExecutions model functionEntry ids
      frames.objectTagLocals frames.objectTagTemps memory
      (taggedScalarObjectValue model payload)
      (taggedScalarTrueValue model)
      (taggedScalarPayloadValue model payload) where
  objectParameter := frames.objectTagParameter
  isScalarTemporary_ne_parameter :=
    frames.isScalarTemporary_ne_parameter
  argumentCast := frames.objectArgumentCast
  classifyIsScalar := frames.classifyIsScalar
  classifyUnbox := frames.classifyUnbox
  isScalarResolution :=
    frames.globalEnvironment.isScalarResolution
      frames.programCertificate frames.objectTagLocals
      frames.isScalarLocalAbsent
  unboxResolution :=
    frames.globalEnvironment.unboxResolution
      frames.programCertificate frames.objectTagLocals
      frames.unboxLocalAbsent
  scalarTest := operators.scalarTest
  unboxBody :=
    operators.unboxBody frames.unboxLocals frames.unboxTemps
      frames.unboxEntry frames.unboxParameter frames.unboxFreeLocals

/--
Primitive facts for the heap branch: one external transition of the adapted
`lean_is_scalar` and the transparent `lean_ptr_tag` body. No scalar-unboxing
evaluation and no arithmetic on the object pointer is required.
-/
structure ConcreteHeapHelperExecutions
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (objectValue isScalarValue pointerTagValue : model.Value) : Type where
  objectParameter :
    temps ids.objectParameter = some objectValue
  isScalarTemporary_ne_parameter :
    ids.isScalarTemporary ≠ ids.objectParameter
  argumentCast :
    model.cast objectValue ids.objectPointerType
        ids.objectPointerType memory =
      some objectValue
  classifyIsScalar :
    model.classifyFunction
        (ids.unaryFunctionType uint8Type) =
      some ([ids.objectPointerType], uint8Type,
        Clight.defaultCallingConvention)
  isScalarResolution :
    GlobalFundefResolution model locals memory ids.isScalar
      (isScalarFundef ids)
  pointerTagResolution :
    InternalFunctionExecution.Resolution model locals memory ids.pointerTag
      (ids.unaryFunctionType uint8Type) (pointerTagFunction ids)
  scalarTest :
    model.externalCall AdaptedHeader.isScalar [objectValue] memory
      model.emptyTrace isScalarValue memory
  pointerTagBody :
    PointerTagBodyExecution model functionEntry ids objectValue
      pointerTagValue memory

/-- The heap-branch helper executions `HeapHelperExecutions` given by concrete heap-branch helper facts, with the same
object, `lean_is_scalar` and `lean_ptr_tag` values. -/
def ConcreteHeapHelperExecutions.toHeapHelperExecutions
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectValue isScalarValue pointerTagValue : model.Value}
    (execution :
      ConcreteHeapHelperExecutions model functionEntry ids locals temps
        memory objectValue isScalarValue pointerTagValue) :
    HeapHelperExecutions model functionEntry ids locals temps memory
      objectValue isScalarValue pointerTagValue where
  objectParameter := execution.objectParameter
  objectParameter_after_isScalar := by
    have parameter_ne_temporary :
        ids.objectParameter ≠ ids.isScalarTemporary :=
      Ne.symm execution.isScalarTemporary_ne_parameter
    simp [ClightSemantics.TempEnvironment.set,
      parameter_ne_temporary, execution.objectParameter]
  argumentCast := execution.argumentCast
  isScalarFunctionValue := execution.isScalarResolution.value
  pointerTagFunctionValue := execution.pointerTagResolution.value
  classifyIsScalar := execution.classifyIsScalar
  evalIsScalar := fun currentTemps =>
    execution.isScalarResolution.evaluation currentTemps
  evalPointerTag := fun currentTemps =>
    execution.pointerTagResolution.evaluation currentTemps
  findIsScalar := execution.isScalarResolution.findFunction
  findPointerTag := execution.pointerTagResolution.findFunction
  isScalarTraces := AdaptedHeader.isScalarTraces model
  pointerTagTraces :=
    [model.emptyTrace, model.emptyTrace, model.emptyTrace]
  executeIsScalar := fun continuation =>
    AdaptedHeader.isScalar_steps execution.scalarTest
      (objectTagFunction ids) ids.isScalarTemporary locals temps
      continuation
  executePointerTag := fun continuation =>
    execution.pointerTagBody.toUnaryReturn.steps rfl
      (objectTagFunction ids) ids.pointerTagTemporary locals
      (temps.set ids.isScalarTemporary isScalarValue) continuation

/--
The fixed trace list generated by a complete execution of the pinned `lean_obj_tag` function
through either branch, given the traces of its `lean_is_scalar` call and of the branch's helper
call (`lean_unbox` on the scalar branch, `lean_ptr_tag` on the heap branch). It is independent
of the generated caller and its continuation.
-/
def executionTraces
    (model : ClightSemantics.Model)
    (isScalarTraces branchCallTraces : List model.Trace) :
    List model.Trace :=
  let branchTraces :=
    model.emptyTrace ::
      (([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        branchCallTraces) ++
      model.emptyTrace ::
        [model.emptyTrace, model.emptyTrace])
  let bodyTraces :=
    model.emptyTrace ::
      (([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        isScalarTraces) ++
      model.emptyTrace :: model.emptyTrace :: branchTraces)
  model.emptyTrace :: bodyTraces

/--
Internal execution of the scalar branch of the pinned
`lean_obj_tag` Clight function: the call to the adapted external
`lean_is_scalar`, the truth test of its result, the internal `lean_unbox`
call, and the return to the caller.
-/
theorem scalarExecution
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue isScalarValue unboxValue resultValue : model.Value}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (entry :
      functionEntry (objectTagFunction ids) [objectValue] memory
        locals temps memory)
    (helpers :
      ScalarHelperExecutions model functionEntry ids locals temps memory
        objectValue isScalarValue unboxValue)
    (isScalarTrue :
      model.boolValue isScalarValue uint8Type memory = some true)
    (returnCast :
      model.cast unboxValue uint64Type uint32Type memory =
        some resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals)
        memory memory)
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (objectTagFunction ids))
        [objectValue]
        (.call (some result) caller callerLocals callerTemps
          continuation)
        memory)
      (executionTraces model helpers.isScalarTraces
        helpers.unboxTraces)
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result resultValue) memory) := by
  clight_steps [entry, helpers.classifyIsScalar, helpers.evalIsScalar,
    ClightSemantics.EvalExprList.singletonTemp helpers.objectParameter
      helpers.argumentCast,
    helpers.findIsScalar, helpers.executeIsScalar, isScalarTrue,
    helpers.classifyUnbox, helpers.evalUnbox,
    ClightSemantics.EvalExprList.singletonTemp helpers.objectParameter_after_isScalar
      helpers.argumentCast,
    helpers.findUnbox, helpers.executeUnbox, returnCast, freeLocals]

/--
Internal execution of the heap branch of the pinned
`lean_obj_tag` Clight function: the call to the adapted external
`lean_is_scalar`, the false truth test of its result, the internal
`lean_ptr_tag` call, and the return to the caller.
-/
theorem heapExecution
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {objectValue isScalarValue pointerTagValue resultValue : model.Value}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (entry :
      functionEntry (objectTagFunction ids) [objectValue] memory
        locals temps memory)
    (helpers :
      HeapHelperExecutions model functionEntry ids locals temps memory
        objectValue isScalarValue pointerTagValue)
    (isScalarFalse :
      model.boolValue isScalarValue uint8Type memory = some false)
    (returnCast :
      model.cast pointerTagValue uint8Type uint32Type memory =
        some resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals)
        memory memory)
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (objectTagFunction ids))
        [objectValue]
        (.call (some result) caller callerLocals callerTemps
          continuation)
        memory)
      (executionTraces model helpers.isScalarTraces
        helpers.pointerTagTraces)
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result resultValue) memory) := by
  clight_steps [entry, helpers.classifyIsScalar, helpers.evalIsScalar,
    ClightSemantics.EvalExprList.singletonTemp helpers.objectParameter
      helpers.argumentCast,
    helpers.findIsScalar, helpers.executeIsScalar, isScalarFalse,
    helpers.evalPointerTag,
    ClightSemantics.EvalExprList.singletonTemp helpers.objectParameter_after_isScalar
      helpers.argumentCast,
    helpers.findPointerTag, helpers.executePointerTag, returnCast,
    freeLocals]

/--
The external `lean_is_scalar` transition and the `lean_unbox` body alone
produce the reusable internal-callee certificate for the
IR-to-Clight object-tag path.
-/
def ConcreteScalarHelperExecutions.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {callerLocals : ClightSemantics.LocalEnvironment model}
    {callerTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectValue isScalarValue unboxValue resultValue : model.Value}
    (execution :
      ConcreteScalarHelperExecutions model functionEntry ids locals
        temps memory objectValue isScalarValue unboxValue)
    (entry :
      functionEntry (objectTagFunction ids) [objectValue] memory
        locals temps memory)
    (isScalarTrue :
      model.boolValue isScalarValue uint8Type memory = some true)
    (returnCast :
      model.cast unboxValue uint64Type uint32Type memory =
        some resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals)
        memory memory)
    (result : Clight.Ident) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (objectTagFunction ids) objectValue resultValue result callerLocals
      callerTemps memory memory where
  traces :=
    executionTraces model
      execution.toScalarHelperExecutions.isScalarTraces
      execution.toScalarHelperExecutions.unboxTraces
  execute := fun caller continuation =>
    scalarExecution entry execution.toScalarHelperExecutions
      isScalarTrue returnCast freeLocals caller result callerLocals
      callerTemps continuation

/--
The exact tagged-scalar operation laws and concrete function frames produce
the internal `lean_obj_tag` certificate expected by the IR proof.
-/
def TaggedScalarExecutionFrames.callee
    {model : ClightSemantics.Model}
    {program : Clight.ProgramInput}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {payload : Nat}
    {memory : model.Memory}
    (frames :
      TaggedScalarExecutionFrames model program functionEntry ids payload
        memory)
    (operators :
      TaggedScalarOperatorExecution model ids payload memory)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (objectTagFunction ids)
      (taggedScalarObjectValue model payload)
      (taggedScalarResultValue model payload)
      result callerLocals callerTemps memory memory :=
  (frames.toConcreteHelpers operators).callee
    frames.objectTagEntry operators.boolTrue
    operators.objectTagReturnCast frames.objectTagFreeLocals result

/--
The Clight context's concrete Lean-object definition determines the exact
lowering of Lean's emitted `lean_object *` surface type.
-/
theorem lowerLeanObjectPointer
    (context : ToClight.Context)
    (ids : Identifiers)
    (leanObjectType :
      context.leanObjectType = ids.objectType) :
    ToClight.ofType context .leanObjectPointer =
      .ok ids.objectPointerType := by
  simp [Surface.CType.leanObjectPointer, ToClight.ofType,
    ToClight.pointerType, leanObjectType, ObjectHeaderIdentifiers.objectPointerType,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/--
The runtime-function expression lowers to the exact pinned
`lean_obj_tag` global without changing the translator state.
-/
theorem lowerObjectTagFunction
    (context : ToClight.Context)
    (state : ToClight.State)
    (surfaceValue : Surface.Expr)
    (ids : Identifiers)
    (identifier :
      context.identifier "lean_obj_tag" = some ids.objectTag)
    (argumentType :
      ToClight.ofType context surfaceValue.typeOf.decayArgument =
        .ok ids.objectPointerType) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunction "lean_obj_tag" (.int .unsigned)
        [surfaceValue])).run state =
      .ok
        ({ setup := []
           value := functionExpression ids.objectTag ids uint32Type },
          state) := by
  have functionType :
      ToClight.ofType context
        (.function (.int .unsigned)
          [surfaceValue.typeOf.decayArgument]) =
        .ok (ids.unaryFunctionType uint32Type) := by
    simp [ToClight.ofType, ToClight.ofTypes, argumentType,
      ObjectHeaderIdentifiers.unaryFunctionType, uint32Type, ToClight.intType,
      RuntimeRefinement.leanObjTagResultType,
      Bind.bind, Pure.pure, Except.bind, Except.pure]
  simpa [Direct.runtimeFunction, functionExpression,
    ToClight.decayArray, ObjectHeaderIdentifiers.unaryFunctionType, Clight.Expr.typeOf] using
      ToClight.lower_global_expression context state "lean_obj_tag"
        (.function (.int .unsigned)
          [surfaceValue.typeOf.decayArgument])
        ids.objectTag (ids.unaryFunctionType uint32Type)
        identifier functionType

/--
The external `lean_is_scalar` transition and the `lean_ptr_tag` body alone
produce the reusable internal-callee certificate for the
IR-to-Clight object-tag path.
-/
def ConcreteHeapHelperExecutions.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {callerLocals : ClightSemantics.LocalEnvironment model}
    {callerTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectValue isScalarValue pointerTagValue resultValue : model.Value}
    (execution :
      ConcreteHeapHelperExecutions model functionEntry ids locals temps
        memory objectValue isScalarValue pointerTagValue)
    (entry :
      functionEntry (objectTagFunction ids) [objectValue] memory
        locals temps memory)
    (isScalarFalse :
      model.boolValue isScalarValue uint8Type memory = some false)
    (returnCast :
      model.cast pointerTagValue uint8Type uint32Type memory =
        some resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals)
        memory memory)
    (result : Clight.Ident) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry
      (objectTagFunction ids) objectValue resultValue result callerLocals
      callerTemps memory memory where
  traces :=
    executionTraces model
      execution.toHeapHelperExecutions.isScalarTraces
      execution.toHeapHelperExecutions.pointerTagTraces
  execute := fun caller continuation =>
    heapExecution entry execution.toHeapHelperExecutions
      isScalarFalse returnCast freeLocals caller result callerLocals
      callerTemps continuation

end CertiLean.EmitC.LeanObjectTagClight
