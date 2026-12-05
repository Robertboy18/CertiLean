/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Runtime.Contract.OfBitVec
import LeanCodegen.Simulation.Concrete.Main.Decrement

/-!
# The object path of the Clight1 `lean_dec` through the external `lean_dec_ref`

The internal `lean_dec` (`DataRuntimeHeaderClight.decFunction`) that the ofBitVec unit defines
(`OfNatClight.ofBitVecUnit`) calls
`lean_dec_ref` when `lean_is_scalar` fails, and the LP64 header declares `lean_dec_ref` external.
This module runs that object path, with the external `lean_dec_ref` answered by its contract,
`DecRefRuntimeLayer.OwnedDecrement` (instances `OwnedDecrement.ofShared` for a count above 1 and
`OwnedDecrement.ofLeaf` for a leaf constructor of count 1):

* `GeneratedMain.Clight1Execution.RefCount.DecHeapExternalExecution`: one heap-path call of the
  Clight1 `lean_dec` whose `lean_dec_ref` is an external declaration
  (`decRefExternalFundef`), and `DecHeapExternalExecution.steps` its run from the call state to
  the caller's `skip`;
* `DecRef.exists_decHeapExternalExecution`: on the concrete model, such a call exists on
  `(block, 0)` for every owned decrement of that pointer, when the runtime answers
  `lean_is_scalar` with 0 on it; its final memory keeps every valid block of the call's memory
  outside the decrement's footprint;
* `Contract.OfBitVec.decObject_callSteps`: the same at a runtime that includes the adapted
  `lean_is_scalar`, next to the scalar path `Contract.OfBitVec.decScalar_callSteps`.

`lean_dec_ref` stays external: no new trusted item, and no `lean_dec` contract.

Scope: the OfBitVec development models lean.h:2156's sequence (the borrowed conversion, then
`lean_dec`, then the scalar) and restricts itself to tagged inputs below `2^63`, with no claim for
the heap-backed decrement case. This module is about the Clight1 `lean_dec` alone, on an owned
heap object; it states nothing about `lean_uintN_of_nat_mk` on a heap-backed `Nat`. No `certify`
route uses it.
-/

namespace LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Clight1.InternalExecution

/-- The external declaration `void lean_dec_ref(lean_object *)` at the identifiers `ids`, with
the external function `external`. -/
def decRefExternalFundef (ids : CtorReleaseHeaderClight.Identifiers)
    (external : Clight.ExternalFunction) : Clight.Fundef :=
  .external external [CtorReleaseHeaderClight.objectPointerType ids] .void
    Clight.defaultCallingConvention

/--
The Clight1 heap path through `lean_dec` with an external `lean_dec_ref`: enter the function,
call the external `lean_is_scalar` on `o`, take the branch `!t`, and call the external
`lean_dec_ref` (`decRefExternalFundef ids external`) on `o`, whose transition goes from
`entryMemory` to `decrementedMemory` with the trace `decRefTrace`.
-/
structure DecHeapExternalExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (external : Clight.ExternalFunction)
    (objectValue isScalarValue notScalarValue decRefResult : model.Value)
    (decRefTrace : model.Trace)
    (initialMemory entryMemory decrementedMemory finalMemory : model.Memory) :
    Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (DataRuntimeHeaderClight.decFunction ids) [objectValue]
      initialMemory locals temps entryMemory
  parameter :
    LocalRead model locals entryMemory ids.projection.objectParameter
      (CtorReleaseHeaderClight.objectPointerType ids) objectValue
  callTemporary_ne_objectParameter :
    ids.projection.callTemporary ≠ ids.projection.objectParameter
  argumentCast :
    model.cast objectValue (CtorReleaseHeaderClight.objectPointerType ids)
        (CtorReleaseHeaderClight.objectPointerType ids) entryMemory =
      some objectValue
  classifyIsScalar :
    model.classifyFunction
        (CtorReleaseHeaderClight.isScalarFunctionExpression ids).typeOf =
      some
        ([CtorReleaseHeaderClight.objectPointerType ids],
          CtorReleaseHeaderClight.uint8Type, Clight.defaultCallingConvention)
  isScalarResolution :
    LeanObjectTagClight.GlobalFundefResolution model locals entryMemory ids.isScalar
      (CtorReleaseHeaderClight.isScalarFundef ids)
  scalarTest :
    model.externalCall AdaptedHeader.isScalar [objectValue] entryMemory
      model.emptyTrace isScalarValue entryMemory
  logicalNot :
    model.unary .notBool isScalarValue CtorReleaseHeaderClight.uint8Type
        entryMemory =
      some notScalarValue
  condition :
    model.boolValue notScalarValue CtorReleaseHeaderClight.signedIntType
        entryMemory =
      some true
  classifyDecRef :
    model.classifyFunction
        (CtorReleaseHeaderClight.decRefFunctionExpression ids).typeOf =
      some
        ([CtorReleaseHeaderClight.objectPointerType ids], .void,
          Clight.defaultCallingConvention)
  decRefResolution :
    LeanObjectTagClight.GlobalFundefResolution model locals entryMemory ids.decRef
      (decRefExternalFundef ids external)
  decRefExternal :
    model.externalCall external [objectValue] entryMemory decRefTrace decRefResult
      decrementedMemory
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) decrementedMemory finalMemory

/--
A Clight1 heap-path call of `lean_dec` with an external `lean_dec_ref` runs from the call state
to the caller's `skip` with the traces `decHeapTraces` of the external call's trace, the caller's
locals and temporaries and the call's final memory `finalMemory`.
-/
theorem DecHeapExternalExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {external : Clight.ExternalFunction}
    {objectValue isScalarValue notScalarValue decRefResult : model.Value}
    {decRefTrace : model.Trace}
    {initialMemory entryMemory decrementedMemory finalMemory : model.Memory}
    (execution :
      DecHeapExternalExecution model functionEntry ids external objectValue isScalarValue
        notScalarValue decRefResult decRefTrace initialMemory entryMemory decrementedMemory
        finalMemory)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (DataRuntimeHeaderClight.decFunction ids)) [objectValue]
        (.call none caller callerLocals callerTemps continuation)
        initialMemory)
      (decHeapTraces model (AdaptedHeader.isScalarTraces model)
        [decRefTrace, model.emptyTrace])
      (.executing caller .skip continuation callerLocals callerTemps
        finalMemory) := by
  have isScalarSteps :
      ∀ continuation : ClightSemantics.Continuation model,
        ClightSemantics.Steps model functionEntry
          (.executing (DataRuntimeHeaderClight.decFunction ids) (isScalarCall ids)
            continuation execution.locals execution.temps entryMemory)
          (model.emptyTrace :: AdaptedHeader.isScalarTraces model)
          (.executing (DataRuntimeHeaderClight.decFunction ids) .skip continuation
            execution.locals
            (execution.temps.set ids.projection.callTemporary isScalarValue)
            entryMemory) := by
    intro continuation
    clight_steps [execution.classifyIsScalar,
      execution.isScalarResolution.evaluation execution.temps,
      objectArgumentList (temps := execution.temps) execution.parameter
        execution.argumentCast,
      execution.isScalarResolution.findFunction, execution.scalarTest]
  have conditionEvaluation :
      ClightSemantics.EvalExpr model execution.locals
        (execution.temps.set ids.projection.callTemporary isScalarValue) entryMemory
        (.unary .notBool (CtorReleaseHeaderClight.scalarCondition ids)
          CtorReleaseHeaderClight.signedIntType)
        notScalarValue :=
    .unary (.temp (by simp [ClightSemantics.TempEnvironment.set]))
      execution.logicalNot
  have decRefSteps :
      ∀ continuation : ClightSemantics.Continuation model,
        ClightSemantics.Steps model functionEntry
          (.executing (DataRuntimeHeaderClight.decFunction ids) (decRefCall ids)
            continuation execution.locals
            (execution.temps.set ids.projection.callTemporary isScalarValue)
            entryMemory)
          (model.emptyTrace :: [decRefTrace, model.emptyTrace])
          (.executing (DataRuntimeHeaderClight.decFunction ids) .skip continuation
            execution.locals
            (execution.temps.set ids.projection.callTemporary isScalarValue)
            decrementedMemory) := by
    intro continuation
    clight_steps [execution.classifyDecRef,
      execution.decRefResolution.evaluation
        (execution.temps.set ids.projection.callTemporary isScalarValue),
      objectArgumentList
        (temps := execution.temps.set ids.projection.callTemporary isScalarValue)
        execution.parameter execution.argumentCast,
      execution.decRefResolution.findFunction, execution.decRefExternal]
  clight_steps [execution.entry,
    decFunction_body ids execution.callTemporary_ne_objectParameter,
    isScalarSteps, conditionEvaluation, execution.condition, decRefSteps,
    execution.freeLocals]

end LeanCodegen.EmitC.GeneratedMain.Clight1Execution.RefCount

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC

namespace DecRef

open LeanCodegen.EmitC.CtorReleaseHeaderClight in
/--
On the concrete model, the Clight1 `lean_dec` runs its heap path on `(block, 0)` with the
external `lean_dec_ref` of the program (`decRefMember`), when the runtime answers
`lean_is_scalar` with 0 on that pointer (as `IsScalarRuntimeLayer.heap_external` does) and
`decrement` is an owned decrement of that pointer at `memory` (the contract of the external
`lean_dec_ref`, `DecRefRuntimeLayer.OwnedDecrement`): a complete heap-path call exists whose
`lean_dec_ref` transition has the empty trace, and its final memory keeps every block that is
valid in `memory` and outside the decrement's footprint.
-/
theorem exists_decHeapExternalExecution (program : CheckedProgram)
    (runtime : Runtime.Interface) {ids : Identifiers}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (isScalarMember : (ids.isScalar, .function (isScalarFundef ids)) ∈ program.input.definitions)
    (decRefMember :
      (ids.decRef,
          .function
            (GeneratedMain.Clight1Execution.RefCount.decRefExternalFundef ids
              (DecRefRuntimeLayer.external LP64ClightContext.context))) ∈
        program.input.definitions)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (isScalarDistinct : ids.isScalar ≠ ids.projection.objectParameter)
    (decRefDistinct : ids.decRef ≠ ids.projection.objectParameter)
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory : Memory.State} {block : Block}
    (isScalarHeap :
      ∀ memory : Memory.State,
        runtime.externalCall AdaptedHeader.isScalar [.pointer block Offset.zero] memory
          runtime.emptyTrace (.int (UInt32.ofNat 0)) memory)
    (decrement :
      DecRefRuntimeLayer.OwnedDecrement runtime locals (.pointer block Offset.zero) memory) :
    ∃ finalMemory,
      Nonempty
          (Σ entryMemory, Σ decrementedMemory,
            GeneratedMain.Clight1Execution.RefCount.DecHeapExternalExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
              ids (DecRefRuntimeLayer.external LP64ClightContext.context)
              (.pointer block Offset.zero) (.int (UInt32.ofNat 0))
              (.int (UInt32.ofNat 1)) .undefined (clightModel program runtime).emptyTrace
              memory entryMemory decrementedMemory finalMemory) ∧
        memory.PreservesReservedBlocks
          (fun other => memory.validBlock other ∧ ¬ decrement.footprint other) finalMemory := by
  obtain ⟨entryLocals, temps, entryMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (GeneratedMain.DataRuntimeHeaderClight.decFunction ids)
      ids.projection.objectParameter (objectPointerType ids) (.pointer block Offset.zero)
      memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks entryMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero)
  have absent :
      ∀ identifier, identifier ≠ ids.projection.objectParameter →
        entryLocals identifier = none := by
    intro identifier distinct
    apply entry.localAbsent
    show identifier ∉ [ids.projection.objectParameter]
    simpa using distinct
  obtain ⟨decrementedMemory, release, frame⟩ :=
    decrement.release entryMemory (decrement.owned_of_preservesExistingBlocks entryPreservation)
  have decRefExternal :
      runtime.externalCall (DecRefRuntimeLayer.external LP64ClightContext.context)
        [.pointer block Offset.zero] entryMemory runtime.emptyTrace .undefined
        decrementedMemory := by
    rw [decrement.value_eq]
    exact decrement.includes.call release
  have fresh := Memory.functionEntry_blocksOfLocalsFresh program runtime entry
  have localsOutside :
      ∀ {identifier localBlock type}, entryLocals identifier = some (localBlock, type) →
        ¬ decrement.footprint localBlock := by
    intro identifier localBlock type lookup member
    exact
      fresh _
        (List.mem_map.mpr
          ⟨(identifier, localBlock, type),
            (entryLocals.elementsLookup identifier (localBlock, type)).mpr lookup, rfl⟩)
        (decrement.footprint_valid localBlock member)
  have decrementedInvariant :=
    (Memory.functionEntry_localAllocationInvariant program runtime entry).ofPreservesReservedBlocks
      frame localsOutside
  obtain ⟨finalMemory, freed⟩ :=
    decrementedInvariant.freeLocalsExists
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have preservation :
      memory.PreservesReservedBlocks
        (fun other => memory.validBlock other ∧ ¬ decrement.footprint other) finalMemory :=
    ((entryPreservation.preservesReservedBlocks fun _ member => member.1).trans
        (frame.mono fun _ member => member.2)).freeList
      (fun range member reserved => fresh range member reserved.1) freed
  refine ⟨finalMemory, ⟨⟨entryMemory, decrementedMemory, ?_⟩⟩, preservation⟩
  exact
    { locals := entryLocals
      temps := temps
      entry := entry
      parameter := parameter
      callTemporary_ne_objectParameter := callDistinct
      argumentCast := rfl
      classifyIsScalar := rfl
      isScalarResolution :=
        ((Laws.globalEnvironment program runtime entryMemory).toProgramGlobalEnvironment
            namesNodup).resolveFunction
          entryLocals ids.isScalar (isScalarFundef ids) (absent _ isScalarDistinct)
          isScalarMember
      scalarTest := isScalarHeap entryMemory
      logicalNot := rfl
      condition := rfl
      classifyDecRef := rfl
      decRefResolution :=
        ((Laws.globalEnvironment program runtime entryMemory).toProgramGlobalEnvironment
            namesNodup).resolveFunction
          entryLocals ids.decRef _ (absent _ decRefDistinct) decRefMember
      decRefExternal := decRefExternal
      freeLocals := freed }

end DecRef

end LeanCodegen.CompCert.V318.Concrete.Runtime

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/--
The call of the Clight1 `lean_dec` over the identifiers `decIds` on the object `(block, 0)`, at a
runtime that includes the adapted `lean_is_scalar`, under the facts of its object path (the
definition names distinct, `decIds.isScalar` the adapted `lean_is_scalar`, `decIds.decRef` the
external `lean_dec_ref`, the temporary, `decIds.isScalar` and `decIds.decRef` not the parameter)
and an owned decrement `decrement` of that pointer at `memory`, the contract of the external
`lean_dec_ref` (`DecRefRuntimeLayer.OwnedDecrement`): from `memory`, the call without a result
from every caller frame runs back to the caller, which executes `skip` with its own temporaries,
in a memory that keeps every valid block of `memory` outside the decrement's footprint. Only
`lean_is_scalar` and the external `lean_dec_ref` run. The scalar path is `decScalar_callSteps`.

Scope: the OfBitVec development models lean.h:2156's sequence (the borrowed conversion, then
`lean_dec`, then the scalar) and restricts itself to tagged inputs below `2^63`, with no claim for
the heap-backed decrement case. This theorem is about `lean_dec` alone, not about
`lean_uintN_of_nat_mk` on a heap-backed `Nat`.
-/
theorem decObject_callSteps (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {decIds : CtorReleaseHeaderClight.Identifiers}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (isScalarMember :
      (decIds.isScalar, .function (CtorReleaseHeaderClight.isScalarFundef decIds)) ∈
        program.input.definitions)
    (decRefMember :
      (decIds.decRef,
          .function
            (GeneratedMain.Clight1Execution.RefCount.decRefExternalFundef decIds
              (DecRefRuntimeLayer.external LP64ClightContext.context))) ∈
        program.input.definitions)
    (callDistinct : decIds.projection.callTemporary ≠ decIds.projection.objectParameter)
    (isScalarDistinct : decIds.isScalar ≠ decIds.projection.objectParameter)
    (decRefDistinct : decIds.decRef ≠ decIds.projection.objectParameter)
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory : Memory.State} {block : Block}
    (decrement :
      DecRefRuntimeLayer.OwnedDecrement runtime locals (.pointer block Offset.zero) memory) :
    ∃ finalMemory : Memory.State,
      memory.PreservesReservedBlocks
          (fun other => memory.validBlock other ∧ ¬ decrement.footprint other) finalMemory ∧
      ∀ (caller : Clight.Function)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (GeneratedMain.DataRuntimeHeaderClight.decFunction decIds))
            [.pointer block Offset.zero]
            (.call none caller callerLocals callerTemps continuation) memory)
          (GeneratedMain.Clight1Execution.RefCount.decHeapTraces (clightModel program runtime)
            (AdaptedHeader.isScalarTraces (clightModel program runtime))
            [(clightModel program runtime).emptyTrace, (clightModel program runtime).emptyTrace])
          (.executing caller .skip continuation callerLocals callerTemps finalMemory) := by
  obtain ⟨finalMemory, ⟨⟨_, _, execution⟩⟩, preservation⟩ :=
    DecRef.exists_decHeapExternalExecution program runtime namesNodup isScalarMember
      decRefMember callDistinct isScalarDistinct decRefDistinct
      (fun _ => isScalar.call (.heap (by decide))) decrement
  exact ⟨finalMemory, preservation, execution.steps⟩


/-- `ofBitVecSlicesProgram` with the external `lean_dec_ref` declared at `decIdentifiers.decRef`
(`29`), the identifier that the object path of its `lean_dec` calls. -/
def ofBitVecDecRefProgram : CheckedProgram where
  input :=
    { compositeTypes := []
      definitions :=
        ofBitVecSlicesProgram.input.definitions ++
          [(decIdentifiers.decRef,
            .function
              (GeneratedMain.Clight1Execution.RefCount.decRefExternalFundef decIdentifiers
                (DecRefRuntimeLayer.external LP64ClightContext.context)))]
      publicNames := ofBitVecSlicesProgram.input.publicNames
      main := ofBitVecSlicesProgram.input.main }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/--
The program premises of `decObject_callSteps` hold at a concrete program: in
`ofBitVecDecRefProgram`, over `decIdentifiers`, the call of the Clight1 `lean_dec` on every owned
object `(block, 0)` runs back to the caller, at every runtime that includes the adapted
`lean_is_scalar`. The contract `DecRefRuntimeLayer.OwnedDecrement` of the external `lean_dec_ref`
has its own instances (`OwnedDecrement.ofShared`, `OwnedDecrement.ofLeaf`).
-/
theorem decObject_callSteps_ofBitVecDecRefProgram {runtime : Runtime.Interface}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory : Memory.State} {block : Block}
    (decrement :
      DecRefRuntimeLayer.OwnedDecrement runtime locals (.pointer block Offset.zero) memory) :
    ∃ finalMemory : Memory.State,
      memory.PreservesReservedBlocks
          (fun other => memory.validBlock other ∧ ¬ decrement.footprint other) finalMemory ∧
      ∀ (caller : Clight.Function)
        (callerLocals :
          ClightSemantics.LocalEnvironment (clightModel ofBitVecDecRefProgram runtime))
        (callerTemps :
          ClightSemantics.TempEnvironment (clightModel ofBitVecDecRefProgram runtime))
        (continuation :
          ClightSemantics.Continuation (clightModel ofBitVecDecRefProgram runtime)),
        ClightSemantics.Steps (clightModel ofBitVecDecRefProgram runtime)
          (Clight1FunctionEntry ofBitVecDecRefProgram runtime)
          (.calling (.internal
              (GeneratedMain.DataRuntimeHeaderClight.decFunction decIdentifiers))
            [.pointer block Offset.zero]
            (.call none caller callerLocals callerTemps continuation) memory)
          (GeneratedMain.Clight1Execution.RefCount.decHeapTraces
            (clightModel ofBitVecDecRefProgram runtime)
            (AdaptedHeader.isScalarTraces (clightModel ofBitVecDecRefProgram runtime))
            [(clightModel ofBitVecDecRefProgram runtime).emptyTrace,
              (clightModel ofBitVecDecRefProgram runtime).emptyTrace])
          (.executing caller .skip continuation callerLocals callerTemps finalMemory) :=
  decObject_callSteps isScalar (by decide +kernel) (List.mem_append_left _ (.head _))
    (List.mem_append_right _ (.head _)) (by decide) (by decide) (by decide) decrement

end Concrete

end LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec
