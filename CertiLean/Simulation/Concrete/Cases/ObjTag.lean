/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.IsScalar
import CertiLean.Simulation.Cases.Tag
import CertiLean.Simulation.Concrete.Main.Inline
import CertiLean.Simulation.Concrete.Cases.Arm
import CertiLean.Simulation.Concrete.Laws
import CertiLean.Simulation.Concrete.Call.Frame

/-!
# `lean_obj_tag` under `function_entry1`

The closed end-to-end chain runs Clight1, where function entry allocates every
parameter in memory (`function_entry1`). This module proves that the Clight1
form of the adapted header's `lean_obj_tag` (`Clight1Header.objectTagFunction`)
runs to its return in the concrete CompCert 3.18 model with the
`lean_is_scalar` layer (`IsScalarRuntimeLayer.extend base`), for any program
containing the header slice (`Clight1ObjectTagSlice`), on two kinds of argument:

* `exists_clight1ObjectTagHeapCallee`: on a heap object at offset zero whose
  `m_tag` byte holds `tag`, it returns `tag`;
* `exists_clight1ObjectTagTaggedCallee`: on the tagged word `2 * payload + 1`
  of a payload below `2^32`, it returns the payload.

In both cases the final memory preserves every block of the entry memory: the
callee's own allocations and frees are an extension of the caller's world.
The steps are proved generically in `clight1_objectTag_heap_steps` and
`clight1_objectTag_scalar_steps`; the internal `lean_ptr_tag` and `lean_unbox`
calls are `exists_clight1PointerTagExecution` and
`exists_clight1UnboxExecution`.

The only assumption is the `lean_is_scalar` transition
`IsScalarRuntimeLayer.Call` of the adapted header; everything else
is stock CompCert 3.18 semantics.

The second part uses these callees for `cases` on an object
discriminant whose alternatives take an optimized two-arm route, emitted as
`if (lean_obj_tag(x) == cidx) ... else ...`:

* `exists_framedObjectTagSetup`: the setup call of `lean_obj_tag` into a fresh
  temporary runs to completion and the lowered tag evaluates to `Vint tag`, the
  memory after the call preserves every valid `reserved` block of the entry
  memory, and the located entry of the `cases` survives the call in an
  extension of the world; it is the setup of every branch on the tag, and
  `exists_framedObjectTagSetup_of_callee` is the same step from any run of the
  callee on the discriminant;
* `exists_framedObjectTagCondition`: the setup call of `lean_obj_tag` runs to
  completion, the condition evaluates to `cidx = tag`, the memory after the
  call preserves every valid `reserved` block of the entry memory
  (`Memory.State.PreservesReservedBlocks`, `Call.Frame`), and the located
  entry of the `cases` survives the call in an extension of the world;
  `exists_objectTagCondition` is the same step without the memory frame, and
  `exists_framedObjectTagCondition_of_callee` the same step from any run of the
  callee, through the condition of the lowered tag
  (`exists_objectTagEquality_of_lowering`);
* `LocatedEntryRelation.objectTagIfSimulation` (two
  constructor arms) builds the recursive generated-body simulation of the `cases`
  from recursive simulations of the selected arm, entered with
  `LocatedEntryRelation.selectedCase` after the call;
  `LocatedEntryRelation.objectTagIfSimulation_of_callee` builds it from any run of
  the callee on the values of the discriminant.

The discriminant must be a constructor value (`ObjectTagDiscriminant`): a
tagged scalar below `2^32`, or a heap constructor, whose tag read comes from
the world's constructor-heap relation.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.Clight1.InternalExecution

section Clight1ObjectTag

open LeanObjectTagClight

/-- The Clight1 body of `lean_obj_tag`: the parameter is read from memory. -/
def clight1ObjectTagBody (ids : InlineHeaderClight.Identifiers) :
    Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      .call (some ids.isScalarTemporary)
        (functionExpression ids.isScalar (InlineHeaderClight.objectTagIdentifiers ids) uint8Type)
        [Clight1Execution.ObjectTag.objectArgument ids]])
    (.ifThenElse (.tempVariable ids.isScalarTemporary uint8Type)
      (.sequence
        (Clight.Statement.makeSeq [
          .call (some ids.unboxTemporary)
            (functionExpression ids.unbox (InlineHeaderClight.objectTagIdentifiers ids) uint64Type)
            [Clight1Execution.ObjectTag.objectArgument ids]])
        (.return (some (.tempVariable ids.unboxTemporary uint64Type))))
      (.sequence
        (Clight.Statement.makeSeq [
          .call (some ids.pointerTagTemporary)
            (functionExpression ids.pointerTag
                (InlineHeaderClight.objectTagIdentifiers ids) uint8Type)
            [Clight1Execution.ObjectTag.objectArgument ids]])
        (.return
          (some (.tempVariable ids.pointerTagTemporary uint8Type)))))

/-- The Clight1 body of `lean_obj_tag` once its parameter reads are restored. -/
theorem clight1ObjectTagFunction_body
    (ids : InlineHeaderClight.Identifiers)
    (parameter_ne_isScalarTemporary :
      ids.projection.objectParameter ≠ ids.isScalarTemporary)
    (parameter_ne_pointerTagTemporary :
      ids.projection.objectParameter ≠ ids.pointerTagTemporary)
    (parameter_ne_unboxTemporary :
      ids.projection.objectParameter ≠ ids.unboxTemporary) :
    (Clight1Header.objectTagFunction ids).body = clight1ObjectTagBody ids := by
  simp [Clight1Header.objectTagFunction, Clight1Header.withoutLiftedLocals,
    Clight1.RestoreLiftedBindings.function,
    Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression,
    Clight1.RestoreLiftedBindings.bindingType?,
    LeanObjectTagClight.objectTagFunction, objectTagBody, isScalarCall,
    unboxCall, pointerTagCall, scalarBranch, heapBranch,
    objectTagCondition, ObjectHeaderIdentifiers.objectArgument,
    functionExpression, Clight.Statement.makeSeq,
    Clight.Statement.makeSeqFrom, InlineHeaderClight.objectTagIdentifiers,
    clight1ObjectTagBody, Clight1Execution.ObjectTag.objectArgument,
    parameter_ne_isScalarTemporary, parameter_ne_pointerTagTemporary,
    parameter_ne_unboxTemporary]

/--
The heap branch of the Clight1 `lean_obj_tag` in any Clight model: the call
to the external `lean_is_scalar` returns a false value, `lean_ptr_tag` runs as
an internal call, and its result is returned as `uint32_t`.
-/
theorem clight1_objectTag_heap_steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : InlineHeaderClight.Identifiers}
    {objectValue isScalarValue tagValue resultValue : model.Value}
    {isScalarFunctionValue pointerTagFunctionValue : model.Value}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    {pointerTagTraces : List model.Trace}
    (body :
      (Clight1Header.objectTagFunction ids).body = clight1ObjectTagBody ids)
    (entry :
      functionEntry (Clight1Header.objectTagFunction ids) [objectValue]
        initialMemory locals temps bodyMemory)
    (arguments :
      ∀ currentTemps : ClightSemantics.TempEnvironment model,
        ClightSemantics.EvalExprList model locals currentTemps bodyMemory
          [Clight1Execution.ObjectTag.objectArgument ids]
          [(InlineHeaderClight.objectTagIdentifiers ids).objectPointerType] [objectValue])
    (classifyIsScalar :
      model.classifyFunction ((InlineHeaderClight.objectTagIdentifiers ids).unaryFunctionType
          uint8Type) =
        some ([(InlineHeaderClight.objectTagIdentifiers ids).objectPointerType], uint8Type,
          Clight.defaultCallingConvention))
    (evalIsScalar :
      ∀ currentTemps : ClightSemantics.TempEnvironment model,
        ClightSemantics.EvalExpr model locals currentTemps bodyMemory
          (functionExpression ids.isScalar (InlineHeaderClight.objectTagIdentifiers ids) uint8Type)
          isScalarFunctionValue)
    (findIsScalar :
      model.findFunction isScalarFunctionValue =
        some (isScalarFundef (InlineHeaderClight.objectTagIdentifiers ids)))
    (scalarTest :
      model.externalCall AdaptedHeader.isScalar [objectValue] bodyMemory
        model.emptyTrace isScalarValue bodyMemory)
    (isScalarFalse :
      model.boolValue isScalarValue uint8Type bodyMemory = some false)
    (evalPointerTag :
      ∀ currentTemps : ClightSemantics.TempEnvironment model,
        ClightSemantics.EvalExpr model locals currentTemps bodyMemory
          (functionExpression ids.pointerTag
              (InlineHeaderClight.objectTagIdentifiers ids) uint8Type)
          pointerTagFunctionValue)
    (findPointerTag :
      model.findFunction pointerTagFunctionValue =
        some (.internal (Clight1Header.pointerTagFunction ids)))
    (executePointerTag :
      ∀ continuation : ClightSemantics.Continuation model,
        ClightSemantics.Steps model functionEntry
          (.calling (.internal (Clight1Header.pointerTagFunction ids))
            [objectValue]
            (.call (some ids.pointerTagTemporary)
              (Clight1Header.objectTagFunction ids) locals
              (temps.set ids.isScalarTemporary isScalarValue) continuation)
            bodyMemory)
          pointerTagTraces
          (.executing (Clight1Header.objectTagFunction ids) .skip
            continuation locals
            ((temps.set ids.isScalarTemporary isScalarValue).set
              ids.pointerTagTemporary tagValue)
            callMemory))
    (returnCast :
      model.cast tagValue uint8Type uint32Type callMemory = some resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals) callMemory finalMemory)
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (Clight1Header.objectTagFunction ids))
        [objectValue]
        (.call (some result) caller callerLocals callerTemps continuation)
        initialMemory)
      (executionTraces model (AdaptedHeader.isScalarTraces model)
        pointerTagTraces)
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result resultValue) finalMemory) := by
  have executeIsScalar :
      ∀ continuation : ClightSemantics.Continuation model,
        ClightSemantics.Steps model functionEntry
          (.calling (isScalarFundef (InlineHeaderClight.objectTagIdentifiers ids)) [objectValue]
            (.call (some ids.isScalarTemporary)
              (Clight1Header.objectTagFunction ids) locals temps
              continuation)
            bodyMemory)
          (AdaptedHeader.isScalarTraces model)
          (.executing (Clight1Header.objectTagFunction ids) .skip
            continuation locals (temps.set ids.isScalarTemporary isScalarValue)
            bodyMemory) :=
    fun continuation =>
      AdaptedHeader.isScalar_steps scalarTest _ _ _ _ continuation
  rw [clight1ObjectTagBody] at body
  clight_steps [entry, body, classifyIsScalar, evalIsScalar, arguments,
    findIsScalar, executeIsScalar, isScalarFalse, evalPointerTag,
    findPointerTag, executePointerTag, returnCast, freeLocals]

/--
The scalar branch of the Clight1 `lean_obj_tag` in any Clight model: the call
to the external `lean_is_scalar` returns a true value, `lean_unbox` runs as an
internal call, and its result is returned as `uint32_t`.
-/
theorem clight1_objectTag_scalar_steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : InlineHeaderClight.Identifiers}
    {objectValue isScalarValue unboxValue resultValue : model.Value}
    {isScalarFunctionValue unboxFunctionValue : model.Value}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    {unboxTraces : List model.Trace}
    (body :
      (Clight1Header.objectTagFunction ids).body = clight1ObjectTagBody ids)
    (entry :
      functionEntry (Clight1Header.objectTagFunction ids) [objectValue]
        initialMemory locals temps bodyMemory)
    (arguments :
      ∀ currentTemps : ClightSemantics.TempEnvironment model,
        ClightSemantics.EvalExprList model locals currentTemps bodyMemory
          [Clight1Execution.ObjectTag.objectArgument ids]
          [(InlineHeaderClight.objectTagIdentifiers ids).objectPointerType] [objectValue])
    (classifyIsScalar :
      model.classifyFunction ((InlineHeaderClight.objectTagIdentifiers ids).unaryFunctionType
          uint8Type) =
        some ([(InlineHeaderClight.objectTagIdentifiers ids).objectPointerType], uint8Type,
          Clight.defaultCallingConvention))
    (classifyUnbox :
      model.classifyFunction ((InlineHeaderClight.objectTagIdentifiers ids).unaryFunctionType
          uint64Type) =
        some ([(InlineHeaderClight.objectTagIdentifiers ids).objectPointerType], uint64Type,
          Clight.defaultCallingConvention))
    (evalIsScalar :
      ∀ currentTemps : ClightSemantics.TempEnvironment model,
        ClightSemantics.EvalExpr model locals currentTemps bodyMemory
          (functionExpression ids.isScalar (InlineHeaderClight.objectTagIdentifiers ids) uint8Type)
          isScalarFunctionValue)
    (findIsScalar :
      model.findFunction isScalarFunctionValue =
        some (isScalarFundef (InlineHeaderClight.objectTagIdentifiers ids)))
    (scalarTest :
      model.externalCall AdaptedHeader.isScalar [objectValue] bodyMemory
        model.emptyTrace isScalarValue bodyMemory)
    (isScalarTrue :
      model.boolValue isScalarValue uint8Type bodyMemory = some true)
    (evalUnbox :
      ∀ currentTemps : ClightSemantics.TempEnvironment model,
        ClightSemantics.EvalExpr model locals currentTemps bodyMemory
          (functionExpression ids.unbox (InlineHeaderClight.objectTagIdentifiers ids) uint64Type)
          unboxFunctionValue)
    (findUnbox :
      model.findFunction unboxFunctionValue =
        some (.internal (Clight1Header.unboxFunction ids)))
    (executeUnbox :
      ∀ continuation : ClightSemantics.Continuation model,
        ClightSemantics.Steps model functionEntry
          (.calling (.internal (Clight1Header.unboxFunction ids))
            [objectValue]
            (.call (some ids.unboxTemporary)
              (Clight1Header.objectTagFunction ids) locals
              (temps.set ids.isScalarTemporary isScalarValue) continuation)
            bodyMemory)
          unboxTraces
          (.executing (Clight1Header.objectTagFunction ids) .skip
            continuation locals
            ((temps.set ids.isScalarTemporary isScalarValue).set
              ids.unboxTemporary unboxValue)
            callMemory))
    (returnCast :
      model.cast unboxValue uint64Type uint32Type callMemory =
        some resultValue)
    (freeLocals :
      model.freeLocals (model.blocksOfLocals locals) callMemory finalMemory)
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (Clight1Header.objectTagFunction ids))
        [objectValue]
        (.call (some result) caller callerLocals callerTemps continuation)
        initialMemory)
      (executionTraces model (AdaptedHeader.isScalarTraces model)
        unboxTraces)
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result resultValue) finalMemory) := by
  have executeIsScalar :
      ∀ continuation : ClightSemantics.Continuation model,
        ClightSemantics.Steps model functionEntry
          (.calling (isScalarFundef (InlineHeaderClight.objectTagIdentifiers ids)) [objectValue]
            (.call (some ids.isScalarTemporary)
              (Clight1Header.objectTagFunction ids) locals temps
              continuation)
            bodyMemory)
          (AdaptedHeader.isScalarTraces model)
          (.executing (Clight1Header.objectTagFunction ids) .skip
            continuation locals (temps.set ids.isScalarTemporary isScalarValue)
            bodyMemory) :=
    fun continuation =>
      AdaptedHeader.isScalar_steps scalarTest _ _ _ _ continuation
  rw [clight1ObjectTagBody] at body
  clight_steps [entry, body, classifyIsScalar, evalIsScalar, arguments,
    findIsScalar, executeIsScalar, isScalarTrue, classifyUnbox, evalUnbox,
    findUnbox, executeUnbox, returnCast, freeLocals]

/--
What a checked program must contain for the Clight1 `lean_obj_tag` slice of
the adapted header to run under `function_entry1`: the adapted external
`lean_is_scalar` and the Clight1 forms of `lean_unbox`, `lean_ptr_tag` and
`lean_obj_tag` under uniquely named globals, the checked `lean_object`
layout, and the identifier separations that hold for the pinned header.
-/
structure Clight1ObjectTagSlice
    (program : CheckedProgram) (ids : InlineHeaderClight.Identifiers) :
    Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  isScalarMember :
    (ids.isScalar, .function (isScalarFundef (InlineHeaderClight.objectTagIdentifiers ids))) ∈
      program.input.definitions
  unboxMember :
    (ids.unbox, .function (.internal (Clight1Header.unboxFunction ids))) ∈
      program.input.definitions
  pointerTagMember :
    (ids.pointerTag,
      .function (.internal (Clight1Header.pointerTagFunction ids))) ∈
      program.input.definitions
  objectTagMember :
    (ids.objectTag,
      .function (.internal (Clight1Header.objectTagFunction ids))) ∈
      program.input.definitions
  objectLayout :
    program.composites ids.projection.objectComposite =
      some (InlineHeaderClight.objectTagIdentifiers ids).objectLayout
  parameter_ne_isScalarTemporary :
    ids.projection.objectParameter ≠ ids.isScalarTemporary
  parameter_ne_pointerTagTemporary :
    ids.projection.objectParameter ≠ ids.pointerTagTemporary
  parameter_ne_unboxTemporary :
    ids.projection.objectParameter ≠ ids.unboxTemporary
  isScalar_ne_parameter : ids.isScalar ≠ ids.projection.objectParameter
  unbox_ne_parameter : ids.unbox ≠ ids.projection.objectParameter
  pointerTag_ne_parameter : ids.pointerTag ≠ ids.projection.objectParameter
  tagField_ne_referenceCountField :
    ids.projection.tagField ≠ ids.projection.referenceCountField
  tagField_ne_scalarSizeField :
    ids.projection.tagField ≠ ids.projection.scalarSizeField
  tagField_ne_otherField :
    ids.projection.tagField ≠ ids.projection.otherField

/-- A load from an existing block survives every memory that preserves it. -/
theorem tagRead_preserved
    {memory later : Memory.State}
    {block : Block}
    {word : UInt32}
    (valid : memory.validBlock block)
    (preservation : memory.PreservesExistingBlocks later)
    (tagRead :
      Memory.dereference signedIntType memory block (Offset.ofInt 4)
        (.bits .i32 .unsigned 24 8) (.int word)) :
    Memory.dereference signedIntType later block (Offset.ofInt 4)
      (.bits .i32 .unsigned 24 8) (.int word) := by
  unfold Memory.dereference at tagRead ⊢
  rw [← preservation.dereferenceLocation valid signedIntType
    (Offset.ofInt 4) (.bits .i32 .unsigned 24 8)]
  exact tagRead

/--
The Clight1 `lean_ptr_tag` callee on a heap object whose `m_tag` byte holds
`tag`, entered from any memory that preserves the object's block.
-/
theorem exists_clight1PointerTagExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    (slice : Clight1ObjectTagSlice program ids)
    {memory : Memory.State}
    {block : Block}
    {tag : Nat}
    (valid : memory.validBlock block)
    (tagRead :
      Memory.dereference signedIntType memory block (Offset.ofInt 4)
        (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag))) :
    ∃ finalMemory,
      Nonempty
          (Σ bodyMemory,
            Clight1Execution.ObjectTag.PointerTagExecution
              (clightModel program runtime)
              (Laws.Clight1FunctionEntry program runtime)
              ids (.pointer block Offset.zero) (.int (UInt32.ofNat tag))
              memory bodyMemory finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (Clight1Header.pointerTagFunction ids) ids.projection.objectParameter
      ((InlineHeaderClight.objectTagIdentifiers ids).objectPointerType) (.pointer block Offset.zero)
          memory
      rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback
        _ _ block Offset.zero)
  have bodyTag := tagRead_preserved valid entryPreservation tagRead
  have fieldLoad :
      (clightModel program runtime).dereference signedIntType bodyMemory
        block
        ((clightModel program runtime).addOffset Offset.zero
          (Offset.ofInt 4))
        (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag)) := by
    show Memory.dereference signedIntType bodyMemory block
      (Offset.add Offset.zero (Offset.ofInt 4)) _ _
    rw [Offset.zero_add]
    exact bodyTag
  obtain ⟨finalMemory, ⟨execution⟩, preservation⟩ :=
    Laws.GeneratedMain.Clight1Execution.ObjectTag.pointerTagWithCleanup
      program runtime locals temps entry parameter rfl rfl
      (tagFieldOffset_of_layout (ids :=
          InlineHeaderClight.objectTagIdentifiers ids) slice.objectLayout
        slice.tagField_ne_referenceCountField
        slice.tagField_ne_scalarSizeField slice.tagField_ne_otherField
        runtime)
      fieldLoad (cast_tag_uint8 program runtime bodyMemory (tagRead_lt tagRead))
  exact ⟨finalMemory, ⟨⟨bodyMemory, execution⟩⟩, preservation⟩

/--
The heap branch of the Clight1 `lean_obj_tag` in the concrete CompCert 3.18
model with the adapted header and `function_entry1`, on a heap object at
offset zero whose `m_tag` byte holds `tag`: it returns `tag`, and the final
memory preserves every block of the entry memory.

Every step is a stock CompCert 3.18 fact proved here except the
`lean_is_scalar` call, which is the assumed external transition
`IsScalarRuntimeLayer.Call.heap` of the adapted header.
-/
theorem exists_clight1ObjectTagHeapCallee
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    (slice : Clight1ObjectTagSlice program ids)
    {memory : Memory.State}
    {block : Block}
    {tag : Nat}
    (valid : memory.validBlock block)
    (tagRead :
      Memory.dereference signedIntType memory block (Offset.ofInt 4)
        (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag)))
    (result : Clight.Ident)
    (callerLocals :
      ClightSemantics.LocalEnvironment (clightModel program (extend base)))
    (callerTemps :
      ClightSemantics.TempEnvironment (clightModel program (extend base))) :
    ∃ finalMemory,
      Nonempty
          (RuntimeRefinement.InternalCalleeExecution
            (clightModel program (extend base))
            (Laws.Clight1FunctionEntry program (extend base))
            (Clight1Header.objectTagFunction ids) (.pointer block Offset.zero)
            (.int (UInt32.ofNat tag)) result callerLocals callerTemps memory
            finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program
      (extend base) (Clight1Header.objectTagFunction ids)
      ids.projection.objectParameter ((InlineHeaderClight.objectTagIdentifiers
          ids).objectPointerType)
      (.pointer block Offset.zero) memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program (extend base) entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program (extend base)).pointerAssignmentReadback
        _ _ block Offset.zero)
  obtain ⟨callMemory, ⟨⟨_, pointerTag⟩⟩, callPreservation⟩ :=
    exists_clight1PointerTagExecution program (extend base) slice
      (entryPreservation.validBlock valid)
      (tagRead_preserved valid entryPreservation tagRead)
  let globalEnvironment :=
    (Laws.globalEnvironment program (extend base) bodyMemory)
      |>.toProgramGlobalEnvironment slice.namesNodup
  have localAbsent :
      ∀ identifier, identifier ≠ ids.projection.objectParameter →
        locals identifier = none := by
    intro identifier distinct
    apply entry.localAbsent
    simpa [Clight1Header.objectTagFunction, Clight1Header.withoutLiftedLocals,
      Clight1.RestoreLiftedBindings.function,
      LeanObjectTagClight.objectTagFunction,
      InlineHeaderClight.objectTagIdentifiers] using distinct
  let isScalarResolution :=
    globalEnvironment.resolveFunction locals ids.isScalar
      (isScalarFundef
          (InlineHeaderClight.objectTagIdentifiers ids)) (localAbsent _ slice.isScalar_ne_parameter)
      slice.isScalarMember
  let pointerTagResolution :=
    globalEnvironment.resolveInternal locals ids.pointerTag
      ((InlineHeaderClight.objectTagIdentifiers ids).unaryFunctionType uint8Type)
      (Clight1Header.pointerTagFunction ids)
      (localAbsent _ slice.pointerTag_ne_parameter) rfl
      slice.pointerTagMember
  apply
    Laws.executionWithCleanup program (extend base) entry callPreservation
      (fun finalMemory =>
        RuntimeRefinement.InternalCalleeExecution
          (clightModel program (extend base))
          (Laws.Clight1FunctionEntry program (extend base))
          (Clight1Header.objectTagFunction ids) (.pointer block Offset.zero)
          (.int (UInt32.ofNat tag)) result callerLocals callerTemps memory
          finalMemory)
  intro finalMemory freeLocals
  exact {
    traces :=
      executionTraces (clightModel program (extend base))
        (AdaptedHeader.isScalarTraces (clightModel program (extend base)))
        (pointerTag.callee ids.pointerTagTemporary locals
          (temps.set ids.isScalarTemporary (.int (UInt32.ofNat 0)))).traces
    execute := fun caller continuation =>
      clight1_objectTag_heap_steps
        (clight1ObjectTagFunction_body ids
          slice.parameter_ne_isScalarTemporary
          slice.parameter_ne_pointerTagTemporary
          slice.parameter_ne_unboxTemporary)
        entry (fun _ => parameter.singletonArgument rfl) rfl
        (isScalarResolution.evaluation)
        isScalarResolution.findFunction (heap_external block)
        (boolValue_zero program (extend base) bodyMemory)
        (pointerTagResolution.evaluation)
        pointerTagResolution.findFunction
        (fun continuation =>
          (pointerTag.callee ids.pointerTagTemporary locals
            (temps.set ids.isScalarTemporary (.int (UInt32.ofNat 0)))).execute
            (Clight1Header.objectTagFunction ids) continuation)
        (cast_uint8_uint32 program (extend base) callMemory _) freeLocals
        caller result callerLocals callerTemps continuation }

/-- A tagged object word reads back from an object-pointer local. -/
theorem taggedWord_readback
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (ids : InlineHeaderClight.Identifiers)
    (word : UInt64) :
    ClightSemantics.AssignmentReadback (clightModel program runtime)
      ((InlineHeaderClight.objectTagIdentifiers ids).objectPointerType) (.long word) := by
  apply (Laws.byValueAssignment program runtime).byValueReadback
    (.pointer _ _)
  intro memory
  rfl

/--
The Clight1 `lean_unbox` callee on the tagged word of a payload below
`2^32`, from any memory: it returns the payload as a 64-bit word.
-/
theorem exists_clight1UnboxExecution
    (program : CheckedProgram)
    (base : Runtime.Interface)
    (ids : InlineHeaderClight.Identifiers)
    {payload : Nat}
    (memory : Memory.State)
    (payload_lt_uint32 : payload < UInt32.size) :
    ∃ finalMemory,
      Nonempty
          (Σ bodyMemory,
            Clight1Execution.ObjectTag.UnboxExecution
              (clightModel program (extend base))
              (Laws.Clight1FunctionEntry program (extend base)) ids
              (taggedScalarObjectValue (clightModel program (extend base))
                payload)
              (taggedScalarPayloadValue (clightModel program (extend base))
                payload)
              memory bodyMemory finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program
      (extend base) (Clight1Header.unboxFunction ids)
      ids.projection.objectParameter ((InlineHeaderClight.objectTagIdentifiers
          ids).objectPointerType)
      (taggedScalarObjectValue (clightModel program (extend base)) payload)
      memory rfl rfl (.pointer _ _)
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      (taggedWord_readback program (extend base) ids _)
  have operators :=
    taggedOperators program base
        (InlineHeaderClight.objectTagIdentifiers ids) bodyMemory payload_lt_uint32
  obtain ⟨finalMemory, ⟨execution⟩, preservation⟩ :=
    Laws.GeneratedMain.Clight1Execution.ObjectTag.unboxWithCleanup
      program (extend base) locals temps entry parameter
      operators.pointerCast operators.shift operators.unboxReturnCast
  exact ⟨finalMemory, ⟨⟨bodyMemory, execution⟩⟩, preservation⟩

/--
The scalar branch of the Clight1 `lean_obj_tag` in the concrete CompCert
3.18 model with the adapted header and `function_entry1`, on the tagged word
of a payload below `2^32`: it returns the payload, and the final memory
preserves every block of the entry memory.

Every step is a stock CompCert 3.18 fact proved here except the
`lean_is_scalar` call, which is the assumed external transition
`IsScalarRuntimeLayer.Call.tagged` of the adapted header.
-/
theorem exists_clight1ObjectTagTaggedCallee
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    (slice : Clight1ObjectTagSlice program ids)
    {payload : Nat}
    (memory : Memory.State)
    (payload_lt_uint32 : payload < UInt32.size)
    (result : Clight.Ident)
    (callerLocals :
      ClightSemantics.LocalEnvironment (clightModel program (extend base)))
    (callerTemps :
      ClightSemantics.TempEnvironment (clightModel program (extend base))) :
    ∃ finalMemory,
      Nonempty
          (RuntimeRefinement.InternalCalleeExecution
            (clightModel program (extend base))
            (Laws.Clight1FunctionEntry program (extend base))
            (Clight1Header.objectTagFunction ids)
            (taggedScalarObjectValue (clightModel program (extend base))
              payload)
            (taggedScalarResultValue (clightModel program (extend base))
              payload)
            result callerLocals callerTemps memory finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program
      (extend base) (Clight1Header.objectTagFunction ids)
      ids.projection.objectParameter ((InlineHeaderClight.objectTagIdentifiers
          ids).objectPointerType)
      (taggedScalarObjectValue (clightModel program (extend base)) payload)
      memory rfl rfl (.pointer _ _)
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      (taggedWord_readback program (extend base) ids _)
  obtain ⟨callMemory, ⟨⟨_, unbox⟩⟩, callPreservation⟩ :=
    exists_clight1UnboxExecution program base ids bodyMemory payload_lt_uint32
  have bodyOperators :=
    taggedOperators program base
        (InlineHeaderClight.objectTagIdentifiers ids) bodyMemory payload_lt_uint32
  have callOperators :=
    taggedOperators program base
        (InlineHeaderClight.objectTagIdentifiers ids) callMemory payload_lt_uint32
  let globalEnvironment :=
    (Laws.globalEnvironment program (extend base) bodyMemory)
      |>.toProgramGlobalEnvironment slice.namesNodup
  have localAbsent :
      ∀ identifier, identifier ≠ ids.projection.objectParameter →
        locals identifier = none := by
    intro identifier distinct
    apply entry.localAbsent
    simpa [Clight1Header.objectTagFunction, Clight1Header.withoutLiftedLocals,
      Clight1.RestoreLiftedBindings.function,
      LeanObjectTagClight.objectTagFunction,
      InlineHeaderClight.objectTagIdentifiers] using distinct
  let isScalarResolution :=
    globalEnvironment.resolveFunction locals ids.isScalar
      (isScalarFundef
          (InlineHeaderClight.objectTagIdentifiers ids)) (localAbsent _ slice.isScalar_ne_parameter)
      slice.isScalarMember
  let unboxResolution :=
    globalEnvironment.resolveInternal locals ids.unbox
      ((InlineHeaderClight.objectTagIdentifiers ids).unaryFunctionType uint64Type)
      (Clight1Header.unboxFunction ids)
      (localAbsent _ slice.unbox_ne_parameter) rfl slice.unboxMember
  apply
    Laws.executionWithCleanup program (extend base) entry callPreservation
      (fun finalMemory =>
        RuntimeRefinement.InternalCalleeExecution
          (clightModel program (extend base))
          (Laws.Clight1FunctionEntry program (extend base))
          (Clight1Header.objectTagFunction ids)
          (taggedScalarObjectValue (clightModel program (extend base))
            payload)
          (taggedScalarResultValue (clightModel program (extend base))
            payload)
          result callerLocals callerTemps memory finalMemory)
  intro finalMemory freeLocals
  exact {
    traces :=
      executionTraces (clightModel program (extend base))
        (AdaptedHeader.isScalarTraces (clightModel program (extend base)))
        (unbox.callee ids.unboxTemporary locals
          (temps.set ids.isScalarTemporary
            (taggedScalarTrueValue (clightModel program (extend base))))).traces
    execute := fun caller continuation =>
      clight1_objectTag_scalar_steps
        (clight1ObjectTagFunction_body ids
          slice.parameter_ne_isScalarTemporary
          slice.parameter_ne_pointerTagTemporary
          slice.parameter_ne_unboxTemporary)
        entry (fun _ => parameter.singletonArgument rfl) rfl rfl
        (isScalarResolution.evaluation)
        isScalarResolution.findFunction bodyOperators.scalarTest
        bodyOperators.boolTrue
        (unboxResolution.evaluation)
        unboxResolution.findFunction
        (fun continuation =>
          (unbox.callee ids.unboxTemporary locals
            (temps.set ids.isScalarTemporary
              (taggedScalarTrueValue
                (clightModel program (extend base))))).execute
            (Clight1Header.objectTagFunction ids) continuation)
        callOperators.objectTagReturnCast freeLocals
        caller result callerLocals callerTemps continuation }

end Clight1ObjectTag

end CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain

namespace LocatedEntryRelation

/--
A located entry survives a target transition that keeps the generated
function's locals and preserves every existing memory block: for any final
temporaries, the same located relation holds in some extension of the world,
at the same lowering state, code, Clight tail and lexical root.
-/
theorem preserveTarget
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory finalMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals initialTemps allocation initialMemory
        sourceJoins sourceState code clightTail root)
    (finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (preservation : initialMemory.PreservesExistingBlocks finalMemory) :
    ∃ laterAllocation,
      allocation.Extends laterAllocation ∧
        LocatedEntryRelation program runtime projectionIds
          directContext function functionStringTable functionContinuation
          loweringState targetLocals finalTemps laterAllocation finalMemory
          sourceJoins sourceState code clightTail root := by
  obtain ⟨laterAllocation, extension, _, state⟩ :=
    located.entry.invariant.state.preserveTarget preservation
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  exact
    ⟨laterAllocation, extension,
      { entry :=
          { invariant :=
              located.entry.invariant.afterTargetStep rfl state
                ⟨{ lexicalEntry with
                    capturedReads :=
                      lexicalEntry.capturedReads.transport
                        located.entry.invariant.state.callerLocals
                        extension preservation }⟩
                located.entry.invariant.returnsReady
                located.entry.invariant.partialApplicationLocalsReady
            checkedLowering := located.entry.checkedLowering
            declaredLocals := located.entry.declaredLocals }
        codeRegion := located.codeRegion }⟩

end LocatedEntryRelation

/--
The CompCert 3.18 equality of a `uint32_t` value with a natural
literal supported on LP64 (an `int` or `long` constant) is defined.
-/
theorem exists_equal_uint32_literal
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : UInt32)
    {pivotTag : Nat}
    (supported :
      EmittedNatLiteralSupported LP64ClightContext.context pivotTag)
    (memory : Memory.State) :
    ∃ conditionValue,
      (clightModel program runtime).binary .equal
          (.int value) (ToClight.intType .unsigned)
          (emittedNatLiteralValue (clightModel program runtime)
            LP64ClightContext.context pivotTag)
          (emittedNatLiteralClightExpr LP64ClightContext.context
            pivotTag).typeOf
          memory =
        some conditionValue := by
  have fit :=
    emittedNatLiteralSupported_lp64_lt LP64ClightContext.context pivotTag
      rfl supported
  rw [emittedNatLiteralValue_lp64 _ _ pivotTag rfl fit,
    emittedNatLiteralClightExpr_lp64 _ pivotTag rfl fit]
  by_cases intFit : pivotTag < 2 ^ 31
  · simp [intFit, Clight.Expr.typeOf,
      clightModel,
      Scalar.binary,
      Scalar.compare,
      Scalar.binaryArithmetic,
      Scalar.evaluateWord,
      Scalar.cast,
      Scalar.valueOfBool,
      Scalar.compareWord,
      ToClight.intType,
      typeConversion,
      removeAttributes,
      changeAttributes,
      classifyCompare,
      classifyBinaryArithmetic,
      binaryArithmeticType,
      classifyCast,
      Scalar.comparisonOfOperation]
  · simp [intFit, Clight.Expr.typeOf,
      clightModel,
      Scalar.binary,
      Scalar.compare,
      Scalar.binaryArithmetic,
      Scalar.evaluateWord,
      Scalar.cast,
      Scalar.valueOfBool,
      Scalar.compareWord,
      ToClight.intType,
      typeConversion,
      removeAttributes,
      changeAttributes,
      classifyCompare,
      classifyBinaryArithmetic,
      binaryArithmeticType,
      classifyCast,
      Scalar.comparisonOfOperation,
      Word32.toLong]

/--
The source discriminant of an object `cases` is a constructor value: a tagged
scalar whose payload is below `2^32`, or a heap object whose payload is a
constructor.
-/
inductive ObjectTagDiscriminant (state : Runtime.State) : Runtime.Value → Prop where
  | tagged (payload : Nat) (fits : payload < UInt32.size) :
      ObjectTagDiscriminant state (.tagged payload)
  | heap (address : SourceAddress) (object : Runtime.HeapObject)
      (lookup : state.heap address = some object)
      (objectFields : List SourceValue) (usizeFields : List UInt64)
      (scalarBytes : List UInt8)
      (constructor :
        object.payload = .constructor objectFields usizeFields scalarBytes) :
      ObjectTagDiscriminant state (.heap address)

/--
The Clight1 `lean_obj_tag` callee on the target value of a constructor
discriminant (`ObjectTagDiscriminant`) related in the current world: the
source case tag is below `2^32`, and the call returns it as an `unsigned int`
with a final memory that preserves every block of the entry memory.

For a tagged scalar this is `exists_clight1ObjectTagTaggedCallee`; for a heap
constructor the `m_tag` read and block validity come from the world's
constructor-heap relation and this is `exists_clight1ObjectTagHeapCallee`.
Both assume `IsScalarRuntimeLayer.Call`.
-/
theorem exists_clight1ObjectTagCallee
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {memory : Memory.State}
    (relation :
      AllocationStateRelation projectionIds reserved allocation sourceState memory)
    {sourceDiscriminant : Runtime.Value}
    {targetValue : Value}
    (valueRelated : allocation.ValueRelation sourceDiscriminant targetValue)
    (discriminant : ObjectTagDiscriminant sourceState sourceDiscriminant)
    {sourceTag : Nat}
    (tagRead : sourceDiscriminant.caseTag? sourceState = some sourceTag)
    (result : Clight.Ident)
    (callerLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base)))
    (callerTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))) :
    sourceTag < UInt32.size ∧
      ∃ finalMemory,
        Nonempty
            (InternalCalleeExecution
              (clightModel program (IsScalarRuntimeLayer.extend base))
              (Laws.Clight1FunctionEntry program
                (IsScalarRuntimeLayer.extend base))
              (Clight1Header.objectTagFunction ids) targetValue
              (.int (UInt32.ofNat sourceTag)) result callerLocals callerTemps
              memory finalMemory) ∧
          memory.PreservesExistingBlocks finalMemory := by
  have representation := valueRelated.representation
  cases discriminant with
  | tagged payload fits =>
      have tag_eq : payload = sourceTag :=
        Option.some.inj (show some payload = some sourceTag from tagRead)
      subst tag_eq
      cases representation with
      | tagged _ _ =>
          exact
            ⟨fits,
              IsScalarRuntimeLayer.exists_clight1ObjectTagTaggedCallee
                program base slice memory fits result callerLocals
                callerTemps⟩
  | heap address object lookup objectFields usizeFields scalarBytes
      constructor =>
      have tag_eq : object.header.tag = sourceTag := by
        have := tagRead
        simp [CertiLean.Runtime.Value.caseTag?, lookup] at this
        exact this
      subst tag_eq
      have layout :=
        (relation.constructors address object objectFields usizeFields
          scalarBytes lookup constructor).layout
      cases representation with
      | heap _ =>
          exact
            ⟨layout.tagFits,
              IsScalarRuntimeLayer.exists_clight1ObjectTagHeapCallee
                program base slice layout.validBlock layout.tagRead result
                callerLocals callerTemps⟩

/--
**Framed setup of the tag of an object discriminant, from a run of the callee.**

The step of `exists_framedObjectTagSetup` for any discriminant on which the Clight1 header
`lean_obj_tag` runs to its return with the source case tag (`tagCallee`, in the world and memory
of the located entry, for every related target value): the setup call runs to completion, the
lowered tag evaluates to `Vint sourceTag`, the memory after the call preserves the `reserved`
blocks, and the located entry holds after the call in an extension of the world. The callee run
is `exists_clight1ObjectTagCallee` on a constructor discriminant.
-/
theorem exists_framedObjectTagSetup_of_callee
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {ids : InlineHeaderClight.Identifiers}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program
        (IsScalarRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        clightTail root)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    {discriminantType : Expr}
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    {sourceDiscriminant : Runtime.Value}
    (sourceRead : sourceState.read discriminant = some sourceDiscriminant)
    {sourceTag : Nat}
    (tagCallee :
      ∀ {targetValue : Value},
        allocation.ValueRelation sourceDiscriminant targetValue →
        ∀ (result : Clight.Ident)
          (callerLocals :
            ClightSemantics.LocalEnvironment
              (clightModel program (IsScalarRuntimeLayer.extend base)))
          (callerTemps :
            ClightSemantics.TempEnvironment
              (clightModel program (IsScalarRuntimeLayer.extend base))),
          sourceTag < UInt32.size ∧
            ∃ finalMemory,
              Nonempty
                  (InternalCalleeExecution
                    (clightModel program (IsScalarRuntimeLayer.extend base))
                    (Laws.Clight1FunctionEntry program
                      (IsScalarRuntimeLayer.extend base))
                    (Clight1Header.objectTagFunction ids) targetValue
                    (.int (UInt32.ofNat sourceTag)) result callerLocals callerTemps
                    targetMemory finalMemory) ∧
                targetMemory.PreservesExistingBlocks finalMemory)
    {tagExpression : Surface.Expr}
    (tagEmission :
      Direct.emitTag directContext discriminant = .ok tagExpression)
    {reserved : Block → Prop}
    (reservedValid : ∀ block, reserved block → targetMemory.validBlock block)
    (continuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))) :
    sourceTag < UInt32.size ∧
    ∃ (tagResult : ToClight.LoweredExpr)
      (tagState : ToClight.State)
      (branchTemps :
        ClightSemantics.TempEnvironment
          (clightModel program (IsScalarRuntimeLayer.extend base)))
      (branchMemory : Memory.State)
      (laterAllocation : BlockAllocation)
      (setupTraces :
        List (clightModel program (IsScalarRuntimeLayer.extend base)).Trace),
      (ToClight.lowerExpr LP64ClightContext.context tagExpression).run loweringState =
          .ok (tagResult, tagState) ∧
        ClightSemantics.Steps
          (clightModel program (IsScalarRuntimeLayer.extend base))
          (Laws.Clight1FunctionEntry program
            (IsScalarRuntimeLayer.extend base))
          (.executing function
            (Clight.Statement.makeSeq tagResult.setup) continuation
            targetLocals targetTemps targetMemory)
          setupTraces
          (.executing function .skip continuation targetLocals branchTemps
            branchMemory) ∧
        ClightSemantics.EvalExpr
          (clightModel program (IsScalarRuntimeLayer.extend base))
          targetLocals branchTemps branchMemory tagResult.value
          (.int (UInt32.ofNat sourceTag)) ∧
        tagResult.value.typeOf = ToClight.intType .unsigned ∧
        targetMemory.PreservesReservedBlocks reserved branchMemory ∧
        allocation.Extends laterAllocation ∧
        LocatedEntryRelation program
          (IsScalarRuntimeLayer.extend base) projectionIds directContext
          function functionStringTable functionContinuation loweringState
          targetLocals branchTemps laterAllocation branchMemory sourceJoins
          sourceState
          (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
          clightTail root := by
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables discriminant := by
    cases lexicalEntry.ready
    assumption
  let read := lexicalEntry.capturedReads.capture inScope sourceRead
  have surfaceType_eq : read.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType read.argumentEmission
      discriminantLookup objectType
  have tagExpression_eq :
      tagExpression =
        Direct.runtimeCall "lean_obj_tag" (.int .unsigned)
          [.local read.sourceName read.sourceSurfaceType] :=
    Except.ok.inj
      (tagEmission.symm.trans
        (emitTag_object directContext discriminant
          (.local read.sourceName read.sourceSurfaceType) discriminantType
          read.argumentEmission discriminantLookup objectType))
  have pointerType :=
    LeanObjectTagClight.lowerLeanObjectPointer LP64ClightContext.context
      (InlineHeaderClight.objectTagIdentifiers ids) leanObjectType
  have bindingType_eq :
      read.sourceBinding.type =
        (InlineHeaderClight.objectTagIdentifiers ids).objectPointerType
          := by
    have translation := read.sourceTypeTranslation
    rw [surfaceType_eq] at translation
    exact Except.ok.inj (translation.symm.trans pointerType)
  have objectArgumentType :
      ToClight.ofType LP64ClightContext.context
          (Surface.Expr.local read.sourceName
            read.sourceSurfaceType).typeOf.decayArgument =
        .ok ((InlineHeaderClight.objectTagIdentifiers ids).objectPointerType)
          := by
    rw [surfaceType_eq]
    simpa [Surface.CType.leanObjectPointer, Surface.Expr.typeOf,
      Surface.CType.decayArgument] using pointerType
  have decay :
      ToClight.decayArray (ToClight.localExpr read.sourceBinding) =
        ToClight.localExpr read.sourceBinding := by
    simp [ToClight.localExpr, read.sourceKind, bindingType_eq,
      ToClight.decayArray, Clight.Expr.typeOf,
      ObjectHeaderIdentifiers.objectPointerType]
  let temporary :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState LeanObjectTagClight.uint32Type :=
    { identifier := LP64ClightContext.freshIdentifier loweringState.nextFresh
      identifierResolution := rfl }
  have tagLowering :=
    lowerObjectTagCall LP64ClightContext.context loweringState loweringState
      loweringState temporary.finalState
      (.local read.sourceName read.sourceSurfaceType)
      (LeanObjectTagClight.functionExpression ids.objectTag
        (InlineHeaderClight.objectTagIdentifiers ids) LeanObjectTagClight.uint32Type)
      [ToClight.decayArray (ToClight.localExpr read.sourceBinding)]
      LeanObjectTagClight.uint32Type temporary.identifier
      (LeanObjectTagClight.lowerObjectTagFunction LP64ClightContext.context loweringState
        (.local read.sourceName read.sourceSurfaceType)
        (InlineHeaderClight.objectTagIdentifiers ids) identifier objectArgumentType)
      (ToClight.lower_single_local_expression_list LP64ClightContext.context
        loweringState read.sourceBinding read.sourceName
        read.sourceSurfaceType read.sourceBindingLookup)
      (ofType_unsignedInt LP64ClightContext.context)
      temporary.lower
  obtain ⟨fits, finalMemory, ⟨callee⟩, preservation⟩ :=
    tagCallee read.valueRelated temporary.identifier targetLocals targetTemps
  let globalEnvironment :=
    (Laws.globalEnvironment program (IsScalarRuntimeLayer.extend base)
      targetMemory).toProgramGlobalEnvironment slice.namesNodup
  let resolution :=
    globalEnvironment.resolveInternal targetLocals ids.objectTag
      ((InlineHeaderClight.objectTagIdentifiers ids).unaryFunctionType
        LeanObjectTagClight.uint32Type)
      (Clight1Header.objectTagFunction ids) objectTagAbsent rfl
      slice.objectTagMember
  have casted := read.targetObjectCasted surfaceType_eq
  have arguments :
      ClightSemantics.EvalExprList
        (clightModel program (IsScalarRuntimeLayer.extend base))
        targetLocals targetTemps targetMemory
        [ToClight.decayArray (ToClight.localExpr read.sourceBinding)]
        [(InlineHeaderClight.objectTagIdentifiers ids).objectPointerType]
        [read.targetValue] := by
    refine .cons read.evaluation ?_ .nil
    rw [decay]
    have cast := casted.cast targetMemory
    rw [bindingType_eq] at cast
    simpa [ToClight.localExpr, read.sourceKind, Clight.Expr.typeOf,
      bindingType_eq] using cast
  have classify :
      (clightModel program (IsScalarRuntimeLayer.extend base)).classifyFunction
          (LeanObjectTagClight.functionExpression ids.objectTag
            (InlineHeaderClight.objectTagIdentifiers ids)
            LeanObjectTagClight.uint32Type).typeOf =
        some
          ([(InlineHeaderClight.objectTagIdentifiers ids).objectPointerType],
            LeanObjectTagClight.uint32Type,
            Clight.defaultCallingConvention) :=
    rfl
  have functionType :
      ClightSemantics.functionType (Clight1Header.objectTagFunction ids) =
        Clight.CType.function
          [(InlineHeaderClight.objectTagIdentifiers ids).objectPointerType]
          LeanObjectTagClight.uint32Type Clight.defaultCallingConvention :=
    rfl
  have evalFunction := resolution.evaluation targetTemps
  have findFunction := resolution.findFunction
  have execute := callee.execute
  have steps :
      ClightSemantics.Steps
          (clightModel program (IsScalarRuntimeLayer.extend base))
          (Laws.Clight1FunctionEntry program
            (IsScalarRuntimeLayer.extend base))
          (.executing function
            (Clight.Statement.makeSeq
              [.call (some temporary.identifier)
                (LeanObjectTagClight.functionExpression ids.objectTag
                  (InlineHeaderClight.objectTagIdentifiers ids)
                  LeanObjectTagClight.uint32Type)
                [ToClight.decayArray
                  (ToClight.localExpr read.sourceBinding)]])
            continuation targetLocals targetTemps targetMemory)
          ([(clightModel program (IsScalarRuntimeLayer.extend base)).emptyTrace,
              (clightModel program
                (IsScalarRuntimeLayer.extend base)).emptyTrace,
              (clightModel program
                (IsScalarRuntimeLayer.extend base)).emptyTrace] ++
            callee.traces)
          (.executing function .skip continuation targetLocals
            (targetTemps.set temporary.identifier
              (.int (UInt32.ofNat sourceTag)))
            finalMemory) := by
    clight_steps [classify, evalFunction, arguments, findFunction,
      functionType, execute]
  obtain ⟨laterAllocation, extension, laterLocated⟩ :=
    located.preserveTarget
      (targetTemps.set temporary.identifier (.int (UInt32.ofNat sourceTag)))
      preservation
  refine
    ⟨fits,
      { setup :=
          [.call (some temporary.identifier)
            (LeanObjectTagClight.functionExpression ids.objectTag
              (InlineHeaderClight.objectTagIdentifiers ids) LeanObjectTagClight.uint32Type)
            [ToClight.decayArray (ToClight.localExpr read.sourceBinding)]]
        value := .tempVariable temporary.identifier LeanObjectTagClight.uint32Type },
      temporary.finalState,
      targetTemps.set temporary.identifier (.int (UInt32.ofNat sourceTag)),
      finalMemory, laterAllocation, _, ?_, steps,
      .temp (by simp [ClightSemantics.TempEnvironment.set]), rfl,
      preservation.preservesReservedBlocks reservedValid, extension, laterLocated⟩
  rw [tagExpression_eq]
  exact tagLowering

/--
**Framed setup of the tag of an object discriminant.**

Let a located entry be at a `cases` on the local `discriminant` whose type is an object type, with
a constructor discriminant (`ObjectTagDiscriminant`) of source case tag `sourceTag`, and let the
`reserved` blocks be valid in the entry memory `targetMemory`. The emitted tag is
`lean_obj_tag(x)`. The source case tag is below `2^32`, and the checked lowering of the tag from
`loweringState` is a call of the Clight1 header `lean_obj_tag` into a fresh temporary: its setup
runs to completion under `function_entry1`, after which the lowered tag evaluates to
`Vint sourceTag`. The memory `branchMemory` after the call preserves the `reserved` blocks of
`targetMemory` (the callee's final memory preserves every block of its entry memory,
`exists_clight1ObjectTagCallee`), and the located entry of the `cases` holds at the new
temporaries and memory in a world `laterAllocation` extending the entry world.

This is the setup of every branch on the tag of an object: the two-arm `if` compares the tag with
a literal (`exists_framedObjectTagCondition`), and a `switch` on the tag selects its arm by the
value. It holds at every Clight tail `clightTail` and lexical root `root` of the located entry,
which it keeps. Assumes `IsScalarRuntimeLayer.Call` through the callee.
-/
theorem exists_framedObjectTagSetup
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {ids : InlineHeaderClight.Identifiers}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program
        (IsScalarRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        clightTail root)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    {discriminantType : Expr}
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    {sourceDiscriminant : Runtime.Value}
    (sourceRead : sourceState.read discriminant = some sourceDiscriminant)
    (discriminantShape :
      ObjectTagDiscriminant sourceState sourceDiscriminant)
    {sourceTag : Nat}
    (tagRead : sourceDiscriminant.caseTag? sourceState = some sourceTag)
    {tagExpression : Surface.Expr}
    (tagEmission :
      Direct.emitTag directContext discriminant = .ok tagExpression)
    {reserved : Block → Prop}
    (reservedValid : ∀ block, reserved block → targetMemory.validBlock block)
    (continuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))) :
    sourceTag < UInt32.size ∧
    ∃ (tagResult : ToClight.LoweredExpr)
      (tagState : ToClight.State)
      (branchTemps :
        ClightSemantics.TempEnvironment
          (clightModel program (IsScalarRuntimeLayer.extend base)))
      (branchMemory : Memory.State)
      (laterAllocation : BlockAllocation)
      (setupTraces :
        List (clightModel program (IsScalarRuntimeLayer.extend base)).Trace),
      (ToClight.lowerExpr LP64ClightContext.context tagExpression).run loweringState =
          .ok (tagResult, tagState) ∧
        ClightSemantics.Steps
          (clightModel program (IsScalarRuntimeLayer.extend base))
          (Laws.Clight1FunctionEntry program
            (IsScalarRuntimeLayer.extend base))
          (.executing function
            (Clight.Statement.makeSeq tagResult.setup) continuation
            targetLocals targetTemps targetMemory)
          setupTraces
          (.executing function .skip continuation targetLocals branchTemps
            branchMemory) ∧
        ClightSemantics.EvalExpr
          (clightModel program (IsScalarRuntimeLayer.extend base))
          targetLocals branchTemps branchMemory tagResult.value
          (.int (UInt32.ofNat sourceTag)) ∧
        tagResult.value.typeOf = ToClight.intType .unsigned ∧
        targetMemory.PreservesReservedBlocks reserved branchMemory ∧
        allocation.Extends laterAllocation ∧
        LocatedEntryRelation program
          (IsScalarRuntimeLayer.extend base) projectionIds directContext
          function functionStringTable functionContinuation loweringState
          targetLocals branchTemps laterAllocation branchMemory sourceJoins
          sourceState
          (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
          clightTail root :=
  exists_framedObjectTagSetup_of_callee slice identifier leanObjectType located objectTagAbsent
    discriminantLookup objectType sourceRead
    (fun valueRelated => exists_clight1ObjectTagCallee program base slice
      located.entry.invariant.state.runtime valueRelated discriminantShape tagRead)
    tagEmission reservedValid continuation

/--
**The condition `lean_obj_tag(x) == pivot` from the lowered tag.**

Let the checked lowering of the emitted tag be `tagResult`, whose value evaluates to
`Vint sourceTag` with `sourceTag` below `2^32` and has the type `unsigned int`. Then the checked
lowering of the equality of the tag with the emitted literal `pivot` has the setup of the tag, its
value evaluates, and its truth value is `decide (pivot = sourceTag)`.
-/
theorem exists_objectTagEquality_of_lowering
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {directContext : Direct.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {loweringState tagState : ToClight.State}
    {tagExpression : Surface.Expr}
    {tagResult : ToClight.LoweredExpr}
    (tagLowering :
      (ToClight.lowerExpr LP64ClightContext.context tagExpression).run loweringState =
        .ok (tagResult, tagState))
    {pivot : Nat}
    {literal : Surface.Expr}
    (literalEmission : Direct.natLiteral directContext pivot = .ok literal)
    {conditionResult : ToClight.LoweredExpr}
    {conditionState : ToClight.State}
    (conditionLowering :
      (ToClight.lowerExpr LP64ClightContext.context
          (.binary .equal tagExpression literal (.int .signed))).run
          loweringState =
        .ok (conditionResult, conditionState))
    {sourceTag : Nat}
    (fits : sourceTag < UInt32.size)
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {memory : Memory.State}
    (tagValue :
      ClightSemantics.EvalExpr
        (clightModel program (IsScalarRuntimeLayer.extend base))
        locals temps memory tagResult.value (.int (UInt32.ofNat sourceTag)))
    (valueType : tagResult.value.typeOf = ToClight.intType .unsigned) :
    conditionResult.setup = tagResult.setup ∧
      ∃ conditionValue : Value,
        ClightSemantics.EvalExpr
          (clightModel program (IsScalarRuntimeLayer.extend base))
          locals temps memory conditionResult.value conditionValue ∧
        (clightModel program (IsScalarRuntimeLayer.extend base)).boolValue
            conditionValue conditionResult.value.typeOf memory =
          some (decide (pivot = sourceTag)) := by
  have equalityLowering :=
    lowerTagEquality
      (clightLiteral := emittedNatLiteralClightExpr LP64ClightContext.context pivot)
      (conditionType := ToClight.intType .signed) tagLowering
      (lowerEmittedNatLiteral directContext LP64ClightContext.context
        compatibility pivot literal tagState literalEmission)
      (by simp only [ToClight.ofType]; rfl)
  obtain ⟨rfl, rfl⟩ :=
    Prod.mk.inj (Except.ok.inj (conditionLowering.symm.trans equalityLowering))
  have supported :=
    emittedNatLiteralSupported_of_emission compatibility pivot literal
      literalEmission
  obtain ⟨conditionValue, binary⟩ :=
    exists_equal_uint32_literal program (IsScalarRuntimeLayer.extend base)
      (UInt32.ofNat sourceTag) supported memory
  have comparison :=
    (CertiLean.CompCert.V318.Concrete.Laws.CaseOperators.laws
      program
      (IsScalarRuntimeLayer.extend base)).toUnsignedCaseOperatorLaws.equal_uint32
      (UInt32.ofNat sourceTag) supported binary
  rw [UInt32.toNat_ofNat_of_lt' fits, natBEq_eq_decide] at comparison
  exact
    ⟨rfl, conditionValue,
      .binary tagValue (evalEmittedNatLiteral _ _ _ _ _ pivot) (valueType ▸ binary),
      comparison⟩

/--
**Framed condition of an optimized two-arm `if` on an object discriminant, from a run of the
callee.**

The step of `exists_framedObjectTagCondition` for any discriminant on which the Clight1 header
`lean_obj_tag` runs to its return with the source case tag (`tagCallee`, as in
`exists_framedObjectTagSetup_of_callee`): the setup call runs to completion, the condition
`lean_obj_tag(x) == pivot` evaluates to `decide (pivot = sourceTag)`, the memory after the call
preserves the `reserved` blocks, and the located entry holds after the call in an extension of
the world.
-/
theorem exists_framedObjectTagCondition_of_callee
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {ids : InlineHeaderClight.Identifiers}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program
        (IsScalarRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        clightTail root)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {discriminantType : Expr}
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    {sourceDiscriminant : Runtime.Value}
    (sourceRead : sourceState.read discriminant = some sourceDiscriminant)
    {sourceTag : Nat}
    (tagCallee :
      ∀ {targetValue : Value},
        allocation.ValueRelation sourceDiscriminant targetValue →
        ∀ (result : Clight.Ident)
          (callerLocals :
            ClightSemantics.LocalEnvironment
              (clightModel program (IsScalarRuntimeLayer.extend base)))
          (callerTemps :
            ClightSemantics.TempEnvironment
              (clightModel program (IsScalarRuntimeLayer.extend base))),
          sourceTag < UInt32.size ∧
            ∃ finalMemory,
              Nonempty
                  (InternalCalleeExecution
                    (clightModel program (IsScalarRuntimeLayer.extend base))
                    (Laws.Clight1FunctionEntry program
                      (IsScalarRuntimeLayer.extend base))
                    (Clight1Header.objectTagFunction ids) targetValue
                    (.int (UInt32.ofNat sourceTag)) result callerLocals callerTemps
                    targetMemory finalMemory) ∧
                targetMemory.PreservesExistingBlocks finalMemory)
    {tagExpression : Surface.Expr}
    (tagEmission :
      Direct.emitTag directContext discriminant = .ok tagExpression)
    {pivot : Nat}
    {literal : Surface.Expr}
    (literalEmission : Direct.natLiteral directContext pivot = .ok literal)
    {conditionResult : ToClight.LoweredExpr}
    {conditionState : ToClight.State}
    (conditionLowering :
      (ToClight.lowerExpr LP64ClightContext.context
          (.binary .equal tagExpression literal (.int .signed))).run
          loweringState =
        .ok (conditionResult, conditionState))
    {reserved : Block → Prop}
    (reservedValid : ∀ block, reserved block → targetMemory.validBlock block)
    (continuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))) :
    ∃ (branchTemps :
        ClightSemantics.TempEnvironment
          (clightModel program (IsScalarRuntimeLayer.extend base)))
      (branchMemory : Memory.State)
      (laterAllocation : BlockAllocation)
      (setupTraces :
        List (clightModel program (IsScalarRuntimeLayer.extend base)).Trace)
      (conditionValue : Value),
      ClightSemantics.Steps
          (clightModel program (IsScalarRuntimeLayer.extend base))
          (Laws.Clight1FunctionEntry program
            (IsScalarRuntimeLayer.extend base))
          (.executing function
            (Clight.Statement.makeSeq conditionResult.setup) continuation
            targetLocals targetTemps targetMemory)
          setupTraces
          (.executing function .skip continuation targetLocals branchTemps
            branchMemory) ∧
        ClightSemantics.EvalExpr
          (clightModel program (IsScalarRuntimeLayer.extend base))
          targetLocals branchTemps branchMemory conditionResult.value
          conditionValue ∧
        (clightModel program (IsScalarRuntimeLayer.extend base)).boolValue
            conditionValue conditionResult.value.typeOf branchMemory =
          some (decide (pivot = sourceTag)) ∧
        targetMemory.PreservesReservedBlocks reserved branchMemory ∧
        allocation.Extends laterAllocation ∧
        LocatedEntryRelation program
          (IsScalarRuntimeLayer.extend base) projectionIds directContext
          function functionStringTable functionContinuation loweringState
          targetLocals branchTemps laterAllocation branchMemory sourceJoins
          sourceState
          (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
          clightTail root := by
  obtain ⟨fits, tagResult, tagState, branchTemps, branchMemory, laterAllocation, setupTraces,
      tagLowering, steps, tagValue, valueType, preserves, extension, laterLocated⟩ :=
    exists_framedObjectTagSetup_of_callee slice identifier leanObjectType located
      objectTagAbsent discriminantLookup objectType sourceRead tagCallee tagEmission
      reservedValid continuation
  obtain ⟨setup_eq, conditionValue, evaluation, comparison⟩ :=
    exists_objectTagEquality_of_lowering compatibility tagLowering literalEmission
      conditionLowering fits tagValue valueType
  refine
    ⟨branchTemps, branchMemory, laterAllocation, setupTraces, conditionValue, ?_,
      evaluation, comparison, preserves, extension, laterLocated⟩
  rw [setup_eq]
  exact steps

/--
**Framed condition of an optimized two-arm `if` on an object discriminant.**

Let a located entry be at a `cases` on the local `discriminant` whose type is an
object type, with a constructor discriminant (`ObjectTagDiscriminant`) of source case tag
`sourceTag`, and let the `reserved` blocks be valid in the entry memory `targetMemory`. The
emitted tag is `lean_obj_tag(x)`, and the checked lowering of `lean_obj_tag(x) == pivot` is a
call of the Clight1 header `lean_obj_tag` into a fresh temporary followed by an equality with the
emitted literal. The setup call runs to completion under `function_entry1`, the condition
evaluates, and its truth value is `decide (pivot = sourceTag)`. The memory `branchMemory` after
the call preserves the `reserved` blocks of `targetMemory` (the callee's final memory preserves
every block of its entry memory, `exists_clight1ObjectTagCallee`), and the located entry of the
`cases` holds at the new temporaries and memory in a world `laterAllocation` extending the entry
world, at the same Clight tail `clightTail` and lexical root `root`.

Assumes `IsScalarRuntimeLayer.Call` through the callee.
-/
theorem exists_framedObjectTagCondition
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {ids : InlineHeaderClight.Identifiers}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program
        (IsScalarRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        clightTail root)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {discriminantType : Expr}
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    {sourceDiscriminant : Runtime.Value}
    (sourceRead : sourceState.read discriminant = some sourceDiscriminant)
    (discriminantShape :
      ObjectTagDiscriminant sourceState sourceDiscriminant)
    {sourceTag : Nat}
    (tagRead : sourceDiscriminant.caseTag? sourceState = some sourceTag)
    {tagExpression : Surface.Expr}
    (tagEmission :
      Direct.emitTag directContext discriminant = .ok tagExpression)
    {pivot : Nat}
    {literal : Surface.Expr}
    (literalEmission : Direct.natLiteral directContext pivot = .ok literal)
    {conditionResult : ToClight.LoweredExpr}
    {conditionState : ToClight.State}
    (conditionLowering :
      (ToClight.lowerExpr LP64ClightContext.context
          (.binary .equal tagExpression literal (.int .signed))).run
          loweringState =
        .ok (conditionResult, conditionState))
    {reserved : Block → Prop}
    (reservedValid : ∀ block, reserved block → targetMemory.validBlock block)
    (continuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))) :
    ∃ (branchTemps :
        ClightSemantics.TempEnvironment
          (clightModel program (IsScalarRuntimeLayer.extend base)))
      (branchMemory : Memory.State)
      (laterAllocation : BlockAllocation)
      (setupTraces :
        List (clightModel program (IsScalarRuntimeLayer.extend base)).Trace)
      (conditionValue : Value),
      ClightSemantics.Steps
          (clightModel program (IsScalarRuntimeLayer.extend base))
          (Laws.Clight1FunctionEntry program
            (IsScalarRuntimeLayer.extend base))
          (.executing function
            (Clight.Statement.makeSeq conditionResult.setup) continuation
            targetLocals targetTemps targetMemory)
          setupTraces
          (.executing function .skip continuation targetLocals branchTemps
            branchMemory) ∧
        ClightSemantics.EvalExpr
          (clightModel program (IsScalarRuntimeLayer.extend base))
          targetLocals branchTemps branchMemory conditionResult.value
          conditionValue ∧
        (clightModel program (IsScalarRuntimeLayer.extend base)).boolValue
            conditionValue conditionResult.value.typeOf branchMemory =
          some (decide (pivot = sourceTag)) ∧
        targetMemory.PreservesReservedBlocks reserved branchMemory ∧
        allocation.Extends laterAllocation ∧
        LocatedEntryRelation program
          (IsScalarRuntimeLayer.extend base) projectionIds directContext
          function functionStringTable functionContinuation loweringState
          targetLocals branchTemps laterAllocation branchMemory sourceJoins
          sourceState
          (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
          clightTail root := by
  obtain ⟨fits, tagResult, tagState, branchTemps, branchMemory, laterAllocation, setupTraces,
      tagLowering, steps, tagValue, valueType, preserves, extension, laterLocated⟩ :=
    exists_framedObjectTagSetup slice identifier leanObjectType located objectTagAbsent
      discriminantLookup objectType sourceRead discriminantShape tagRead tagEmission
      reservedValid continuation
  have equalityLowering :=
    lowerTagEquality
      (clightLiteral := emittedNatLiteralClightExpr LP64ClightContext.context pivot)
      (conditionType := ToClight.intType .signed) tagLowering
      (lowerEmittedNatLiteral directContext LP64ClightContext.context
        compatibility pivot literal tagState literalEmission)
      (by simp only [ToClight.ofType]; rfl)
  obtain ⟨rfl, rfl⟩ :=
    Prod.mk.inj (Except.ok.inj (conditionLowering.symm.trans equalityLowering))
  have supported :=
    emittedNatLiteralSupported_of_emission compatibility pivot literal
      literalEmission
  obtain ⟨conditionValue, binary⟩ :=
    exists_equal_uint32_literal program (IsScalarRuntimeLayer.extend base)
      (UInt32.ofNat sourceTag) supported branchMemory
  have comparison :=
    (CertiLean.CompCert.V318.Concrete.Laws.CaseOperators.laws
      program
      (IsScalarRuntimeLayer.extend base)).toUnsignedCaseOperatorLaws.equal_uint32
      (UInt32.ofNat sourceTag) supported binary
  rw [UInt32.toNat_ofNat_of_lt' fits, natBEq_eq_decide] at comparison
  exact
    ⟨branchTemps, branchMemory, laterAllocation, setupTraces, conditionValue, steps,
      .binary tagValue (evalEmittedNatLiteral _ _ _ _ _ pivot) (valueType ▸ binary),
      comparison,
      preserves, extension, laterLocated⟩

/--
The condition of an optimized two-arm `if` on an object discriminant.

Let a located entry be at a `cases` on the local `discriminant`
whose type is an object type, with a constructor discriminant
(`ObjectTagDiscriminant`) of source case tag `sourceTag`. The emitted tag is
`lean_obj_tag(x)`, and the checked lowering of `lean_obj_tag(x) == pivot`
is a call of the Clight1 header `lean_obj_tag` into a fresh temporary followed
by an equality with the emitted literal. The setup call runs to completion
under `function_entry1`, the condition evaluates, and its truth value is
`decide (pivot = sourceTag)`. After the call the located entry of the `cases`
holds at the new temporaries and memory in a world `laterAllocation` extending the
entry world (`allocation.Extends laterAllocation`).

This is `exists_framedObjectTagCondition` without the memory frame (no
`reserved` blocks). Assumes `IsScalarRuntimeLayer.Call` through the callee.
-/
theorem exists_objectTagCondition
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {ids : InlineHeaderClight.Identifiers}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program
        (IsScalarRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        clightTail root)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {discriminantType : Expr}
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    {sourceDiscriminant : Runtime.Value}
    (sourceRead : sourceState.read discriminant = some sourceDiscriminant)
    (discriminantShape :
      ObjectTagDiscriminant sourceState sourceDiscriminant)
    {sourceTag : Nat}
    (tagRead : sourceDiscriminant.caseTag? sourceState = some sourceTag)
    {tagExpression : Surface.Expr}
    (tagEmission :
      Direct.emitTag directContext discriminant = .ok tagExpression)
    {pivot : Nat}
    {literal : Surface.Expr}
    (literalEmission : Direct.natLiteral directContext pivot = .ok literal)
    {conditionResult : ToClight.LoweredExpr}
    {conditionState : ToClight.State}
    (conditionLowering :
      (ToClight.lowerExpr LP64ClightContext.context
          (.binary .equal tagExpression literal (.int .signed))).run
          loweringState =
        .ok (conditionResult, conditionState))
    (continuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))) :
    ∃ (branchTemps :
        ClightSemantics.TempEnvironment
          (clightModel program (IsScalarRuntimeLayer.extend base)))
      (branchMemory : Memory.State)
      (laterAllocation : BlockAllocation)
      (setupTraces :
        List (clightModel program (IsScalarRuntimeLayer.extend base)).Trace)
      (conditionValue : Value),
      ClightSemantics.Steps
          (clightModel program (IsScalarRuntimeLayer.extend base))
          (Laws.Clight1FunctionEntry program
            (IsScalarRuntimeLayer.extend base))
          (.executing function
            (Clight.Statement.makeSeq conditionResult.setup) continuation
            targetLocals targetTemps targetMemory)
          setupTraces
          (.executing function .skip continuation targetLocals branchTemps
            branchMemory) ∧
        ClightSemantics.EvalExpr
          (clightModel program (IsScalarRuntimeLayer.extend base))
          targetLocals branchTemps branchMemory conditionResult.value
          conditionValue ∧
        (clightModel program (IsScalarRuntimeLayer.extend base)).boolValue
            conditionValue conditionResult.value.typeOf branchMemory =
          some (decide (pivot = sourceTag)) ∧
        allocation.Extends laterAllocation ∧
        LocatedEntryRelation program
          (IsScalarRuntimeLayer.extend base) projectionIds directContext
          function functionStringTable functionContinuation loweringState
          targetLocals branchTemps laterAllocation branchMemory sourceJoins
          sourceState
          (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
          clightTail root := by
  obtain ⟨branchTemps, branchMemory, laterAllocation, setupTraces, conditionValue, steps,
      evaluation, comparison, -, extension, laterLocated⟩ :=
    exists_framedObjectTagCondition slice identifier leanObjectType located
      objectTagAbsent compatibility discriminantLookup objectType sourceRead
      discriminantShape tagRead tagEmission literalEmission conditionLowering
      (reserved := fun _ => False) (fun _ member => False.elim member)
      continuation
  exact
    ⟨branchTemps, branchMemory, laterAllocation, setupTraces, conditionValue, steps,
      evaluation, comparison, extension, laterLocated⟩

namespace LocatedEntryRelation

/--
**Object `cases` with two constructor arms, from a run of the callee.**

The simulation of `objectTagIfSimulation` for any discriminant on which the Clight1 header
`lean_obj_tag` runs to its return with the source case tag (`tagCallee`: for every value read for
`discriminant` and its case tag, in the world and memory of the located entry, for every related
target value). The condition is `exists_framedObjectTagCondition_of_callee`; the selected arm is
entered after the call. The callee run is `exists_clight1ObjectTagCallee` on a constructor
discriminant.
-/
theorem objectTagIfSimulation_of_callee
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody : Code .impure}
    {discriminantType : Expr}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (located :
      LocatedEntryRelation program
        (IsScalarRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        [])
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (tagCallee :
      ∀ value, sourceState.read discriminant = some value →
        ∀ sourceTag, value.caseTag? sourceState = some sourceTag →
        ∀ {targetValue : Value},
          allocation.ValueRelation value targetValue →
          ∀ (result : Clight.Ident)
            (callerLocals :
              ClightSemantics.LocalEnvironment
                (clightModel program (IsScalarRuntimeLayer.extend base)))
            (callerTemps :
              ClightSemantics.TempEnvironment
                (clightModel program (IsScalarRuntimeLayer.extend base))),
            sourceTag < UInt32.size ∧
              ∃ finalMemory,
                Nonempty
                    (InternalCalleeExecution
                      (clightModel program (IsScalarRuntimeLayer.extend base))
                      (Laws.Clight1FunctionEntry program
                        (IsScalarRuntimeLayer.extend base))
                      (Clight1Header.objectTagFunction ids) targetValue
                      (.int (UInt32.ofNat sourceTag)) result callerLocals callerTemps
                      targetMemory finalMemory) ∧
                  targetMemory.PreservesExistingBlocks finalMemory)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        sourceResult)
    (arm :
      ∀ {armLoweringState : ToClight.State}
        {armTemps :
          ClightSemantics.TempEnvironment
            (clightModel program (IsScalarRuntimeLayer.extend base))}
        {armAllocation : BlockAllocation}
        {armMemory : Memory.State}
        {armTail : List Clight.Statement}
        {tag : Nat}
        {armCode : Code .impure},
        selectAlt? tag
            [.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody] =
          some armCode →
        (∃ (surfaceJoins : List Surface.Statement)
          (joinsInitialState joinsFinalState : ToClight.State),
          Direct.emitJoinPoints directContext armCode = .ok surfaceJoins ∧
            (ToClight.lowerStatements LP64ClightContext.context
                surfaceJoins).run joinsInitialState =
              .ok (armTail, joinsFinalState)) →
        allocation.Extends armAllocation →
        LocatedEntryRelation program
            (IsScalarRuntimeLayer.extend base) projectionIds directContext
            function functionStringTable functionContinuation
            armLoweringState targetLocals armTemps armAllocation armMemory
            sourceJoins sourceState armCode armTail →
        Exec (Runtime.model primitives) sourceJoins sourceState armCode
            sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
            directContext LP64ClightContext.context armLoweringState
            (Laws.Clight1FunctionEntry program
              (IsScalarRuntimeLayer.extend base))
            function executionContinuation targetLocals armTemps armMemory
            sourceJoins sourceState armCode sourceResult armTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
        directContext LP64ClightContext.context loweringState
        (Laws.Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
        function executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        sourceResult []) := by
  obtain
      ⟨sourceDiscriminant, sourceTag, selectedBody, discriminantRead, tagRead,
        caseSelection, bodyExecution⟩ :=
    (Exec.cases_iff _ _ _ _ _).mp sourceExecution
  have selection :
      selectAlt? sourceTag
          [.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody] =
        some selectedBody :=
    caseSelection
  rcases CasesLowering.ofChecked located.entry.checkedLowering with
    ⟨parent⟩
  rcases parent.twoConstructors selection with ⟨optimized⟩
  let caseRoute :
      SelectedCaseLowering directContext LP64ClightContext.context
        loweringState typeName resultType discriminant
        [.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]
        sourceTag selectedBody parent :=
    .optimized
      (optimized.toSelectedCaseLowering
        [.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]
        selection parent.alternativesEmission)
  have selectedInitialShape :
      if firstInfo.cidx = sourceTag then
        caseRoute.bodyData.selected.bodyInitialState =
          optimized.conditionState
      else
        caseRoute.bodyData.selected.bodyInitialState =
          optimized.thenState := by
    by_cases selectedThen : firstInfo.cidx = sourceTag
    · have codeShape : selectedBody = firstBody := by
        simpa [selectedThen] using optimized.selectedCodeShape
      subst selectedBody
      simp [caseRoute, SelectedCaseLowering.bodyData,
        OptimizedCaseLowering.toSelectedCaseLowering,
        OptimizedCaseLowering.lowering, selectedThen]
    · have codeShape : selectedBody = secondBody := by
        simpa [selectedThen] using optimized.selectedCodeShape
      subst selectedBody
      simp [caseRoute, SelectedCaseLowering.bodyData,
        OptimizedCaseLowering.toSelectedCaseLowering,
        OptimizedCaseLowering.lowering, selectedThen]
  obtain
      ⟨branchTemps, branchMemory, laterAllocation, setupTraces, conditionValue,
        setupSteps, evaluation, comparison, -, extension, laterLocated⟩ :=
    exists_framedObjectTagCondition_of_callee slice identifier leanObjectType located
      objectTagAbsent compatibility discriminantLookup objectType
      discriminantRead (tagCallee _ discriminantRead _ tagRead)
      parent.tagEmission optimized.literalEmission
      optimized.conditionLowering
      (reserved := fun _ => False) (fun _ member => False.elim member)
      (.sequence
        (.ifThenElse optimized.conditionResult.value
          optimized.thenStatement optimized.elseStatement)
        executionContinuation)
  obtain ⟨bodyLowering, bodyLocated⟩ :=
    laterLocated.selectedCase parent caseRoute selection
  obtain ⟨body⟩ :=
    arm selection
      ⟨bodyLowering.surfaceJoins, bodyLowering.basicFinalState,
        bodyLowering.joinsFinalState, bodyLowering.joinsEmission,
        bodyLowering.joinsLowering⟩
      extension bodyLocated bodyExecution
  let generated := bodyLowering.generated (simulation := body.simulation)
  have bodyInitial :
      if firstInfo.cidx = sourceTag then
        generated.bodyInitialLoweringState = optimized.conditionState
      else
        generated.bodyInitialLoweringState = optimized.thenState :=
    selectedInitialShape
  let simulation :=
    BasicBlockSimulation.optimizedTwoConstructorCases
      (typeName := typeName) (resultType := resultType)
      generated parent.tagEmission optimized.thenEmission
      optimized.elseEmission optimized.literalEmission
      optimized.conditionLowering optimized.thenLowering
      optimized.elseLowering bodyInitial discriminantRead tagRead selection
      setupSteps evaluation comparison
  exact
    ⟨{
      simulation := simulation
      derivation := .cases body.derivation simulation
    }⟩

/--
**Object `cases` with two constructor arms.**

Let a located world-indexed entry be at a `cases` on the local
`discriminant` with alternatives `[ctor first, ctor second]`, whose type is
an object type, in a program containing the Clight1 `lean_obj_tag` header
slice, under `IsScalarRuntimeLayer.extend base` and `function_entry1`.
Suppose the value read for `discriminant` is a constructor discriminant
(`ObjectTagDiscriminant`), and that for every alternative `armCode` selected
by `selectAlt?`, every located entry of `armCode` at any temporaries and
memory and at any world extending `allocation`, whose tail is the checked lowering
of its emitted join points, has a recursive simulation of each source
execution of `armCode` at `executionContinuation`. Then every source execution of the `cases` with
result `sourceResult` has a recursive generated-body simulation at
`executionContinuation`.

The emitted `if (lean_obj_tag(x) == first.cidx)` calls the Clight1 header
`lean_obj_tag`; the callee's allocations and frees are an extension of the
world, and the selected arm is entered after the call. Assumes
`IsScalarRuntimeLayer.Call` through the callee.
-/
theorem objectTagIfSimulation
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody : Code .impure}
    {discriminantType : Expr}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (located :
      LocatedEntryRelation program
        (IsScalarRuntimeLayer.extend base) projectionIds directContext
        function functionStringTable functionContinuation loweringState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        [])
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (discriminantShape :
      ∀ value, sourceState.read discriminant = some value →
        ObjectTagDiscriminant sourceState value)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        sourceResult)
    (arm :
      ∀ {armLoweringState : ToClight.State}
        {armTemps :
          ClightSemantics.TempEnvironment
            (clightModel program (IsScalarRuntimeLayer.extend base))}
        {armAllocation : BlockAllocation}
        {armMemory : Memory.State}
        {armTail : List Clight.Statement}
        {tag : Nat}
        {armCode : Code .impure},
        selectAlt? tag
            [.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody] =
          some armCode →
        (∃ (surfaceJoins : List Surface.Statement)
          (joinsInitialState joinsFinalState : ToClight.State),
          Direct.emitJoinPoints directContext armCode = .ok surfaceJoins ∧
            (ToClight.lowerStatements LP64ClightContext.context
                surfaceJoins).run joinsInitialState =
              .ok (armTail, joinsFinalState)) →
        allocation.Extends armAllocation →
        LocatedEntryRelation program
            (IsScalarRuntimeLayer.extend base) projectionIds directContext
            function functionStringTable functionContinuation
            armLoweringState targetLocals armTemps armAllocation armMemory
            sourceJoins sourceState armCode armTail →
        Exec (Runtime.model primitives) sourceJoins sourceState armCode
            sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
            directContext LP64ClightContext.context armLoweringState
            (Laws.Clight1FunctionEntry program
              (IsScalarRuntimeLayer.extend base))
            function executionContinuation targetLocals armTemps armMemory
            sourceJoins sourceState armCode sourceResult armTail)) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation resultRelation
        directContext LP64ClightContext.context loweringState
        (Laws.Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
        function executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        sourceResult []) :=
  objectTagIfSimulation_of_callee
    slice identifier leanObjectType compatibility located objectTagAbsent discriminantLookup
    objectType
    (fun value read _ tagRead _ valueRelated => exists_clight1ObjectTagCallee program base
      slice located.entry.invariant.state.runtime valueRelated (discriminantShape value read)
      tagRead)
    sourceExecution arm

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
