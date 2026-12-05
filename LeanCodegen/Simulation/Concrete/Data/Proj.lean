/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.LetCall
import LeanCodegen.ToClight.Call.Proj
import LeanCodegen.Simulation.Concrete.Main.Inline
import LeanCodegen.Simulation.Let.Proj

/-!
# Constructor object-field projection on the concrete model

The two halves of `let y := x.i` (`oproj`) on the concrete model:

* `GeneratedFunctionStateRelation.objectProjection`: a source projection
  of an object related in a block world reads a heap constructor whose field
  `i` is stored at its object-field offset as a value related to the result;
* `Represented.Projection.objectGetField`: from such a stored field, the exact
  source-stage `lean_ctor_get(o, i)` helper of the generated-main inline header
  returns the stored value under `function_entry1`.

`objectGetField` generalizes `Represented.Projection.objectGetZero` from the
payload of an `IO.Result` to every object field of a constructor.

`GeneratedFunctionStateRelation.objectProjectionAssignment` joins them
with the caller: the generated statement
`{ ; t = lean_ctor_get(args); } y = t;` executes the call and the destination
assignment, with a `LetCallOutcome` that re-establishes the block-world
relation at the written source state. The projected field is an object, and
its index is below `2 ^ 32`, by well-formedness of the source state
(`ObjectProjection.isObject_of_wellFormed`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

namespace GeneratedFunctionStateRelation

/--
A source object projection `oproj index` of an object related in the world
reads a heap constructor: the source state is unchanged, the object is the
pointer `.pointer block Offset.zero` to a valid block, and field `index` is
stored in that block at its object-field offset as a value related to the
result.
-/
theorem objectProjection
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {source evaluated : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation
        source memory)
    {index : Nat}
    {object result : SourceValue}
    {targetObject : Value}
    (projection :
      LeanCodegen.Runtime.ObjectProjection index object source evaluated
        result)
    (objectRelated : allocation.ValueRelation object targetObject) :
    evaluated = source ∧
      ∃ block targetValue,
        targetObject = .pointer block Offset.zero ∧
          memory.validBlock block ∧
          allocation.ValueRelation result targetValue ∧
          Memory.dereference (ProjectionHeaderClight.objectPointerType ids)
            memory block (Layout.constructorObjectFieldOffset index) .full
            targetValue := by
  cases projection with
  | constructor lookup payload field =>
      refine ⟨rfl, ?_⟩
      have constructor :=
        relation.constructors _ _ _ _ _ lookup payload
      obtain ⟨_, target_eq⟩ :=
        EmbeddedValueRelation.heap_iff.mp objectRelated
      obtain ⟨targetValue, related, read⟩ :=
        constructor.objectField field
      exact
        ⟨_, targetValue, target_eq, constructor.layout.validBlock, related,
          read⟩

end GeneratedFunctionStateRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Layout

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

/--
Adding a 32-bit constructor field index to the address of the object-field
array of a constructor at offset zero gives the field's byte offset.
-/
theorem objectPointerIndex
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (block : Block)
    (index : Nat)
    (bound : index < UInt32.size) :
    (clightModel program runtime).binary .add
        ((clightModel program runtime).pointerValue block
          (Offset.add Offset.zero Runtime.Layout.constructorObjectsOffset))
        (ProjectionHeaderClight.objectPointerPointerType ids.projection)
        ((clightModel program runtime).intValue (UInt32.ofNat index))
        ProjectionHeaderClight.uint32Type memory =
      some
        ((clightModel program runtime).pointerValue block
          (Runtime.Layout.constructorObjectFieldOffset index)) := by
  change
    Scalar.binary (Memory.scalarContext program.composites) .add
        (.pointer block (Offset.add Offset.zero Runtime.Layout.constructorObjectsOffset))
        (ProjectionHeaderClight.objectPointerPointerType ids.projection)
        (.int (UInt32.ofNat index))
        ProjectionHeaderClight.uint32Type memory =
      some
        (.pointer block
          (Runtime.Layout.constructorObjectFieldOffset index))
  simp only [Scalar.binary, Scalar.add, classifyAdd, typeConversion,
    removeAttributes, changeAttributes, Scalar.addPointerInt,
    Scalar.scaledOffset, Scalar.offsetOfWord32,
    Memory.scalarContext, Scalar.Context.sizeOf,
    ProjectionHeaderClight.objectPointerPointerType,
    ProjectionHeaderClight.objectPointerType,
    ProjectionHeaderClight.objectType,
    ProjectionHeaderClight.uint32Type]
  rw [sizeOf_pointer]
  apply congrArg (fun offset => some (Value.pointer block offset))
  have below32 : index < 2 ^ 32 := by
    have read := (UInt32.ofNat index).toBitVec.isLt
    rw [show (UInt32.ofNat index).toBitVec.toNat = (UInt32.ofNat index).toNat from rfl,
      UInt32.toNat_ofNat_of_lt' bound] at read
    exact read
  have lt64 : 2 ^ 32 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
  have eight64 : 8 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by decide : 8 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by decide))
  have fieldBelow : 8 + 8 * index < 2 ^ 64 := by
    have step : 8 + 8 * index ≤ 2 ^ 3 * 2 ^ 32 := by
      rw [show 8 + 8 * index = 2 ^ 3 * (index + 1) by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]]
      exact Nat.mul_le_mul_left _ below32
    rw [← Nat.pow_add] at step
    exact Nat.lt_of_le_of_lt step (Nat.pow_lt_pow_right (by decide) (by decide))
  have productBelow : 8 * index < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fieldBelow
  have fixed : (FixedWidth.repr 64 8).toNat = 8 :=
    (BitVec.toNat_ofInt 8).trans
      (congrArg Int.toNat (Int.emod_eq_of_lt (by decide) (Int.ofNat_lt.mpr eight64)))
  have objects : (Runtime.Layout.constructorObjectsOffset).toNat = 8 :=
    Int.ofNat.inj (Offset.intOfNat_toNat_ofInt (by decide) (Int.ofNat_lt.mpr eight64))
  have field : (Runtime.Layout.constructorObjectFieldOffset index).toNat = 8 + 8 * index :=
    Int.ofNat.inj
      (Offset.intOfNat_toNat_ofInt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr fieldBelow))
  have widened :
      (Word32.toLong Clight.Signedness.unsigned (UInt32.ofNat index)).toNat = index := by
    show (BitVec.setWidth 64 (UInt32.ofNat index).toBitVec).toNat = index
    rw [BitVec.toNat_setWidth,
      show (UInt32.ofNat index).toBitVec.toNat = (UInt32.ofNat index).toNat from rfl,
      UInt32.toNat_ofNat_of_lt' bound]
    exact Nat.mod_eq_of_lt (Nat.lt_trans below32 lt64)
  apply UInt64.toNat.inj
  rw [Offset.zero_add, field]
  show ((Runtime.Layout.constructorObjectsOffset).toBitVec +
      (FixedWidth.repr 64 8 *
        (Word32.toLong Clight.Signedness.unsigned (UInt32.ofNat index)).toBitVec)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_mul, fixed,
    show (Runtime.Layout.constructorObjectsOffset).toBitVec.toNat =
      (Runtime.Layout.constructorObjectsOffset).toNat from rfl, objects,
    show (Word32.toLong Clight.Signedness.unsigned (UInt32.ofNat index)).toBitVec.toNat =
      (Word32.toLong Clight.Signedness.unsigned (UInt32.ofNat index)).toNat from rfl, widened,
    Nat.mod_eq_of_lt productBelow, Nat.mod_eq_of_lt fieldBelow]

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Layout

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Projection

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

/--
For a constructor at offset zero of a valid block whose object field `index`
(below `2 ^ 32`) holds a value canonical at `lean_object *`, the exact
source-stage `lean_ctor_get(o, index)` helper returns that value, and the call
preserves every existing block.
-/
theorem objectGetField
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    (composites_eq :
      program.composites =
        LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Layout.composites)
    {block : Block}
    {index : Nat}
    {fieldValue : Value}
    {initialMemory : Memory.State}
    (bound : index < UInt32.size)
    (valid : initialMemory.validBlock block)
    (fieldRead :
      Memory.dereference
        (ProjectionHeaderClight.objectPointerType ids.projection)
        initialMemory block
        (Runtime.Layout.constructorObjectFieldOffset index)
        .full fieldValue)
    (canonical :
      Scalar.CanonicalFor (InlineHeaderClight.objectPointerType ids)
        fieldValue) :
    ∃ dataPointer bodyMemory callMemory finalMemory,
      Nonempty
          (LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Projection.ObjectGetExecution
            (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            ids
            (.pointer block Offset.zero)
            (.int (UInt32.ofNat index))
            dataPointer
            fieldValue
            fieldValue
            initialMemory bodyMemory callMemory finalMemory) ∧
        initialMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Entry.objectGet_nonempty
      program runtime (.pointer block Offset.zero)
      (.int (UInt32.ofNat index)) initialMemory
  have entryPreservation :
      initialMemory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks
      program runtime entry
  let objectParameter :=
    Parameters.objectGetObject entry
      (Parameters.heapObjectPointerReadback
        program runtime block Offset.zero)
  let indexParameter :=
    Parameters.objectGetIndex entry
      (Parameters.uint32Readback
        program runtime (UInt32.ofNat index))
  let resolution :=
    certificate.objectPointerDataResolution runtime entry
  obtain
      ⟨nestedBodyMemory, nestedCallMemory, callMemory,
        ⟨nestedExecution⟩, objectPointerDataPreservation⟩ :=
    objectPointerData
      program runtime certificate composites_eq block Offset.zero
      bodyMemory
  have objectParameter_ne_temporary :
      ids.projection.objectParameter ≠
        ids.projection.callTemporary := by
    change
      LP64ClightContext.sourceIdentifier "o" ≠
        LP64ClightContext.freshIdentifier 0
    simp [LP64ClightContext.sourceIdentifier,
      LP64ClightContext.freshIdentifier]
  let callee :=
    nestedExecution.callee
      objectParameter_ne_temporary
      ids.projection.callTemporary locals temps
  have fieldReadLater :
      Memory.dereference
        (ProjectionHeaderClight.objectPointerType ids.projection)
        callMemory block
        (Runtime.Layout.constructorObjectFieldOffset index)
        .full fieldValue := by
    unfold Memory.dereference at fieldRead ⊢
    rw [← (entryPreservation.trans
      objectPointerDataPreservation).dereferenceLocation
      valid
      (ProjectionHeaderClight.objectPointerType ids.projection)
      (Runtime.Layout.constructorObjectFieldOffset index)
      .full]
    exact fieldRead
  obtain ⟨finalMemory, execution, preservation⟩ :=
    LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Projection.objectGetWithCleanup
      program runtime locals temps entry objectParameter indexParameter
      (Scalar.objectPointerIdentityCast
        program runtime bodyMemory block Offset.zero)
      (by rfl)
      resolution callee
      (Layout.objectPointerIndex
        program runtime callMemory block index bound)
      fieldReadLater
      (Scalar.canonicalObjectPointerIdentityCast
        program runtime callMemory fieldValue canonical)
      objectPointerDataPreservation
  exact
    ⟨.pointer block (Offset.add Offset.zero Runtime.Layout.constructorObjectsOffset),
      bodyMemory, callMemory, finalMemory, execution, preservation⟩

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Projection

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

namespace GeneratedFunctionStateRelation

/--
A source `oproj index` (with `index < 2 ^ 32`) of an object related in a block
world, under the projection identifiers of the generated-main inline header,
whose result is an object: the source state is unchanged, and the exact
source-stage `lean_ctor_get` helper, called on the related target object and
the index, returns a target value related to the result and preserves every
existing block.
-/
theorem objectProjection_objectGet
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    (composites_eq :
      program.composites =
        LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Layout.composites)
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {source evaluated : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation
        Program.GeneratedMainInlineHeader.identifiers.projection composites
        locals allocation source memory)
    {index : Nat}
    {object result : SourceValue}
    {targetObject : Value}
    (projection :
      LeanCodegen.Runtime.ObjectProjection index object source evaluated
        result)
    (objectRelated : allocation.ValueRelation object targetObject)
    (isObject : result.IsObject)
    (bound : index < UInt32.size) :
    evaluated = source ∧
      ∃ resultValue dataPointer bodyMemory callMemory finalMemory,
        allocation.ValueRelation result resultValue ∧
          Nonempty
            (LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Projection.ObjectGetExecution
              (clightModel program runtime)
              (Laws.Clight1FunctionEntry program runtime)
              Program.GeneratedMainInlineHeader.identifiers
              targetObject
              (.int (UInt32.ofNat index))
              dataPointer
              resultValue
              resultValue
              memory bodyMemory callMemory finalMemory) ∧
          memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨evaluated_eq, block, resultValue, target_eq, valid, related,
      read⟩ :=
    relation.objectProjection projection objectRelated
  subst target_eq
  obtain ⟨dataPointer, bodyMemory, callMemory, finalMemory, execution,
      preservation⟩ :=
    LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Represented.Projection.objectGetField
      program runtime certificate composites_eq bound valid read
      (related.canonicalFor_objectPointer isObject _ _)
  exact
    ⟨evaluated_eq, resultValue, dataPointer, bodyMemory, callMemory,
      finalMemory, related, execution, preservation⟩

end GeneratedFunctionStateRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

namespace GeneratedFunctionStateRelation

/--
In a state well-formed for the 64-bit runtime, an object projection reads an
object, at an index below `RuntimeLimits.lean64.maxCtorFields`.
-/
theorem _root_.LeanCodegen.Runtime.ObjectProjection.isObject_of_wellFormed
    {index : Nat}
    {object result : SourceValue}
    {source evaluated : LeanCodegen.Runtime.State}
    (projection :
      LeanCodegen.Runtime.ObjectProjection index object source evaluated
        result)
    (wellFormed : source.WellFormed RuntimeLimits.lean64) :
    result.IsObject ∧ index < RuntimeLimits.lean64.maxCtorFields := by
  cases projection with
  | constructor lookup payload field =>
      have valid := wellFormed.validObjects _ _ lookup
      unfold LeanCodegen.Runtime.HeapObject.Valid at valid
      rw [payload] at valid
      obtain ⟨_, _, _, fieldsBound, _, objects⟩ := valid
      obtain ⟨indexBound, _⟩ := List.getElem?_eq_some_iff.mp field
      exact ⟨objects _ (List.mem_of_getElem? field), by omega⟩

/--
A source `let y := x.index` (`oproj`) under the projection identifiers of the
generated-main inline header, in a caller whose locals do not shadow
`lean_ctor_get`. If the argument expressions evaluate to the target object
related to `x` and to the index, then the evaluated value is the source value
and there is a `LetCallOutcome` whose call memory preserves every block of
the calling memory such that, under every continuation, the
generated statement `{ ; t = lean_ctor_get(arguments); } y = t;` runs under
`function_entry1` to `skip` with `t` holding the outcome's assigned value.
-/
theorem objectProjectionAssignment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    (composites_eq :
      program.composites =
        LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Layout.composites)
    {caller : Clight.Function}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source evaluated : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation
        Program.GeneratedMainInlineHeader.identifiers.projection
        program.composites locals allocation source memory)
    {index : Nat}
    {object result : SourceValue}
    {targetObject : Value}
    (projection :
      LeanCodegen.Runtime.ObjectProjection index object source evaluated
        result)
    (objectRelated : allocation.ValueRelation object targetObject)
    {arguments : List Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) locals
        temps memory arguments
        (Projection.clightParameters
          Program.GeneratedMainInlineHeader.identifiers.projection)
        [targetObject, .int (UInt32.ofNat index)])
    (objectGetAbsent :
      locals Program.GeneratedMainInlineHeader.identifiers.projection.objectGet =
        none)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    (destination :
      LeanCodegen.EmitC.Simulation.LetLocal directContext
        LP64ClightContext.context loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (ProjectionHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers.projection))
    (destinationType :
      destination.generatedLocal.binding.type =
        ProjectionHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers.projection)
    {destinationBlock : Block}
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (destinationBlock, destination.generatedLocal.binding.type)) :
    evaluated = source ∧
      ∃ outcome :
          LetCallOutcome program runtime
            Program.GeneratedMainInlineHeader.identifiers.projection locals
            allocation source evaluated memory destination result,
        memory.PreservesExistingBlocks outcome.callMemory ∧
        ∀ continuation :
          ClightSemantics.Continuation (clightModel program runtime),
        ∃ traces,
          ClightSemantics.Steps (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime)
            (.executing caller
              (LeanCodegen.EmitC.Simulation.projectionClightStatement
                destination
                (Projection.objectFunctionExpression
                  Program.GeneratedMainInlineHeader.identifiers.projection)
                arguments
                (ProjectionHeaderClight.objectPointerType
                  Program.GeneratedMainInlineHeader.identifiers.projection)
                fresh)
              continuation locals temps memory)
            traces
            (.executing caller .skip continuation locals
              (temps.set fresh.identifier outcome.resultValue)
              outcome.finalMemory) := by
  obtain ⟨isObject, fieldBound⟩ :=
    projection.isObject_of_wellFormed relation.runtime.sourceWellFormed
  have bound : index < UInt32.size :=
    Nat.lt_of_lt_of_le fieldBound (by decide)
  obtain ⟨evaluated_eq, resultValue, dataPointer, bodyMemory, callMemory,
      calleeMemory, related, ⟨execution⟩, preservation⟩ :=
    relation.objectProjection_objectGet program runtime certificate
      composites_eq projection objectRelated isObject bound
  subst evaluated_eq
  obtain ⟨laterAllocation, extension, _sourceNext, laterRelation⟩ :=
    relation.preserveTarget preservation
  have objectParameter_ne_indexParameter :
      Program.GeneratedMainInlineHeader.identifiers.projection.objectParameter ≠
        Program.GeneratedMainInlineHeader.identifiers.projection.indexParameter := by
    apply Program.GeneratedMainInlineHeader.sourceIdentifier_ne
    decide
  have objectParameter_ne_temporary :
      Program.GeneratedMainInlineHeader.identifiers.projection.objectParameter ≠
        Program.GeneratedMainInlineHeader.identifiers.projection.callTemporary := by
    change
      LP64ClightContext.sourceIdentifier "o" ≠
        LP64ClightContext.freshIdentifier 0
    simp [LP64ClightContext.sourceIdentifier,
      LP64ClightContext.freshIdentifier]
  have indexParameter_ne_temporary :
      Program.GeneratedMainInlineHeader.identifiers.projection.indexParameter ≠
        Program.GeneratedMainInlineHeader.identifiers.projection.callTemporary := by
    change
      LP64ClightContext.sourceIdentifier "i" ≠
        LP64ClightContext.freshIdentifier 0
    simp [LP64ClightContext.sourceIdentifier,
      LP64ClightContext.freshIdentifier]
  let callee :=
    execution.callee
      objectParameter_ne_indexParameter
      objectParameter_ne_temporary
      indexParameter_ne_temporary
      fresh.identifier locals temps
  let resolution :
      LeanCodegen.EmitC.InternalFunctionExecution.Resolution
        (clightModel program runtime) locals memory
        Program.GeneratedMainInlineHeader.identifiers.projection.objectGet
        (ProjectionHeaderClight.getterFunctionType
          Program.GeneratedMainInlineHeader.identifiers.projection
          (ProjectionHeaderClight.objectPointerType
            Program.GeneratedMainInlineHeader.identifiers.projection))
        (Clight1Header.objectGetFunction
          Program.GeneratedMainInlineHeader.identifiers) :=
    certificate.resolveInternal runtime rfl certificate.objectGetMember
      objectGetAbsent
  have destinationByValue :
      ClightSemantics.ByValueType
        destination.generatedLocal.binding.type := by
    rw [destinationType]
    exact .pointer _ _
  obtain ⟨finalMemory, assignResult⟩ :=
    laterRelation.callerLocals.toStoresAvailable.scalar
      (value := resultValue)
      destinationByValue destinationLookup
  have concreteAssignment :
      Memory.assign program.composites
        destination.generatedLocal.binding.type calleeMemory
        destinationBlock
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield
        resultValue finalMemory := by
    simpa [clightModel] using assignResult
  have canonical :
      Scalar.CanonicalFor
        (ProjectionHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers.projection)
        resultValue :=
    related.canonicalFor_objectPointer isObject _ _
  have castResult :
      (clightModel program runtime).cast resultValue
          (ProjectionHeaderClight.objectPointerType
            Program.GeneratedMainInlineHeader.identifiers.projection)
          destination.generatedLocal.binding.type calleeMemory =
        some resultValue := by
    rw [destinationType]
    simpa [clightModel] using
      (Scalar.cast_canonical
        (Memory.scalarContext program.composites) canonical)
  have destinationExprType :
      (ToClight.localExpr
        destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destination.generatedLocal.kind]
    rfl
  have targetSteps :=
    fun continuation : ClightSemantics.Continuation (clightModel program runtime) =>
    ClightSemantics.Steps.sequence_skip_resolved_call_result_assign
      (function := caller)
      (result := fresh.identifier)
      (functionExpression :=
        Projection.objectFunctionExpression
          Program.GeneratedMainInlineHeader.identifiers.projection)
      (arguments := arguments)
      (argumentTypes :=
        Projection.clightParameters
          Program.GeneratedMainInlineHeader.identifiers.projection)
      (resultType :=
        ProjectionHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers.projection)
      (convention := Clight.defaultCallingConvention)
      (calledFunction :=
        .internal
          (Clight1Header.objectGetFunction
            Program.GeneratedMainInlineHeader.identifiers))
      (left := ToClight.localExpr destination.generatedLocal.binding)
      (continuation := continuation)
      (locals := locals)
      (temps := temps)
      (memory := memory)
      (memory' := calleeMemory)
      (memory'' := finalMemory)
      (resultValue := resultValue)
      (converted := resultValue)
      (argumentValues := [targetObject, .int (UInt32.ofNat index)])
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
            (temps := temps.set fresh.identifier resultValue)
            (memory := calleeMemory)
            destinationLookup))
      (by
        rw [destinationExprType]
        exact castResult)
      (by
        simpa [ToClight.localExpr, destination.generatedLocal.kind,
          Clight.Expr.typeOf, clightModel] using assignResult)
  have canonicalDestination :
      Scalar.CanonicalFor destination.generatedLocal.binding.type
        resultValue := by
    rw [destinationType]
    exact canonical
  have casted :
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type resultValue := by
    intro castMemory
    simpa [clightModel] using
      (Scalar.cast_canonical
        (Memory.scalarContext program.composites) canonicalDestination)
  exact
    ⟨rfl,
      { resultValue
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
            declaration.fvarId result concreteAssignment },
      preservation,
      fun continuation => ⟨_, targetSteps continuation⟩⟩

end GeneratedFunctionStateRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
