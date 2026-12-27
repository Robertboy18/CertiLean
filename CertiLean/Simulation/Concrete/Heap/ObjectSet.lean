/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Ctor.Set
public import CertiLean.Simulation.Concrete.Heap.SetTag
public import CertiLean.Simulation.Concrete.Heap.Shape

import all CertiLean.Simulation.Block.Locals
import all CertiLean.Simulation.Locals.Captured

/-!
# `lean_ctor_set` calls of the constructor layer

The step of an object field update `oset x[i] := y; next`, as `LCNF.EmitC` emits it: the void
call `lean_ctor_set(x, i, y)` of the runtime header followed by the statements of `next`, under
any runtime that includes the constructor layer (`ConstructorRuntimeLayer.Includes`), whose rule
`Call.setter` stores the pointer of `y` into object field `i` of the block of `x`:

* `EmbeddedConstructorBlockRelation.objectSet`, `AllocationStateRelation.objectSet` and
  `GeneratedFunctionStateRelation.objectSet`: the relations hold after a source `ObjectSet` and
  the assignment of the field;
* `EmbeddedConstructorScalarHeapRelation.objectSet`: the scalar heap relation holds after a
  source `ObjectSet` and the assignment of the field;
* `GeneratedFunctionStateRelation.exists_objectSetCall`: the call against every source
  `ObjectSet`, from a memory with `CountsReady`;
* `BasicBlockEmissionReady.objectSet`: the emitted block is the call of the prototyped designator
  of `lean_ctor_set` on the local of `x`, the literal of `i` and the emitted argument, before the
  statements of `next`;
* `LocatedEntryRelation.countedObjectSetRecursive`: the step for a local `y` under the entry
  premises `CountsReady`, a fact and one further premise `extra` that every source `ObjectSet` with
  the external call carries over, at every result relation, headroom, frame and pair of facts; at
  `extra := True`, `countedOfTrueStep` makes it a step of `CountedLocatedRecursiveWith`;
* `LocatedEntryRelation.afterStatement`: a located entry across one emitted statement whose
  lowering allocates temporaries but keeps the locals;
* `LocatedEntryRelation.countedErasedObjectSetRecursive`: the same step for an erased `y`, emitted
  as `lean_ctor_set(x, i, lean_box(0))` and lowered to `t = lean_box(0); lean_ctor_set(x, i, t)`:
  the internal box call keeps every existing block and returns `.long 1`, the image of the erased
  value; the box call carries `extra` over as a call that keeps every existing block
  (`KeepsPreserveTarget`).

All results are operational refinement statements for every program (compiler IR → C refinement).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

namespace EmbeddedConstructorBlockRelation

/-- `objectSet`: assigning the target value of an object `value` to object field `index` of a
constructor block keeps `EmbeddedConstructorBlockRelation` with field `index` set to `value`. -/
theorem objectSet
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {header : CertiLean.Runtime.Header}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {composites : CompositeEnvironment}
    {memory assigned : Memory.State}
    {block : Block}
    {index : Nat}
    {value : SourceValue}
    {targetValue : Value}
    (relation :
      EmbeddedConstructorBlockRelation ids embedding header objectFields usizeFields scalarBytes
        memory block)
    (fieldsBound : objectFields.length < 256)
    (indexFits : index < objectFields.length)
    (represented : EmbeddedValueRelation embedding value targetValue)
    (isObject : value.IsObject)
    (assignment :
      Memory.assign composites ids.objectPointerType memory block
        (Layout.constructorObjectFieldOffset index) .full targetValue assigned) :
    EmbeddedConstructorBlockRelation ids embedding header (objectFields.set index value)
      usizeFields scalarBytes assigned block := by
  have indexFit : index < 256 := by omega
  have stored := objectFieldAssignment_store (ids := ids) indexFit assignment
  have other :
      ∀ {otherIndex : Nat} {sourceValue : SourceValue}, otherIndex ≠ index →
        (objectFields.set index value)[otherIndex]? = some sourceValue →
          objectFields[otherIndex]? = some sourceValue := by
    intro otherIndex sourceValue different field
    rwa [List.getElem?_set_ne (Ne.symm different)] at field
  have self :
      ∀ {sourceValue : SourceValue},
        (objectFields.set index value)[index]? = some sourceValue → sourceValue = value := by
    intro sourceValue field
    rw [List.getElem?_set_self indexFits] at field
    exact (Option.some.inj field).symm
  exact {
    layout := {
      validBlock := by
        rw [Memory.State.validBlock, Memory.State.nextBlock_store stored]
        exact relation.layout.validBlock
      tagFits := relation.layout.tagFits
      tagRead := objectFieldAssignment_preserves_tagRead indexFit assignment relation.layout.tagRead
      objectFieldRead := by
        intro otherIndex sourceValue field
        by_cases same : otherIndex = index
        · subst same
          cases self field
          exact ⟨targetValue, represented.representation,
            objectFieldAssignment_readback
              (represented.canonicalFor_objectPointer isObject _ _) assignment⟩
        · rcases relation.layout.objectFieldRead otherIndex sourceValue (other same field) with
            ⟨otherValue, otherRepresented, read⟩
          have otherFit : otherIndex < 256 := by
            have inside := (List.getElem?_eq_some_iff.mp (other same field)).1
            omega
          refine ⟨otherValue, otherRepresented, ?_⟩
          unfold Memory.dereference at read ⊢
          simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
            ObjectHeaderIdentifiers.objectPointerType, accessMode] at read ⊢
          rw [constructorObjectFieldOffset_intOfNat otherIndex otherFit] at read ⊢
          rw [Memory.State.load_store_other_same_block stored] at *
          · exact read
          · rcases Nat.lt_or_gt_of_ne same with lower | higher
            · right
              simp [Memory.chunkSize]
              omega
            · left
              simp [Memory.chunkSize]
              omega }
    objectFieldsAllocated := by
      intro otherIndex sourceValue field
      by_cases same : otherIndex = index
      · subst same
        cases self field
        exact represented.allocated
      · exact relation.objectFieldsAllocated otherIndex sourceValue (other same field)
    headerRead := by
      rw [List.length_set]
      exact relation.headerRead.objectFieldAssignment indexFit assignment }

end EmbeddedConstructorBlockRelation

/-- A source `ObjectSet` of field `index` on the object at `address`, together with the
assignment of the target value of the stored object to that field of the object's block, keeps the
world state relation at the same world. -/
theorem AllocationStateRelation.objectSet
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source source' : CertiLean.Runtime.State}
    {memory assigned : Memory.State}
    {address : SourceAddress}
    {index : Nat}
    {value : SourceValue}
    {targetValue : Value}
    {composites : CompositeEnvironment}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (sourceSet : CertiLean.Runtime.ObjectSet (.heap address) index value source source')
    (represented : EmbeddedValueRelation allocation.embedding value targetValue)
    (assignment :
      Memory.assign composites ids.objectPointerType memory
        (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
        targetValue assigned) :
    AllocationStateRelation ids reserved allocation source' assigned := by
  have wellFormed := sourceSet.preserves_wellFormed relation.sourceWellFormed
  cases sourceSet with
  | constructor lookup payload indexFits isObject =>
    have validObject := relation.sourceWellFormed.validObjects _ _ lookup
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
    obtain ⟨_, _, _, fieldsBound, _, _⟩ := validObject
    have fieldsLimit : CertiLean.RuntimeLimits.lean64.maxCtorFields = 256 := rfl
    have stored := objectFieldAssignment_store (ids := ids) (by omega) assignment
    rw [CertiLean.Simulation.Concrete.Heap.withObjectField_of_payload payload] at wellFormed ⊢
    refine relation.replaceObject_store wellFormed lookup stored ?_
    intro objectFields' usizeFields' scalarBytes' payload'
    cases payload'
    exact
      (relation.constructors _ _ _ _ _ lookup payload).objectSet fieldsBound indexFits
        represented isObject assignment

/-- A source `ObjectSet` of field `index` on the object at `address`, together with the
assignment of the target value of the stored object to that field of the object's block, keeps the
scalar heap relation (`EmbeddedConstructorScalarHeapRelation`) of the world state relation's
world: the stored block keeps its `size_t` and scalar areas
(`EmbeddedConstructorScalarHeapRelation.objectFieldAssignment`), and the new object field leaves
the number of object fields unchanged. -/
theorem EmbeddedConstructorScalarHeapRelation.objectSet
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source source' : CertiLean.Runtime.State}
    {memory assigned : Memory.State}
    {address : SourceAddress}
    {index : Nat}
    {value : SourceValue}
    {targetValue : Value}
    {composites : CompositeEnvironment}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap memory)
    (sourceSet : CertiLean.Runtime.ObjectSet (.heap address) index value source source')
    (assignment :
      Memory.assign composites ids.objectPointerType memory
        (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
        targetValue assigned) :
    EmbeddedConstructorScalarHeapRelation allocation.embedding source'.heap assigned := by
  cases sourceSet with
  | constructor lookup payload indexFits _ =>
    have validObject := relation.sourceWellFormed.validObjects _ _ lookup
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
    obtain ⟨_, _, _, fieldsBound, _, _⟩ := validObject
    have fieldsLimit : CertiLean.RuntimeLimits.lean64.maxCtorFields = 256 := rfl
    have stored :=
      scalarHeap.objectFieldAssignment (fun _ _ found => relation.heapAddressBelow found) lookup
        payload indexFits (by omega) assignment
    intro other otherObject otherFields otherUsize otherBytes otherLookup otherPayload
    change (source.heap.insert address _) other = some otherObject at otherLookup
    by_cases same : other = address
    · subst same
      rw [CertiLean.Runtime.Heap.insert_self] at otherLookup
      cases otherLookup
      rw [CertiLean.Simulation.Concrete.Heap.withObjectField_of_payload payload] at otherPayload
      cases otherPayload
      have scalar := stored other _ _ _ _ lookup payload
      exact
        { usizeRead := fun position word field => by
            rw [List.length_set]
            exact scalar.usizeRead position word field
          scalarRead := fun position byte field => by
            rw [List.length_set]
            exact scalar.scalarRead position byte field }
    · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at otherLookup
      exact stored other otherObject otherFields otherUsize otherBytes otherLookup otherPayload

/-- **An entry premise that survives an in-place store survives an object setter**
(`KeepsReplaceStore`): a source `ObjectSet` of field `index` on the object at `address` replaces a
constructor object by one with the same header, and the assignment of the target value to the
field's slot is one store at byte `8 + 8 * index` of the object's block. -/
theorem KeepsReplaceStore.objectSet
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsReplaceStore premise)
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source source' : CertiLean.Runtime.State}
    {memory assigned : Memory.State}
    {address : SourceAddress}
    {index : Nat}
    {value : SourceValue}
    {targetValue : Value}
    {composites : CompositeEnvironment}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (sourceSet : CertiLean.Runtime.ObjectSet (.heap address) index value source source')
    (assignment :
      Memory.assign composites ids.objectPointerType memory
        (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
        targetValue assigned)
    (holds : premise allocation source memory) : premise allocation source' assigned := by
  cases sourceSet with
  | constructor lookup payload indexFits _ =>
    have validObject := relation.sourceWellFormed.validObjects _ _ lookup
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
    obtain ⟨_, _, _, fieldsBound, _, _⟩ := validObject
    have fieldsLimit : CertiLean.RuntimeLimits.lean64.maxCtorFields = 256 := rfl
    have stored := objectFieldAssignment_store (ids := ids) (by omega) assignment
    rw [CertiLean.Simulation.Concrete.Heap.withObjectField_of_payload payload]
    exact keeps relation lookup rfl ⟨_, _, _, rfl⟩
      (show (4 : Int) ≤ ((8 + 8 * index : Nat) : Int) by omega) stored holds

namespace GeneratedFunctionStateRelation

/-- A source `ObjectSet` of field `index` on the object at `address`, together with the
assignment of the target value of the stored object to that field of the object's block, keeps the
generated-function state relation at the same world. -/
theorem objectSet
    {ids : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source source' : CertiLean.Runtime.State}
    {memory assigned : Memory.State}
    {address : SourceAddress}
    {index : Nat}
    {value : SourceValue}
    {targetValue : Value}
    (relation :
      GeneratedFunctionStateRelation ids program.composites locals allocation source memory)
    (sourceSet : CertiLean.Runtime.ObjectSet (.heap address) index value source source')
    (represented : EmbeddedValueRelation allocation.embedding value targetValue)
    (assignment :
      Memory.assign program.composites ids.objectPointerType memory
        (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
        targetValue assigned) :
    GeneratedFunctionStateRelation ids program.composites locals allocation source'
      assigned where
  runtime := relation.runtime.objectSet sourceSet represented assignment
  callerLocals := relation.callerLocals.assign assignment

/--
Under a runtime that includes the constructor layer, every source `ObjectSet` of field `index` on
the heap object at `address`, from a memory related to `source` with `CountsReady headroom`, has a
call of `lean_ctor_set` on the object's pointer, the natural literal value of `index` and the
target value of the stored object, when the object is counted (`counted`). The call is one 64-bit
store into the field's slot, which `CountsReady` makes writable at a counted object; the final
memory is related to the final source state with `CountsReady headroom`, agrees with `memory` on
every local block, keeps every block but the object's own, preserves every reserved family that
holds the block of no live object of `source`, and is the assignment of the target value to the
field's slot (`Memory.assign`).
-/
theorem exists_objectSetCall
    {ids : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source source' : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {index : Nat}
    {value : SourceValue}
    {targetValue : Value}
    (includes : ConstructorRuntimeLayer.Includes runtime program ids)
    (relation :
      GeneratedFunctionStateRelation ids program.composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (counted :
      ∀ object, source.heap address = some object → object.header.references ≠ .uncounted)
    (sourceSet : CertiLean.Runtime.ObjectSet (.heap address) index value source source')
    (represented : EmbeddedValueRelation allocation.embedding value targetValue) :
    ∃ finalMemory,
      runtime.externalCall (ObjectSet.setterExternal LP64ClightContext.context)
          [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
            targetValue]
          memory runtime.emptyTrace .undefined finalMemory ∧
        GeneratedFunctionStateRelation ids program.composites locals allocation source'
          finalMemory ∧
        CountsReady headroom allocation source' finalMemory ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
        memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
          finalMemory ∧
        (∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
          memory.PreservesReservedBlocks reserved finalMemory) ∧
        Memory.assign program.composites ids.objectPointerType memory
          (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
          targetValue finalMemory := by
  have setStep := sourceSet
  cases setStep with
  | constructor lookup payload indexFits isObject =>
    rename_i object objectFields usizeFields scalarBytes
    have header := (relation.runtime.constructors _ _ _ _ _ lookup payload).headerRead
    have validObject := relation.runtime.sourceWellFormed.validObjects _ _ lookup
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
    obtain ⟨_, _, _, fieldsBound, _, _⟩ := validObject
    have fieldsLimit : CertiLean.RuntimeLimits.lean64.maxCtorFields = 256 := rfl
    have indexFit : index < 256 := by omega
    have lower := constructorAllocationBytes_le_blockBytes objectFields.length
      usizeFields.length scalarBytes.length
    have alignment : Memory.chunkAlignment .int64 = 8 := rfl
    have writable :
        memory.validAccess .int64 (allocation.embedding address) (Int.ofNat (8 + 8 * index))
          .writable = true := by
      refine header.validAccess ((counts _ _ lookup).2.2 (counted _ lookup)) .int64
        (by simp only [Int.ofNat_eq_natCast]; omega) ?_ ?_ .writable
      · simp [constructorAllocationBytes, Memory.chunkSize] at lower ⊢
        omega
      · simp only [Memory.aligned, alignment, decide_eq_true_eq, Int.ofNat_eq_natCast]
        omega
    obtain ⟨finalMemory, stored⟩ :=
      Memory.State.store_exists_of_validAccess memory .int64 _ _ targetValue writable
    have assignment :
        Memory.assign program.composites ids.objectPointerType memory
          (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
          targetValue finalMemory := by
      unfold Memory.assign
      simp only [Memory.assignLocation, Memory.State.storePointer_eq, accessMode]
      rw [constructorObjectFieldOffset_intOfNat index indexFit]
      exact stored
    have notLocal : ¬ LocalBlock locals (allocation.embedding address) :=
      relation.runtime.heapBlock_not_reserved lookup
    have references :
        (object.withObjectField index value).header.references = object.header.references := by
      rw [CertiLean.Simulation.Concrete.Heap.withObjectField_of_payload payload]
    refine
      ⟨finalMemory,
        includes.call (.setter (Nat.lt_trans indexFit (by decide)) rfl rfl rfl rfl assignment),
        relation.objectSet sourceSet represented assignment,
        counts.replaceObject_store relation.runtime lookup references
          (by simp only [Int.ofNat_eq_natCast]; omega) stored,
        fun block isLocal =>
          Memory.State.store_agreesAt_of_ne
            (fun same => notLocal (by rw [← same]; exact isLocal)) stored,
        Memory.State.PreservesReservedBlocks.store (fun different => different rfl) stored,
        fun reserved avoids => Memory.State.PreservesReservedBlocks.store (avoids lookup) stored,
        assignment⟩

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EmitC.Simulation.BasicBlockEmissionReady

open Lean.Compiler.LCNF

/--
Invert successful emission of `oset objectId[index] := argument; next` into the emitted local of
`objectId`, the emitted argument, the emitted literal of `index`, the emitted statements of `next`,
and the block: the void call of the prototyped designator of `lean_ctor_set` on that local, literal
and argument, before the statements of `next`.
-/
theorem objectSet
    {context : Direct.Context}
    {objectId : Lean.FVarId}
    {index : Nat}
    {argument : Arg .impure}
    {next : Code .impure}
    (ready : BasicBlockEmissionReady context (.oset objectId index argument next)) :
    ∃ object value indexExpression childStatements,
      context.local objectId = .ok object ∧
        Direct.emitArg context argument = .ok value ∧
        Direct.natLiteral context index = .ok indexExpression ∧
        Direct.emitBasicBlock context next = .ok childStatements ∧
        Direct.emitBasicBlock context (.oset objectId index argument next) =
          .ok
            (.expression
                (Direct.runtimeCallWithPrototype "lean_ctor_set" .void
                  Direct.objectSetParameterTypes [object, indexExpression, value]) ::
              childStatements) := by
  rcases ready with ⟨statements, emission⟩
  have whole := emission
  lowering_cases emission [Direct.emitBasicBlock] with object value indexExpression childStatements
  subst emission
  exact ⟨object, value, indexExpression, childStatements, hobject, hvalue, hindexExpression,
    hchildStatements, whole⟩

end CertiLean.EmitC.Simulation.BasicBlockEmissionReady

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace LocatedEntryRelation

/--
An object field update `oset x[i] := y; next` of a local `y`, emitted as `lean_ctor_set(x, i, y)`
and lowered to the external declaration of the runtime header `header`, extends a counted simulation
of its continuation `next` at `headroom` and the fact `nextFact` to one of the update at `headroom`
and the fact `fact`, at every result relation `resultRelation`, frame and lexical root `root`, under
any runtime that includes the constructor layer (`includes`). Every source `ObjectSet` of the values
of `x` and `y` from a state with `fact` reaches a state with `nextFact` (`transport`), and `fact`
makes the object of `x` counted (`counted`). The target call is
`GeneratedFunctionStateRelation.exists_objectSetCall`; the final memory keeps every reserved block
of the frame, since the caller reserves no block of a live object. `extra` carries over every source
`ObjectSet` of a heap object with the call of the external `lean_ctor_set` on its block from
a state relation of the locals, with a final memory that keeps every other block and assigns the
stored value to the field's slot (`extraTransport`). `environment` identifies the checked program,
the function's compiler context and its emitted names.
At `extra := True`, `countedOfTrueStep` makes it a step of `CountedLocatedRecursiveWith`.
-/
theorem countedObjectSetRecursive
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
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
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (transport :
      ∀ {source later : Runtime.State} {object value : Runtime.Value},
        fact source → source.read objectId = some object → source.read valueId = some value →
          CertiLean.Runtime.ObjectSet object index value source later → nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (extraTransport :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃value : SourceValue⦄
        ⦃targetValue : Value⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites projectionIds.objectPointerType memory
              (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
              targetValue laterMemory →
          extra allocation later laterMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.oset objectId index (.fvar valueId) next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨object, value, laterState, objectRead, valueEvaluation, setStep, nextExecution⟩ :=
    (Exec.objectSet_iff _ _ _ _ _ _ _ _).mp sourceExecution
  have valueRead : sourceState.read valueId = some value := by
    cases valueEvaluation
    assumption
  have runtimeStep :
      CertiLean.Runtime.ObjectSet object index value sourceState laterState := setStep
  obtain ⟨address, rfl⟩ : ∃ address, object = .heap address := by
    cases runtimeStep
    exact ⟨_, rfl⟩
  have indexBound : index < 256 := by
    cases runtimeStep with
    | constructor lookup payload indexFits _ =>
      have validObject := located.entry.invariant.state.runtime.sourceWellFormed.validObjects
        _ _ lookup
      rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
      obtain ⟨_, _, _, fieldsBound, _, _⟩ := validObject
      have fieldsLimit : CertiLean.RuntimeLimits.lean64.maxCtorFields = 256 := rfl
      omega
  have reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId := by
    intro fvarId
    cases runtimeStep
    rfl
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  obtain ⟨objectInScope, valueInScope⟩ :
      lexicalEntry.scope.variables objectId ∧ lexicalEntry.scope.variables valueId := by
    cases lexicalEntry.ready with
    | objectSet hobject hvalue _ => exact ⟨hobject, hvalue⟩
  obtain ⟨⟨objectSourceType, objectTypeLookup, objectSourceObject⟩,
      ⟨valueSourceType, valueTypeLookup, valueSourceObject⟩⟩ :
      ObjectRepresentationReadiness.ObjectLocalReady directContext objectId ∧
        ObjectRepresentationReadiness.ObjectLocalReady directContext valueId := by
    cases lexicalEntry.objectRepresentationsReady with
    | objectSet objectReady argumentReady _ =>
      cases argumentReady with
      | fvar valueReady => exact ⟨objectReady, valueReady⟩
  let objectCapture := lexicalEntry.capturedReads.capture objectInScope objectRead
  let valueCapture := lexicalEntry.capturedReads.capture valueInScope valueRead
  obtain ⟨objectExpression, valueExpression, indexExpression, childStatements, objectEmission,
      valueEmission, indexEmission, childEmission, parentEmission⟩ :=
    located.entry.emissionReady.objectSet
  have objectExpression_eq :
      objectExpression = .local objectCapture.sourceName objectCapture.sourceSurfaceType :=
    Except.ok.inj (objectEmission.symm.trans objectCapture.argumentEmission)
  subst objectExpression_eq
  have valueExpression_eq :
      valueExpression = .local valueCapture.sourceName valueCapture.sourceSurfaceType :=
    Except.ok.inj (valueEmission.symm.trans (by simpa [Direct.emitArg] using
      valueCapture.argumentEmission))
  subst valueExpression_eq
  have objectType : objectCapture.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType objectCapture.argumentEmission objectTypeLookup
      objectSourceObject
  have valueType : valueCapture.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType valueCapture.argumentEmission valueTypeLookup
      valueSourceObject
  have compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  let lowering :=
    Clight1.ObjectSet.fvarLoweringCertificate_of_emission compatibility header
      objectCapture.toTargetRead.toGeneratedLocalRead valueCapture.toTargetRead index
      indexExpression indexEmission
  have indexCasts :
      ObjectSetExecution.NatLiteralUnsignedCastAvailable (clightModel program runtime)
        LP64ClightContext.context := by
    intro literal memory
    exact ⟨_, emittedConstructorNaturalCast program runtime literal memory⟩
  obtain ⟨⟨values, evaluates, callArguments⟩⟩ :=
    clight1FVarArgumentsExecute objectCapture.toTargetRead.toGeneratedLocalRead
      valueCapture.toTargetRead index lowering
      (objectCapture.toTargetRead.objectPointerCast objectType) valueType
      indexCasts
  cases callArguments with
  | converted convertedIndex _ _ indexCast _ _ =>
  have convertedIndex_eq : convertedIndex = constructorNaturalValue index := by
    rw [← emittedConstructorNaturalValue_of_lt (Nat.lt_trans indexBound (by decide))]
    exact Option.some.inj
      (indexCast.symm.trans (emittedConstructorNaturalCast program runtime index targetMemory))
  subst convertedIndex_eq
  have relation := located.entry.invariant.state
  obtain ⟨finalMemory, call, finalRelation, finalCounts, agree, others, frame, assigned⟩ :=
    relation.exists_objectSetCall includes counts (counted holds address objectRead) runtimeStep
      valueCapture.valueRelated
  have transition :
      CodeReadinessTransition directContext (.oset objectId index (.fvar valueId) next) next :=
    single_continuation_transition
  have parentCall :
      Direct.emitBasicBlock directContext (.oset objectId index (.fvar valueId) next) =
        .ok
          (.expression
              (.call
                (Direct.runtimeFunctionWithPrototype ObjectSetHeaderClight.setterName .void
                  Clight1.ObjectSet.setterSurfaceParameters)
                [.local objectCapture.sourceName objectCapture.sourceSurfaceType,
                  indexExpression,
                  .local valueCapture.sourceName valueCapture.sourceSurfaceType] .void) ::
            childStatements) := by
    simpa [Direct.runtimeCallWithPrototype, ObjectSetHeaderClight.setterName,
      ObjectSet.setterSurfaceParameters] using parentEmission
  have childLocated :=
    located.afterSetter finalRelation
      (fun lexicalEntry =>
        lexicalEntry.advance transition
          (fun ready => by cases ready; assumption) (fun spine => .objectSetNext spine)
          (lexicalEntry.capturedReads.frameAgrees reads agree) rfl)
      (fun ⟨sourceType, resultReady, codeReady⟩ =>
        ⟨sourceType, resultReady, by cases codeReady; assumption⟩)
      (fun ready => ready.mapCurrent transition.partialApplicationLocals)
      (fun locals =>
        ⟨by
          intro target spine
          exact locals.joinParameters (.objectSetNext _ _ _ _ spine),
        by
          intro target spine
          exact locals.lets (.objectSetNext _ _ _ _ spine)⟩)
      (by simp only [Direct.emitJoinPoints])
      parentCall childEmission
      (Clight1.ObjectSet.lowerSetterFunction header loweringState) lowering.lowerArguments
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated finalCounts
      (transport holds objectRead valueRead runtimeStep)
      (extraTransport extraHolds relation runtimeStep valueCapture.valueRelated call others
        assigned)
      (sourceTyped.ofReads reads)
      rootExtension
      (rootFrame.trans (frame reserved (relation.runtime.avoidsLive allocationAvoids)))
      nextExecution
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program runtime) certified.program targetMemory := by
    rw [← environment.checkedProgramInput]
    exact globalEnvironment program runtime targetMemory
  let target :=
    resolvedClight1SetterTarget (temps := targetTemps) certified header
      globalLaws (functionClassification program runtime)
      (located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
        (environment.functionNames.runtimeIdentifierAbsent ObjectSetHeaderClight.setterName
          header.setterIdentifier ObjectSetFunctionNames.setterGeneratedNameSeparation
          header.initialization.ctorSetIdentifier_eq)))
  have classify :
      (clightModel program runtime).classifyFunction
          (Clight1.ObjectSet.setterFunctionExpression header).typeOf =
        some
          (Clight1.ObjectSet.setterClightParameters LP64ClightContext.context, .void,
            Clight.defaultCallingConvention) := by
    simpa [Clight1.ObjectSet.setterFunctionExpression, ObjectSet.setterFunctionType,
      Clight.Expr.typeOf] using target.target.classify
  have evaluateFunction :
      ClightSemantics.EvalExpr (clightModel program runtime) targetLocals targetTemps
        targetMemory (Clight1.ObjectSet.setterFunctionExpression header)
        target.target.functionValue := by
    simpa [Clight1.ObjectSet.setterFunctionExpression, ObjectSet.setterFunctionType] using
      target.target.evaluateFunction
  have findFunction :
      (clightModel program runtime).findFunction target.target.functionValue =
        some
          (.external (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
            (Clight1.ObjectSet.setterClightParameters LP64ClightContext.context) .void
            Clight.defaultCallingConvention) := by
    rw [target.target.findFunction, target.calledFunction_eq]
  have externalCall :
      runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
          [objectCapture.targetValue, constructorNaturalValue index, valueCapture.targetValue]
          targetMemory runtime.emptyTrace .undefined finalMemory := by
    rw [(EmbeddedValueRelation.heap_iff.mp objectCapture.valueRelated).2]
    exact call
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.externalCall child.simulation
      (.objectSet objectRead valueEvaluation setStep child.simulation.sourceExecution)
      parentCall (Clight1.ObjectSet.lowerSetterFunction header loweringState)
      lowering.lowerArguments classify evaluateFunction evaluates findFunction externalCall
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation .objectSet resources
    }⟩

/--
Advance a located entry of `code` across one emitted statement to the located entry of `next` at a
later lowering state, later temporaries and a later world, under lexical entries anchored at the
same root `root`: `code` emits `surfaceStatement` before the statements of `next`,
`surfaceStatement` lowers to the label-free `clightStatement` with the lowering state
`laterLoweringState`, which keeps the locals (`localsEqual`) and the generated variables
(`variablesKept`), and `code` and `next` have the same join points. `state` is the
generated-function state relation at the later world, and `lexicalNext`, `returnsNext`,
`partialNext` and `declaredNext` carry the lexical entry, the return and partial-application
readiness, and the declared locals from `code` to `next`.
-/
theorem afterStatement
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState laterLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps laterTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation laterAllocation : BlockAllocation}
    {targetMemory laterMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState laterState : CertiLean.Runtime.State}
    {code next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {surfaceStatement : Surface.Statement}
    {childSurface : List Surface.Statement}
    {clightStatement : Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState code clightTail root)
    (state :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals laterAllocation laterState laterMemory)
    (lexicalNext :
      AllocationLexicalEntry program runtime directContext
          function.returnType loweringState targetLocals targetTemps allocation
          targetMemory sourceJoins sourceState code root →
        AllocationLexicalEntry program runtime directContext
          function.returnType laterLoweringState targetLocals laterTemps
          laterAllocation laterMemory sourceJoins laterState next root)
    (returnsNext :
      ReturnReadiness directContext function.returnType code →
        ReturnReadiness directContext function.returnType next)
    (partialNext :
      PartialApplicationLocalReadiness.Environment directContext
          LP64ClightContext.context function sourceJoins code →
        PartialApplicationLocalReadiness.Environment directContext
          LP64ClightContext.context function sourceJoins next)
    (declaredNext :
      DeclaredLocals directContext LP64ClightContext.context loweringState
          code →
        DeclaredLocals directContext LP64ClightContext.context loweringState
          next)
    (joinPoints :
      Direct.emitJoinPoints directContext code =
        Direct.emitJoinPoints directContext next)
    (parentEmission :
      Direct.emitBasicBlock directContext code = .ok (surfaceStatement :: childSurface))
    (childEmission :
      Direct.emitBasicBlock directContext next = .ok childSurface)
    (statementLowering :
      (ToClight.lowerStatement LP64ClightContext.context surfaceStatement).run loweringState =
        .ok (clightStatement, laterLoweringState))
    (statementLabelsEmpty : clightStatement.declaredLabels = [])
    (localsEqual : laterLoweringState.locals = loweringState.locals)
    (variablesKept :
      ∀ {item}, item ∈ loweringState.variables → item ∈ laterLoweringState.variables) :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      laterLoweringState targetLocals laterTemps laterAllocation laterMemory
      sourceJoins laterState next clightTail root := by
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
  have childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements := by
    rw [← joinPoints]
    exact region.joinLowering.emission
  rcases
      region.afterStatement parentEmission childEmission childJoinEmission
        statementLowering statementLabelsEmpty with
    ⟨childRegion⟩
  exact {
    entry := {
      invariant :=
        located.entry.invariant.afterTargetStep localsEqual state
          ⟨lexicalNext lexicalEntry⟩
          (returnsNext located.entry.invariant.returnsReady)
          (partialNext located.entry.invariant.partialApplicationLocalsReady)
      checkedLowering := childRegion.checkedBasic
      declaredLocals :=
        DeclaredLocals.rebaseLoweringState
          (fun lookup => by rw [localsEqual]; exact lookup) variablesKept
          (declaredNext located.entry.declaredLocals)
    }
    codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩
  }

/--
An object field update `oset x[i] := ◾; next` of the erased value, emitted as
`lean_ctor_set(x, i, lean_box(0))` and lowered to `t = lean_box(0); lean_ctor_set(x, i, t)` with a
fresh temporary `t`, the internal box helper and the external declaration of the runtime header
`header`, extends a counted simulation of its continuation `next` at `headroom` and the fact
`nextFact` to one of the update at `headroom` and the fact `fact`, at every result relation
`resultRelation`, frame and lexical root `root`, under any runtime that includes the constructor
layer (`includes`). Every source `ObjectSet` of the value of `x` and the erased value from a state
with `fact` reaches a state with `nextFact` (`transport`), and `fact` makes the object of `x`
counted (`counted`). The box call returns the boxed scalar
`.long 1`, the image of the erased value, and keeps every existing block; the store is
`GeneratedFunctionStateRelation.exists_objectSetCall` at the world after the box call. `extra`
carries over the box call, which keeps every existing block (`extraPreserve`), and every source
`ObjectSet` of a heap object with the call of the external `lean_ctor_set` on its block from a
state relation of the locals, with a final memory that keeps every other block and assigns the
stored value to the field's slot (`extraTransport`). `environment` identifies the checked program,
the function's compiler context and its emitted names.
At `extra := True`, `countedOfTrueStep` makes it a step of `CountedLocatedRecursiveWith`.
-/
theorem countedErasedObjectSetRecursive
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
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
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {objectId : FVarId}
    {index : Nat}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (transport :
      ∀ {source later : Runtime.State} {object : Runtime.Value},
        fact source → source.read objectId = some object →
          CertiLean.Runtime.ObjectSet object index .erased source later → nextFact later)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt objectId)
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (extraPreserve : KeepsPreserveTarget extra)
    (extraTransport :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃value : SourceValue⦄
        ⦃targetValue : Value⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites projectionIds.objectPointerType memory
              (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
              targetValue laterMemory →
          extra allocation later laterMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.oset objectId index .erased next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨object, value, laterState, objectRead, valueEvaluation, setStep, nextExecution⟩ :=
    (Exec.objectSet_iff _ _ _ _ _ _ _ _).mp sourceExecution
  cases valueEvaluation
  have runtimeStep :
      CertiLean.Runtime.ObjectSet object index .erased sourceState laterState := setStep
  obtain ⟨address, rfl⟩ : ∃ address, object = .heap address := by
    cases runtimeStep
    exact ⟨_, rfl⟩
  have indexBound : index < 256 := by
    cases runtimeStep with
    | constructor lookup payload indexFits _ =>
      have validObject := located.entry.invariant.state.runtime.sourceWellFormed.validObjects
        _ _ lookup
      rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
      obtain ⟨_, _, _, fieldsBound, _, _⟩ := validObject
      have fieldsLimit : CertiLean.RuntimeLimits.lean64.maxCtorFields = 256 := rfl
      omega
  have reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId := by
    intro fvarId
    cases runtimeStep
    rfl
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have objectInScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready with
    | objectSet hobject _ _ => exact hobject
  obtain ⟨objectSourceType, objectTypeLookup, objectSourceObject⟩ :
      ObjectRepresentationReadiness.ObjectLocalReady directContext objectId := by
    cases lexicalEntry.objectRepresentationsReady with
    | objectSet objectReady _ _ => exact objectReady
  let objectCapture := lexicalEntry.capturedReads.capture objectInScope objectRead
  obtain ⟨objectExpression, valueExpression, indexExpression, childStatements, objectEmission,
      valueEmission, indexEmission, childEmission, parentEmission⟩ :=
    located.entry.emissionReady.objectSet
  have objectExpression_eq :
      objectExpression = .local objectCapture.sourceName objectCapture.sourceSurfaceType :=
    Except.ok.inj (objectEmission.symm.trans objectCapture.argumentEmission)
  subst objectExpression_eq
  obtain ⟨zeroExpression, zeroEmission, rfl⟩ :=
    Simulation.emitErasedArgument_eq_ok directContext valueExpression valueEmission
  have objectType : objectCapture.sourceSurfaceType = .leanObjectPointer :=
    Direct.Context.local_type_of_isObjectType objectCapture.argumentEmission objectTypeLookup
      objectSourceObject
  have compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate loweringState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  let lowering :=
    Clight1.ObjectSet.erasedLoweringCertificate_of_emission compatibility header
      objectCapture.toTargetRead.toGeneratedLocalRead index zeroExpression indexExpression
      zeroEmission indexEmission fresh
  have relation := located.entry.invariant.state
  have globalLaws :
      ∀ memory,
        LeanObjectTagClight.ProgramGlobalEnvironmentLaws
          (clightModel program runtime) certified.program memory := by
    intro memory
    rw [← environment.checkedProgramInput]
    exact globalEnvironment program runtime memory
  let boxArguments :
      BoxExecution.ArgumentExecution (clightModel program runtime) LP64ClightContext.context
        targetLocals targetTemps targetMemory := {
    value := .long Word64.zero
    cast := by rfl
    evaluates :=
      .cons
        (evalEmittedNatLiteral (clightModel program runtime) LP64ClightContext.context
          targetLocals targetTemps targetMemory 0)
        (by rfl) .nil
  }
  obtain ⟨boxMemory, ⟨boxBody⟩, boxPreservation⟩ :=
    clight1BoxZeroExecution_nonempty program runtime header.ids targetMemory
  obtain ⟨boxAllocation, boxExtension, _, boxRelation⟩ := relation.preserveTarget boxPreservation
  have boxCounts := counts.preserveTarget relation.runtime boxExtension boxPreservation
  have blockEq : boxAllocation.embedding address = allocation.embedding address := by
    cases runtimeStep with
    | constructor lookup _ _ _ =>
      exact boxExtension.toBlock_eq (relation.runtime.heapAddressBelow lookup)
  obtain ⟨finalMemory, call, finalRelation, finalCounts, agree, others, frame, assigned⟩ :=
    boxRelation.exists_objectSetCall includes boxCounts (counted holds address objectRead)
      runtimeStep
      (targetValue := .long Word64.one) (by
        change EmbeddedValueRelation boxAllocation.embedding (.tagged 0) (.long Word64.one)
        exact ⟨.tagged 0 (Nat.two_pow_pos _), trivial⟩)
  let objectReadAfterBox :
      GeneratedLocalRead (clightContext := LP64ClightContext.context)
        (clightModel program runtime) loweringState targetLocals targetTemps boxMemory :=
    GeneratedLocalRead.ofPreservesExistingBlocks objectCapture.toTargetRead.toGeneratedLocalRead
      relation.callerLocals boxPreservation
  have indexCasts :
      ObjectSetExecution.NatLiteralUnsignedCastAvailable (clightModel program runtime)
        LP64ClightContext.context := by
    intro literal memory
    exact ⟨_, emittedConstructorNaturalCast program runtime literal memory⟩
  obtain ⟨setterArguments⟩ :=
    clight1ErasedSetterArgumentsExecute objectReadAfterBox
      objectCapture.toTargetRead.toGeneratedLocalRead index fresh lowering rfl (.long Word64.one)
      (objectCapture.toTargetRead.objectPointerCast objectType) indexCasts (by rfl)
  have values_eq :
      setterArguments.values =
        [objectCapture.targetValue, constructorNaturalValue index, .long Word64.one] := by
    obtain ⟨values, _, callArguments⟩ := setterArguments
    cases callArguments with
    | converted convertedIndex _ _ indexCast _ =>
    have convertedIndex_eq : convertedIndex = constructorNaturalValue index := by
      rw [← emittedConstructorNaturalValue_of_lt (Nat.lt_trans indexBound (by decide))]
      exact Option.some.inj
        (indexCast.symm.trans (emittedConstructorNaturalCast program runtime index boxMemory))
    subst convertedIndex_eq
    rfl
  have externalCall :
      runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
          [objectCapture.targetValue, constructorNaturalValue index, .long Word64.one]
          boxMemory runtime.emptyTrace .undefined finalMemory := by
    rw [(EmbeddedValueRelation.heap_iff.mp objectCapture.valueRelated).2, ← blockEq]
    exact call
  let targetExecution :
      Clight1ErasedObjectSetExecution (boxMemory := boxMemory) (finalMemory := finalMemory)
        objectCapture.toTargetRead.toGeneratedLocalRead objectReadAfterBox index fresh lowering
        (Clight1FunctionEntry program runtime) := {
    boxTarget :=
      resolvedClight1BoxTarget (temps := targetTemps) certified header
        (globalLaws targetMemory) (functionClassification program runtime)
        (located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
          (environment.functionNames.runtimeIdentifierAbsent ObjectSetHeaderClight.boxName
            header.ids.box ObjectSetFunctionNames.boxGeneratedNameSeparation
            header.initialization.boxIdentifier_eq)))
    boxArguments
    boxResultValue := .long Word64.one
    boxBody := by simpa [boxArguments] using boxBody
    setterTarget :=
      resolvedClight1SetterTarget
        (temps := targetTemps.set fresh.identifier (.long Word64.one)) certified header
        (globalLaws boxMemory) (functionClassification program runtime)
        (located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
          (environment.functionNames.runtimeIdentifierAbsent ObjectSetHeaderClight.setterName
            header.setterIdentifier ObjectSetFunctionNames.setterGeneratedNameSeparation
            header.initialization.ctorSetIdentifier_eq)))
    setterArguments
    setterTrace := runtime.emptyTrace
    setterResultValue := .undefined
    setterExternalCall := by
      rw [values_eq]
      exact externalCall
  }
  have transition :
      CodeReadinessTransition directContext (.oset objectId index .erased next) next :=
    single_continuation_transition
  have parentStatement :
      Direct.emitBasicBlock directContext (.oset objectId index .erased next) =
        .ok
          (.expression
              (Direct.runtimeCallWithPrototype ObjectSetHeaderClight.setterName .void
                Clight1.ObjectSet.setterSurfaceParameters
                [.local objectCapture.sourceName objectCapture.sourceSurfaceType,
                  indexExpression, Direct.boxCall zeroExpression]) ::
            childStatements) :=
    parentEmission
  have statementLowering :
      (ToClight.lowerStatement LP64ClightContext.context
          (.expression
            (Direct.runtimeCallWithPrototype ObjectSetHeaderClight.setterName .void
              Clight1.ObjectSet.setterSurfaceParameters
              [.local objectCapture.sourceName objectCapture.sourceSurfaceType,
                indexExpression, Direct.boxCall zeroExpression]))).run loweringState =
        .ok
          (Clight.Statement.makeSeq
            [.call (some fresh.identifier) (Clight1.ObjectSet.boxFunctionExpression header)
                [emittedNatLiteralClightExpr LP64ClightContext.context 0],
              .call none (Clight1.ObjectSet.setterFunctionExpression header)
                lowering.setterArguments],
            fresh.finalState) := by
    have lowerStatement := lowering.lowerStatement
    rw [Except.ok.inj (lowering.indexEmission.symm.trans indexEmission),
      Except.ok.inj (lowering.zeroEmission.symm.trans zeroEmission)] at lowerStatement
    exact lowerStatement
  have boxAvoids : boxAllocation.embedding.Avoids reserved :=
    (rootExtension.trans boxExtension).avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  have childLocated :=
    located.afterStatement (laterLoweringState := fresh.finalState)
      (laterTemps := targetTemps.set fresh.identifier (.long Word64.one))
      finalRelation
      (fun lexicalEntry =>
        lexicalEntry.advance transition
          (fun ready => by cases ready; assumption) (fun spine => .objectSetNext spine)
          (ScopedReads.rebaseLoweringStatePreserving
            (initialLoweringState := loweringState) (finalLoweringState := fresh.finalState)
            (fun lookup => lookup)
            ((lexicalEntry.capturedReads.transport relation.callerLocals boxExtension
              boxPreservation).frameAgrees reads agree)) rfl)
      (fun ⟨sourceType, resultReady, codeReady⟩ =>
        ⟨sourceType, resultReady, by cases codeReady; assumption⟩)
      (fun ready => ready.mapCurrent transition.partialApplicationLocals)
      (fun locals =>
        ⟨by
          intro target spine
          exact locals.joinParameters (.objectSetNext _ _ _ _ spine),
        by
          intro target spine
          exact locals.lets (.objectSetNext _ _ _ _ spine)⟩)
      (by simp only [Direct.emitJoinPoints])
      parentStatement childEmission statementLowering (by rfl) rfl fun member => member
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated finalCounts
      (transport holds objectRead runtimeStep)
      (extraTransport (extraPreserve relation.runtime boxExtension boxPreservation extraHolds)
        boxRelation runtimeStep
        (by
          change EmbeddedValueRelation boxAllocation.embedding (.tagged 0) (.long Word64.one)
          exact ⟨.tagged 0 (Nat.two_pow_pos _), trivial⟩)
        call others assigned)
      (sourceTyped.ofReads reads)
      (rootExtension.trans boxExtension)
      ((rootFrame.trans
          (boxPreservation.preservesReservedBlocks fun block isReserved =>
            rootFrame.validBlock (reservedValid block isReserved))).trans
        (frame reserved (boxRelation.runtime.avoidsLive boxAvoids)))
      nextExecution
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.objectSet objectRead .erased setStep child.simulation.sourceExecution) parentStatement
      statementLowering targetExecution.steps (by intro equation; cases equation)⟩

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
