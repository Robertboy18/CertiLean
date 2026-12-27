/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.Setter
public import CertiLean.Simulation.Concrete.Data.Release

/-!
# The let step of a partial application with variable arguments

For `let x := pap f ys` the emitter writes `x = lean_alloc_closure((void*)f, arity, n);
lean_closure_set(x, 0, y₀); …; lean_closure_set(x, n - 1, yₙ₋₁);`. This module connects the
setter statements to the lowering state after the allocation statement, to the reads of the
arguments, and to the source state after `x := pap f ys`:

* `LetLocal.lowerPapSetterTarget` and `PapLetLowering.setterLowering`: the setter target
  `x` lowers in the state after the allocation statement to the variable of the destination, so
  the setter statements lower to the calls of `lean_closure_set` on that variable;
* `AllocationCapturedLocalRead.objectPointerVariable` and `AllocationRemainingFVarReads.papSetterArguments`:
  when no argument is erased, the reads of the arguments give their emitted and lowered
  expressions, the `lean_object *` locals they read and the values those locals hold, related
  position by position to the source argument values;
* `PapLetMemoryRun` and `PapLetMemoryRun.ofPapAllocationExecution`: the memory run of the emitted
  code (allocator stores, store of the result into the destination, setter stores), obtained from
  a `PapAllocationExecution` in `Concrete.clightModel`;
* `GeneratedFunctionStateRelation.ofAgreesAtOutside`: the generated-function state relation
  survives a memory change confined to the block of a source object that is not a constructor;
* `stateRelation_of_papLetMemoryRun`: after such a run, the generated-function state relation and
  the closure heap relation hold in `allocation.extend` for the source state of `pap` followed by the
  write of its result to `x`, and the result `.heap state.next` is related to the fresh pointer.

`AllocationRemainingFVarReads.papSetterArguments` requires that no argument is erased: an erased fixed
argument emits `lean_box(0)`, whose lowering is a setup call, and is not covered here.
-/

@[expose] public section

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/--
The setter target `x` of a partial-application let, the Surface-C local
`.local (binderName declaration.binderName) destination.destinationSurfaceType`, lowers without
setup or state change, in the lowering state `fresh.finalState` after the allocation statement, to
the variable of the destination's generated local with type `lean_object *`, when the destination
has that type.
-/
theorem LetLocal.lowerPapSetterTarget
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType clightContext)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    (ToClight.lowerExpr clightContext
        (.local (Direct.binderName declaration.binderName)
          destination.destinationSurfaceType)).run fresh.finalState =
      .ok
        ({ setup := []
           value :=
             .variable destination.generatedLocal.binding.identifier
               (RuntimeHeaderClight.objectPointerType clightContext) },
          fresh.finalState) := by
  rw [SemanticBridge.lower_local_expression clightContext fresh.finalState
    destination.generatedLocal.binding _ _ destination.generatedLocal.resolves]
  simp [ToClight.localExpr, destination.generatedLocal.kind, destinationType,
    ToClight.decayArray, Clight.Expr.typeOf, RuntimeHeaderClight.objectPointerType,
    InitializationHeaderClight.objectPointerType, ToClight.pointerType]

/--
The setter statements of a `PapLetLowering`, whose destination has type `lean_object *`, lower in
the lowering state `fresh.finalState` after the allocation statement to the calls
`lean_closure_set(x, i, a_i)` on the destination variable `x`, over the entries
`lowering.surfaceArguments.zipIdx.zip loweredArguments`, when `loweredArguments` is at least as
long as the emitted arguments and the argument of each entry lowers to its Clight expression
without setup or state change.
-/
theorem PapLetLowering.setterLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility : NatLiteralTargetCompatibility directContext clightContext)
    {header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState declaration}
    {functionName : Lean.Name}
    {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext clightContext functionName info}
    {arguments : Array (Arg .impure)}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    (lowering : PapLetLowering header destination source arguments fresh)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType clightContext)
    {loweredArguments : List Clight.Expr}
    (length : lowering.surfaceArguments.length ≤ loweredArguments.length)
    (argumentsLowering :
      ∀ entry ∈ lowering.surfaceArguments.zipIdx.zip loweredArguments,
        (ToClight.lowerExpr clightContext entry.1.1).run fresh.finalState =
          .ok ({ setup := [], value := entry.2 }, fresh.finalState)) :
    (ToClight.lowerStatements clightContext lowering.setterStatements).run fresh.finalState =
      .ok
        ((lowering.surfaceArguments.zipIdx.zip loweredArguments).map fun entry =>
            .sequence .skip
              (.call none
                (.variable header.setterIdentifier
                  (EmitC.PartialApplicationHeaderClight.setterFunctionType clightContext))
                [.variable destination.generatedLocal.binding.identifier
                    (RuntimeHeaderClight.objectPointerType clightContext),
                  emittedNatLiteralClightExpr clightContext entry.1.2, entry.2]),
          fresh.finalState) :=
  lowerClosureSetEntries_zipIdx compatibility header fresh.finalState
    (destination.lowerPapSetterTarget destinationType fresh) length argumentsLowering
    lowering.setterEmission

end CertiLean.EmitC.Simulation

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.ObjectRepresentationReadiness

/--
An entry `(entry, value)` of `(l.zipIdx.zip m).zip v` sits at the position `entry.1.2` of `l`, `m`
and `v`.
-/
theorem getElem?_of_mem_zipIdx_zip_zip {α β γ : Type} {l : List α} {m : List β} {v : List γ}
    {entry : (α × Nat) × β} {value : γ}
    (member : (entry, value) ∈ (l.zipIdx.zip m).zip v) :
    l[entry.1.2]? = some entry.1.1 ∧ m[entry.1.2]? = some entry.2 ∧
      v[entry.1.2]? = some value := by
  obtain ⟨position, lookup⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_zip_eq_some] at lookup
  obtain ⟨entryLookup, valueLookup⟩ := lookup
  rw [List.getElem?_zip_eq_some] at entryLookup
  obtain ⟨indexLookup, loweredLookup⟩ := entryLookup
  rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at indexLookup
  obtain ⟨element, elementLookup, entry_eq⟩ := indexLookup
  obtain ⟨⟨first, index⟩, second⟩ := entry
  simp only [Prod.mk.injEq] at entry_eq
  obtain ⟨rfl, rfl⟩ := entry_eq
  simp only [Nat.zero_add]
  exact ⟨elementLookup, loweredLookup, valueLookup⟩

/-- The target of an object value is a pointer or a 64-bit integer. -/
theorem EmbeddedValueRelation.pointer_or_long_of_isObject
    {embedding : BlockEmbedding sourceNext targetNext} {source : SourceValue}
    {target : Value} (relation : EmbeddedValueRelation embedding source target)
    (object : source.IsObject) :
    (∃ block offset, target = .pointer block offset) ∨ ∃ bits, target = .long bits := by
  rcases relation with ⟨representation, -⟩
  cases representation <;>
    simp_all [CertiLean.Runtime.Value.IsObject]

namespace GeneratedFunctionStateRelation

/--
The generated-function state relation survives a memory change with the same frontier that keeps
every block other than the block of the source object at `address`, when that object is not a
constructor.
-/
theorem ofAgreesAtOutside
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State}
    {memory later : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation source memory)
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    (lookup : source.heap address = some object)
    (nonConstructor :
      ∀ objectFields usizeFields scalarBytes,
        object.payload ≠ .constructor objectFields usizeFields scalarBytes)
    (frontier : later.nextBlock = memory.nextBlock)
    (agreement :
      ∀ block, block ≠ allocation.embedding address → memory.AgreesAt later block) :
    GeneratedFunctionStateRelation ids composites locals allocation source later where
  runtime :=
    { sourceNext_eq := relation.runtime.sourceNext_eq
      targetNext_eq := frontier.trans relation.runtime.targetNext_eq
      sourceWellFormed := relation.runtime.sourceWellFormed
      avoidsReserved := relation.runtime.avoidsReserved
      constructors := by
        intro candidate candidateObject objectFields usizeFields scalarBytes candidateLookup
          payload
        have different : candidate ≠ address := by
          intro equal
          subst equal
          rw [lookup] at candidateLookup
          cases candidateLookup
          exact nonConstructor objectFields usizeFields scalarBytes payload
        have blockDifferent : allocation.embedding candidate ≠ allocation.embedding address :=
          fun equal =>
            different
              (allocation.embedding.injective_below
                (relation.runtime.heapAddressBelow candidateLookup)
                (relation.runtime.heapAddressBelow lookup) equal)
        exact
          (relation.runtime.constructors candidate candidateObject objectFields usizeFields
              scalarBytes candidateLookup payload).ofAgreesAt
            frontier (agreement _ blockDifferent) }
  callerLocals :=
    relation.callerLocals.ofAgreesAt frontier fun localLookup =>
      agreement _ fun equal =>
        relation.runtime.heapBlock_not_reserved lookup ⟨_, _, equal ▸ localLookup⟩

end GeneratedFunctionStateRelation

/--
The memory run from `memory` to `finalMemory` of the emitted code
`x = lean_alloc_closure(code function, arity, n); lean_closure_set(x, 0, targets[0]); …;
lean_closure_set(x, n - 1, targets[n - 1]);` with `n = targets.length`, in a frame with local
environment `locals`:

* `codePointer`: the code of `function` is a pointer;
* `allocated`: the allocator stores `closureAllocationMemory` on that code, `arity` and `n`;
* `localLookup`, `assigned`: the store of a value into the block of the local `identifier` of the
  frame, of type `type`;
* `set`: the stores `closureSetMemory` of `targets` into the fresh block `memory.nextBlock`.
-/
structure PapLetMemoryRun
    (composites : CompositeEnvironment)
    (locals : ClightSemantics.LocalEnvironmentData Block)
    (code : Name → Value) (function : Name) (arity : Nat) (targets : List Value)
    (memory finalMemory : Memory.State) : Type where
  functionBlock : Block
  functionOffset : Offset
  codePointer : code function = .pointer functionBlock functionOffset
  allocatedMemory : Memory.State
  allocated :
    closureAllocationMemory memory (code function) arity targets.length = some allocatedMemory
  identifier : Clight.Ident
  localBlock : Block
  type : Clight.CType
  localLookup : locals identifier = some (localBlock, type)
  assignedValue : Value
  assignedMemory : Memory.State
  assigned :
    Memory.assign composites type allocatedMemory localBlock Offset.zero .full assignedValue
      assignedMemory
  set : closureSetMemory memory.nextBlock 0 targets assignedMemory = some finalMemory

/--
After the memory run `run` of a partial-application let from a memory related to `sourceState` in
`allocation`, with targets related position by position to object values `fixedArgs` fewer than
`arity`:

* the generated-function state relation holds in `allocation.extend` for the source state of
  `sourceState.allocateClosure function arity fixedArgs` followed by the write of its result to
  `fvarId`;
* the closure heap relation holds in `allocation.extend` for the heap of that allocation, when it
  holds in `allocation` for the heap of `sourceState` at `memory`;
* the result `.heap sourceState.next` of the allocation is related to the pointer
  `memory.nextBlock` in `allocation.extend`.
-/
theorem stateRelation_of_papLetMemoryRun
    {ids : ProjectionHeaderClight.Identifiers} {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation} {code : Name → Value} {sourceState : CertiLean.Runtime.State}
    {function : Name} {arity : Nat} {fixedArgs : List SourceValue} {targets : List Value}
    {memory finalMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation sourceState memory)
    (run : PapLetMemoryRun composites locals code function arity targets memory finalMemory)
    (numFixedFit : fixedArgs.length < arity)
    (lengths : targets.length = fixedArgs.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
        targets[index]? = some targetValue →
          allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs)
    (fvarId : FVarId) :
    GeneratedFunctionStateRelation ids composites locals allocation.extend
        ((sourceState.allocateClosure function arity fixedArgs).1.write fvarId
          (sourceState.allocateClosure function arity fixedArgs).2) finalMemory ∧
      (EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory →
        EmbeddedClosureHeapRelation allocation.extend.embedding code
          (sourceState.allocateClosure function arity fixedArgs).1.heap finalMemory) ∧
      allocation.extend.ValueRelation (sourceState.allocateClosure function arity fixedArgs).2
        (.pointer memory.nextBlock Offset.zero) := by
  have allocated := run.allocated
  rw [lengths] at allocated
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    simp [Memory.State.validBlock]
  have allocationPreservation := closureAllocationMemory_preservesExistingBlocks allocated
  have transition : ObjectAllocationMemory memory run.allocatedMemory :=
    { preservesExistingBlocks := allocationPreservation
      freshBlockValid := closureAllocationMemory_validBlock allocated
      nextBlock := closureAllocationMemory_nextBlock allocated }
  obtain ⟨allocatedRelation, resultRelation⟩ :=
    relation.allocateNonConstructorObject
      (CertiLean.Runtime.HeapObject.initialClosure function arity fixedArgs)
      (CertiLean.Runtime.HeapObject.initialClosure_valid function arity fixedArgs numFixedFit
        objects)
      (by
        intro objectFields usizeFields scalarBytes payload
        cases payload)
      transition
  have assignedRelation :=
    allocatedRelation.writeAssignLocal run.localLookup fvarId
      (sourceState.allocateClosure function arity fixedArgs).2 run.assigned
  have freshBlock : allocation.extend.embedding sourceState.next = memory.nextBlock := by
    rw [relation.runtime.sourceNext_eq, BlockAllocation.extend_new, relation.runtime.targetNext_eq]
  have localValid : memory.validBlock run.localBlock :=
    relation.callerLocals.blockValid run.localLookup
  have localFresh : run.localBlock ≠ memory.nextBlock :=
    memory.validBlock_ne_nextBlock run.localBlock localValid
  have setFrontier : finalMemory.nextBlock = run.assignedMemory.nextBlock :=
    closureSetMemory_nextBlock run.set
  have stateRelation :
      GeneratedFunctionStateRelation ids composites locals allocation.extend
        ((sourceState.allocateClosure function arity fixedArgs).1.write fvarId
          (sourceState.allocateClosure function arity fixedArgs).2) finalMemory :=
    assignedRelation.ofAgreesAtOutside (address := sourceState.next)
      (CertiLean.Runtime.State.allocateClosure_lookup sourceState function arity fixedArgs)
      (by
        intro objectFields usizeFields scalarBytes payload
        cases payload)
      setFrontier
      (fun block different =>
        Closure.closureSetMemory_agreesAt_of_ne (by rwa [freshBlock] at different) run.set)
  obtain ⟨initializedMemory, initialized⟩ :=
    exists_closureSetMemory memory.nextBlock 0 targets run.allocatedMemory (by
      intro position fits
      rw [Nat.zero_add]
      exact closureAllocationMemory_argumentWritable allocated (by omega))
  have freshRelation :=
    closureBlockRelation_of_initialization run.codePointer allocated initialized lengths related
      objects
  have agreeOutside :
      ∀ block, block ≠ run.localBlock → initializedMemory.AgreesAt finalMemory block := by
    intro block different
    have assignedAgreement : run.allocatedMemory.AgreesAt run.assignedMemory block :=
      Memory.assignLocation_agreesAt_of_ne different run.assigned
    by_cases freshEq : block = memory.nextBlock
    · subst freshEq
      exact closureSetMemory_agreesAt assignedAgreement initialized run.set
    · exact
        ((Closure.closureSetMemory_agreesAt_of_ne freshEq initialized).symm.trans
          assignedAgreement).trans
          (Closure.closureSetMemory_agreesAt_of_ne freshEq run.set)
  have finalFrontier : finalMemory.nextBlock = initializedMemory.nextBlock := by
    rw [setFrontier, Memory.nextBlock_assignLocation run.assigned,
      closureSetMemory_nextBlock initialized]
  refine ⟨stateRelation, fun closures => ?_, resultRelation⟩
  have initializedClosures :=
    closures.allocate (fun address object lookup => relation.runtime.heapAddressBelow lookup)
      relation.runtime.sourceNext_eq.symm relation.runtime.targetNext_eq.symm
      (closureSetMemory_preservesExistingBlocks initialized allocationPreservation fresh)
      freshRelation
  exact initializedClosures.ofAgreesAt finalFrontier fun address object lookup =>
    agreeOutside _ fun equal =>
      allocatedRelation.runtime.heapBlock_not_reserved lookup
        ⟨run.identifier, run.type, equal ▸ run.localLookup⟩


/--
The memory run `run` of a partial-application let from `memory` keeps every block `block` valid in
`memory` other than the block of the destination local: the allocator keeps every existing block,
the store of the result writes only the destination block, and the setter stores write only the
fresh block `memory.nextBlock`.
-/
theorem PapLetMemoryRun.agreesAt
    {composites : CompositeEnvironment} {locals : ClightSemantics.LocalEnvironmentData Block}
    {code : Name → Value} {function : Name} {arity : Nat} {targets : List Value}
    {memory finalMemory : Memory.State}
    (run : PapLetMemoryRun composites locals code function arity targets memory finalMemory)
    {block : Block} (valid : memory.validBlock block) (notLocal : block ≠ run.localBlock) :
    memory.AgreesAt finalMemory block :=
  (((closureAllocationMemory_preservesExistingBlocks run.allocated).agrees block valid).trans
      (Memory.assignLocation_agreesAt_of_ne notLocal run.assigned)).trans
    (Closure.closureSetMemory_agreesAt_of_ne (memory.validBlock_ne_nextBlock block valid) run.set)

/--
After the memory run `run` of a partial-application let from `memory` whose destination block is
valid in `memory`, the fresh closure block `memory.nextBlock` holds the count `1` in its `m_rc`
field, which is a writable 32-bit location: the allocator stores the count, and neither the store
of the result into the destination block nor the setter stores from `m_objs[0]` on touch it.
-/
theorem PapLetMemoryRun.freshCount
    {composites : CompositeEnvironment} {locals : ClightSemantics.LocalEnvironmentData Block}
    {code : Name → Value} {function : Name} {arity : Nat} {targets : List Value}
    {memory finalMemory : Memory.State}
    (run : PapLetMemoryRun composites locals code function arity targets memory finalMemory)
    (localValid : memory.validBlock run.localBlock) :
    finalMemory.load .int32 memory.nextBlock 0 = some (.int Word32.one) ∧
      finalMemory.validAccess .int32 memory.nextBlock 0 .writable = true := by
  have assignedAgreement : run.allocatedMemory.AgreesAt run.assignedMemory memory.nextBlock :=
    Memory.assignLocation_agreesAt_of_ne
      (fun equal => memory.validBlock_ne_nextBlock run.localBlock localValid equal.symm)
      run.assigned
  refine ⟨?_, ?_⟩
  · rw [closureSetMemory_load_below run.set .int32 0
      (by simp [closureArgumentOffset, Memory.chunkSize]), ← assignedAgreement.load .int32 0]
    exact closureAllocationMemory_referenceCountRead run.allocated
  · rw [closureSetMemory_validAccess run.set, ← assignedAgreement.validAccess .int32 0 .writable,
      closureAllocationMemory_validAccess run.allocated]
    have writable :=
      memory.allocate_validAccess (-8) (closureAllocationBytes targets.length) .int32 0 .writable
        (by omega)
        (by simp [closureAllocationBytes, closureArgumentOffset, Memory.chunkSize] <;> omega)
        (by simp [Memory.aligned, Memory.chunkAlignment])
    simpa [Memory.State.allocate] using writable

/--
The memory run of a partial-application let in the concrete Clight model of `program`: the run
`execution` of the allocation statement from `memory` with `count = targets.length` fixed
arguments, whose allocator call is `closureAllocationMemory` from `memory` on the code
`code function` and returns the pointer to the fresh block `memory.nextBlock` (as
`exists_papAllocationExecution` provides), into a destination of type `lean_object *`, followed
by the stores `closureSetMemory memory.nextBlock 0 targets` into the final memory of `execution`.
-/
def PapLetMemoryRun.ofPapAllocationExecution
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {function : Name} {arity count : Nat} {targets : List Value}
    {memory allocatedMemory executionMemory finalMemory : Memory.State}
    {functionBlock : Block} {functionOffset : Offset}
    (execution :
      PapAllocationExecution header destination source arity count locals temps memory
        executionMemory)
    (countLength : count = targets.length)
    (codePointer : code function = .pointer functionBlock functionOffset)
    (allocated :
      closureAllocationMemory memory (code function) arity count = some allocatedMemory)
    (callMemory : execution.callMemory = allocatedMemory)
    (result : execution.resultValue = .pointer memory.nextBlock Offset.zero)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
    (set : closureSetMemory memory.nextBlock 0 targets executionMemory = some finalMemory) :
    PapLetMemoryRun program.composites locals code function arity targets memory finalMemory where
  functionBlock := functionBlock
  functionOffset := functionOffset
  codePointer := codePointer
  allocatedMemory := allocatedMemory
  allocated := by rw [← countLength]; exact allocated
  identifier := destination.generatedLocal.binding.identifier
  localBlock := execution.block
  type := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
  localLookup := by
    have lookup := execution.localLookup
    rw [destinationType] at lookup
    exact lookup
  assignedValue := .pointer memory.nextBlock Offset.zero
  assignedMemory := executionMemory
  assigned := by
    have cast := execution.castResult
    rw [result, destinationType, callMemory,
      Closure.cast_objectPointer_self (Or.inl ⟨memory.nextBlock, Offset.zero, rfl⟩)] at cast
    have converted : execution.convertedValue = .pointer memory.nextBlock Offset.zero :=
      (Option.some.inj cast).symm
    have assigned := execution.assignResult
    rw [destinationType, callMemory, converted] at assigned
    exact assigned
  set := set

namespace AllocationCapturedLocalRead

/--
A read of an argument whose Surface-C type is `lean_object *` reads the Clight variable of its
binding, which has type `lean_object *`, and the block of that variable holds the target value.
-/
theorem objectPointerVariable
    {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {memory : Memory.State} {argumentId : FVarId}
    {sourceValue : CertiLean.Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
        targetTemps allocation memory argumentId sourceValue)
    (objectSurface : read.sourceSurfaceType = .leanObjectPointer) :
    read.sourceBinding.type = RuntimeHeaderClight.objectPointerType LP64ClightContext.context ∧
      ToClight.decayArray (ToClight.localExpr read.sourceBinding) =
        .variable read.sourceBinding.identifier
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
      Memory.dereferenceLocation
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory
          read.readBlock Offset.zero .full =
        some read.targetValue := by
  have translation := read.sourceTypeTranslation
  rw [objectSurface, RuntimeHeaderClight.ofType_leanObjectPointer] at translation
  have typeEq := (Except.ok.inj translation).symm
  have expression :
      ToClight.decayArray (ToClight.localExpr read.sourceBinding) =
        .variable read.sourceBinding.identifier
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) := by
    simp [ToClight.localExpr, read.sourceKind, typeEq, ToClight.decayArray, Clight.Expr.typeOf,
      RuntimeHeaderClight.objectPointerType, InitializationHeaderClight.objectPointerType,
      ToClight.pointerType]
  refine ⟨typeEq, expression, ?_⟩
  have evaluation := read.evaluation
  rw [expression] at evaluation
  have lookup := read.sourceLocalLookup
  rw [typeEq] at lookup
  have before := ClightSemantics.EvalExpr.local_variable_dereference lookup evaluation
  simpa only [clightModel, Memory.dereference] using before

end AllocationCapturedLocalRead

namespace AllocationRemainingFVarReads

/--
The reads of the arguments of a partial application whose arguments are object variables (none is
erased): the arguments emit to Surface-C expressions, and at the position of each, for any lowering
state `laterState` with the locals of `loweringState`:

* the emitted expression lowers in `laterState`, without setup or state change, to a Clight
  expression;
* that Clight expression is the variable `.variable binding.identifier (lean_object *)` of the
  binding of the emitted local of the argument variable, whose block holds a target value;
* that target value is related in `allocation` to the source value at the same position.
-/
theorem papSetterArguments
    {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
    {loweringState laterState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {memory : Memory.State}
    (localsEqual : laterState.locals = loweringState.locals) :
    ∀ {arguments : List (Arg .impure)}, ObjectArgumentsReady directContext arguments →
      Arg.erased ∉ arguments → ∀ {values : List CertiLean.Runtime.Value},
      AllocationRemainingFVarReads program runtime directContext loweringState targetLocals
          targetTemps allocation memory arguments values →
      ∃ (surfaceArguments : List Surface.Expr) (loweredArguments : List Clight.Expr)
        (targetValues : List Value),
        arguments.mapM (Direct.emitArg directContext) = .ok surfaceArguments ∧
        loweredArguments.length = surfaceArguments.length ∧
        targetValues.length = surfaceArguments.length ∧
        (∀ (index : Nat) surfaceArgument (lowered : Clight.Expr),
          surfaceArguments[index]? = some surfaceArgument →
            loweredArguments[index]? = some lowered →
              (ToClight.lowerExpr LP64ClightContext.context surfaceArgument).run laterState =
                .ok ({ setup := [], value := lowered }, laterState)) ∧
        (∀ (index : Nat) (lowered : Clight.Expr) targetValue,
          loweredArguments[index]? = some lowered →
          targetValues[index]? = some targetValue →
            ∃ argumentId name binding block,
              arguments[index]? = some (.fvar argumentId) ∧
              directContext.local argumentId = .ok (.local name .leanObjectPointer) ∧
              ToClight.findLocal? name loweringState.locals = some binding ∧
              lowered =
                .variable binding.identifier
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
              targetLocals binding.identifier =
                some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
              Memory.dereferenceLocation
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                  Offset.zero .full =
                some targetValue) ∧
        ∀ (index : Nat) sourceValue targetValue, values[index]? = some sourceValue →
          targetValues[index]? = some targetValue →
            allocation.ValueRelation sourceValue targetValue := by
  intro arguments ready
  induction ready with
  | nil =>
      intro _ values reads
      cases values with
      | nil => exact ⟨[], [], [], rfl, rfl, rfl, by simp, by simp, by simp⟩
      | cons _ _ => exact (reads : Empty).elim
  | erased _ _ =>
      intro noErased
      exact absurd (List.mem_cons_self ..) noErased
  | @fvar argumentId type arguments typeLookup objectType tail ih =>
      intro noErased values reads
      cases values with
      | nil => exact (reads : Empty).elim
      | cons value values =>
          let read :
              AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
                targetTemps allocation memory argumentId value := reads.1
          obtain ⟨surfaceTail, loweredTail, targetTail, emissionTail, loweredLength,
              targetLength, loweringTail, readsTail, relatedTail⟩ :=
            ih (fun member => noErased (List.mem_cons_of_mem _ member)) reads.2
          have objectSurface : read.sourceSurfaceType = .leanObjectPointer :=
            Direct.Context.local_type_of_isObjectType read.argumentEmission typeLookup
              objectType
          obtain ⟨typeEq, expression, dereference⟩ := read.objectPointerVariable objectSurface
          let readValue : Value := read.targetValue
          refine ⟨.local read.sourceName read.sourceSurfaceType :: surfaceTail,
            .variable read.sourceBinding.identifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) :: loweredTail,
            readValue :: targetTail, ?_, by simp [loweredLength],
            by simp [targetLength], ?_, ?_, ?_⟩
          · exact Readiness.mapM_cons_of_ok read.argumentEmission emissionTail
          · intro index surfaceArgument lowered surfaceLookup loweredLookup
            cases index with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at surfaceLookup
                simp only [List.getElem?_cons_zero, Option.some.injEq] at loweredLookup
                subst surfaceLookup loweredLookup
                rw [SemanticBridge.lower_local_expression LP64ClightContext.context laterState
                  read.sourceBinding _ _ (by rw [localsEqual]; exact read.sourceBindingLookup),
                  expression]
            | succ index =>
                simp only [List.getElem?_cons_succ] at surfaceLookup loweredLookup
                exact loweringTail index surfaceArgument lowered surfaceLookup loweredLookup
          · intro index lowered targetValue loweredLookup targetLookup
            cases index with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at loweredLookup
                simp only [List.getElem?_cons_zero, Option.some.injEq] at targetLookup
                subst loweredLookup targetLookup
                refine ⟨argumentId, read.sourceName, read.sourceBinding, read.readBlock, rfl,
                  by rw [← objectSurface]; exact read.argumentEmission,
                  read.sourceBindingLookup, rfl,
                  by rw [← typeEq]; exact read.sourceLocalLookup, dereference⟩
            | succ index =>
                simp only [List.getElem?_cons_succ] at loweredLookup targetLookup
                simpa only [List.getElem?_cons_succ] using
                  readsTail index lowered targetValue loweredLookup targetLookup
          · intro index sourceValue targetValue sourceLookup targetLookup
            cases index with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at sourceLookup
                simp only [List.getElem?_cons_zero, Option.some.injEq] at targetLookup
                subst sourceLookup targetLookup
                exact read.valueRelated
            | succ index =>
                simp only [List.getElem?_cons_succ] at sourceLookup targetLookup
                exact relatedTail index sourceValue targetValue sourceLookup targetLookup

end AllocationRemainingFVarReads


namespace ScopedCapturedReadBoundary

/--
Transport every captured read of a scope to a later allocation world and to a later memory that
agrees with the earlier one on every local block of `targetLocals`, with any temporaries.
-/
noncomputable def transportOfAgreesAt
    {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
    {scope : Scope} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {earlier laterAllocation : BlockAllocation} {earlierMemory laterMemory : Memory.State}
    {sourceState : CertiLean.Runtime.State}
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope loweringState
        targetLocals initialTemps earlier earlierMemory sourceState)
    (extension : earlier.Extends laterAllocation)
    (agrees :
      ∀ {identifier block type}, targetLocals identifier = some (block, type) →
        earlierMemory.AgreesAt laterMemory block) :
    ScopedCapturedReadBoundary program runtime directContext scope loweringState
      targetLocals finalTemps laterAllocation laterMemory sourceState where
  capture inScope sourceRead :=
    (reads.capture inScope sourceRead).transportOfAgreesAt extension agrees

/--
The captured reads of a scope survive the memory run `run` of a partial-application let from
`memory` to `finalMemory` whose destination block `run.localBlock` is the block of no read: they
hold in `allocation.extend` at `finalMemory`, with any temporaries.
-/
noncomputable def afterPapLetMemoryRun
    {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
    {scope : Scope} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {memory finalMemory : Memory.State}
    {sourceState : CertiLean.Runtime.State}
    {code : Name → Value} {function : Name} {arity : Nat} {targets : List Value}
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope loweringState
        targetLocals initialTemps allocation memory sourceState)
    (locals : Memory.LocalAllocationInvariant program.composites targetLocals memory)
    (run :
      PapLetMemoryRun program.composites targetLocals code function arity targets memory
        finalMemory)
    (different :
      ∀ {fvarId sourceValue} (inScope : scope.variables fvarId)
        (sourceRead : sourceState.read fvarId = some sourceValue),
        run.localBlock ≠ (reads.capture inScope sourceRead).readBlock) :
    ScopedCapturedReadBoundary program runtime directContext scope loweringState
      targetLocals finalTemps allocation.extend finalMemory sourceState :=
  let allocatedReads :=
    reads.transport (finalTemps := finalTemps) locals allocation.extend_extends
      (closureAllocationMemory_preservesExistingBlocks run.allocated)
  let assignedReads :=
    allocatedReads.ofDistinctBlockAssignment (finalTemps := finalTemps)
      (fun inScope sourceRead => different inScope sourceRead) run.assigned
  assignedReads.transportOfAgreesAt (BlockAllocation.Extends.refl _) fun lookup =>
    Closure.closureSetMemory_agreesAt_of_ne
      (memory.validBlock_ne_nextBlock _ (locals.blockValid lookup)) run.set

end ScopedCapturedReadBoundary

end CertiLean.CompCert.V318.Concrete.Runtime
