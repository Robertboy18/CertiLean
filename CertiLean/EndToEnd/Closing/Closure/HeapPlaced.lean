/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.OwnedCallsAt
public import CertiLean.EndToEnd.Closing.Counted.Initial
public import CertiLean.Simulation.Concrete.Closure.Counts
public import CertiLean.Simulation.Concrete.Closure.Initialization
public import CertiLean.Simulation.Concrete.Closure.Return
public import CertiLean.Simulation.Concrete.Ctor.StoreFields
public import CertiLean.Simulation.Concrete.Heap.ScalarFieldStore

/-!
# The caller conditions of the closure claims at memories with placed closures

`ClosureHeapInitial` (`EndToEnd/Closing/Closure/OwnedInitial.lean`) shows that the caller conditions
of the `…RefinesAt` claims of the closure route (the counts `WithCounts 0` and
`EmbeddedClosureHeapRelation`) hold at the initial memory, for a source heap with no object. This
module shows that they keep holding along the emitted code that builds closure arguments and along
the certified calls, for every program:

* `ClosureCallerReady projectionIds code allocation state memory reserved`: the caller conditions
  at a world, a source state and a memory (`AllocationStateRelation` at the reserved blocks
  `reserved`, none by default, the counts at headroom 0 and the closure heap relation);
  `ClosureCallerReady.mono`: they hold at every smaller reserved set;
* `ClosureCallerReady.of_staticWorld`: they hold at the initial world of every program with string
  and constructor statics (`GroundValueInitialWorld` at any table), with the pointer blocks of the
  statics reserved; `ClosureCallerReady.of_world`: at the initial world with no statics, with no
  reserved block;
* `ClosureCallerReady.place`: the emitted `lean_alloc_closure(f, arity, n)` and the `n` calls
  `lean_closure_set` of a partial application keep them, for every closure (every function block,
  arity and list of fixed object arguments related to their targets), and the returned pointer
  represents the new closure object, at every reserved set of valid blocks;
* `ClosureCallerReady.allocateConstructor`: a constructor allocation keeps them, once the later
  source state is related to the later memory (as the constructor step of the generated code
  gives);
* `ClosureCallerReady.construct`: the emitted `lean_alloc_ctor` and the `lean_ctor_set` stores of
  a constructor keep them, for every constructor within the runtime limits and every list of
  object fields related to their targets, and the returned pointer represents the new object, at
  every reserved set of valid blocks;
* `ClosureCallerReady.setScalar`: a store into the scalar area of a constructor object
  (`ScalarFieldStore`, the step of the setters of the scalar and `size_t` fields) keeps them, at
  every reserved set;
* `ClosureEntryReached` and `ClosureEntryReached.ready`: every memory reached from the initial
  memory by emitted closure placements and constructor objects, with any values set in their scalar
  fields, meets them;
* `ClosureCallerReady.call`: every `ClightCallRunAt` at these conditions (the conclusion of each
  closure claim) runs from every memory that meets them and returns to a memory that meets them;
* `ClosureReachedRun` and `ClosureReachedRun.of_callRun`: such a run steps from every memory
  reached from the initial memory by closure placements and constructor objects, with no premise
  on that memory, and
  `ModuleEntryClosureOwnedRefinesAt.reached` gives it for every closure-owned claim, at the
  actual arguments, source state and entry call of the claim;
* `ClosureHeapPlaced program runtime projectionIds code function arity` and
  `ClosureHeapPlaced.of_world`: the memory after one emitted closure allocation with no fixed
  argument from the initial memory, the case of a single closure-valued argument.

So every memory reached from the initial memory by closure placements, emitted constructor objects,
related constructor allocations and calls of certified closure functions meets the caller
conditions, and a certified closure call runs from it. Memories reached through other emitted code
(calls of functions with no closure claim, other heap updates) are not covered here, so the closure
claims keep `CountsReady` and `EmbeddedClosureHeapRelation` as premises at the memory of a caller.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/--
`ClosureCallerReady projectionIds code allocation state memory reserved`: the source state `state`
is in `AllocationStateRelation` at `projectionIds` with the world `allocation` and `memory`, at the
reserved blocks `reserved` (by default none), and meets the invariant of the closure claims: the
counts at headroom 0 and every closure object of its heap related to its block at the code map
`code` (`WithCounts 0 …` of `EmbeddedClosureHeapRelation`).
-/
def ClosureCallerReady (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State)
    (reserved : Block → Prop := fun _ => False) : Prop :=
  AllocationStateRelation projectionIds reserved allocation state memory ∧
    WithCounts 0 (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      allocation state memory

/-- The caller conditions do not read the table of digits of the world. -/
theorem ClosureCallerReady.withDigits {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {reserved : Block → Prop}
    (ready : ClosureCallerReady projectionIds code allocation state memory reserved)
    (digits : DigitTable) :
    ClosureCallerReady projectionIds code (allocation.withDigits digits) state memory reserved :=
  ⟨ready.1.withDigits digits, ready.2⟩

/-- The caller conditions at the reserved blocks `reserved` hold at every smaller set `smaller`:
the reserved set enters them only through `AllocationStateRelation.avoidsReserved`. -/
theorem ClosureCallerReady.mono {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {reserved smaller : Block → Prop}
    (ready : ClosureCallerReady projectionIds code allocation state memory reserved)
    (within : ∀ block, smaller block → reserved block) :
    ClosureCallerReady projectionIds code allocation state memory smaller :=
  ⟨{ ready.1 with
      avoidsReserved := fun address below isSmaller =>
        ready.1.avoidsReserved address below (within _ isSmaller) },
    ready.2⟩

/-- **The caller conditions at the initial world with statics.** The initial world of a program
with string and constructor statics (`GroundValueInitialWorld` at any declarations, table and
strings) relates its source state to its memory at the pointer blocks of the statics
(`GroundValueInitialWorld.allocationStateRelation_ids`), has the counts
(`GroundValueInitialWorld.countsReady`), and no object of its heap is a closure: each is a ground
string or a constructor object (`GroundValueInitialWorld.payload_ne`). This holds at every
projection identifiers and code map. -/
theorem ClosureCallerReady.of_staticWorld {program : CheckedProgram}
    {declarations : List (Lean.Compiler.LCNF.Decl .impure)}
    {pointers : List (Name × Clight.Ident)} {strings : List (Name × String)}
    {memory : Memory.State} {address : Name → SourceAddress} {allocation : BlockAllocation}
    {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value) :
    ClosureCallerReady projectionIds code allocation
      (GroundStatics.initialSourceOf allocation.sourceNext objects) memory
      ((GroundStatics.mk pointers address).PointerBlock program.input) := by
  refine ⟨world.allocationStateRelation_ids projectionIds, world.countsReady 0, ?_⟩
  intro source object function arity fixedArgs lookup payload
  by_cases below : source < allocation.sourceNext
  · simp only [GroundStatics.initialSourceOf, below, ite_true, Option.some.injEq] at lookup
    subst lookup
    exact absurd payload (world.payload_ne (fun _ same => by cases same)
      (fun _ _ same => by cases same) source below)
  · simp [GroundStatics.initialSourceOf, below] at lookup

/-- **The caller conditions at the initial world.** The initial world of a program with no
statics (`GroundValueInitialWorld … [] [] []`) meets them with no reserved block, at every
projection identifiers and code map (`ClosureCallerReady.of_staticWorld`,
`ClosureCallerReady.mono`). -/
theorem ClosureCallerReady.of_world {program : CheckedProgram} {memory : Memory.State}
    {address : Name → SourceAddress} {allocation : BlockAllocation}
    {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value) :
    ClosureCallerReady projectionIds code allocation
      (GroundStatics.initialSourceOf allocation.sourceNext objects) memory :=
  (ClosureCallerReady.of_staticWorld world projectionIds code).mono fun _ => False.elim

/-- **A fresh closure block keeps the caller conditions.** From a world, source state and memory
that meet `ClosureCallerReady`, a final memory that preserves every block of `memory`, has the
frontier `positiveSucc memory.nextBlock` and holds at the fresh block `memory.nextBlock` the block
of `HeapObject.initialClosure function arity fixedArgs` (`ClosureBlockRelation`), for every list
of fixed object arguments below the arity, meets `ClosureCallerReady` with the source state of
`state.allocateClosure function arity fixedArgs` in the extended world, and the pointer to the
block represents the new closure. The state relation and the closure heap relation come from
`ClosureRuntimeLayer.stateRelation_of_closureBlock`; the new object's count word from its closure
block (`ClosureBlockRelation.rcRead`), every other object's from `CountsReady.preserveTarget`. The
reserved blocks `reserved` (none by default) are kept when they are valid blocks of `memory`
(`reservedValid`): the fresh block is beyond them
(`AllocationStateRelation.avoidsReserved_of_extends`). -/
theorem ClosureCallerReady.closureBlock {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {reserved : Block → Prop} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory finalMemory : Memory.State} {function : Name}
    {arity : Nat} {fixedArgs : List SourceValue}
    (ready : ClosureCallerReady projectionIds code allocation state memory reserved)
    (numFixedFit : fixedArgs.length < arity)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs)
    (fresh :
      ClosureBlockRelation allocation.embedding code
        (CertiLean.Runtime.HeapObject.initialClosure function arity fixedArgs).header
        function arity fixedArgs finalMemory memory.nextBlock)
    (preservation : memory.PreservesExistingBlocks finalMemory)
    (frontier : finalMemory.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock)
    (reservedValid : ∀ block, reserved block → memory.validBlock block := by
      exact fun _ => False.elim) :
    ClosureCallerReady projectionIds code allocation.extend
        (state.allocateClosure function arity fixedArgs).1 finalMemory reserved ∧
      allocation.extend.ValueRelation (state.allocateClosure function arity fixedArgs).2
        (.pointer memory.nextBlock Offset.zero) := by
  obtain ⟨relation, counts, closures⟩ := ready
  have generated : GeneratedFunctionStateRelation projectionIds CompositeEnvironment.empty
      HeapImage.noLocals allocation state memory :=
    { runtime :=
        { relation with
          avoidsReserved := fun _ _ ⟨_, _, lookup⟩ => by simp [HeapImage.noLocals] at lookup }
      callerLocals := by constructor <;> intros <;> simp_all [HeapImage.noLocals] }
  obtain ⟨after, closuresAfter, value⟩ :=
    ClosureRuntimeLayer.stateRelation_of_closureBlock generated closures numFixedFit objects fresh
      preservation frontier
  refine ⟨⟨{ after.runtime with
      avoidsReserved :=
        relation.avoidsReserved_of_extends reservedValid allocation.extend_extends },
    ?_, closuresAfter⟩, value⟩
  intro address object lookup
  by_cases isNew : address = state.next
  · subst isNew
    rw [CertiLean.Runtime.State.allocateClosure_lookup] at lookup
    cases lookup
    have block := closuresAfter _ _ function arity fixedArgs
      (CertiLean.Runtime.State.allocateClosure_lookup _ _ _ _) rfl
    obtain ⟨rc, read, encodes⟩ := block.rcRead
    exact ⟨⟨rc, read, encodes⟩, encodes.incrementFits_zero, block.countWritable⟩
  · have old : state.heap address = some object := by
      rwa [CertiLean.Runtime.State.allocateClosure,
        CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ isNew] at lookup
    exact counts.preserveTarget relation allocation.extend_extends preservation address object old

/-- **A placed closure keeps the caller conditions.** In every runtime that includes the closure
layer (`includes`), from a world, source state and memory that meet `ClosureCallerReady`, the
emitted `lean_alloc_closure(code function, arity, fixedArgs.length)` followed by the
`lean_closure_set` calls of the targets of the fixed arguments (`SetterCalls`) runs as external
calls, for every function that `code` points to a block (`codePointer`), every arity below
`2 ^ 16` above the number of fixed arguments, and every list of fixed object arguments related to
their targets (`related`, `objects`). The final memory meets `ClosureCallerReady` with the source
state of `state.allocateClosure function arity fixedArgs` in the extended world, preserves every
block of `memory`, and the returned pointer represents the new closure
(`ClosureRuntimeLayer.Includes.initialization`, `ClosureCallerReady.closureBlock`), at the reserved
blocks `reserved` of `ready` (none by default) when they are valid blocks of `memory`. -/
theorem ClosureCallerReady.place {runtime : Concrete.Runtime.Interface}
    (includes : ClosureRuntimeLayer.Includes runtime)
    {projectionIds : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {function : Name} {arity : Nat} {fixedArgs : List SourceValue}
    {targets : List Value} {functionBlock : Block} {functionOffset : Offset}
    (ready : ClosureCallerReady projectionIds code allocation state memory reserved)
    (arityFit : arity < 2 ^ 16) (numFixedFit : fixedArgs.length < arity)
    (codePointer : code function = .pointer functionBlock functionOffset)
    (lengths : targets.length = fixedArgs.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
        targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs)
    (reservedValid : ∀ block, reserved block → memory.validBlock block := by
      exact fun _ => False.elim) :
    ∃ allocatedMemory finalMemory,
      runtime.externalCall (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
          [code function, constructorNaturalValue arity,
            constructorNaturalValue fixedArgs.length]
          memory runtime.emptyTrace (.pointer memory.nextBlock Offset.zero) allocatedMemory ∧
        ClosureRuntimeLayer.SetterCalls runtime memory.nextBlock 0 targets allocatedMemory
          finalMemory ∧
        ClosureCallerReady projectionIds code allocation.extend
          (state.allocateClosure function arity fixedArgs).1 finalMemory reserved ∧
        memory.PreservesExistingBlocks finalMemory ∧
        allocation.extend.ValueRelation (state.allocateClosure function arity fixedArgs).2
          (.pointer memory.nextBlock Offset.zero) := by
  obtain ⟨allocated, final, call, setters, fresh, preservation, frontier⟩ :=
    includes.initialization arityFit numFixedFit codePointer lengths related objects
  obtain ⟨placed, value⟩ :=
    ready.closureBlock numFixedFit objects fresh preservation frontier reservedValid
  exact ⟨allocated, final, call, setters, placed, preservation, value⟩

/-- **A constructor allocation keeps the caller conditions.** From a world, source state and
memory that meet `ClosureCallerReady`, a step that allocates the constructor object
`HeapObject.initialConstructor info fields` and writes a source local, into a world that extends
the earlier one (`extension`) and a memory that keeps the frontier and the block of every
allocated source address (`frames`), meets `ClosureCallerReady` again as soon as the later source
state is in `AllocationStateRelation` with the later world and memory at some reserved set
(`laterRelation`, which the constructor step of the generated code gives). The new object's
count word and writable `m_rc` field come from `laterRelation`
(`CountsReady.allocate_of_relation`, count `1`, which needs no headroom); the closure blocks of
the earlier objects are kept and the new object is no closure
(`EmbeddedClosureHeapRelation.allocateConstructor_of_frames`). This holds for every constructor,
field list and local. -/
theorem ClosureCallerReady.allocateConstructor {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List CertiLean.Runtime.Value}
    {fvarId : FVarId} {value : CertiLean.Runtime.Value}
    (ready : ClosureCallerReady projectionIds code allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (frames :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.PreservesReservedBlocks (· = allocation.embedding address) laterMemory)
    (laterRelation :
      AllocationStateRelation projectionIds reserved laterAllocation
        ((state.allocateConstructor info fields).1.write fvarId value) laterMemory) :
    ClosureCallerReady projectionIds code laterAllocation
      ((state.allocateConstructor info fields).1.write fvarId value) laterMemory := by
  obtain ⟨relation, counts, closures⟩ := ready
  refine ⟨{ laterRelation with avoidsReserved := fun _ _ => id }, ?_,
    EmbeddedClosureHeapRelation.allocateConstructor_of_frames closures relation extension frames⟩
  exact counts.allocate_of_relation relation extension
    (fun _ _ lookup => (frames lookup).agrees _ rfl) laterRelation rfl rfl
    (by simp [CertiLean.Runtime.HeapObject.initialConstructor,
      CertiLean.Runtime.RefCount.IncrementFits])

/-- **A constructed object keeps the caller conditions.** From a world, source state and memory
that meet `ClosureCallerReady`, the emitted `lean_alloc_ctor(info.cidx, info.size, …)`
(`ConstructorAllocationMemory`) followed by the `lean_ctor_set` stores of the targets of the
fields (`storeObjectFields`), for every constructor within the runtime limits (`readiness`),
every list of object fields of its arity related to their targets (`related`, `objects`), gives a
memory that meets `ClosureCallerReady` with the source state of
`state.allocateConstructor info fields` in the extended world, and the pointer to the fresh block
represents the new object. The state relation comes from the pending constructor
(`PendingConstructorRelationCore.ofAllocation`, `storeFields`, `stateRelation_and_valueRelation`)
at no caller local; the counts from `CountsReady.allocate_of_relation` (count `1`); the closure
blocks of the earlier objects are kept and the new object is no closure
(`EmbeddedClosureHeapRelation.allocateConstructor_of_frames`). The reserved blocks `reserved` of
`ready` (none by default) are kept when they are valid blocks of `memory` (`reservedValid`). -/
theorem ClosureCallerReady.construct {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {reserved : Block → Prop} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory allocatedMemory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List SourceValue} {targets : List Value}
    (ready : ClosureCallerReady projectionIds code allocation state memory reserved)
    (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
    (lengths : targets.length = fields.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fields[index]? = some sourceValue →
        targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fields)
    (allocated :
      ConstructorAllocationMemory memory allocatedMemory info.cidx info.size info.usize
        info.ssize)
    (reservedValid : ∀ block, reserved block → memory.validBlock block := by
      exact fun _ => False.elim) :
    ClosureCallerReady projectionIds code allocation.extend
        (state.allocateConstructor info fields).1
        (storeObjectFields memory.nextBlock 0 targets allocatedMemory) reserved ∧
      allocation.extend.ValueRelation (state.allocateConstructor info fields).2
        (.pointer memory.nextBlock Offset.zero) := by
  obtain ⟨relation, counts, closures⟩ := ready
  have generated : GeneratedFunctionStateRelation projectionIds CompositeEnvironment.empty
      HeapImage.noLocals allocation state memory :=
    { runtime :=
        { relation with
          avoidsReserved := fun _ _ ⟨_, _, lookup⟩ => by simp [HeapImage.noLocals] at lookup }
      callerLocals := by constructor <;> intros <;> simp_all [HeapImage.noLocals] }
  have target : ∀ (index : Nat) sourceValue, fields[index]? = some sourceValue →
      ∃ targetValue, targets[index]? = some targetValue := by
    intro index sourceValue field
    have inside := (List.getElem?_eq_some_iff.mp field).1
    exact ⟨targets[index], List.getElem?_eq_getElem (by omega)⟩
  have pending :=
    PendingConstructorRelationCore.ofAllocation generated readiness arity objects
      (fun index sourceValue field => by
        obtain ⟨targetValue, lookup⟩ := target index sourceValue field
        exact (related index sourceValue targetValue field lookup).allocated)
      allocated
  have placed := pending.storeFields
    (fun index targetValue lookup => by
      have inside := (List.getElem?_eq_some_iff.mp lookup).1
      have field : fields[index]? = some fields[index] := List.getElem?_eq_getElem (by omega)
      exact ⟨_, by simp, BlockAllocation.ValueRelation.transport
        allocation.extend_extends (related index _ targetValue field lookup)⟩)
    (fun index inside => by
      rw [← relation.targetNext_eq, Nat.zero_add]
      exact allocated.objectFieldWritable index (by omega))
  rw [← relation.targetNext_eq] at placed
  obtain ⟨after, value⟩ := placed.stateRelation_and_valueRelation (by simp [lengths])
  have preservation :
      memory.PreservesExistingBlocks
        (storeObjectFields memory.nextBlock 0 targets allocatedMemory) :=
    preservesExistingBlocks_storeObjectFields (by simp [Memory.State.validBlock]) 0 targets
      allocatedMemory allocated.preservesExistingBlocks
  have laterRelation : AllocationStateRelation projectionIds reserved allocation.extend
      (state.allocateConstructor info fields).1
      (storeObjectFields memory.nextBlock 0 targets allocatedMemory) :=
    { after.runtime with
      avoidsReserved := relation.avoidsReserved_of_extends reservedValid allocation.extend_extends }
  refine ⟨⟨laterRelation, ?_, ?_⟩, value⟩
  · exact counts.allocate_of_relation relation allocation.extend_extends
      (fun _ _ lookup => preservation.agrees _ (relation.heapBlockValid lookup)) laterRelation rfl
      rfl (by simp [CertiLean.Runtime.HeapObject.initialConstructor,
        CertiLean.Runtime.RefCount.IncrementFits])
  · exact EmbeddedClosureHeapRelation.allocateConstructor_of_frames (fvarId := ⟨.anonymous⟩)
      (value := (state.allocateConstructor info fields).2) closures relation
      allocation.extend_extends fun _ _ lookup =>
        preservation.preservesReservedBlocks fun block same => by
          subst same; exact relation.heapBlockValid lookup

/-- **A store into the scalar area of a constructor object keeps the caller conditions**, at the
same world and the same reserved blocks: the object keeps its header and its object fields
(`ScalarFieldStore.relation`), no count changes (`ScalarFieldStore.counts`), and the store is in the
block of no closure (`EmbeddedClosureHeapRelation.keepsReplaceStore`). -/
theorem ClosureCallerReady.setScalar {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {reserved : Block → Prop} {allocation : BlockAllocation}
    {state later : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    (ready : ClosureCallerReady projectionIds code allocation state memory reserved)
    (step : ScalarFieldStore allocation state memory later laterMemory) :
    ClosureCallerReady projectionIds code allocation later laterMemory reserved :=
  ⟨step.relation ready.1, step.counts ready.1 ready.2.1,
    step.keeps (EmbeddedClosureHeapRelation.keepsReplaceStore code) ready.1 ready.2.2⟩

/--
`ClosureEntryReached program code allocation state memory`: the world, the source state and the
memory are reached from the initial memory of `program` by emitted closure placements and
constructor objects, whose scalar fields may be set to any values. The initial world of no statics
(`GroundValueInitialWorld … [] [] []`) at the initial memory is reached (`initial`); from a reached
world, source state and memory, the memory of the emitted `lean_alloc_closure(code function, arity,
n)` (`closureAllocationMemory`) and of the `n` stores of the fixed-argument targets
(`closureSetMemory`), for a function that `code` points to a block, an arity below `2 ^ 16` above
`n` and fixed object arguments related to their targets, is reached with the source state of
`state.allocateClosure function arity fixedArgs` in the extended world (`place`); from a reached
world, source state and memory, the memory of the emitted `lean_alloc_ctor(info.cidx, info.size, …)`
(`ConstructorAllocationMemory`) and of the stores of the field targets (`storeObjectFields`), for a
constructor within the runtime limits and object fields of its arity related to their targets, is
reached with the source state of `state.allocateConstructor info fields` in the extended world
(`construct`), whose `size_t` fields and scalar bytes are zero; from a reached world, source state
and memory, one store into the scalar area of a constructor object is reached, with any values of
its scalar fields in the source state (`setScalar`, `ScalarFieldStore`). This is a restricted class
of construction histories, not every memory an execution reaches: it has no reference-count
increment, no call of other emitted code and no big-number, string or array allocation.
`lean_alloc_ctor` leaves a scalar area of 8 bytes and more undefined, and the steps do not say that
a scalar area is written or that it holds the values of the source object: a claim about a body that
reads scalar fields asks for that beside (`ScalarHeapReady`).
-/
inductive ClosureEntryReached (program : CheckedProgram) (code : Name → Value) :
    BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop
  | initial {memory : Memory.State} {address : Name → SourceAddress} {allocation : BlockAllocation}
      {objects : SourceAddress → CertiLean.Runtime.HeapObject}
      (initialized : Global.initialMemory program.input = some memory)
      (world : GroundValueInitialWorld program [] [] [] memory address allocation objects) :
      ClosureEntryReached program code allocation
        (GroundStatics.initialSourceOf allocation.sourceNext objects) memory
  | place {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory allocatedMemory finalMemory : Memory.State} {function : Name} {arity : Nat}
      {fixedArgs : List SourceValue} {targets : List Value} {functionBlock : Block}
      {functionOffset : Offset}
      (reached : ClosureEntryReached program code allocation state memory)
      (arityFit : arity < 2 ^ 16) (numFixedFit : fixedArgs.length < arity)
      (codePointer : code function = .pointer functionBlock functionOffset)
      (lengths : targets.length = fixedArgs.length)
      (related :
        ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
          targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
      (objects : CertiLean.Runtime.allObjectValues fixedArgs)
      (allocated :
        closureAllocationMemory memory (code function) arity fixedArgs.length =
          some allocatedMemory)
      (set : closureSetMemory memory.nextBlock 0 targets allocatedMemory = some finalMemory) :
      ClosureEntryReached program code allocation.extend
        (state.allocateClosure function arity fixedArgs).1 finalMemory
  | construct {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory allocatedMemory : Memory.State} {info : Lean.Compiler.LCNF.CtorInfo}
      {fields : List SourceValue} {targets : List Value}
      (reached : ClosureEntryReached program code allocation state memory)
      (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
      (lengths : targets.length = fields.length)
      (related :
        ∀ (index : Nat) sourceValue targetValue, fields[index]? = some sourceValue →
          targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
      (objects : CertiLean.Runtime.allObjectValues fields)
      (allocated :
        ConstructorAllocationMemory memory allocatedMemory info.cidx info.size info.usize
          info.ssize) :
      ClosureEntryReached program code allocation.extend
        (state.allocateConstructor info fields).1
        (storeObjectFields memory.nextBlock 0 targets allocatedMemory)
  | setScalar {allocation : BlockAllocation} {state later : CertiLean.Runtime.State}
      {memory laterMemory : Memory.State}
      (reached : ClosureEntryReached program code allocation state memory)
      (step : ScalarFieldStore allocation state memory later laterMemory) :
      ClosureEntryReached program code allocation later laterMemory

/-- A memory is reached at every table of digits: the steps keep the table of the initial world. -/
theorem ClosureEntryReached.withDigits {program : CheckedProgram} {code : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program code allocation state memory) (digits : DigitTable) :
    ClosureEntryReached program code (allocation.withDigits digits) state memory := by
  induction reached with
  | initial initialized world => exact .initial initialized (world.withDigits digits)
  | place _ arityFit numFixedFit codePointer lengths related objects allocated set reached =>
      have step := ClosureEntryReached.place reached arityFit numFixedFit codePointer lengths
        related objects allocated set
      exact step
  | construct _ readiness arity lengths related objects allocated reached =>
      have step := ClosureEntryReached.construct reached readiness arity lengths related objects
        allocated
      exact step
  | setScalar _ step reached => exact .setScalar reached (step.withDigits digits)

/-- **Every reached memory meets the caller conditions.** Every world, source state and memory
reached from the initial memory by emitted closure placements and constructor objects
(`ClosureEntryReached`) meet `ClosureCallerReady` at every projection identifiers, for every
program and code map: by induction, the initial world by `ClosureCallerReady.of_world`, each
placement by `ClosureRuntimeLayer.closureInitialization_memory` and
`ClosureCallerReady.closureBlock`, each constructor object by `ClosureCallerReady.construct`, each
store of a scalar field by `ClosureCallerReady.setScalar`. -/
theorem ClosureEntryReached.ready {program : CheckedProgram} {code : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program code allocation state memory)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    ClosureCallerReady projectionIds code allocation state memory := by
  induction reached with
  | initial _ world => exact ClosureCallerReady.of_world world projectionIds code
  | place _ _ numFixedFit codePointer lengths related objects allocated set ready =>
      obtain ⟨fresh, preservation, frontier⟩ :=
        ClosureRuntimeLayer.closureInitialization_memory codePointer lengths related objects
          allocated set
      exact (ready.closureBlock numFixedFit objects fresh preservation frontier).1
  | construct _ readiness arity lengths related objects allocated ready =>
      exact (ready.construct readiness arity lengths related objects allocated).1
  | setScalar _ step ready => exact ready.setScalar step

/-- **A certified closure call keeps the caller conditions.** A `ClightCallRunAt` at the invariant
of the closure claims (`WithCounts 0 …` of `EmbeddedClosureHeapRelation`, the conclusion of each
closure claim) runs from every world, source state and memory that meet `ClosureCallerReady`, with
arguments related and cast to the parameter types, at every caller frame: the Clight call steps
back to the caller with a result value related to the source result, in an extended world whose
final memory meets `ClosureCallerReady` again. -/
theorem ClosureCallerReady.call {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (run : ClightCallRunAt
      (WithCounts 0 fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds function resultTyped arguments state finalState result)
    (ready : ClosureCallerReady projectionIds code allocation state memory)
    (argumentsRelated : allocation.ArgumentsRelation arguments argumentValues)
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
      argumentValues)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      ClosureCallerReady projectionIds code finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧ resultTyped result := by
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, _, relation, good,
      value, typed⟩ :=
    run (fun _ => False) allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary ready.1 ready.2 (fun _ => False.elim) argumentsRelated casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, ⟨relation, good⟩,
    value, typed⟩

/--
`ClosureReachedRun program runtime projectionIds code function resultTyped arguments state
finalState result`: from every world and memory reached with the source state `state` from the
initial memory of `program` by emitted closure placements and constructor objects
(`ClosureEntryReached`), with argument values related to `arguments` in that world and cast to the
parameter types of `function`, the Clight call of `function` steps from every caller frame back to
the caller, with a result value
related to `result`, in an extended world whose final memory meets `ClosureCallerReady` at
`finalState`, and `resultTyped result` holds. It has no premise about the caller's memory: the
counts and the closure heap relation hold at every reached memory (`ClosureEntryReached.ready`).
-/
def ClosureReachedRun (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value)
    (function : Clight.Function) (resultTyped : CertiLean.Runtime.Value → Prop)
    (arguments : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (allocation : BlockAllocation) (memory : Memory.State) (argumentValues : List Value),
    ClosureEntryReached program code allocation state memory →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    ∀ (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        ClosureCallerReady projectionIds code finalAllocation finalState finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧ resultTyped result

/-- **Every closure call run runs from every reached memory.** A `ClightCallRunAt` at the invariant
of the closure claims (`WithCounts 0 …` of `EmbeddedClosureHeapRelation`, the conclusion of each
closure claim at its source premises: `ModuleEntryClosureCountedRefinesAt`,
`ModuleEntryClosureOwnedRefinesAt` and `ModuleEntryClosureSpinesRefinesTo`) gives
`ClosureReachedRun`: at a reached world, source state and memory the caller
conditions hold (`ClosureEntryReached.ready`), so the run is `ClosureCallerReady.call`. For every
program, runtime, projection identifiers, code map and function. -/
theorem ClosureReachedRun.of_callRun {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (run : ClightCallRunAt
      (WithCounts 0 fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds function resultTyped arguments state finalState result) :
    ClosureReachedRun program runtime projectionIds code function resultTyped arguments state
      finalState result :=
  fun _ _ _ reached related casted caller callerLocals callerTemps continuation temporary =>
    (reached.ready projectionIds).call run related casted caller callerLocals callerTemps
      continuation temporary

/-- **The closure-owned claim runs from every reached memory.** A `ModuleEntryClosureOwnedRefinesAt`
claim of a function, with the source premises of the claim at a source state `state`, gives
`ClosureReachedRun` at `state`: from every world and memory reached with `state` from the initial
memory of `program` by emitted closure placements and constructor objects, with the arguments
related in that world and cast to the parameter types, the Clight call runs back to the caller. The
counts and the closure heap relation at the caller's memory are not premises here
(`ClosureReachedRun.of_callRun`). For every program, runtime, code map and function. -/
theorem ModuleEntryClosureOwnedRefinesAt.reached {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {function : Clight.Function} {declaration : Lean.Compiler.LCNF.Decl .impure}
    {body : Lean.Compiler.LCNF.Code .impure} {code : Name → Value}
    {keep tagged shared : Lean.Compiler.LCNF.Param .impure → Bool} {room : Nat} {closures : Bool}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : ModuleEntryClosureOwnedRefinesAt program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (argumentsReady : CertiLean.Runtime.ArgumentsReady
      (keptArguments keep declaration.params.toList arguments) state closures)
    (fit : CountsFit room state)
    (discriminants : ∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value)
    (sharedValues : CertiLean.Runtime.SharedValues
      (keptArguments shared declaration.params.toList arguments) state)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound : bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution : Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        .empty entryState body (.returned result bodyState)) :
    ClosureReachedRun program runtime projectionIds code function
      (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
      state (Source.Model.leave state bodyState) result :=
  .of_callRun
    (refines arguments state entryState result bodyState argumentsReady fit discriminants
      sharedValues typed bound execution)

/--
`ClosureHeapPlaced program runtime projectionIds code function arity`: the program has an initial
memory `memory` from which the external call `lean_alloc_closure(code function, arity, 0)` of
`runtime` returns the pointer to the block `memory.nextBlock` in a memory `placed`, with a world
`allocation` at the frontier of `placed`, a reserved set of valid blocks, and a source state in
`AllocationStateRelation` at `projectionIds` with them that has the counts at headroom 0, relates
every closure object of its heap to its block at `code` (`WithCounts 0 …` of
`EmbeddedClosureHeapRelation`) and holds the closure object
`HeapObject.initialClosure function arity []` at an address that the world relates to the
returned pointer.
-/
def ClosureHeapPlaced (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value) (function : Name)
    (arity : Nat) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ placed, runtime.externalCall (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
        [code function, constructorNaturalValue arity, constructorNaturalValue 0]
        memory runtime.emptyTrace (.pointer memory.nextBlock Offset.zero) placed ∧
      ∃ (reserved : Block → Prop) (allocation : BlockAllocation),
        (∀ block, reserved block → placed.validBlock block) ∧
          allocation.targetNext = placed.nextBlock ∧
          ∃ state, AllocationStateRelation projectionIds reserved allocation state placed ∧
            WithCounts 0 (fun allocation sourceState memory =>
                EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
              allocation state placed ∧
            ∃ address, state.heap address =
                some (CertiLean.Runtime.HeapObject.initialClosure function arity []) ∧
              allocation.ValueRelation (.heap address) (.pointer memory.nextBlock Offset.zero)

/-- **The caller conditions hold at a memory with a placed closure.** A program with an initial
world of no statics (`GroundValueInitialWorld … [] [] []`) has `ClosureHeapPlaced` in every runtime
that includes the closure layer (`includes`), at every projection identifiers, every code map that
points `function` to a block (`codePointer`) and every arity from 1 (`positive`) to `2 ^ 16 - 1`
(`arityFit`): the caller conditions at the initial world (`ClosureCallerReady.of_world`) and
the placement of the closure at no fixed argument (`ClosureCallerReady.place`). -/
theorem ClosureHeapPlaced.of_world {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} (includes : ClosureRuntimeLayer.Includes runtime)
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (projectionIds : ProjectionHeaderClight.Identifiers) {code : Name → Value} {function : Name}
    {arity : Nat} {functionBlock : Block} {functionOffset : Offset}
    (codePointer : code function = .pointer functionBlock functionOffset)
    (positive : 0 < arity) (arityFit : arity < 2 ^ 16) :
    ClosureHeapPlaced program runtime projectionIds code function arity := by
  obtain ⟨memory, initialized, _, allocation, objects, world⟩ := found
  obtain ⟨allocated, final, call, setters, ready, _, value⟩ :=
    (ClosureCallerReady.of_world world projectionIds code).place includes (fixedArgs := [])
      (targets := []) arityFit positive codePointer rfl (fun _ _ _ fixed => nomatch fixed) nofun
  cases setters
  exact ⟨memory, initialized, allocated, call, fun _ => False, allocation.extend,
    fun _ => False.elim,
    ready.1.targetNext_eq.symm, _, ready.1, ready.2, _,
    CertiLean.Runtime.State.allocateClosure_lookup _ function arity [], value⟩

end CertiLean.EndToEnd
