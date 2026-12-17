/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureHeapPlaced

/-!
# The caller conditions at memories reached from an initial world with statics

`ClosureEntryReached` (`EndToEnd/Closing/ClosureHeapPlaced.lean`) starts at the initial world of a
program with no statics. This module starts at the initial world of every program with string and
constructor statics (`GroundValueInitialWorld` at any declarations, pointers and strings), whose
heap holds the objects of the statics, and keeps a reserved set of blocks along the same emitted
code and along stores into the reserved blocks, such as the stores of the module initializer into
the slot and the state of a once cell:

* `ClosureStaticReached program code reserved`: the worlds, source states and memories reached
  from an initial world with statics, whose reserved set `reserved` holds pointer blocks of the
  statics and valid blocks of no object of the world, by emitted closure placements, constructor
  objects and stores that change no block outside `reserved`;
* `ClosureCallerReady.storeReserved`: a store that changes no block outside the reserved set keeps
  `ClosureCallerReady` at that set;
* `ClosureStaticReached.ready`: each of them meets `ClosureCallerReady` at the reserved blocks
  `reserved`, which stay valid blocks of the memory, for every program, code map and projection
  identifiers (`ClosureCallerReady.of_staticWorld`, `ClosureCallerReady.closureBlock`,
  `ClosureCallerReady.construct`, `ClosureCallerReady.storeReserved`);
* `ClosureStaticReached.of_entry`: every memory reached from the initial world with no statics
  (`ClosureEntryReached`) is reached here, with no reserved block.
* `ClosureStaticReached.of_found`: the initial memory of a program with an initial world with
  statics is reached at the pointer blocks of those statics; every closing input has one with no
  statics (`Closing.Input.emptyInitialWorld`).

The static objects keep their own counts, so the facts of `ClosureEntryReached` about a heap of
placed objects with the count 1 (`ClosureEntryReached.heap_singleThreaded_one`) are not claimed
here.
-/

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/--
`ClosureStaticReached program code reserved allocation state memory`: the world, the source state
and the memory are reached from an initial memory of `program` with statics by emitted closure
placements, constructor objects and stores into the reserved blocks `reserved`. The initial world
`GroundValueInitialWorld program declarations pointers strings` at the initial memory is reached
when every block of `reserved` is a pointer block of its statics or a valid block of the memory
that no object of the world maps to (`initial`); a placed closure (`place`) and a constructed
object (`construct`) are the steps of `ClosureEntryReached`; a memory with the same frontier that
agrees with a reached memory at every block outside `reserved` is reached with the same world and
source state (`store`).
-/
inductive ClosureStaticReached (program : CheckedProgram) (code : Name → Value)
    (reserved : Block → Prop) :
    BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop
  | initial {declarations : List (Lean.Compiler.LCNF.Decl .impure)}
      {pointers : List (Name × Clight.Ident)} {strings : List (Name × String)}
      {memory : Memory.State} {address : Name → SourceAddress} {allocation : BlockAllocation}
      {objects : SourceAddress → CertiLean.Runtime.HeapObject}
      (initialized : Global.initialMemory program.input = some memory)
      (world : GroundValueInitialWorld program declarations pointers strings memory address
        allocation objects)
      (within : ∀ block, reserved block →
        (GroundStatics.mk pointers address).PointerBlock program.input block ∨
          memory.validBlock block ∧
            ∀ source, source < allocation.sourceNext → allocation.embedding source ≠ block) :
      ClosureStaticReached program code reserved allocation
        (GroundStatics.initialSourceOf allocation.sourceNext objects) memory
  | place {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory allocatedMemory finalMemory : Memory.State} {function : Name} {arity : Nat}
      {fixedArgs : List SourceValue} {targets : List Value} {functionBlock : Block}
      {functionOffset : Offset}
      (reached : ClosureStaticReached program code reserved allocation state memory)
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
      ClosureStaticReached program code reserved allocation.extend
        (state.allocateClosure function arity fixedArgs).1 finalMemory
  | construct {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory allocatedMemory : Memory.State} {info : Lean.Compiler.LCNF.CtorInfo}
      {fields : List SourceValue} {targets : List Value}
      (reached : ClosureStaticReached program code reserved allocation state memory)
      (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
      (lengths : targets.length = fields.length)
      (related :
        ∀ (index : Nat) sourceValue targetValue, fields[index]? = some sourceValue →
          targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
      (objects : CertiLean.Runtime.allObjectValues fields)
      (allocated :
        ConstructorAllocationMemory memory allocatedMemory info.cidx info.size info.usize
          info.ssize) :
      ClosureStaticReached program code reserved allocation.extend
        (state.allocateConstructor info fields).1
        (storeObjectFields memory.nextBlock 0 targets allocatedMemory)
  | store {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory storedMemory : Memory.State}
      (reached : ClosureStaticReached program code reserved allocation state memory)
      (frontier : storedMemory.nextBlock = memory.nextBlock)
      (agrees : ∀ block, ¬ reserved block → memory.AgreesAt storedMemory block) :
      ClosureStaticReached program code reserved allocation state storedMemory

/-- **Stores into the reserved blocks keep the caller conditions.** A memory with the same frontier
that agrees with `memory` at every block outside the reserved set `reserved` meets
`ClosureCallerReady` at `reserved` when `memory` does: the world avoids the reserved blocks
(`AllocationStateRelation.avoidsReserved`), so the block of every object of the source heap is
unchanged and keeps its constructor fields, its count word and its closure fields
(`EmbeddedConstructorHeapRelation.ofAgreesAt`, `CountsReady.of_agreesAt`,
`ClosureBlockRelation.ofAgreesAt`). For every projection identifiers, code map, world, source
state and memories. -/
theorem ClosureCallerReady.storeReserved {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory storedMemory : Memory.State} {reserved : Block → Prop}
    (ready : ClosureCallerReady projectionIds code allocation state memory reserved)
    (frontier : storedMemory.nextBlock = memory.nextBlock)
    (agrees : ∀ block, ¬ reserved block → memory.AgreesAt storedMemory block) :
    ClosureCallerReady projectionIds code allocation state storedMemory reserved := by
  obtain ⟨relation, counts, closures⟩ := ready
  have objects : ∀ address, address < allocation.sourceNext →
      memory.AgreesAt storedMemory (allocation.embedding address) := fun address below =>
    agrees _ (relation.avoidsReserved address below)
  exact ⟨⟨relation.sourceNext_eq, frontier.trans relation.targetNext_eq, relation.sourceWellFormed,
      relation.avoidsReserved,
      relation.constructors.ofAgreesAt (fun _ _ lookup => relation.heapAddressBelow lookup)
        frontier objects⟩,
    counts.of_agreesAt relation (BlockAllocation.Extends.refl allocation)
      (fun address _ lookup => objects address (relation.heapAddressBelow lookup)),
    fun address object function arity fixedArgs lookup payload =>
      (closures address object function arity fixedArgs lookup payload).ofAgreesAt frontier
        (objects address (relation.heapAddressBelow lookup))⟩

/-- **Every memory reached from a world with statics meets the caller conditions.** Every world,
source state and memory reached from an initial world with statics by emitted closure placements,
constructor objects and stores into the reserved blocks (`ClosureStaticReached`) meet
`ClosureCallerReady` at the reserved blocks `reserved`, and every reserved block is a valid block of
the memory, at every projection identifiers, for every program and code map: by induction, the
initial world by
`ClosureCallerReady.of_staticWorld`, whose pointer blocks are valid (`GroundValueInitialWorld`) and
whose world avoids its pointer blocks and the other reserved blocks; each placement by
`ClosureRuntimeLayer.closureInitialization_memory` and `ClosureCallerReady.closureBlock`, each
constructor object by `ClosureCallerReady.construct`, which keep every block of the memory, and
each store by `ClosureCallerReady.storeReserved`, which keeps the frontier. -/
theorem ClosureStaticReached.ready {program : CheckedProgram} {code : Name → Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (reached : ClosureStaticReached program code reserved allocation state memory)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    ClosureCallerReady projectionIds code allocation state memory reserved ∧
      ∀ block, reserved block → memory.validBlock block := by
  induction reached with
  | initial _ world within =>
      have ready := ClosureCallerReady.of_staticWorld world projectionIds code
      exact ⟨⟨{ ready.1 with
          avoidsReserved := fun address below inside =>
            (within _ inside).elim (ready.1.avoidsReserved address below)
              fun avoided => avoided.2 address below rfl }, ready.2⟩,
        fun block inside => (within block inside).elim (world.2.1 block) And.left⟩
  | place _ _ numFixedFit codePointer lengths related objects allocated set ready =>
      obtain ⟨ready, valid⟩ := ready
      obtain ⟨fresh, preservation, frontier⟩ :=
        ClosureRuntimeLayer.closureInitialization_memory codePointer lengths related objects
          allocated set
      exact ⟨(ready.closureBlock numFixedFit objects fresh preservation frontier valid).1,
        fun block inside => preservation.validBlock (valid block inside)⟩
  | @construct _ _ memory allocatedMemory _ _ targets _ readiness arity lengths related objects
      allocated ready =>
      obtain ⟨ready, valid⟩ := ready
      have preservation :
          memory.PreservesExistingBlocks
            (storeObjectFields memory.nextBlock 0 targets allocatedMemory) :=
        preservesExistingBlocks_storeObjectFields (by simp [Memory.State.validBlock]) 0 targets
          allocatedMemory allocated.preservesExistingBlocks
      exact ⟨(ready.construct readiness arity lengths related objects allocated valid).1,
        fun block inside => preservation.validBlock (valid block inside)⟩
  | store _ frontier agrees ready =>
      obtain ⟨ready, valid⟩ := ready
      refine ⟨ready.storeReserved frontier agrees, fun block inside => ?_⟩
      have earlier := valid block inside
      unfold Memory.State.validBlock at earlier ⊢
      rw [frontier]
      exact earlier

/-- **Memories reached with no statics are reached.** Every world, source state and memory
reached from the initial world with no statics (`ClosureEntryReached`) is reached from an initial
world with statics with no reserved block (`ClosureStaticReached` at `fun _ => False`), by the
same steps, for every program and code map. -/
theorem ClosureStaticReached.of_entry {program : CheckedProgram} {code : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program code allocation state memory) :
    ClosureStaticReached program code (fun _ => False) allocation state memory := by
  induction reached with
  | initial initialized world => exact .initial initialized world fun _ => False.elim
  | place _ arityFit numFixedFit codePointer lengths related objects allocated set reached =>
      exact .place reached arityFit numFixedFit codePointer lengths related objects allocated set
  | construct _ readiness arity lengths related objects allocated reached =>
      exact .construct reached readiness arity lengths related objects allocated

/-- **The initial memory is reached from a world with statics.** A program with an initial world
with statics (`GroundValueInitialWorld` at any declarations, pointers and strings; every closing
input has one with no statics, `Closing.Input.emptyInitialWorld`) has, for every code map, source
addresses of the statics, a world and a source state at which its initial memory is reached, at the
pointer blocks of those statics (`ClosureStaticReached.initial`). So each claim at the memories
reached from an initial world with statics states the run from the initial memory of the program.
For every program. -/
theorem ClosureStaticReached.of_found {program : CheckedProgram}
    {declarations : List (Lean.Compiler.LCNF.Decl .impure)}
    {pointers : List (Lean.Name × Clight.Ident)} {strings : List (Lean.Name × String)}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects)
    (code : Lean.Name → Value) :
    ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation state, ClosureStaticReached program code
        ((GroundStatics.mk pointers address).PointerBlock program.input) allocation state
        memory := by
  obtain ⟨memory, initialized, address, allocation, _, world⟩ := found
  exact ⟨memory, initialized, address, allocation, _,
    .initial initialized world fun _ inside => .inl inside⟩

end CertiLean.EndToEnd
