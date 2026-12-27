/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.Parts

/-!
# Tasks and promises at their blocks

The calls that share a value with other threads, make a promise or resolve one read and write the
blocks of the tasks and the promises (Lean 4.37.0 object.cpp:680-742, 948-1030, 1190-1208, 1331-1380).
`TaskBlock` says what such a block holds:

* a finished task: its header, the word of its value at byte 8 (`m_value` of `lean_task_object`, lean.h) and null at
  byte 16, since the task manager has given up its data (`m_imp`, lean.h:333-336);
* an unfinished task: its header, no value (`m_value` is null), its data of the task manager (`m_imp` is
  not null, lean.h:298-320), and the permission to write both words, which `resolve_core`
  (object.cpp:948) writes;
* a promise: its header and the pointer to its task at byte 8 (`m_result` of `lean_promise_object`);
* a thunk: the permission to write both words, which the thread that evaluates it writes
  (`lean_thunk_get_core`, object.cpp:548-571);
* an array, a thunk, a reference or an external object: that `free` takes the block, as every block of
  `malloc`. Other threads can change the count of such an object and free it, whatever its count is
  (`Contract.Moves`). The header of a task or a promise has this fact (`SpecialHeader.sizeWord`).

`TasksHeld` says it of every object of the heap that is not persistent. It has the laws of the counted route
(`TasksHeld.routeKeeps`), and it survives a new count of an object (`TasksHeld.recount`). Nothing is
asked of an object of another kind: the state relation and the headers of the counted route have the block of a
constructor, a closure, a string, a scalar array and a big number (`RouteTie.mallocFree_isSome`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean (Name)
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- What the block of a task or of a promise holds, at the world `allocation`, that a thunk can be written, and
that `free` takes the block of an array, a thunk, a reference and an external object. -/
def TaskBlock (allocation : BlockAllocation) (payload : CertiLean.Runtime.Payload)
    (memory : Memory.State) (block : Block) : Prop :=
  match payload with
  | .task (.finished value) =>
      SpecialHeader .task memory block ∧ WordHeld allocation memory block 0 value ∧
        memory.load .int64 block 16 = some (.long 0)
  | .task _ =>
      SpecialHeader .task memory block ∧ memory.load .int64 block 8 = some (.long 0) ∧
        (∃ data, memory.load .int64 block 16 = some data ∧ data ≠ .long 0) ∧
        memory.validAccess .int64 block 8 .writable = true ∧
        memory.validAccess .int64 block 16 .writable = true
  | .promise task =>
      SpecialHeader .promise memory block ∧ WordHeld allocation memory block 0 (.heap task)
  | .thunk _ _ =>
      memory.validAccess .int64 block 8 .writable = true ∧
        memory.validAccess .int64 block 16 .writable = true ∧ (memory.mallocFree block).isSome = true
  | .array .. | .ref _ | .external .. => (memory.mallocFree block).isSome = true
  | _ => True

/-- The block keeps its facts when its header, the words after the header, the permissions and that `free` takes
it are kept, at a later world. -/
theorem TaskBlock.of_load {allocation laterAllocation : BlockAllocation}
    {memory laterMemory : Memory.State} {block : Block} {payload : CertiLean.Runtime.Payload}
    (extension : allocation.Extends laterAllocation)
    (headers : ∀ kind, SpecialHeader kind memory block → SpecialHeader kind laterMemory block)
    (loads : ∀ index : Nat, laterMemory.load .int64 block (Int.ofNat (8 + 8 * index)) =
      memory.load .int64 block (Int.ofNat (8 + 8 * index)))
    (access : ∀ offset : Int, laterMemory.validAccess .int64 block offset .writable =
      memory.validAccess .int64 block offset .writable)
    (frees : (laterMemory.mallocFree block).isSome = (memory.mallocFree block).isSome)
    (held : TaskBlock allocation payload memory block) :
    TaskBlock laterAllocation payload laterMemory block := by
  cases payload with
  | task state =>
      cases state with
      | finished => exact ⟨headers _ held.1, held.2.1.of_load extension loads, (loads 1).trans held.2.2⟩
      | _ => exact ⟨headers _ held.1, (loads 0).trans held.2.1,
          held.2.2.1.imp fun _ there => ⟨(loads 1).trans there.1, there.2⟩,
          (access 8).trans held.2.2.2.1, (access 16).trans held.2.2.2.2⟩
  | promise => exact ⟨headers _ held.1, held.2.of_load extension loads⟩
  | thunk => exact ⟨(access 8).trans held.1, (access 16).trans held.2.1, frees.trans held.2.2⟩
  | array | ref | external => exact frees.trans held
  | _ => trivial

/-- `TaskBlock` at an object that is not persistent. -/
def HeldTask (allocation : BlockAllocation) (object : CertiLean.Runtime.HeapObject)
    (memory : Memory.State) (block : Block) : Prop :=
  object.header.references ≠ .uncounted → TaskBlock allocation object.payload memory block

/-- The facts that `TaskBlock` has are facts about the block. -/
theorem HeldTask.blockFact : BlockFact HeldTask :=
  .of_asked (asked := (· ≠ .uncounted))
    (by
      rintro _ _ (same | ⟨_, rfl⟩) counted rfl
      · cases same
        exact counted rfl
      · exact counted rfl)
    TaskBlock.of_load

/-- **The blocks of the objects of a heap that other threads can write or free**: those of the tasks, promises,
thunks, references, arrays and external objects that are not persistent (`TaskBlock`). -/
abbrev TasksHeld : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
  AtBlocks HeldTask

/-- The block of an object whose count is a number. -/
theorem TasksHeld.taskBlock {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (held : TasksHeld allocation state memory) (lookup : state.heap address = some object)
    (counted : ∃ count, object.header.references.count? = some count) :
    TaskBlock allocation object.payload memory (allocation.embedding address) :=
  held address object lookup fun zero => by
    obtain ⟨_, number⟩ := counted
    rw [zero] at number
    cases number

/-- These facts have the laws of the route, at every code map. -/
theorem TasksHeld.routeKeeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Name → Value) : RouteKeeps projectionIds code TasksHeld :=
  AtBlocks.routeKeeps projectionIds code HeldTask.blockFact
    (fun payload _ => by rw [payload]; trivial) fun payload _ => by rw [payload]; trivial

/-- These facts survive a new count of an object, with the store of a word at its count word, when an object that
was persistent stays so. -/
theorem TasksHeld.recount {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory stored : Memory.State} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} {references : CertiLean.Runtime.RefCount}
    {word : Value} (held : TasksHeld allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (lookup : state.heap address = some object)
    (still : references ≠ .uncounted → object.header.references ≠ .uncounted)
    (store : memory.store .int32 (allocation.embedding address) 0 word = some stored) :
    TasksHeld allocation (state.replaceObject address (object.withReferences references)) stored :=
  held.replace HeldTask.blockFact.transport relation lookup
    (fun _ different => Memory.State.store_agreesAt_of_ne different store)
    (HeldTask.blockFact.storeCount store fun counted =>
      held address object lookup (still counted))

end CertiLean.CompCert.V318.Concrete.Runtime
