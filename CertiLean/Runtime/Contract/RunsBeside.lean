/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.ArrayGet
import CertiLean.Simulation.Concrete.Data.GetRc
import CertiLean.Simulation.Concrete.Data.Release
import CertiLean.Simulation.Concrete.Heap.Counts

/-!
# Effects that also run beside further blocks

The C code of a copy of an array allocates the copy before it changes the counts of the old objects,
and the source step allocates last. So the count changes are followed in the memory without the
copy, and they run in the memory with it.

* `RunsBeside`: an effect of the runtime that leads from one memory to another, and that also runs
  from every memory with further blocks. It holds for a store into a valid block (`store`), for the
  count write of an increment (`increment`) and for the free of a valid block (`mallocFree`), and it
  composes (`trans`).
* `IncrementsBeside`: the count changes of the loop that copies a list of words, one after the
  other.
* `KeptDrop`: `lean_dec_ref` on an object that stays allocated. It is a case of
  `DecRefRuntimeLayer.Release` (`KeptDrop.release`), and it also runs beside further blocks
  (`RunsBeside.keptDrop`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- **An effect that also runs beside further blocks.** `run` is the effect of a function of the
runtime. It leads from `memory` to `later` in place, and from every memory that preserves the blocks
of `memory` to one that preserves the blocks of `later`. No effect allocates, and none changes a
block that is not valid in `memory`. -/
structure RunsBeside (run : Memory.State → Memory.State → Prop) (memory later : Memory.State) :
    Prop where
  runs : run memory later
  frontier : later.nextBlock = memory.nextBlock
  beside : ∀ inner, memory.PreservesExistingBlocks inner →
    ∃ innerLater, run inner innerLater ∧ later.PreservesExistingBlocks innerLater ∧
      innerLater.nextBlock = inner.nextBlock ∧
        ∀ block, ¬ memory.validBlock block → inner.AgreesAt innerLater block

variable {memory middleMemory laterMemory : Memory.State}

namespace RunsBeside

variable {run first second : Memory.State → Memory.State → Prop}

/-- The blocks that are valid after the effect are those that were valid before. -/
theorem validBlock_iff (step : RunsBeside run memory laterMemory) {block : Block} :
    laterMemory.validBlock block ↔ memory.validBlock block := by
  unfold Memory.State.validBlock
  rw [step.frontier]

/-- An effect that changes nothing. -/
theorem refl (same : ∀ inner, memory.PreservesExistingBlocks inner → run inner inner) :
    RunsBeside run memory memory where
  runs := same memory (Memory.State.PreservesExistingBlocks.refl memory)
  frontier := rfl
  beside := fun inner preserved =>
    ⟨inner, same inner preserved, preserved, rfl, fun _ _ => Memory.State.AgreesAt.refl _ _⟩

/-- A wider effect. -/
theorem mono (step : RunsBeside first memory laterMemory)
    (wider : ∀ {inner innerLater}, memory.PreservesExistingBlocks inner → first inner innerLater →
      second inner innerLater) : RunsBeside second memory laterMemory where
  runs := wider (Memory.State.PreservesExistingBlocks.refl memory) step.runs
  frontier := step.frontier
  beside := fun inner preserved =>
    let ⟨innerLater, ran, rest⟩ := step.beside inner preserved
    ⟨innerLater, wider preserved ran, rest⟩

/-- One effect after the other. -/
theorem trans (left : RunsBeside first memory middleMemory)
    (right : RunsBeside second middleMemory laterMemory) :
    RunsBeside (fun start stop => ∃ between, first start between ∧ second between stop) memory
      laterMemory where
  runs := ⟨_, left.runs, right.runs⟩
  frontier := right.frontier.trans left.frontier
  beside := fun inner preserved =>
    let ⟨between, ranFirst, keptFirst, frontierFirst, agreesFirst⟩ := left.beside inner preserved
    let ⟨innerLater, ranSecond, keptSecond, frontierSecond, agreesSecond⟩ :=
      right.beside between keptFirst
    ⟨innerLater, ⟨between, ranFirst, ranSecond⟩, keptSecond,
      frontierSecond.trans frontierFirst, fun block invalid =>
        (agreesFirst block invalid).trans
          (agreesSecond block fun valid => invalid (left.validBlock_iff.mp valid))⟩

/-- A store into a valid block. -/
theorem store {chunk : Clight.MemoryChunk} {block : Block} {offset : Int} {value : Value}
    (valid : memory.validBlock block)
    (stored : memory.store chunk block offset value = some laterMemory) :
    RunsBeside (fun start stop => start.store chunk block offset value = some stop) memory
      laterMemory where
  runs := stored
  frontier := Memory.State.nextBlock_store stored
  beside := fun _ preserved =>
    let ⟨innerStored, innerStore, kept⟩ := preserved.storeExisting valid stored
    ⟨innerStored, innerStore, kept, Memory.State.nextBlock_store innerStore, fun _ invalid =>
      Memory.State.store_agreesAt_of_ne (fun same => invalid (same ▸ valid)) innerStore⟩

/-- The count write of an increment. -/
theorem increment {block : Block} {n : USize} (valid : memory.validBlock block)
    (effect : RefCountRuntimeLayer.IncrementMemory memory block n laterMemory) :
    RunsBeside (RefCountRuntimeLayer.IncrementMemory · block n ·) memory laterMemory := by
  obtain ⟨rc, count, stored | ⟨same, rfl⟩⟩ := effect
  · exact (RunsBeside.store valid stored).mono fun preserved ran =>
      ⟨rc, count.of_preservesExistingBlocks valid preserved, .inl ran⟩
  · exact .refl fun _ preserved =>
      ⟨rc, count.of_preservesExistingBlocks valid preserved, .inr ⟨same, rfl⟩⟩

/-- The free of a valid block. -/
theorem mallocFree {block : Block} (valid : memory.validBlock block)
    (freed : memory.mallocFree block = some laterMemory) :
    RunsBeside (fun start stop => start.mallocFree block = some stop) memory laterMemory where
  runs := freed
  frontier := Memory.State.nextBlock_mallocFree freed
  beside := fun _ preserved =>
    let ⟨innerFreed, innerFree, kept⟩ := preserved.mallocFreeExisting valid freed
    ⟨innerFreed, innerFree, kept, Memory.State.nextBlock_mallocFree innerFree, fun _ invalid =>
      Memory.State.mallocFree_agreesAt_of_ne (fun same => invalid (same ▸ valid)) innerFree⟩

end RunsBeside

/-- **The count changes of the loop that copies `words`**: `lean_inc` on every word in turn when
`inc` holds, and nothing otherwise. Each step also runs beside further blocks. -/
inductive IncrementsBeside (inc : Bool) : List Value → Memory.State → Memory.State → Prop
  | nil (memory : Memory.State) : IncrementsBeside inc [] memory memory
  | cons {word : Value} {words : List Value} {memory counted later : Memory.State} :
      RunsBeside (fun start stop => cond inc (Contract.IncrementWord start word stop) (stop = start))
        memory counted →
      IncrementsBeside inc words counted later → IncrementsBeside inc (word :: words) memory later

/-- The loop allocates nothing. -/
theorem IncrementsBeside.frontier {inc : Bool} {words : List Value}
    (steps : IncrementsBeside inc words memory laterMemory) :
    laterMemory.nextBlock = memory.nextBlock := by
  induction steps with
  | nil => rfl
  | cons step _ ih => exact ih.trans step.frontier

/-- The blocks that are valid after the loop are those that were valid before. -/
theorem IncrementsBeside.validBlock_iff {inc : Bool} {words : List Value}
    (steps : IncrementsBeside inc words memory laterMemory) {block : Block} :
    laterMemory.validBlock block ↔ memory.validBlock block := by
  unfold Memory.State.validBlock
  rw [steps.frontier]

/-- Without `lean_inc` the loop changes no count. -/
theorem IncrementsBeside.none (words : List Value) (memory : Memory.State) :
    IncrementsBeside false words memory memory := by
  induction words with
  | nil => exact .nil memory
  | cons word words ih => exact .cons (.refl fun _ _ => rfl) ih

/-- **`lean_dec_ref(o)` on an object that stays allocated**, the one at `block`: its count `rc` is
one that a drop keeps (`RcModel.decRef rc = some rc'`). Nothing is written when the count does not
change (a persistent object, or a count where Lean has stopped counting), and the new count is
stored otherwise. The last reference is left out (`rc = 1`, or `rc = -1` on an object shared between
threads): the C code then releases the object. -/
def KeptDrop (memory : Memory.State) (block : Block) (later : Memory.State) : Prop :=
  ∃ rc rc' : Int32, DecRef.CountAt memory block Offset.zero rc ∧
    CertiLean.Runtime.RcModel.decRef rc = some rc' ∧
      ((rc' = rc ∧ later = memory) ∨
        (rc' ≠ rc ∧ memory.store .int32 block 0 (.int rc'.toUInt32) = some later))

namespace KeptDrop

variable {block : Block}

/-- It is an effect of `lean_dec_ref`. -/
theorem release (drop : KeptDrop memory block laterMemory) :
    DecRefRuntimeLayer.Release memory block laterMemory :=
  let ⟨_, _, count, dropped, effect⟩ := drop
  .of_decRef count dropped effect

/-- It keeps every load at offset 4 or above, in every block. -/
theorem load_eq (drop : KeptDrop memory block laterMemory) (other : Block)
    (chunk : Clight.MemoryChunk) {offset : Int} (above : 4 ≤ offset) :
    laterMemory.load chunk other offset = memory.load chunk other offset := by
  obtain ⟨_, _, _, _, ⟨_, rfl⟩ | ⟨_, stored⟩⟩ := drop
  · rfl
  · exact Memory.State.load_store_count stored other chunk above

/-- It keeps every other block. -/
theorem agreesAt_of_ne (drop : KeptDrop memory block laterMemory) {other : Block}
    (different : other ≠ block) : memory.AgreesAt laterMemory other := by
  obtain ⟨_, _, _, _, ⟨_, rfl⟩ | ⟨_, stored⟩⟩ := drop
  · exact Memory.State.AgreesAt.refl _ _
  · exact Memory.State.store_agreesAt_of_ne different stored

/-- It allocates nothing. -/
theorem nextBlock_eq (drop : KeptDrop memory block laterMemory) :
    laterMemory.nextBlock = memory.nextBlock := by
  obtain ⟨_, _, _, _, ⟨_, rfl⟩ | ⟨_, stored⟩⟩ := drop
  · rfl
  · exact Memory.State.nextBlock_store stored

end KeptDrop

/-- `lean_dec_ref` on an object that stays allocated also runs beside further blocks. -/
theorem RunsBeside.keptDrop {block : Block} (valid : memory.validBlock block)
    (drop : KeptDrop memory block laterMemory) :
    RunsBeside (KeptDrop · block ·) memory laterMemory := by
  obtain ⟨rc, rc', count, dropped, ⟨same, rfl⟩ | ⟨different, stored⟩⟩ := drop
  · exact .refl fun _ preserved =>
      ⟨rc, rc', count.of_preservesExistingBlocks valid preserved, dropped, .inl ⟨same, rfl⟩⟩
  · exact (RunsBeside.store valid stored).mono fun preserved ran =>
      ⟨rc, rc', count.of_preservesExistingBlocks valid preserved, dropped, .inr ⟨different, ran⟩⟩

end CertiLean.CompCert.V318.Concrete.Runtime
