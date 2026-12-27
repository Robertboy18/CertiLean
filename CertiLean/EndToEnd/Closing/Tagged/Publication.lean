/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Static.Publication

/-!
# Publishing the tagged result of a closed initializer

Use the reserved blocks of the actual program. The two cell stores and the slot store change
no permissions, so a subsequent initializer can publish its own result.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace TaggedPublication

/-- `block` is the block of some global symbol of `program` (`Global.ofProgram`). -/
def globals (program : CheckedProgram) (block : Block) : Prop :=
  ∃ id, (Global.ofProgram program.input).findSymbol id = some block

/-- The source state with no locals and an empty heap (`initialSource` with next address 0). -/
def source := GroundStatics.initialSource 0 fun _ => ""

variable {input : Input} {program : CheckedProgram} {n : Nat}
    {initial memory : Memory.State} {allocation : BlockAllocation}

/-- Permissions needed to store a result and publish and unlock its cell. -/
def Writable (program : CheckedProgram) (slotId cellId : Clight.Ident) (memory : Memory.State) :
    Prop :=
  ∃ slot cell,
    (Global.ofProgram program.input).findSymbol slotId = some slot ∧
    (Global.ofProgram program.input).findSymbol cellId = some cell ∧
    slot ≠ cell ∧ memory.validAccess .int64 slot 0 .writable = true ∧
    memory.validAccess .int32 cell 0 .writable = true ∧
    memory.validAccess .int32 cell 4 .writable = true

/-- In the initial memory of `input`, the slot and cell of a cold object read `read` are
`Writable` when its entry `(read.name, read.slot, read.cell)` passes `cellsDefinedCheck` over the
lowered definitions of `input`. -/
theorem writable (read : input.ObjectColdRead)
    (initialized : Global.initialMemory input.program.input = some initial)
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true) :
    Writable input.program read.slot read.cell initial := by
  let statics := OnceStatics.mk [(read.name, read.slot, read.cell)] (fun _ => .tagged 0)
  have cold := (input.onceInitialWorld initialized).2 (statics := statics)
    (BlockAllocation.entry initial.nextBlock) (fun _ _ => Nat.le_refl _) cells
  obtain ⟨slot, cell, hs, _, hc, _, unlocked, status⟩ :=
    cold (read.name, read.slot, read.cell) List.mem_cons_self
  rcases status with ⟨_, diff, _, ws, wc⟩ | ⟨_, _, impossible, _⟩
  · exact ⟨slot, cell, hs, hc, diff, ws, wc, unlocked.2⟩
  · cases impossible

/-- Preserve permissions across both Clight calls and publication stores. -/
def Keeps (program : CheckedProgram) (initial memory : Memory.State) : Prop :=
  ∀ b, globals program b → memory.validBlock b ∧
    ∀ c i, memory.validAccess c b i .writable = initial.validAccess c b i .writable

/-- `Keeps program initial` passes from `memory` to `later` when `later` preserves the blocks of
`globals program` (`PreservesReservedBlocks`). -/
theorem Keeps.call (kept : Keeps program initial memory) {later : Memory.State}
    (frame : memory.PreservesReservedBlocks (globals program) later) :
    Keeps program initial later := by
  intro b h
  exact ⟨frame.validBlock (kept b h).1, fun c i => by
    rw [← (frame.agrees _ h).validAccess]; exact (kept b h).2 c i⟩

/-- Actual target publication, including the scalar path of the mark walk. -/
def Stores (program : CheckedProgram) (slotId cellId : Clight.Ident)
    (n : Nat) (memory released : Memory.State) : Prop :=
  ∃ slot cell stored published,
    (Global.ofProgram program.input).findSymbol slotId = some slot ∧
    (Global.ofProgram program.input).findSymbol cellId = some cell ∧
    memory.store .int64 slot 0 (.long (taggedWord n)) = some stored ∧
    MarkPersistentMemoryRun program.input [.long (taggedWord n)] stored [] stored ∧
    stored.store .int32 cell 0 (.int 1) = some published ∧
    published.store .int32 cell 4 (.int 0) = some released ∧
    released.load .int64 slot 0 = some (.long (taggedWord n))

/-- Publishing a tagged result `n` succeeds from a memory that `Keeps` the initial permissions,
given `Writable` slot and cell, an `AllocationStateRelation` of `source` and the memory at the
blocks of `globals program`, and the value relation of `.tagged n`. The resulting memory
`released` meets `Stores`, still `Keeps` the permissions and the allocation relation with
`source`, and makes the once static `name` warm with `.tagged n`. -/
theorem publish (name : Name) {slotId cellId : Clight.Ident}
    (permissions : Writable program slotId cellId initial)
    (kept : Keeps program initial memory)
    (relation : AllocationStateRelation dispatcherIds (globals program) allocation source memory)
    (related : allocation.ValueRelation (.tagged n) (.long (taggedWord n))) :
    ∃ released, Stores program slotId cellId n memory released ∧
      Keeps program initial released ∧
      AllocationStateRelation dispatcherIds (globals program) allocation source released ∧
      (OnceStatics.mk [(name, slotId, cellId)] (fun _ => .tagged n)).Warm
        program.input (globals program) allocation released := by
  obtain ⟨slot, cell, hs, hc, distinct, ws, wc, wl⟩ := permissions
  have rs : globals program slot := ⟨_, hs⟩
  have rc : globals program cell := ⟨_, hc⟩
  obtain ⟨stored, store⟩ := memory.store_exists_of_validAccess .int64 slot 0
    (.long (taggedWord n)) (by rw [(kept _ rs).2]; exact ws)
  have walk : MarkPersistentMemoryRun program.input [.long (taggedWord n)] stored [] stored :=
    .tail (.scalar (by unfold taggedWord; simp only [UInt64.toNat_ofNat']; omega)) (.refl _ _)
  obtain ⟨published, publish⟩ := stored.store_exists_of_validAccess .int32 cell 0 (.int 1)
    (by rw [Memory.State.validAccess_store store, (kept _ rc).2]; exact wc)
  obtain ⟨released, release⟩ := published.store_exists_of_validAccess .int32 cell 4 (.int 0)
    (by rw [Memory.State.validAccess_store publish, Memory.State.validAccess_store store,
      (kept _ rc).2]; exact wl)
  have read : released.load .int64 slot 0 = some (.long (taggedWord n)) := by
    rw [← (Memory.State.store_agreesAt_of_ne distinct release).load .int64 0,
      ← (Memory.State.store_agreesAt_of_ne distinct publish).load .int64 0,
      Memory.State.load_store_same store,
      OnceStatics.decode_encode_int64_of_object related.representation trivial]
  have warm := (OnceStatics.warm_of_cold (name := name) hs hc rs rc distinct
    related trivial store walk.markPersistentMemory publish release read).1
  refine ⟨released, ⟨slot, cell, stored, published, hs, hc, store, walk, publish, release, read⟩,
    ?_, ((relation.storeReserved rs store).storeReserved rc publish).storeReserved rc release, ?_⟩
  · intro b rb
    constructor
    · unfold Memory.State.validBlock
      rw [Memory.State.nextBlock_store release, Memory.State.nextBlock_store publish,
        Memory.State.nextBlock_store store]
      exact (kept b rb).1
    · intro c i
      rw [Memory.State.validAccess_store release, Memory.State.validAccess_store publish,
        Memory.State.validAccess_store store, (kept _ rb).2]
  · intro e member
    obtain rfl := List.mem_singleton.mp member
    exact warm _ List.mem_cons_self

end TaggedPublication
end CertiLean.EndToEnd.Closing
