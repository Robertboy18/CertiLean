/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent.Simulation
public import CertiLean.Simulation.Concrete.Body.Once.Cold

/-!
# Publishing the result of a cold initializer

The memory side of the cold path of a once cell whose initializer returns an object `target`: the
`.int64` store of `target` at offset 0 of the slot, the walk of `lean_mark_persistent` from it
(`MarkState.coldWalkOffGlobals`, by `MarkState.runOffGlobals`), then the stores of 1 at offset 0
and of 0 at offset 4 of the cell (`MarkState.publishOffGlobals`), after which the slot reads
`target`, `MarkState` holds at the final source state of the source walk and the cell is warm
(`OnceStatics.Warm`, by `OnceStatics.warm_of_cold`). Besides `MarkState` before the stores, the
source walk (`MarkPersistent`) and the relation of `target` to an object value, the premises are
writable access to the three words, distinct reserved slot and cell blocks and no counted object
at a global (`OffGlobals`); stores to reserved blocks keep `MarkState` (`MarkState.storeReserved`).
`MarkState.coldWalk` and `MarkState.publish` are the forms where every global block is reserved.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

open CertiLean.CompCert.V318.Concrete.Laws

/-- A write to a reserved slot, state word or lock cannot change a live
allocation. The input may contain aliases between array elements. -/
theorem MarkState.storeReserved {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {room : Nat}
    {state : CertiLean.Runtime.State} {initialized stored : Memory.State}
    {chunk : Clight.MemoryChunk} {slot : Block} {offset : Int} {target : Value}
    (h : MarkState ids reserved allocation room state initialized)
    (slotReserved : reserved slot)
    (store : initialized.store chunk slot offset target = some stored) :
    MarkState ids reserved allocation room state stored := by
  have agrees : ∀ a o, state.heap a = some o →
      initialized.AgreesAt stored (allocation.embedding a) :=
    fun a _ lookup => Memory.State.store_agreesAt_of_ne
      (fun eq => h.relation.avoidsReserved a (h.relation.heapAddressBelow lookup)
        (eq ▸ slotReserved)) store
  refine ⟨h.relation.storeReserved slotReserved store,
    h.counts.of_agreesAt h.relation (BlockAllocation.Extends.refl _) agrees,
    fun a o lk nz => (h.kinds a o lk nz).ofAgreesAt (agrees a o lk)⟩

/-- Store the result of a cold initializer in its reserved slot, then mark its
reachable objects. The walk preserves every reserved block, including the slot, and
the final state has the same count budget for subsequent calls. -/
theorem MarkState.coldWalkOffGlobals {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {input : Clight.ProgramInput}
    {state final : CertiLean.Runtime.State} {value : SourceValue} {target : Value}
    {room : Nat} {slot : Block} {initialized stored : Memory.State}
    (h : MarkState ids reserved allocation room state initialized)
    (related : allocation.ValueRelation value target)
    (fresh : OffGlobals input allocation state)
    (slotReserved : reserved slot)
    (store : initialized.store .int64 slot 0 target = some stored)
    (source : CertiLean.Runtime.MarkPersistent value state final) :
    ∃ marked, MarkPersistentMemoryRun input [target] stored [] marked ∧
      MarkState ids reserved allocation room final marked ∧
      marked.nextBlock = initialized.nextBlock ∧ stored.PreservesReservedBlocks reserved marked := by
  have storedState := h.storeReserved slotReserved store
  obtain ⟨_, marked, walk, rel, after, kept⟩ :=
    MarkState.runOffGlobals fresh source storedState (.cons related.representation .nil)
  cases rel
  have next := after.relation.targetNext_eq.trans storedState.relation.targetNext_eq.symm
  exact ⟨marked, walk, after, next.trans (Memory.State.nextBlock_store store),
    ⟨by rw [next]; exact Nat.le_refl _, kept⟩⟩

/-- Specialize to programs reserving every global block. -/
theorem MarkState.coldWalk {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {input : Clight.ProgramInput}
    {state final : CertiLean.Runtime.State} {value : SourceValue} {target : Value}
    {room : Nat} {slot : Block} {initialized stored : Memory.State}
    (h : MarkState ids reserved allocation room state initialized)
    (related : allocation.ValueRelation value target)
    (globals : ∀ identifier block, (Global.ofProgram input).findSymbol identifier = some block →
      reserved block)
    (slotReserved : reserved slot)
    (store : initialized.store .int64 slot 0 target = some stored)
    (source : CertiLean.Runtime.MarkPersistent value state final) :
    ∃ marked, MarkPersistentMemoryRun input [target] stored [] marked ∧
      MarkState ids reserved allocation room final marked ∧
      marked.nextBlock = initialized.nextBlock ∧ stored.PreservesReservedBlocks reserved marked :=
  h.coldWalkOffGlobals related (h.offGlobals globals) slotReserved store source

/-- Publish with a mixed table. The slot and lock are reserved, while
static objects can occur as uncounted leaves of the new graph. -/
theorem MarkState.publishOffGlobals {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {input : Clight.ProgramInput}
    {state final : CertiLean.Runtime.State} {value : SourceValue} {target : Value}
    {room : Nat} {slot cell : Block} {initialized : Memory.State}
    {slotIdent cellIdent : Clight.Ident} (name : Lean.Name)
    (h : MarkState ids reserved allocation room state initialized)
    (related : allocation.ValueRelation value target)
    (isObject : CertiLean.Runtime.Value.IsObject value)
    (fresh : OffGlobals input allocation state) (rs : reserved slot) (rc : reserved cell)
    (slotSymbol : (Global.ofProgram input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram input).findSymbol cellIdent = some cell)
    (distinct : slot ≠ cell)
    (writeSlot : initialized.validAccess .int64 slot 0 .writable = true)
    (writeCell : initialized.validAccess .int32 cell 0 .writable = true)
    (writeLock : initialized.validAccess .int32 cell 4 .writable = true)
    (source : CertiLean.Runtime.MarkPersistent value state final) :
    ∃ stored marked published released,
      initialized.store .int64 slot 0 target = some stored ∧
      MarkPersistentMemoryRun input [target] stored [] marked ∧
      marked.store .int32 cell 0 (.int 1) = some published ∧
      published.store .int32 cell 4 (.int 0) = some released ∧
      released.load .int64 slot 0 = some target ∧
      MarkState ids reserved allocation room final released ∧
      (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm input reserved
        allocation released := by
  obtain ⟨stored, store⟩ := initialized.store_exists_of_validAccess _ _ _ target writeSlot
  obtain ⟨marked, walk, after, _, _⟩ := h.coldWalkOffGlobals related fresh rs store source
  have cellKept := walk.markPersistentMemory.agreesAt cellSymbol
  obtain ⟨published, publish⟩ := marked.store_exists_of_validAccess .int32 cell 0 (.int 1)
    (by rw [← cellKept.validAccess, Memory.State.validAccess_store store]; exact writeCell)
  obtain ⟨released, release⟩ := published.store_exists_of_validAccess .int32 cell 4 (.int 0)
    (by rw [Memory.State.validAccess_store publish, ← cellKept.validAccess,
      Memory.State.validAccess_store store]; exact writeLock)
  have read : released.load .int64 slot 0 = some target := by
    rw [← (Memory.State.store_agreesAt_of_ne distinct release).load .int64 0,
      ← (Memory.State.store_agreesAt_of_ne distinct publish).load .int64 0,
      ← (walk.markPersistentMemory.agreesAt slotSymbol).load .int64 0, Memory.State.load_store_same store,
      OnceStatics.decode_encode_int64_of_object related.representation isObject]
  exact ⟨stored, marked, published, released, store, walk, publish, release, read,
    (after.storeReserved rc publish).storeReserved rc release,
    (OnceStatics.warm_of_cold slotSymbol cellSymbol rs rc distinct related isObject store
      walk.markPersistentMemory publish release read).1⟩

/-- Publish a checked initializer result. The slot, publication flag and lock
stores exist from the original access rights. The resulting warm cell returns
the exact target value and retains the complete heap relation. -/
theorem MarkState.publish {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {input : Clight.ProgramInput}
    {state final : CertiLean.Runtime.State} {value : SourceValue} {target : Value}
    {room : Nat} {slot cell : Block} {initialized : Memory.State}
    {slotIdent cellIdent : Clight.Ident} (name : Lean.Name)
    (h : MarkState ids reserved allocation room state initialized)
    (related : allocation.ValueRelation value target)
    (isObject : CertiLean.Runtime.Value.IsObject value)
    (globals : ∀ identifier block, (Global.ofProgram input).findSymbol identifier = some block →
      reserved block)
    (slotSymbol : (Global.ofProgram input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram input).findSymbol cellIdent = some cell)
    (distinct : slot ≠ cell)
    (writeSlot : initialized.validAccess .int64 slot 0 .writable = true)
    (writeCell : initialized.validAccess .int32 cell 0 .writable = true)
    (writeLock : initialized.validAccess .int32 cell 4 .writable = true)
    (source : CertiLean.Runtime.MarkPersistent value state final) :
    ∃ stored marked published released,
      initialized.store .int64 slot 0 target = some stored ∧
      MarkPersistentMemoryRun input [target] stored [] marked ∧
      marked.store .int32 cell 0 (.int 1) = some published ∧
      published.store .int32 cell 4 (.int 0) = some released ∧
      released.load .int64 slot 0 = some target ∧
      MarkState ids reserved allocation room final released ∧
      (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm input reserved
        allocation released :=
  h.publishOffGlobals name related isObject (h.offGlobals globals)
    (globals _ _ slotSymbol) (globals _ _ cellSymbol) slotSymbol cellSymbol distinct
    writeSlot writeCell writeLock source

end CertiLean.Tactic.Certify.ArrayCall
