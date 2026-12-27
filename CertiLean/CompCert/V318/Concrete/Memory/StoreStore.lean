/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteLoad
public import CertiLean.CompCert.V318.Concrete.Memory.StoreLoad

/-!
# A store over a store

* `setCells_setCells`: writing cells over cells of the same length at the same offset leaves the
  second write alone;
* `State.store_store`: a typed store at the place of an earlier store of the same chunk is the
  store from the memory before the earlier one;
* `State.store_store_of_load`: storing back, over an earlier `int32` store, the integer the place
  held before it returns the memory before the earlier store;
* `State.AgreesAt.exists_store`, `State.AgreesAt.store_store_of_load`: the same store from two memories
  that agree at the block, and the store back from a memory that agrees with the earlier store at
  the block, which agrees with the memory before the earlier store there.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Writing `second` over `first` at `start`, of the same length, writes `second` alone. -/
theorem setCells_setCells (first second : List MemValue) (start : Int)
    (contents : Int → MemValue) (length : first.length = second.length) :
    setCells second start (setCells first start contents) = setCells second start contents := by
  funext query
  by_cases before : query < start
  · rw [setCells_of_lt _ _ before, setCells_of_lt _ _ before, setCells_of_lt _ _ before]
  by_cases after : start + Int.ofNat second.length ≤ query
  · have afterFirst : start + Int.ofNat first.length ≤ query := by rw [length]; exact after
    rw [setCells_of_ge _ _ after, setCells_of_ge _ _ afterFirst, setCells_of_ge _ _ after]
  · simp only [Int.ofNat_eq_natCast] at after
    have inside : (query - start).toNat < second.length := by omega
    have shape : query = start + ((query - start).toNat : Nat) := by omega
    rw [shape, setCells_inside _ _ _ _ inside, setCells_inside _ _ _ _ inside]

/-- Updating a block twice keeps the second update. -/
theorem updateBlock_updateBlock {α : Type} (map : Block → α) (block : Block) (first second : α) :
    updateBlock (updateBlock map block first) block second = updateBlock map block second := by
  funext query
  simp only [updateBlock]
  split <;> rfl

/-- **A store over a store.** When `memory` stores `first` to `middle` and `middle` stores
`second` of the same chunk at the same place to `final`, `memory` stores `second` there to
`final`. -/
theorem State.store_store {memory middle final : State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {first second : Value}
    (earlier : memory.store chunk block offset first = some middle)
    (later : middle.store chunk block offset second = some final) :
    memory.store chunk block offset second = some final := by
  simp only [State.store] at earlier later ⊢
  split at earlier
  · rename_i writable
    cases earlier
    simp only [writable, ↓reduceIte]
    split at later
    · cases later
      simp only [updateBlock_updateBlock]
      simp only [updateBlock, ↓reduceIte, setCells_setCells _ _ _ _
        ((encode_length chunk first).trans (encode_length chunk second).symm)]
    · cases later
  · cases earlier

/-- **Storing back over a store.** When the `int32` load at `block` and `offset` of `memory`
reads `.int bits`, `memory` stores another value there to `middle`, and `middle` stores
`.int bits` back to `final`, then `final` is `memory`. -/
theorem State.store_store_of_load {memory middle final : State} {block : Block} {offset : Int}
    {bits : UInt32} {first : Value}
    (loaded : memory.load .int32 block offset = some (.int bits))
    (earlier : memory.store .int32 block offset first = some middle)
    (later : middle.store .int32 block offset (.int bits) = some final) :
    final = memory :=
  State.store_int32_of_load loaded (State.store_store earlier later)

/-- A store at a block where two memories agree: when `right` stores `value` at `block` and
`offset` to `stored`, `left` stores it there to a memory that agrees with `stored` at `block`. -/
theorem State.AgreesAt.exists_store {left right stored : State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value} (agreement : left.AgreesAt right block)
    (storedEquation : right.store chunk block offset value = some stored) :
    ∃ leftStored, left.store chunk block offset value = some leftStored ∧
      leftStored.AgreesAt stored block := by
  simp only [State.store] at storedEquation ⊢
  rw [agreement.validAccess]
  split at storedEquation
  · rename_i writable
    cases storedEquation
    refine ⟨{ left with
        contents := updateBlock left.contents block
          (setCells (encode chunk value) offset (left.contents block)) },
      by simp only [writable, ↓reduceIte], ?_⟩
    exact
      { contents := by
          simp only [updateBlock, ↓reduceIte]
          rw [agreement.contents]
        currentPermission := agreement.currentPermission
        maximumPermission := agreement.maximumPermission }
  · cases storedEquation

/-- **Storing back over a store, at a block where memories agree.** When the `int32` load at
`block` and `offset` of `memory` reads `.int bits`, `memory` stores another value there to
`middle`, `later` agrees with `middle` at `block` and stores `.int bits` back there to `final`,
then `memory` agrees with `final` at `block`. -/
theorem State.AgreesAt.store_store_of_load {memory middle later final : State} {block : Block}
    {offset : Int} {bits : UInt32} {first : Value}
    (loaded : memory.load .int32 block offset = some (.int bits))
    (earlier : memory.store .int32 block offset first = some middle)
    (agreement : middle.AgreesAt later block)
    (restored : later.store .int32 block offset (.int bits) = some final) :
    memory.AgreesAt final block := by
  obtain ⟨back, stored, agrees⟩ := agreement.exists_store restored
  cases State.store_store_of_load loaded earlier stored
  exact agrees

end CertiLean.CompCert.V318.Concrete.Memory
