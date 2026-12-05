/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Contract

/-!
# Satisfiability of the contract of `lean_big_size_t_to_int`

The registry entry `Contract.bigSizeToIntEntry` (Runtime/Contract.lean) states the contract of
`lean_object * lean_big_size_t_to_int(size_t)` (lean.h:1844), the big branch of `lean_nat_to_int`
(lean.h:1879-1889), as the rule `Contract.BigSizeToInt` over the ghost reading of the MPZ objects.
Its result is a fresh block, which the ghost of an entry heap (`MpzGhost.ofHeap`) reads as `none`;
this module gives the ghosts at which the rule has an outcome:

* `MpzGhost.ofWord`: a concrete memory reading of MPZ objects, the unsigned 64-bit word at byte
  offset 8, which every change that preserves the existing blocks keeps
  (`MpzGhost.ofWord_preserved`).
* `Contract.bigSizeToInt_exists`: the satisfiability of the rule at `ofWord`: every memory and
  every word of the domain have an admitted call.
* `MpzGhost.withWord`: the ghost of an entry heap at the blocks of the entry world and `ofWord` at
  every other block, the ghost of the contract route (`contractRuntime`,
  Runtime/Contract/Closing.lean). It ties the entry heap at every memory
  (`MpzGhost.withWord_ties`; `MpzGhost.withWord_mpzTied`, the entry premise of
  `Closing.Input.CalleeEntryReady.contractCallRefinesTied_linked`), has the frame law
  (`MpzGhost.withWord_framed`) and keeps the reading of every existing block under every change
  that preserves the existing blocks (`MpzGhost.withWord_preserved`).
* `Contract.withWord_admits`: at `withWord`, the ghost premise of the contract route holds and the
  rule admits a call on every word of the domain in every memory in which the blocks of the entry
  world are valid.

`ofWord` is a model reading for the satisfiability of the contract, not the layout of the
runtime's `mpz`, which the pinned toolchain does not fix.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

namespace MpzGhost

/--
A concrete memory reading of MPZ objects: the block holds the integer of the unsigned 64-bit
word at byte offset 8, past the 8-byte object header, whose reference count at offset 0 the
generated code writes.
-/
def ofWord : MpzGhost where
  mpzOf memory block :=
    match memory.load .int64 block 8 with
    | some (.long w) => some (w.toNat : Int)
    | _ => none

/-- `ofWord` reads every block that a memory change preserves as before. -/
theorem ofWord_preserved {memory later : Memory.State}
    (preservation : memory.PreservesExistingBlocks later) {block : Block}
    (valid : memory.validBlock block) :
    ofWord.mpzOf later block = ofWord.mpzOf memory block := by
  simp only [ofWord, preservation.load valid .int64 8]

/--
The ghost of the entry heap `heap` through the entry world `allocation` with the word reading at
the other blocks: a block that `allocation` maps reads as `ofHeap allocation heap` (the payload
of its MPZ object, at every memory), every other block reads as `ofWord`.
-/
noncomputable def withWord (allocation : BlockAllocation) (heap : LeanCodegen.Runtime.Heap) :
    MpzGhost where
  mpzOf memory block :=
    open Classical in
    if ∃ address, address < allocation.sourceNext ∧ allocation.embedding address = block then
      (ofHeap allocation heap).mpzOf memory block
    else ofWord.mpzOf memory block

/-- `withWord allocation heap` ties `heap` at every memory. -/
theorem withWord_ties (allocation : BlockAllocation) (heap : LeanCodegen.Runtime.Heap)
    (memory : Memory.State) : (withWord allocation heap).Ties allocation heap memory := by
  intro address object value below found payload
  have mapped :
      ∃ other, other < allocation.sourceNext ∧
        allocation.embedding other = allocation.embedding address :=
    ⟨address, below, rfl⟩
  simp only [withWord, ite_eq_left mapped]
  exact ofHeap_ties allocation heap memory below found payload

/-- `withWord` reads every block that a memory change preserves as before. -/
theorem withWord_preserved {allocation : BlockAllocation} {heap : LeanCodegen.Runtime.Heap}
    {memory later : Memory.State} (preservation : memory.PreservesExistingBlocks later)
    {block : Block} (valid : memory.validBlock block) :
    (withWord allocation heap).mpzOf later block =
      (withWord allocation heap).mpzOf memory block := by
  by_cases mapped :
      ∃ address, address < allocation.sourceNext ∧ allocation.embedding address = block
  · simp only [withWord, ite_eq_left mapped]
    rfl
  · simp only [withWord, ite_eq_right mapped]
    exact ofWord_preserved preservation valid

/--
`withWord` is framed (`MpzGhost.Framed`): it reads a block of the entry world without the memory,
and every other block through the word at offset 8, which depends on that block alone and which a
store of the reference count at the offsets `[0, 4)` leaves unchanged
(`Memory.State.load_store_other_same_block`).
-/
theorem withWord_framed (allocation : BlockAllocation) (heap : LeanCodegen.Runtime.Heap) :
    (withWord allocation heap).Framed where
  agrees := by
    intro memory later block agreement
    by_cases mapped :
        ∃ address, address < allocation.sourceNext ∧ allocation.embedding address = block
    · simp only [withWord, ite_eq_left mapped]
      rfl
    · simp only [withWord, ite_eq_right mapped, ofWord, agreement.load .int64 8]
  count := by
    intro memory later block word stored
    by_cases mapped :
        ∃ address, address < allocation.sourceNext ∧ allocation.embedding address = block
    · simp only [withWord, ite_eq_left mapped]
      rfl
    · simp only [withWord, ite_eq_right mapped, ofWord,
        Memory.State.load_store_other_same_block (readChunk := .int64) (readOffset := 8) stored
          (Or.inl (by decide))]

/--
**Non-vacuity of `MpzTied`.** At every entry world `entry`, entry state `state` and memory
`memory`, the ghost `withWord entry state.heap` is tied at the entry: `entry` extends itself and
the ghost reads every MPZ object of the heap of `state` that `entry` maps, with its payload
(`withWord_ties`).
-/
theorem withWord_mpzTied (entry : BlockAllocation) (state : LeanCodegen.Runtime.State)
    (memory : Memory.State) : MpzTied (withWord entry state.heap) entry entry state memory :=
  ⟨BlockAllocation.Extends.refl entry, withWord_ties entry state.heap memory⟩

end MpzGhost

namespace Contract

/--
Satisfiability of the contract of `lean_big_size_t_to_int`: at the concrete ghost
`MpzGhost.ofWord`, every memory and every word of the contract's domain have an admitted call
(the fresh block of `[0, 16)` with the word stored at offset 8).
-/
theorem bigSizeToInt_exists (memory : Memory.State) {w : UInt64}
    (above : 2 ^ 31 ≤ w.toNat) (below : w.toNat < 2 ^ 63) :
    ∃ result finalMemory, BigSizeToInt MpzGhost.ofWord [.long w] memory result finalMemory := by
  obtain ⟨stored, storedEquation⟩ :=
    (memory.allocate 0 16).1.store_exists_of_validAccess .int64 memory.nextBlock 8 (.long w)
      (memory.allocate_validAccess 0 16 .int64 8 .writable (by decide)
        (by simp [Memory.chunkSize]) (by decide))
  have preservation : memory.PreservesExistingBlocks stored :=
    ((Memory.State.PreservesExistingBlocks.refl memory).allocate 0 16).store
      (by simp [Memory.State.validBlock]) storedEquation
  refine ⟨.pointer memory.nextBlock Offset.zero, stored, w, rfl, above, below, rfl,
    ⟨preservation, ?_, ?_⟩, ?_, fun _ valid => MpzGhost.ofWord_preserved preservation valid⟩
  · unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store storedEquation]
    exact memory.allocate_validBlock_new 0 16
  · rw [Memory.State.nextBlock_store storedEquation]
    rfl
  · simp only [MpzGhost.ofWord, Memory.State.load_store_same storedEquation,
      Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
        (value := .long w) (by rfl) trivial]

/--
**Non-vacuity of the contract route with `lean_big_size_t_to_int`.** For every entry world
`entry` and entry heap `entryHeap`, the ghost `MpzGhost.withWord entry entryHeap` ties the entry
heap at every memory (`MpzGhost.withWord_ties`, which gives the entry premise
`MpzGhost.withWord_mpzTied` of `Closing.Input.CalleeEntryReady.contractCallRefinesTied_linked`),
and in every memory in which the blocks of the entry world are valid the rule of
`lean_big_size_t_to_int` at that ghost admits a call on every word of its domain: the call of
`bigSizeToInt_exists`, whose fresh block lies outside the entry world.
-/
theorem withWord_admits (entry : BlockAllocation) (entryHeap : LeanCodegen.Runtime.Heap) :
    (∀ memory, (MpzGhost.withWord entry entryHeap).Ties entry entryHeap memory) ∧
      ∀ (memory : Memory.State),
        (∀ ⦃address : SourceAddress⦄, address < entry.sourceNext →
          memory.validBlock (entry.embedding address)) →
        ∀ {w : UInt64}, 2 ^ 31 ≤ w.toNat → w.toNat < 2 ^ 63 →
          ∃ result finalMemory,
            BigSizeToInt (MpzGhost.withWord entry entryHeap) [.long w] memory result
              finalMemory := by
  refine ⟨MpzGhost.withWord_ties entry entryHeap, fun memory valid w above below => ?_⟩
  obtain ⟨result, finalMemory, w', same, above', below', resultEq, allocation, fresh, -⟩ :=
    bigSizeToInt_exists memory above below
  refine ⟨result, finalMemory, w', same, above', below', resultEq, allocation, ?_,
    fun _ old => MpzGhost.withWord_preserved allocation.preservesExistingBlocks old⟩
  have outside :
      ¬ ∃ address, address < entry.sourceNext ∧ entry.embedding address = memory.nextBlock := by
    rintro ⟨address, below, mapped⟩
    have stale := valid below
    rw [mapped] at stale
    exact Nat.lt_irrefl _ stale
  simp only [MpzGhost.withWord, ite_eq_right outside]
  exact fresh

end Contract

end LeanCodegen.CompCert.V318.Concrete.Runtime
