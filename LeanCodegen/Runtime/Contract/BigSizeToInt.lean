/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Contract

/-!
# Model ghosts for the allocating contracts and the ghost of the contract route

The registry entry `Contract.bigSizeToIntEntry` (Runtime/Contract.lean) states the contract of
`lean_object * lean_big_size_t_to_int(size_t)` (lean.h:1844), the big branch of `lean_nat_to_int`
(lean.h:1879-1889), as the rule `Contract.BigSizeToInt` over the ghost reading of the MPZ objects,
and the contracts of the runtime functions that return a new `Nat` or `Int` object
(`Contract.NatArith`, `Contract.IntArith`) are premises of the same kind. Their results are fresh
blocks, which the ghost of an entry heap (`MpzGhost.ofHeap`) reads as `none`; this module gives the
ghosts at which they have an outcome:

* `MpzGhost.ofWord`: a concrete memory reading of MPZ objects, the unsigned 64-bit word at byte
  offset 8, which every change that preserves the existing blocks keeps
  (`MpzGhost.ofWord_preserved`).
* `Contract.bigSizeToInt_exists`: the satisfiability of the rule at `ofWord`: every memory and
  every word of the domain have an admitted call.
* `MpzGhost.ofExtent`: a block whose maximum permissions are those of an allocation on
  `[0, 16 + code i)` (`extent i`, `code` an injection of `Int` into the natural numbers) holds
  `i`. Unlike `ofWord` it reads every integer. It has the frame law (`ofExtent_framed`) and keeps
  the reading of every block that a memory change preserves (`ofExtent_preserved`) or a store
  (`ofExtent_store`).
* `Contract.Allocates ghost memory i result finalMemory`: the outcome of a runtime function that
  returns `i` as one fresh MPZ object: a pointer at offset zero to the fresh block
  `memory.nextBlock`, the memory changed only by allocating it (`ObjectAllocationMemory`), the
  ghost reading `i` there and every existing block as before. `Contract.allocates_exists`: at
  `ofExtent`, every memory and every integer have one, the allocation on `[0, 16 + code i)`.
* `MpzGhost.withWord`: the ghost of an entry heap at the blocks of the entry world and, at every
  other block, `ofExtent`, or `ofWord` where `ofExtent` reads nothing; the ghost of the contract
  route (`contractRuntime`,
  Runtime/Contract/Closing.lean). It ties the entry heap at every memory
  (`MpzGhost.withWord_ties`; `MpzGhost.withWord_mpzTied`, the entry premise of
  `Closing.Input.CalleeEntryReady.contractCallRefinesTied_linked`), has the frame law
  (`MpzGhost.withWord_framed`) and keeps the reading of every existing block under every change
  that preserves the existing blocks (`MpzGhost.withWord_preserved`).
* `Contract.withWord_allocates`: at `withWord`, from every memory in which the blocks of the entry
  world are valid, every integer has an outcome of `Allocates`, the one of `allocates_exists`.
* `Contract.withWord_admits`: at `withWord`, the ghost premise of the contract route holds and the
  rule admits a call on every word of the domain in every memory in which the blocks of the entry
  world are valid.

`ofWord` and `ofExtent` are model readings for the satisfiability of the contracts, not the layout
of the runtime's `mpz`, which the pinned toolchain does not fix.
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

/-- An injection of the integers into the natural numbers, as integers: `2 i` for `0 ≤ i` and
`-2 i - 1` below. -/
def code (i : Int) : Int :=
  if 0 ≤ i then 2 * i else -2 * i - 1

/-- The maximum permissions of a block allocated on `[0, 16 + code i)`. -/
def extent (i : Int) : Int → Option Memory.Permission :=
  fun offset => if 0 ≤ offset ∧ offset < 16 + code i then some .freeable else none

/-- Two extents with the same permissions are those of one integer. -/
theorem extent_inj {i j : Int} (same : extent i = extent j) : i = j := by
  have atI := congrFun same (16 + code i)
  have atJ := congrFun same (16 + code j)
  have nonneg : ∀ k, 0 ≤ code k := fun k => by unfold code; split <;> omega
  have ci := nonneg i
  have cj := nonneg j
  simp only [extent] at atI atJ
  have codes : code i = code j := by
    rcases Int.lt_trichotomy (code i) (code j) with lt | same | lt
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at atI
      cases atI
    · exact same
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)] at atJ
      cases atJ
  unfold code at codes
  split at codes <;> split at codes <;> omega

/-- The integer whose extent the permissions `permissions` of a block are, if any. -/
noncomputable def extentOf (permissions : Int → Option Memory.Permission) : Option Int :=
  open Classical in
  if h : ∃ i : Int, permissions = extent i then some h.choose else none

/--
A model reading of MPZ objects for the satisfiability of the allocating contracts: a block whose
maximum permissions are those of an allocation on `[0, 16 + code i)` (`extent i`) holds `i`.
Unlike `ofWord`, it reads every integer, and a store, which keeps the permissions, keeps it.
-/
noncomputable def ofExtent : MpzGhost where
  mpzOf memory block := extentOf (memory.maximumPermission block)

/-- `ofExtent` reads `i` at a block with the permissions of `extent i`. -/
theorem ofExtent_of_extent {memory : Memory.State} {block : Block} {i : Int}
    (permissions : memory.maximumPermission block = extent i) :
    ofExtent.mpzOf memory block = some i := by
  have found : ∃ j : Int, memory.maximumPermission block = extent j := ⟨i, permissions⟩
  simp only [ofExtent, extentOf, dite_eq_left found]
  rw [extent_inj (found.choose_spec.symm.trans permissions)]

/-- `ofExtent` reads `i` at the block of an allocation on `[0, 16 + code i)`. -/
theorem ofExtent_allocate (memory : Memory.State) (i : Int) :
    ofExtent.mpzOf (memory.allocate 0 (16 + code i)).1 memory.nextBlock = some i := by
  apply ofExtent_of_extent
  funext offset
  simp [Memory.State.allocate, Memory.updateBlock, extent]

/-- A change that keeps the maximum permissions of a block keeps its `ofExtent` reading. -/
theorem ofExtent_of_permissions {memory later : Memory.State} {block : Block}
    (same : later.maximumPermission block = memory.maximumPermission block) :
    ofExtent.mpzOf later block = ofExtent.mpzOf memory block := by
  simp only [ofExtent, same]

/-- `ofExtent` has the frame law: it reads the permissions of the block alone, which a store
keeps. -/
theorem ofExtent_framed : ofExtent.Framed where
  agrees := fun _ _ _ agreement => ofExtent_of_permissions agreement.maximumPermission.symm
  count := fun memory later block word stored => by
    apply ofExtent_of_permissions
    unfold Memory.State.store at stored
    split at stored
    · cases stored
      rfl
    · cases stored

/-- `ofExtent` reads every block that a memory change preserves as before. -/
theorem ofExtent_preserved {memory later : Memory.State}
    (preservation : memory.PreservesExistingBlocks later) {block : Block}
    (valid : memory.validBlock block) :
    ofExtent.mpzOf later block = ofExtent.mpzOf memory block :=
  ofExtent_of_permissions (preservation.agrees block valid).maximumPermission.symm

/-- `ofExtent` reads every block after a store as before: a store keeps the permissions. -/
theorem ofExtent_store {memory later : Memory.State} {chunk : Clight.MemoryChunk} {block : Block}
    {offset : Int} {value : Value} (stored : memory.store chunk block offset value = some later)
    (other : Block) : ofExtent.mpzOf later other = ofExtent.mpzOf memory other := by
  apply ofExtent_of_permissions
  unfold Memory.State.store at stored
  split at stored
  · cases stored
    rfl
  · cases stored

/--
The ghost of the entry heap `heap` through the entry world `allocation` with the model readings
at the other blocks: a block that `allocation` maps reads as `ofHeap allocation heap` (the payload
of its MPZ object, at every memory), every other block reads as `ofExtent`, or as `ofWord` where
`ofExtent` reads nothing.
-/
noncomputable def withWord (allocation : BlockAllocation) (heap : LeanCodegen.Runtime.Heap) :
    MpzGhost where
  mpzOf memory block :=
    open Classical in
    if ∃ address, address < allocation.sourceNext ∧ allocation.embedding address = block then
      (ofHeap allocation heap).mpzOf memory block
    else (ofExtent.mpzOf memory block).or (ofWord.mpzOf memory block)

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
  · simp only [withWord, ite_eq_right mapped, ofExtent_preserved preservation valid,
      ofWord_preserved preservation valid]

/--
`withWord` is framed (`MpzGhost.Framed`): it reads a block of the entry world without the memory,
and every other block through its permissions (`ofExtent_framed`) and the word at offset 8, which
depend on that block alone and which a store of the reference count at the offsets `[0, 4)` leaves
unchanged (`Memory.State.load_store_other_same_block`).
-/
theorem withWord_framed (allocation : BlockAllocation) (heap : LeanCodegen.Runtime.Heap) :
    (withWord allocation heap).Framed where
  agrees := by
    intro memory later block agreement
    by_cases mapped :
        ∃ address, address < allocation.sourceNext ∧ allocation.embedding address = block
    · simp only [withWord, ite_eq_left mapped]
      rfl
    · simp only [withWord, ite_eq_right mapped, ofExtent_framed.agrees agreement]
      simp only [ofWord, agreement.load .int64 8]
  count := by
    intro memory later block word stored
    by_cases mapped :
        ∃ address, address < allocation.sourceNext ∧ allocation.embedding address = block
    · simp only [withWord, ite_eq_left mapped]
      rfl
    · simp only [withWord, ite_eq_right mapped, ofExtent_framed.count stored]
      simp only [ofWord,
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
The outcome `result`, `finalMemory` of a runtime function that returns the integer `i` from
`memory` as one fresh MPZ object: a pointer at offset zero to the fresh block `memory.nextBlock`,
the memory changed only by allocating it (`ObjectAllocationMemory`), the ghost reading `i` there
and every existing block as before.
-/
def Allocates (ghost : MpzGhost) (memory : Memory.State) (i : Int) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  result = .pointer memory.nextBlock Offset.zero ∧ ObjectAllocationMemory memory finalMemory ∧
    ghost.mpzOf finalMemory memory.nextBlock = some i ∧
    ∀ ⦃block : Block⦄, memory.validBlock block →
      ghost.mpzOf finalMemory block = ghost.mpzOf memory block

/-- At `MpzGhost.ofExtent`, every memory and every integer have an outcome of `Allocates`: the
allocation on `[0, 16 + code i)`. -/
theorem allocates_exists (memory : Memory.State) (i : Int) :
    ∃ result finalMemory, Allocates MpzGhost.ofExtent memory i result finalMemory := by
  have preservation : memory.PreservesExistingBlocks (memory.allocate 0 (16 + MpzGhost.code i)).1 :=
    (Memory.State.PreservesExistingBlocks.refl memory).allocate 0 _
  exact ⟨_, _, rfl, ⟨preservation, memory.allocate_validBlock_new 0 _, rfl⟩,
    MpzGhost.ofExtent_allocate memory i,
    fun _ valid => MpzGhost.ofExtent_preserved preservation valid⟩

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
At `MpzGhost.withWord entry entryHeap`, from every memory in which the blocks of the entry world
are valid, every integer has an outcome of `Allocates`: the allocation of `allocates_exists`, whose
fresh block lies outside the entry world and which `ofExtent` reads.
-/
theorem withWord_allocates {entry : BlockAllocation} {entryHeap : LeanCodegen.Runtime.Heap}
    {memory : Memory.State}
    (valid : ∀ ⦃address : SourceAddress⦄, address < entry.sourceNext →
      memory.validBlock (entry.embedding address)) (i : Int) :
    ∃ result finalMemory,
      Allocates (MpzGhost.withWord entry entryHeap) memory i result finalMemory := by
  obtain ⟨result, finalMemory, resultEq, allocation, fresh, -⟩ := allocates_exists memory i
  refine ⟨result, finalMemory, resultEq, allocation, ?_,
    fun _ old => MpzGhost.withWord_preserved allocation.preservesExistingBlocks old⟩
  have outside :
      ¬ ∃ address, address < entry.sourceNext ∧ entry.embedding address = memory.nextBlock := by
    rintro ⟨address, below, mapped⟩
    have stale := valid below
    rw [mapped] at stale
    exact Nat.lt_irrefl _ stale
  simp only [MpzGhost.withWord, ite_eq_right outside]
  rw [fresh]
  rfl

/--
**Non-vacuity of the contract route with `lean_big_size_t_to_int`.** For every entry world
`entry` and entry heap `entryHeap`, the ghost `MpzGhost.withWord entry entryHeap` ties the entry
heap at every memory (`MpzGhost.withWord_ties`, which gives the entry premise
`MpzGhost.withWord_mpzTied` of `Closing.Input.CalleeEntryReady.contractCallRefinesTied_linked`),
and in every memory in which the blocks of the entry world are valid the rule of
`lean_big_size_t_to_int` at that ghost admits a call on every word of its domain: the allocation
of `withWord_allocates`.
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
  obtain ⟨result, finalMemory, resultEq, allocation, fresh, preserved⟩ :=
    withWord_allocates (entryHeap := entryHeap) valid (w.toNat : Int)
  exact ⟨result, finalMemory, w, rfl, above, below, resultEq, allocation, fresh, preserved⟩

end Contract

end LeanCodegen.CompCert.V318.Concrete.Runtime
