/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.Keeps
public import CertiLean.Source.Claim.ArrayRep

/-!
# The parts of a tie that read the payload of each object at its block

`PayloadPart held counted` says that `held` holds of the payload of every object of the heap at its
block; at `counted = true` only of the objects that have a count. When `held` reads the block
through its contents and permissions, does not read the count word, and holds of every constructor
and every closure (`PayloadReads`), the part has all the laws of the route
(`PayloadPart.routeKeeps`), and it survives a new object at any address and the replacement of an
object by one that it holds of (`PayloadPart.keepsInsert`, `.keepsReplacement`).

`ArraysWritable` is the case of the arrays that have a count: the size word and the slots of each
one are writable at its block. A write into an array in place needs it, and the read tie does not
say it.

All results hold for every program, world, memory and `held`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `PayloadPart held counted`: `held` holds of the payload of every object of the heap at its
block. When `counted = true`, only of the objects whose count is not `uncounted`. -/
def PayloadPart (held : CertiLean.Runtime.Payload → Memory.State → Block → Prop) (counted : Bool)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State) :
    Prop :=
  ∀ address object, state.heap address = some object →
    (counted = true → object.header.references ≠ .uncounted) →
      held object.payload memory (allocation.embedding address)

/-- `held` reads a block through its contents and permissions (`agrees`) and not through its count
word (`count`), and holds of every constructor and every closure. -/
structure PayloadReads (held : CertiLean.Runtime.Payload → Memory.State → Block → Prop) : Prop where
  agrees : ∀ ⦃payload : CertiLean.Runtime.Payload⦄ ⦃memory later : Memory.State⦄ ⦃block : Block⦄,
    held payload memory block → memory.AgreesAt later block → held payload later block
  count : ∀ ⦃payload : CertiLean.Runtime.Payload⦄ ⦃memory later : Memory.State⦄ ⦃block : Block⦄
      ⦃value : Value⦄,
    held payload memory block → memory.store .int32 block 0 value = some later →
      held payload later block
  constructors : ∀ objectFields usizeFields scalarBytes memory block,
    held (.constructor objectFields usizeFields scalarBytes) memory block
  closures : ∀ function arity fixedArgs memory block,
    held (.closure function arity fixedArgs) memory block

namespace PayloadPart

variable {held : CertiLean.Runtime.Payload → Memory.State → Block → Prop} {counted : Bool}

/-- What the part asks of a new object at its block. -/
def Fresh (held : CertiLean.Runtime.Payload → Memory.State → Block → Prop) (counted : Bool)
    (_ : BlockAllocation) (object : CertiLean.Runtime.HeapObject) (memory : Memory.State)
    (block : Block) : Prop :=
  (counted = true → object.header.references ≠ .uncounted) → held object.payload memory block

/-- The part survives a new object that it holds of. -/
theorem keepsInsert : KeepsInsert (Fresh held counted) (PayloadPart held counted) :=
  fun _ _ _ _ _ _ heap_eq isFresh part _ _ found isCounted => by
    rw [heap_eq] at found
    rcases CertiLean.Runtime.Heap.insert_cases found with ⟨rfl, rfl⟩ | old
    · exact isFresh isCounted
    · exact part _ _ old isCounted

/-- The part survives a step that keeps the heap and the blocks of its objects. -/
theorem keepsJump (reads : PayloadReads held) : KeepsJump (PayloadPart held counted) := by
  intro _ _ _ _ _ _ _ _ relation same extension kept part address object found isCounted
  rw [same] at found
  rw [extension.toBlock_eq (relation.heapAddressBelow found)]
  exact reads.agrees (part address object found isCounted) (kept address object found)

/-- The part survives the erasure of an object. -/
theorem keepsErase : KeepsErase (PayloadPart held counted) :=
  fun _ _ part address object found =>
    part address object (CertiLean.Runtime.State.eraseObject_heap_some found).2

/-- The part survives the allocation of an object that it holds of. -/
theorem keepsAllocation (reads : PayloadReads held) :
    KeepsAllocation (Fresh held counted) (PayloadPart held counted) :=
  keepsInsert.keepsAllocation (KeepsJump.up (keepsJump reads))

/-- The part survives the replacement of an object by one that it holds of. -/
theorem keepsReplacement (reads : PayloadReads held) :
    KeepsReplacement (Fresh held counted) (PayloadPart held counted) :=
  keepsInsert.keepsReplacement keepsErase (KeepsJump.up (keepsJump reads))

/-- The part survives a store into the block of an object with the replacement of the object by one
that it holds of there. -/
theorem replaceStore (reads : PayloadReads held) {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory stored : Memory.State} {address : SourceAddress}
    {object replacement : CertiLean.Runtime.HeapObject} {chunk : Clight.MemoryChunk} {offset : Int}
    {value : Value} (part : PayloadPart held counted allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (lookup : state.heap address = some object)
    (store : memory.store chunk (allocation.embedding address) offset value = some stored)
    (isFresh : Fresh held counted allocation replacement stored (allocation.embedding address)) :
    PayloadPart held counted allocation (state.replaceObject address replacement) stored :=
  keepsReplacement reads relation lookup
    (by rw [Memory.State.nextBlock_store store]; exact Nat.le_refl _)
    (fun _ _ different found => Memory.State.store_agreesAt_of_ne
      (fun equal => different (allocation.embedding.injective_below
        (relation.heapAddressBelow found) (relation.heapAddressBelow lookup) equal)) store)
    isFresh part

/-- The part survives a new count of an object with a store of its count word, when an object that
has a count afterwards had one before. -/
theorem recount (reads : PayloadReads held) {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory stored : Memory.State} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} {references : CertiLean.Runtime.RefCount}
    {value : Value} (part : PayloadPart held counted allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (lookup : state.heap address = some object)
    (store : memory.store .int32 (allocation.embedding address) 0 value = some stored)
    (still : references ≠ .uncounted → object.header.references ≠ .uncounted) :
    PayloadPart held counted allocation
      (state.replaceObject address (object.withReferences references)) stored :=
  have old := part _ _ lookup
  replaceStore reads part relation lookup store fun isCounted =>
    reads.count (old fun on => still (isCounted on)) store

/-- The part survives an increment with its count write. -/
theorem keepsIncrementZero (reads : PayloadReads held) :
    KeepsIncrementZero (PayloadPart held counted) := by
  intro _ _ allocation _ _ memory _ _ n _ relation _ step effect part
  cases step with
  | taggedChecked =>
      have same : _ = _ := effect
      subst same
      exact part
  | @heap object address _ _ _ lookup =>
      simp only [IncrementTarget] at effect
      have still : object.header.references.increment n.toNat ≠ .uncounted →
          object.header.references ≠ .uncounted := fun isCounted uncounted =>
        isCounted (by rw [uncounted]; rfl)
      obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := effect
      · exact recount reads part relation lookup stored still
      · have old := part _ _ lookup
        exact keepsReplacement reads relation lookup (Nat.le_refl _)
          (fun _ _ _ _ => Memory.State.AgreesAt.refl _ _)
          (fun isCounted => old fun on => still (isCounted on)) part

/-- The part survives a decrement that is not final, with its count write. -/
theorem keepsDecrement (reads : PayloadReads held) :
    KeepsDecrement (PayloadPart held counted) := by
  intro _ _ allocation _ _ memory _ address _ _ relation step effect part
  cases step with
  | heap lookup decrement =>
      obtain ⟨_, _, _, _, stored⟩ := effect
      refine recount reads part relation lookup stored fun isCounted uncounted => ?_
      rw [uncounted] at decrement
      simp only [CertiLean.Runtime.RefCount.decrementNonfinal, Option.some.injEq] at decrement
      exact isCounted decrement.symm

/-- The part survives the replacement of an object by a constructor, with a store into its block. -/
theorem keepsReplaceStore (reads : PayloadReads held) :
    KeepsReplaceStore (PayloadPart held counted) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ relation lookup _ constructor _ stored part
  obtain ⟨_, _, _, payload⟩ := constructor
  exact replaceStore reads part relation lookup stored fun _ =>
    payload ▸ reads.constructors _ _ _ _ _

/-- The part survives the erasure of an object with a free of its block. -/
theorem keepsRelease (reads : PayloadReads held) : KeepsRelease (PayloadPart held counted) := by
  intro _ _ allocation _ _ _ _ _ _ _ relation lookup freed part other object found isCounted
  obtain ⟨different, old⟩ := CertiLean.Runtime.State.eraseObject_heap_some found
  exact reads.agrees (part other object old isCounted) (Memory.State.free_agreesAt_of_ne
    (fun equal => different (allocation.embedding.injective_below
      (relation.heapAddressBelow old) (relation.heapAddressBelow lookup) equal)) freed)

/-- The part has the laws of the contract line. -/
theorem keeps (reads : PayloadReads held) (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds (PayloadPart held counted) where
  preserve := fun _ _ _ _ _ _ part relation extension preserved =>
    KeepsJumpUp.keepsPreserveTarget (KeepsJump.up (keepsJump reads)) relation extension preserved
      part
  write := by
    intro _ _ _ allocation _ _ _ _ _ _ block _ _ _ _ _ part laterRelation lookup assignment
      address object found isCounted
    have different : allocation.embedding address ≠ block := fun equal =>
      laterRelation.runtime.heapBlock_not_reserved found
        (by rw [equal]; exact laterRelation.localBlock lookup)
    rw [CertiLean.Runtime.State.write_heap] at found
    exact reads.agrees (part address object found isCounted)
      (Memory.assignLocation_agreesAt_of_ne different assignment)
  freeList := by
    intro _ _ _ memory _ _ part relation freedReserved freedEquation address object found isCounted
    exact reads.agrees (part address object found isCounted)
      (memory.freeList_agreesAt_of_blocks_ne (fun range member equal =>
        relation.avoidsReserved address (relation.heapAddressBelow found)
          (by rw [equal]; exact freedReserved range member)) freedEquation)
  heap := fun _ _ _ _ part same address object found => part address object (same ▸ found)
  allocateConstructor := by
    intro _ _ _ state _ _ info fields _ _ part relation extension agreesAt address object found
      isCounted
    by_cases fresh : address = state.next
    · subst fresh
      have allocated :
          (state.allocateConstructor info fields).1.heap state.next = some object := found
      rw [CertiLean.Runtime.State.allocateConstructor_lookup] at allocated
      cases allocated
      exact reads.constructors _ _ _ _ _
    · have old : state.heap address = some object :=
        (CertiLean.Runtime.State.allocate_preserves_lookup state
          (CertiLean.Runtime.HeapObject.initialConstructor info fields) address
          fresh).symm.trans found
      rw [extension.toBlock_eq (relation.heapAddressBelow old)]
      exact reads.agrees (part address object old isCounted) ((agreesAt old).agrees _ rfl)

/-- **The part has the laws of the route**, at every code map. -/
theorem routeKeeps (reads : PayloadReads held) (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Name → Value) : RouteKeeps projectionIds code (PayloadPart held counted) where
  keeps := keeps reads projectionIds
  increment := keepsIncrementZero reads
  replaceStore := keepsReplaceStore reads
  decrement := keepsDecrement reads
  release := keepsRelease reads
  preserveTarget := KeepsJumpUp.keepsPreserveTarget (KeepsJump.up (keepsJump reads))
  closure := (keepsAllocation reads).mono fun _ _ _ _ isFresh _ => by
    obtain ⟨_, _, _, payload, _⟩ := isFresh
    exact payload ▸ reads.closures _ _ _ _ _
  jump := KeepsJump.up (keepsJump reads)
  erase := keepsErase

end PayloadPart

/-! ## The arrays that can be written -/

/-- The size word and the slots of an array are writable at its block (`ArrayWritable`). Nothing is
asked of an object of another kind. -/
def ArrayWrites (payload : CertiLean.Runtime.Payload) (memory : Memory.State) (block : Block) :
    Prop :=
  ∀ size capacity elements, payload = .array size capacity elements →
    CertiLean.Source.Claim.ArrayWritable memory block capacity

/-- The write permission of an array has the conditions of a part: it is one of the block's
permissions, which a store of the count word keeps, and constructors and closures are no arrays. -/
theorem arrayWrites_reads : PayloadReads ArrayWrites where
  agrees := fun _ _ _ _ writes agreement size capacity elements payload => by
    have writable := writes size capacity elements payload
    refine ⟨?_, fun i below => ?_⟩
    · rw [← agreement.validAccess]; exact writable.1
    · rw [← agreement.validAccess]; exact writable.2 i below
  count := fun _ _ _ _ _ writes stored size capacity elements payload => by
    have writable := writes size capacity elements payload
    refine ⟨?_, fun i below => ?_⟩
    · rw [Memory.State.validAccess_store stored]; exact writable.1
    · rw [Memory.State.validAccess_store stored]; exact writable.2 i below
  constructors := fun _ _ _ _ _ => nofun
  closures := fun _ _ _ _ _ => nofun

/-- **Every array that has a count can be written**: the size word and the slots of each one are
writable at its block. An array without a count (`m_rc = 0`) may lie in read-only memory. -/
abbrev ArraysWritable : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
  PayloadPart ArrayWrites true

/-- The write permission of the arrays has the laws of the route, at every code map. -/
theorem ArraysWritable.routeKeeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Name → Value) : RouteKeeps projectionIds code ArraysWritable :=
  PayloadPart.routeKeeps arrayWrites_reads projectionIds code

/-! ## The references that can be written -/

/-- The word `m_value` of a reference is writable at its block. Nothing is asked of an object of
another kind. -/
def RefWrites (payload : CertiLean.Runtime.Payload) (memory : Memory.State) (block : Block) : Prop :=
  ∀ value, payload = .ref value → memory.validAccess .int64 block 8 .writable = true

/-- The write permission of a reference has the conditions of a part, as that of an array. -/
theorem refWrites_reads : PayloadReads RefWrites where
  agrees := fun _ _ _ _ writes agreement value payload => by
    rw [← agreement.validAccess]; exact writes value payload
  count := fun _ _ _ _ _ writes stored value payload => by
    rw [Memory.State.validAccess_store stored]; exact writes value payload
  constructors := fun _ _ _ _ _ => nofun
  closures := fun _ _ _ _ _ => nofun

/-- **Every reference that has a count can be written.** -/
abbrev RefsWritable : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
  PayloadPart RefWrites true

end CertiLean.CompCert.V318.Concrete.Runtime
