/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.InitMem
public import CertiLean.Simulation.Concrete.State

/-!
# No counted constructor object at the initial memory

The constructor correspondence of `AllocationStateRelation` (its field `constructors`,
`EmbeddedConstructorHeapRelation`) asks the block of every source constructor object for
`ConstructorHeaderRelation`, whose field `storage` (`ConstructorStorage`) is either `heap`, freeable
current permission on the bytes of the object (the range that `lean_alloc_ctor` allocates and
`lean_free_small_object` frees), or `persistent`: an uncounted object (`m_rc = 0`) whose block is
readable with a read-only `m_rc` word. CompCert's initial memory has no freeable byte:
`allocateGlobal` drops the permission of each global variable to `globalPermission` (nonempty,
readable or writable) and that of each function block to nonempty. So every constructor object of
a source state related to the initial memory is uncounted, with persistent storage, and no counted
(heap-mode) constructor object is related to it.

## Main statements

* `Global.hasPermission_freeable_of_initialMemory`: no byte of the initial memory has freeable
  current permission.
* `Global.rangePermission_freeable_of_initialMemory`: no nonempty range of it does.
* `ConstructorHeaderRelation.uncounted_of_initialMemory`: a block of the initial memory that
  satisfies the constructor header relation has an uncounted header.
* `AllocationStateRelation.uncounted_of_initialMemory`: every constructor object of a source state
  related to the initial memory is uncounted.
* `AllocationStateRelation.payload_ne_constructor_of_initialMemory`: a source state related to the
  initial memory holds no counted constructor object.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory

/-- Memories with the same permission query on the one-byte range at `offset` have the same
permission at `offset`. -/
theorem hasPermission_eq_of_rangePermission_eq {memory other : State} {kind : PermissionKind}
    {block : Block} {offset : Int} {requested : Permission}
    (same : other.rangePermission kind block offset (offset + 1) requested =
      memory.rangePermission kind block offset (offset + 1) requested) :
    other.hasPermission kind block offset requested =
      memory.hasPermission kind block offset requested := by
  have point : ∀ state : State, state.rangePermission kind block offset (offset + 1) requested =
      state.hasPermission kind block offset requested := by
    intro state
    simp only [State.rangePermission, show (offset + 1 - offset).toNat = 1 by omega, allOffsets,
      Bool.and_true]
  rw [← point, ← point]
  exact same

/-- After `allocate low high`, the new block has every permission on `[low, high)` and none
elsewhere, and every other block keeps its permissions. -/
theorem hasPermission_allocate {memory allocated : State} {low high : Int} {block : Block}
    (allocatedEq : memory.allocate low high = (allocated, block)) (query : Block) (offset : Int)
    (requested : Permission) :
    allocated.hasPermission .current query offset requested =
      if query = memory.nextBlock then decide (low ≤ offset ∧ offset < high)
      else memory.hasPermission .current query offset requested := by
  simp only [State.allocate, Prod.mk.injEq] at allocatedEq
  obtain ⟨rfl, rfl⟩ := allocatedEq
  simp only [State.hasPermission, State.permissionAt, updateBlock]
  by_cases isNew : query = memory.nextBlock
  · by_cases inRange : low ≤ offset ∧ offset < high
    · simp [isNew, inRange]
    · simp [isNew, inRange]
  · simp [isNew]

/-- After `dropPermission block low high permission`, the range `[low, high)` of `block` has
exactly `permission`, and every other byte keeps its permission. -/
theorem hasPermission_dropPermission {memory dropped : State} {block : Block} {low high : Int}
    {permission : Permission}
    (droppedEq : memory.dropPermission block low high permission = some dropped)
    (query : Block) (offset : Int) (requested : Permission) :
    dropped.hasPermission .current query offset requested =
      if query = block ∧ low ≤ offset ∧ offset < high then permission.implies requested
      else memory.hasPermission .current query offset requested := by
  simp only [State.dropPermission] at droppedEq
  split at droppedEq
  · simp only [Option.some.injEq] at droppedEq
    subst dropped
    simp only [State.hasPermission, State.permissionAt]
    by_cases inRange : query = block ∧ low ≤ offset ∧ offset < high
    · simp [inRange]
    · simp [inRange]
  · contradiction

/-- The permission of a global variable is never freeable. -/
theorem globalPermission_implies_freeable (globalVariable : Clight.GlobVar Clight.CType) :
    (globalPermission globalVariable).implies .freeable = false := by
  unfold globalPermission
  split
  · rfl
  · split <;> rfl

/-- Allocating one global keeps a memory without freeable bytes without freeable bytes. -/
theorem hasPermission_freeable_allocateGlobal {environment : Environment} {memory allocated : State}
    {entry : Clight.Ident × Clight.GlobDef}
    (noFreeable : ∀ block offset, memory.hasPermission .current block offset .freeable = false)
    (allocatedEq : allocateGlobal environment memory entry = some allocated) :
    ∀ block offset, allocated.hasPermission .current block offset .freeable = false := by
  intro block offset
  obtain ⟨identifier, definition⟩ := entry
  cases definition with
  | function _ =>
      simp only [allocateGlobal] at allocatedEq
      generalize pairEq : memory.allocate 0 1 = pair at allocatedEq
      obtain ⟨fresh, freshBlock⟩ := pair
      have blockEq : freshBlock = memory.nextBlock := by
        simp only [State.allocate, Prod.mk.injEq] at pairEq
        exact pairEq.2.symm
      simp only at allocatedEq
      rw [hasPermission_dropPermission allocatedEq, hasPermission_allocate pairEq]
      subst blockEq
      by_cases inRange : block = memory.nextBlock ∧ 0 ≤ offset ∧ offset < 1
      · rw [ite_eq_left inRange]
        rfl
      · rw [ite_eq_right inRange]
        by_cases isNew : block = memory.nextBlock
        · rw [ite_eq_left isNew, decide_eq_false_iff_not]
          exact fun range => inRange ⟨isNew, range⟩
        · rw [ite_eq_right isNew]
          exact noFreeable block offset
  | «variable» globalVariable =>
      simp only [allocateGlobal] at allocatedEq
      generalize pairEq : memory.allocate 0 (initDataListSize globalVariable.initializers) =
        pair at allocatedEq
      obtain ⟨fresh, freshBlock⟩ := pair
      have blockEq : freshBlock = memory.nextBlock := by
        simp only [State.allocate, Prod.mk.injEq] at pairEq
        exact pairEq.2.symm
      simp only at allocatedEq
      split at allocatedEq
      · contradiction
      rename_i zeroed zeroedEq
      split at allocatedEq
      · contradiction
      rename_i initialized initializedEq
      rw [hasPermission_dropPermission allocatedEq]
      subst blockEq
      by_cases inRange : block = memory.nextBlock ∧ 0 ≤ offset ∧
          offset < initDataListSize globalVariable.initializers
      · rw [ite_eq_left inRange]
        exact globalPermission_implies_freeable globalVariable
      rw [ite_eq_right inRange, hasPermission_eq_of_rangePermission_eq
          (storeInitDataList_rangePermission initializedEq .current block offset (offset + 1)
            .freeable),
        hasPermission_eq_of_rangePermission_eq
          (storeZeros_rangePermission zeroedEq .current block offset (offset + 1) .freeable),
        hasPermission_allocate pairEq]
      by_cases isNew : block = memory.nextBlock
      · rw [ite_eq_left isNew, decide_eq_false_iff_not]
        exact fun range => inRange ⟨isNew, range⟩
      · rw [ite_eq_right isNew]
        exact noFreeable block offset

/-- Allocating a list of globals keeps a memory without freeable bytes without freeable bytes. -/
theorem hasPermission_freeable_allocateGlobals {environment : Environment} :
    ∀ {memory final : State} {definitions : List (Clight.Ident × Clight.GlobDef)},
      (∀ block offset, memory.hasPermission .current block offset .freeable = false) →
      allocateGlobals environment memory definitions = some final →
      ∀ block offset, final.hasPermission .current block offset .freeable = false
  | memory, final, [], noFreeable, finalEq => by
      simp only [allocateGlobals, Option.some.injEq] at finalEq
      subst finalEq
      exact noFreeable
  | memory, final, entry :: rest, noFreeable, finalEq => by
      simp only [allocateGlobals] at finalEq
      split at finalEq
      · contradiction
      rename_i allocated allocatedEq
      exact hasPermission_freeable_allocateGlobals
        (hasPermission_freeable_allocateGlobal noFreeable allocatedEq) finalEq

/-- **No byte of the initial memory has freeable current permission.** Every global variable ends
with `globalPermission` and every function block with nonempty permission. -/
theorem hasPermission_freeable_of_initialMemory {program : Clight.ProgramInput} {memory : State}
    (initial : initialMemory program = some memory) (block : Block) (offset : Int) :
    memory.hasPermission .current block offset .freeable = false :=
  hasPermission_freeable_allocateGlobals
    (fun _ _ => by simp [State.hasPermission, State.permissionAt, Memory.empty]) initial block
    offset

/-- No nonempty range of the initial memory has freeable current permission. -/
theorem rangePermission_freeable_of_initialMemory {program : Clight.ProgramInput}
    {memory : State} (initial : initialMemory program = some memory) (block : Block)
    {low high : Int} (nonempty : low < high) :
    memory.rangePermission .current block low high .freeable = false := by
  cases range : memory.rangePermission .current block low high .freeable with
  | false => rfl
  | true =>
      have first := (State.rangePermission_eq_true_iff memory .current block low high .freeable
        (by omega)).mp range low (Int.le_refl low) nonempty
      rw [hasPermission_freeable_of_initialMemory initial] at first
      cases first

end CertiLean.CompCert.V318.Concrete.Global

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- **A constructor block of the initial memory is persistent**: the header relation of a block of
the initial memory has an uncounted header. Its storage (`ConstructorStorage`) is not `heap`,
which asks freeable permission on the at least eight bytes of the object, which no byte of the
initial memory has; so it is `persistent`, whose header is uncounted. -/
theorem ConstructorHeaderRelation.uncounted_of_initialMemory {program : Clight.ProgramInput}
    {memory : Memory.State} (initial : Global.initialMemory program = some memory)
    {header : CertiLean.Runtime.Header} {objectFields usizeFields scalarBytes : Nat}
    {block : Block}
    (relation : ConstructorHeaderRelation header objectFields usizeFields scalarBytes memory block) :
    header.references = .uncounted := by
  cases relation.storage with
  | heap freeable =>
      have eight := eight_le_constructorAllocationBytes objectFields usizeFields scalarBytes
      have aligned := constructorAllocationBytes_le_blockBytes objectFields usizeFields scalarBytes
      rw [Global.rangePermission_freeable_of_initialMemory initial block (by omega)] at freeable
      cases freeable
  | persistent uncounted _ _ => exact uncounted

/-- **Every constructor object of a source state related to the initial memory is uncounted**:
the constructor correspondence of `AllocationStateRelation` puts the header relation of the
object at a block of the initial memory (`ConstructorHeaderRelation.uncounted_of_initialMemory`).
-/
theorem AllocationStateRelation.uncounted_of_initialMemory
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State} {memory : Memory.State}
    {program : Clight.ProgramInput}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (initial : Global.initialMemory program = some memory)
    {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    (lookup : source.heap address = some object)
    {objectFields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes) :
    object.header.references = .uncounted :=
  ConstructorHeaderRelation.uncounted_of_initialMemory initial
    (relation.constructors address object objectFields usizeFields scalarBytes lookup
      payload).headerRead

/-- **A source state related to the initial memory holds no counted constructor object** (heap
mode): every constructor object of it is uncounted
(`AllocationStateRelation.uncounted_of_initialMemory`). -/
theorem AllocationStateRelation.payload_ne_constructor_of_initialMemory
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State} {memory : Memory.State}
    {program : Clight.ProgramInput}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (initial : Global.initialMemory program = some memory)
    {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    (lookup : source.heap address = some object)
    (counted : object.header.references ≠ .uncounted)
    (objectFields : List CertiLean.Runtime.Value) (usizeFields : List UInt64)
    (scalarBytes : List UInt8) :
    object.payload ≠ .constructor objectFields usizeFields scalarBytes := fun payload =>
  counted (relation.uncounted_of_initialMemory initial lookup payload)

end CertiLean.CompCert.V318.Concrete.Runtime
