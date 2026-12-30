/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Laws
public import CertiLean.Runtime.Concrete.Value

/-! # Temporary argument arrays for boxed entries

An array of Lean objects on the LP64 target occupies one word per
argument. This file treats a word as either a tagged scalar or a pointer.
The construction allocates one fresh block and stores its words in order.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ArgumentArray

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- Byte address of the word at an index, or the extent of the preceding words. -/
def bytes (index : Nat) : Int := 8 * (index : Int)

/-- Store the first `count` arguments from left to right. -/
def write (memory : Memory.State) (block : Block) (values : Nat → Value) :
    Nat → Option Memory.State
  | 0 => some memory
  | n + 1 => do
    let previous ← write memory block values n
    previous.store .int64 block (bytes n) (values n)

/-- Allocate and fill the block passed to the wrapper. -/
def prepare (memory : Memory.State) (values : Nat → Value) (count : Nat) :
    Option Memory.State :=
  write (memory.allocate 0 (bytes count)).1 memory.nextBlock values count

/-- Facts kept throughout initialization. The prefix already written is
readable, and the unused part remains writable. -/
structure Prefix (memory : Memory.State) (values : Nat → Value) (count written : Nat)
    (current : Memory.State) : Prop where
  preserve : memory.PreservesExistingBlocks current
  valid : current.validBlock memory.nextBlock
  free : current.rangePermission .current memory.nextBlock 0 (bytes count) .freeable = true
  writable : ∀ i < count, current.validAccess .int64 memory.nextBlock (bytes i) .writable = true
  read : ∀ i < written, current.load .int64 memory.nextBlock (bytes i) = some (values i)

private theorem fresh (memory : Memory.State) : ¬ memory.validBlock memory.nextBlock :=
  fun old => memory.validBlock_ne_nextBlock _ old rfl

/-- Every aligned word in the newly allocated block is available. -/
theorem start (memory : Memory.State) (values : Nat → Value) (count : Nat) :
    Prefix memory values count 0 (memory.allocate 0 (bytes count)).1 where
  preserve := (Memory.State.PreservesExistingBlocks.refl memory).allocate _ _
  valid := memory.allocate_validBlock_new _ _
  free := memory.allocate_rangePermission _ _ _
  writable := by
    intro i below
    apply Memory.State.allocate_validAccess
    · unfold bytes
      omega
    · change bytes i + 8 ≤ bytes count
      unfold bytes
      omega
    · simp [Memory.aligned, Memory.chunkAlignment, bytes]
  read := fun i below => absurd below (Nat.not_lt_zero i)

/-- A store at the end of a prefix preserves all its earlier words. -/
theorem Prefix.next {memory current after : Memory.State} {values : Nat → Value}
    {count n : Nat} (before : Prefix memory values count n current)
    (word : Scalar.CanonicalFor (.pointer .void {}) (values n))
    (stored : current.store .int64 memory.nextBlock (bytes n) (values n) = some after) :
    Prefix memory values count (n + 1) after where
  preserve := before.preserve.store (fresh memory) stored
  valid := by
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store stored]
    exact before.valid
  free := (Memory.State.rangePermission_store stored _ _ _ _ _).trans before.free
  writable := fun i below =>
    (Memory.State.validAccess_store stored _ _ _ _).trans (before.writable i below)
  read := by
    intro i below
    by_cases last : i = n
    · subst i
      rw [Memory.State.load_store_same stored, Memory.decode_encode_of_canonical
        (type := .pointer .void {}) rfl word]
    have disjoint : bytes i + Int.ofNat (Memory.chunkSize .int64) ≤ bytes n := by
      change bytes i + 8 ≤ bytes n
      unfold bytes
      omega
    rw [Memory.State.load_store_other_same_block stored (Or.inr disjoint)]
    exact before.read i (by omega)

/-- A block large enough for `count` words can be filled up to any prefix. -/
theorem exists_prefix (memory : Memory.State) (values : Nat → Value) (count : Nat)
    (words : ∀ i < count, Scalar.CanonicalFor (.pointer .void {}) (values i))
    (n : Nat) (below : n ≤ count) :
    ∃ current,
      write (memory.allocate 0 (bytes count)).1 memory.nextBlock values n = some current ∧
        Prefix memory values count n current := by
  induction n with
  | zero => exact ⟨_, rfl, start memory values count⟩
  | succ n ih =>
    obtain ⟨previous, filled, before⟩ := ih (by omega)
    obtain ⟨after, stored⟩ :=
      previous.store_exists_of_validAccess .int64 memory.nextBlock (bytes n) (values n)
        (before.writable n below)
    exact ⟨after, by simp [write, filled, stored], before.next (words n below) stored⟩

/-- Preparing the array succeeds and gives the exact argument at every index. -/
theorem exists_prepared (memory : Memory.State) (values : Nat → Value) (count : Nat)
    (words : ∀ i < count, Scalar.CanonicalFor (.pointer .void {}) (values i)) :
    ∃ current, prepare memory values count = some current ∧
      Prefix memory values count count current :=
  exists_prefix memory values count words count (Nat.le_refl count)

/-- The temporary block can be freed, preserving every old block. -/
theorem Prefix.release {memory current : Memory.State} {values : Nat → Value}
    {count n : Nat} (ready : Prefix memory values count n current) :
    ∃ freed, current.free memory.nextBlock 0 (bytes count) = some freed ∧
      memory.PreservesExistingBlocks freed := by
  obtain ⟨freed, released⟩ := current.free_exists_of_rangePermission _ _ _ ready.free
  refine ⟨freed, released, ready.preserve.freeList
    (ranges := [(memory.nextBlock, 0, bytes count)]) ?_ ?_⟩
  · rintro range member
    obtain rfl := List.mem_singleton.mp member
    exact fresh memory
  · simp [Memory.State.freeList, released]

/-- Memory extension, for example allocating and filling fresh locals of the
wrapper, preserves both the values and permissions of the temporary block. -/
theorem Prefix.extend {memory current later : Memory.State} {values : Nat → Value}
    {count n : Nat} (ready : Prefix memory values count n current)
    (preservation : current.PreservesExistingBlocks later) :
    Prefix memory values count n later where
  preserve := ready.preserve.trans preservation
  valid := preservation.validBlock ready.valid
  free := ((preservation.agrees _ ready.valid).rangePermission _ _ _ _).symm.trans ready.free
  writable := fun i below =>
    ((preservation.agrees _ ready.valid).validAccess _ _ _).symm.trans (ready.writable i below)
  read := fun i below => (preservation.load ready.valid _ _).symm.trans (ready.read i below)

private theorem offset {count i : Nat} (fits : 8 * count ≤ 2 ^ 64) (below : i < count) :
    Int.ofNat (Offset.ofInt (bytes i)).toNat = bytes i := by
  have address : bytes i = Int.ofNat (8 * i) := by simp [bytes]
  have bound : 8 * i < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left below (by decide)) fits
  rw [address, Offset.ofInt_natCast, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound]

/-- The actual subscript used by the generated unpacking prefix reads the
stored word. The explicit bound prevents address wraparound. -/
theorem Prefix.dereference {memory current : Memory.State} {values : Nat → Value}
    {count : Nat} (ready : Prefix memory values count count current)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (fits : 8 * count ≤ 2 ^ 64) (i : Nat) (below : i < count) :
    let model := clightModel program runtime
    let element := ToClight.pointerType LP64ClightContext.context.leanObjectType
    model.dereference element current memory.nextBlock
      (boxedArgumentElementOffset model element Offset.zero i) model.fullBitfield (values i) := by
  change Memory.dereferenceLocation (ToClight.pointerType LP64ClightContext.context.leanObjectType)
    current memory.nextBlock (Offset.add Offset.zero (Offset.ofInt (bytes i))) .full =
      some (values i)
  have access :
      accessMode (ToClight.pointerType LP64ClightContext.context.leanObjectType) =
        .byValue .int64 :=
    rfl
  simp only [Memory.dereferenceLocation, Offset.zero_add, Memory.State.loadPointer_eq, access,
    offset fits below]
  exact ready.read i below

/-- Concrete preparation applies to any list of represented Lean objects,
including tagged scalars as well as heap pointers. -/
theorem exists_represented {source : Nat → SourceValue} {values : Nat → Value}
    {blocks : SourceAddress → Block} (memory : Memory.State) (count : Nat)
    (relation : ∀ i < count, ValueRelation blocks (source i) (values i))
    (objects : ∀ i < count, CertiLean.Runtime.Value.IsObject (source i)) :
    ∃ current, prepare memory values count = some current ∧
      Prefix memory values count count current :=
  exists_prepared memory values count fun i below =>
    (relation i below).canonicalFor_objectPointer (objects i below) .void {}

end CertiLean.CompCert.V318.Concrete.Runtime.ArgumentArray
