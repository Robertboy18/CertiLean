/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Scalar.Append
public import CertiLean.Contract.Scalar.Reserve
public import CertiLean.Contract.TypedCopy

/-!
# The buffer copy inside `lean_copy_sarray`

Before releasing the old array the runtime allocates an unmarked scalar
array, copies the initialized prefix with `memcpy` and retains the requested
capacity. These proofs use the cells of the actual source, including the
empty range. The spare capacity is never read.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim (arrayDataOffset)
open CertiLean.Source.Model (ScalarKind)

variable {k : ScalarKind} {m body out : Memory.State} {src dst : Block}
  {n cap : Nat} {xs : List k.Element}

/-- A larger element index never precedes a smaller one. -/
theorem stride (k : ScalarKind) {i j : Nat} (le : i ≤ j) : k.offset i ≤ k.offset j := by
  cases k <;> simp only [ScalarKind.offset] <;> omega

/-- A cell starts immediately after its predecessor's last byte. -/
theorem succ_offset (k : ScalarKind) (i : Nat) :
    k.offset (i + 1) = k.offset i + Memory.chunkSize k.chunk := by
  cases k <;> simp only [ScalarKind.offset, Memory.chunkSize] <;> omega

/-- The element alignment follows from the data offset and stride. -/
theorem aligned (k : ScalarKind) (i : Nat) :
    Memory.aligned k.chunk ((arrayDataOffset : Int) + k.offset i) = true := by
  cases k <;> simp [Memory.aligned, Memory.chunkAlignment, ScalarKind.offset, arrayDataOffset]

/-- The individual typed loads imply the existence of one contiguous
read of the initialized prefix. No capacity beyond it is required. -/
theorem read_prefix (old : k.rep.holds m xs (.pointer src Offset.zero)) (inside : n ≤ xs.length) :
    ∃ cells, m.loadBytes src arrayDataOffset (k.offset n : Int) = some cells := by
  obtain ⟨_, same, -, -, data⟩ := old
  cases (Value.pointer.inj same).1
  induction n with
  | zero =>
    cases k <;> exact ⟨[], rfl⟩
  | succ i ih =>
    obtain ⟨_, first⟩ := ih (by omega)
    obtain ⟨_, next, _⟩ := Memory.State.cells_of_load
      (data i _ (List.getElem?_eq_getElem (by omega)))
    rw [succ_offset]
    rw [show Int.ofNat (arrayDataOffset + k.offset i) =
      (arrayDataOffset : Int) + k.offset i by simp] at next
    exact ⟨_, Memory.State.loadBytes_append first next⟩

/-- A copy that fills the new block reproduces each typed read of its
source. The size is read from the destination's existing header. -/
theorem copied {cells : List Memory.MemValue}
    (old : k.rep.holds m xs (.pointer src Offset.zero))
    (read : m.loadBytes src arrayDataOffset (k.offset xs.length : Int) = some cells)
    (stored : body.storeBytes dst arrayDataOffset cells = some out)
    (size : body.load .int64 dst 8 = some (.long (UInt64.ofNat xs.length))) :
    k.rep.holds out xs (.pointer dst Offset.zero) := by
  obtain ⟨_, same, fits, -, data⟩ := old
  cases (Value.pointer.inj same).1
  have written := Memory.State.loadBytes_storeBytes_same stored
  rw [Memory.State.length_of_loadBytes read] at written
  refine ⟨_, rfl, fits, (Memory.State.load_storeBytes_of_le stored (by decide)).trans size,
    fun i y at_i => ?_⟩
  have room := stride k (List.getElem?_eq_some_iff.mp at_i).1
  rw [succ_offset] at room
  have input := data i y at_i
  simp only [Int.ofNat_eq_natCast, Int.natCast_add] at input ⊢
  exact Memory.State.load_in_copy read written room input (aligned k i)

/-- Writing the payload leaves all five metadata words and the block's
permissions intact. -/
theorem layout_copy {cells : List Memory.MemValue}
    (before : ScalarReserve.Layout k body dst n cap)
    (stored : body.storeBytes dst arrayDataOffset cells = some out) :
    ScalarReserve.Layout k out dst n cap := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold DecRef.CountAt
    rw [Memory.State.load_storeBytes_of_le stored (by decide)]
    exact before.count
  · exact (Memory.State.load_storeBytes_of_le stored (by decide)).trans before.tag
  · exact (Memory.State.load_storeBytes_of_le stored (by decide)).trans before.capacity
  · exact (Memory.State.load_storeBytes_of_le stored (by decide)).trans before.allocation
  · rw [Memory.State.rangePermission_storeBytes stored]
    exact before.free
  · rw [Memory.State.rangePermission_storeBytes stored]
    exact before.write
  · exact (Memory.State.load_storeBytes_of_le stored (by decide)).trans before.size

/-- The allocation, read and write of `lean_copy_sarray` before `lean_dec`.
The source block exists before allocation and so differs from the destination. -/
structure Copy (k : ScalarKind) (m : Memory.State) (src : Block) (n cap : Nat)
    (out : Memory.State) : Prop where
  live : m.validBlock src
  fits : arrayDataOffset + k.offset cap < UInt64.size
  room : n ≤ cap
  run : ∃ body cells, ScalarReserve.Stores k m n cap body ∧
    body.loadBytes src arrayDataOffset (k.offset n : Int) = some cells ∧
    body.storeBytes m.nextBlock arrayDataOffset cells = some out

/-- Every readable input with a sufficiently large, representable requested
capacity admits the allocation and the complete byte copy. -/
theorem copy (live : m.validBlock src) (old : k.rep.holds m xs (.pointer src Offset.zero))
    (room : xs.length ≤ cap) (fits : arrayDataOffset + k.offset cap < UInt64.size) :
    ∃ out, Copy k m src xs.length cap out := by
  obtain ⟨body, built⟩ := ScalarReserve.allocate k m xs.length cap
  obtain ⟨cells, read⟩ := read_prefix old (Nat.le_refl _)
  have write : body.rangePermission .current m.nextBlock arrayDataOffset
      ((arrayDataOffset : Int) + Int.ofNat cells.length) .writable = true := by
    rw [Memory.State.length_of_loadBytes read]
    have le := stride k room
    apply body.rangePermission_of_subrange .current m.nextBlock _ _ _ _ .writable
      built.layout.write <;> simp [arrayDataOffset] <;> omega
  obtain ⟨out, written⟩ := body.storeBytes_exists_of_rangePermission _ _ _ write
  rw [built.frame.2.loadBytes live] at read
  exact ⟨out, live, fits, room, body, cells, built, read, written⟩

/-- The new array is exclusive, has capacity `cap` and has the old contents.
All earlier blocks agree up to the point where `lean_dec` releases the source. -/
theorem Copy.result (old : k.rep.holds m xs (.pointer src Offset.zero))
    (step : Copy k m src xs.length cap out) :
    out.nextBlock = FrontendHelpers.positiveSucc m.nextBlock ∧
    m.PreservesExistingBlocks out ∧ ScalarReserve.Layout k out m.nextBlock xs.length cap ∧
    k.rep.holds out xs (.pointer m.nextBlock Offset.zero) := by
  obtain ⟨live, -, -, _, _, built, read, stored⟩ := step
  obtain ⟨frontier, preserved⟩ := built.frame
  rw [← preserved.loadBytes live] at read
  refine ⟨(Memory.State.nextBlock_storeBytes stored).trans frontier,
    preserved.storeBytes ?_ stored, layout_copy built.layout stored,
    copied old read stored built.layout.size⟩
  simp [Memory.State.validBlock]

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray
