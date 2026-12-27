/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteRange

/-!
# Joining adjacent byte ranges

The converse of the sub-range reads of `Memory.ByteRange`, for every block, offset and count:

* `getCells_append`: a read of `count + extra` cells is the read of `count` cells followed by the
  read of `extra` cells after them;
* `State.rangePermission_union`: a permission on `[low, middle)` and on `[middle, high)` is one
  on `[low, high)`;
* `State.loadBytes_append`: two successful reads of adjacent ranges give a successful read of
  their union, the first cells followed by the second;
* `State.loadBytes_storeBytes_of_le`: a byte store leaves a range read that ends before it
  unchanged.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

/-- A read of `count + extra` cells is the read of `count` cells followed by the read of `extra`
cells from `count` cells further. -/
theorem getCells_append (contents : Int → MemValue) (offset : Int) (count extra : Nat) :
    getCells contents offset (count + extra) =
      getCells contents offset count ++ getCells contents (offset + count) extra := by
  have split := List.take_append_drop count (getCells contents offset (count + extra))
  rw [take_getCells, drop_getCells] at split
  exact split.symm

/-- A permission on two adjacent ranges `[low, middle)` and `[middle, high)` is a permission on
`[low, high)`. -/
theorem State.rangePermission_union (memory : State) (kind : PermissionKind) (block : Block)
    (low middle high : Int) (requested : Permission)
    (first : memory.rangePermission kind block low middle requested = true)
    (second : memory.rangePermission kind block middle high requested = true)
    (lowMiddle : low ≤ middle) (middleHigh : middle ≤ high) :
    memory.rangePermission kind block low high requested = true := by
  rw [memory.rangePermission_eq_true_iff kind block low middle requested lowMiddle] at first
  rw [memory.rangePermission_eq_true_iff kind block middle high requested middleHigh] at second
  rw [memory.rangePermission_eq_true_iff kind block low high requested
    (Int.le_trans lowMiddle middleHigh)]
  intro current lowCurrent currentHigh
  by_cases before : current < middle
  · exact first current lowCurrent before
  · exact second current (by omega) currentHigh

/-- **Adjacent reads join**: a read of `count` cells at `offset` and a read of `extra` cells at
`offset + count` give a read of `count + extra` cells at `offset`, the first cells followed by the
second. -/
theorem State.loadBytes_append {memory : State} {block : Block} {offset : Int}
    {count extra : Nat} {cells extraCells : List MemValue}
    (first : memory.loadBytes block offset (count : Int) = some cells)
    (second : memory.loadBytes block (offset + count) (extra : Int) = some extraCells) :
    memory.loadBytes block offset ((count + extra : Nat) : Int) = some (cells ++ extraCells) := by
  simp only [State.loadBytes] at first second ⊢
  split at first
  · split at second
    · rename_i firstReadable secondReadable
      simp only [Option.some.injEq, Int.toNat_natCast] at first second
      subst first second
      have union := memory.rangePermission_union .current block offset (offset + count)
        (offset + count + extra) .readable firstReadable secondReadable (by omega) (by omega)
      have ends : offset + ((count + extra : Nat) : Int) = offset + count + extra := by omega
      simp only [ends, union, ↓reduceIte, Int.toNat_natCast, getCells_append]
    · contradiction
  · contradiction

/-- A range read that ends before a byte store in the same block reads the memory before the
store. -/
theorem State.loadBytes_storeBytes_of_le {memory stored : State} {block : Block} {offset : Int}
    {cells : List MemValue} (storedEquation : memory.storeBytes block offset cells = some stored)
    {readOffset : Int} {count : Nat} (before : readOffset + (count : Int) ≤ offset) :
    stored.loadBytes block readOffset (count : Int) =
      memory.loadBytes block readOffset (count : Int) := by
  have range :=
    State.rangePermission_storeBytes storedEquation .current block readOffset
      (readOffset + (count : Int)) .readable
  simp only [State.storeBytes] at storedEquation
  split at storedEquation
  · simp only [Option.some.injEq] at storedEquation
    subst stored
    simp only [State.loadBytes] at range ⊢
    rw [range, updateBlock_same, Int.toNat_natCast,
      getCells_setCells_of_read_before _ _ offset readOffset count before]
  · contradiction

end CertiLean.CompCert.V318.Concrete.Memory
