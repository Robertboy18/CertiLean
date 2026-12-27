/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteLoad

/-!
# Indexed block updates

A read near the start of a bulk write would traverse one function update per later
cell. Preserve CompCert's permission query and use a single array for the written range.
-/

public section

namespace CertiLean.CompCert.V318.Concrete.Memory

/-- Look up the new cells in one array, delegating offsets outside the interval. -/
private def indexed (data : Array MemValue) (start : Int) (old : Int → MemValue) : Int → MemValue :=
  fun q => if q < start then old q else
    let i := (q - start).toNat
    if h : i < data.size then data[i] else old q

/-- A range read agrees with all the point updates, including at negative offsets. -/
private theorem indexed_eq (cells : List MemValue) (start : Int) (old : Int → MemValue) :
    indexed cells.toArray start old = setCells cells start old := by
  funext q
  simp only [indexed, List.size_toArray, List.getElem_toArray]
  split
  · exact (setCells_of_lt cells old ‹_›).symm
  · split
    · rename_i h
      have atCell := setCells_inside cells old start (q - start).toNat h
      rw [show start + ↑(q - start).toNat = q by omega] at atCell
      exact atCell.symm
    · exact (setCells_of_ge cells old (by simp only [Int.ofNat_eq_natCast]; omega)).symm

/-- Store a contiguous sequence in one indexed block update. -/
def State.indexedStoreBytes (m : State) (b : Block) (start : Int) (cells : List MemValue) :
    Option State :=
  if m.rangePermission .current b start (start + Int.ofNat cells.length) .writable then
    some {m with contents := updateBlock m.contents b (indexed cells.toArray start (m.contents b))}
  else none

/-- Every store agrees on all cells and permission failures, including empty ranges. -/
@[csimp] theorem State.storeBytes_eq_indexed : State.storeBytes = State.indexedStoreBytes := by
  funext m b start cells
  simp only [State.storeBytes, State.indexedStoreBytes, indexed_eq]

end CertiLean.CompCert.V318.Concrete.Memory
