/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteRangeJoin

/-!
# Typed loads through a byte copy

A copied subrange, read at the same alignment, decodes to the same value.
The result works for every Clight chunk, without interpreting the cells
as integers or assuming that every cell is an ordinary byte.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

/-- A typed load at an offset aligned for its chunk, where a byte range read of the size of the
chunk succeeds, decodes the cells that the range read returns. -/
theorem State.load_of_loadBytes {memory : State} {chunk : Clight.MemoryChunk} {block : Block}
    {offset : Int} {cells : List MemValue}
    (loaded : memory.loadBytes block offset (chunkSize chunk : Int) = some cells)
    (alignedAt : aligned chunk offset = true) :
    memory.load chunk block offset = some (decode chunk cells) := by
  simp only [State.loadBytes] at loaded
  split at loaded
  · rename_i readable
    simp only [Option.some.injEq] at loaded
    subst cells
    simp only [State.load, State.validAccess, Int.ofNat_eq_natCast, readable, alignedAt,
      Bool.and_self, ↓reduceIte, Int.toNat_natCast]
  · contradiction

/-- The bytes behind a typed load exist and decode to the loaded value. -/
theorem State.cells_of_load {m : State} {chunk : Clight.MemoryChunk} {b : Block}
    {pos : Int} {v : Value} (read : m.load chunk b pos = some v) :
    ∃ cells, m.loadBytes b pos (chunkSize chunk : Int) = some cells ∧
      aligned chunk pos = true ∧ decode chunk cells = v := by
  unfold State.load at read
  split at read
  · rename_i access
    obtain ⟨range, align⟩ := Bool.and_eq_true_iff.mp access
    refine ⟨_, ?_, align, Option.some.inj read⟩
    simp only [State.loadBytes, ↓reduceIte, Int.toNat_natCast,
      (show m.rangePermission .current b pos (pos + (chunkSize chunk : Int)) .readable = true from
        range)]
  · contradiction

/-- A typed value wholly contained in the source occurs at the same
relative offset in every aligned copy, regardless of the source and
destination blocks or the memory transformations between the two reads. -/
theorem State.load_in_copy {m out : State} {chunk : Clight.MemoryChunk} {src dst : Block}
    {start base : Int} {n i : Nat} {cells : List MemValue} {v : Value}
    (read : m.loadBytes src start (n : Int) = some cells)
    (write : out.loadBytes dst base (n : Int) = some cells)
    (inside : i + chunkSize chunk ≤ n)
    (atSrc : m.load chunk src (start + i) = some v)
    (alignedAt : aligned chunk (base + i) = true) :
    out.load chunk dst (base + i) = some v := by
  obtain ⟨_, bytes, -, value⟩ := cells_of_load atSrc
  rw [loadBytes_of_loadBytes_sub read inside] at bytes
  cases Option.some.inj bytes
  exact (load_of_loadBytes (loadBytes_of_loadBytes_sub write inside) alignedAt).trans
    (congrArg some value)

end CertiLean.CompCert.V318.Concrete.Memory
