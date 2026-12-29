/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Runtime.Concrete.ClosureApply

/-! # Storing newly supplied arguments after freeing the old closure

Closure initialization writes the entire prefix consecutively. In the
exclusive branch of `fix_args` the old closure is freed between copying
its captured values and writing the new ones. These operations give the
same memory because the two blocks are distinct.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318

/-- A typed store on one block and a successful malloc free of a different
block can be put in the opposite order. Permissions on the stored block
and the size word on the freed block are preserved. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Memory.State.store_mallocFree
    {m stored done : Memory.State} {fresh old : Block} {chunk : Clight.MemoryChunk}
    {offset : Int} {v : Value} (different : fresh ≠ old)
    (store : m.store chunk fresh offset v = some stored)
    (release : stored.mallocFree old = some done) :
    ∃ released, m.mallocFree old = some released ∧
      released.store chunk fresh offset v = some done := by
  obtain ⟨size, word, free⟩ := Memory.State.mallocFree_eq_some release
  have read := (Memory.State.store_agreesAt_of_ne different.symm store).load .int64 (-8)
  rw [Memory.State.mallocFree_eq_free (read.trans word)]
  have writable := Memory.State.validAccess_of_store store
  rw [Memory.State.eq_of_store store] at free
  unfold Memory.State.free at free
  split at free
  · rename_i permission
    have can : m.rangePermission .current old (-8) (Int.ofNat size.toNat) .freeable = true :=
      permission
    let released := {m with
      currentPermission := Memory.clearRange m.currentPermission old (-8) (Int.ofNat size.toNat)
      maximumPermission := Memory.clearRange m.maximumPermission old (-8) (Int.ofNat size.toNat)}
    have effect : m.free old (-8) (Int.ofNat size.toNat) = some released := by
      rw [Memory.State.free, ite_eq_left can]
    have ok := (Memory.State.free_agreesAt_of_ne different effect).validAccess chunk offset .writable
    refine ⟨released, effect, ?_⟩
    rw [Memory.State.store, ite_eq_left (ok.symm.trans writable)]
    exact free
  · contradiction

/-- The free may precede the whole suffix of stores in the fresh block. -/
theorem closureSetMemory_mallocFree {m stored done : Memory.State}
    {fresh old : Block} {index : Nat} {vs : List Value} (different : fresh ≠ old)
    (stores : closureSetMemory fresh index vs m = some stored)
    (release : stored.mallocFree old = some done) :
    ∃ released, m.mallocFree old = some released ∧
      closureSetMemory fresh index vs released = some done := by
  induction vs generalizing m index with
  | nil =>
    cases stores
    exact ⟨done, release, rfl⟩
  | cons v vs ih =>
    obtain ⟨first, store, tail⟩ := closureSetMemory_cons stores
    obtain ⟨mid, free, after⟩ := ih tail
    obtain ⟨before, free', store'⟩ := Memory.State.store_mallocFree different store free
    exact ⟨before, free', by simp only [closureSetMemory, store', Option.bind_some, after]⟩

/-- Split the initialization at the boundary between captured and supplied values. -/
theorem closureSetMemory_append {m done : Memory.State}
    {block : Block} {index : Nat} {saved args : List Value}
    (stores : closureSetMemory block index (saved ++ args) m = some done) :
    ∃ mid, closureSetMemory block index saved m = some mid ∧
      closureSetMemory block (index + saved.length) args mid = some done := by
  induction saved generalizing m index with
  | nil => exact ⟨m, rfl, by simpa using stores⟩
  | cons v vs ih =>
    obtain ⟨first, store, tail⟩ := closureSetMemory_cons stores
    obtain ⟨mid, left, right⟩ := ih tail
    refine ⟨mid, by simp only [closureSetMemory, store, Option.bind_some, left], ?_⟩
    rwa [List.length_cons, show index + (vs.length + 1) = index + 1 + vs.length by omega]

end CertiLean.CompCert.V318.Concrete.Runtime
