/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Runtime.Concrete.ClosureCopy

/-! # Moving reference count stores before fresh closure stores

The shared branch of `fix_args` retains each captured argument just after
copying it. The resulting bytes are the same as those obtained by first
filling the fresh closure and then retaining the arguments in order.
Only stores in distinct blocks are exchanged.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318

/-- Two successful stores to distinct blocks may be performed in the
opposite order with the very same chunks, offsets and values. -/
theorem Memory.State.swap_stores {m stored done : Memory.State}
    {left right : Block} {c d : Clight.MemoryChunk} {i j : Int} {x y : Value}
    (distinct : left ≠ right) (first : m.store c left i x = some stored)
    (second : stored.store d right j y = some done) :
    ∃ mid, m.store d right j y = some mid ∧ mid.store c left i x = some done := by
  have writable := (Memory.State.store_agreesAt_of_ne distinct.symm first).validAccess
    d j .writable
  rw [Memory.State.validAccess_of_store second] at writable
  have earlier : ∃ mid, m.store d right j y = some mid :=
    ⟨_, by rw [Memory.State.store, ite_eq_left writable]⟩
  obtain ⟨mid, before⟩ := earlier
  have valid := (Memory.State.store_agreesAt_of_ne distinct before).validAccess c i .writable
  rw [Memory.State.validAccess_of_store first] at valid
  refine ⟨mid, before, ?_⟩
  rw [Memory.State.store, ite_eq_left valid.symm, Memory.State.eq_of_store second,
    Memory.State.eq_of_store first, Memory.State.eq_of_store before]
  congr 2
  funext block
  by_cases atLeft : block = left
  · simp [Memory.updateBlock, atLeft, distinct]
  · simp [Memory.updateBlock, atLeft, distinct.symm]

namespace Runtime

variable {m stored done : Memory.State} {fresh block : Block} {index : Nat} {values : List Value}

/-- The contents of other blocks are unaffected by all stores to this closure. -/
theorem closureSetMemory_other (other : block ≠ fresh)
    (stores : closureSetMemory fresh index values m = some stored) :
    m.AgreesAt stored block := by
  induction values generalizing index m with
  | nil =>
    cases stores
    exact .refl _ _
  | cons v vs ih =>
    obtain ⟨mid, first, tail⟩ := closureSetMemory_cons stores
    exact (Memory.State.store_agreesAt_of_ne other first).trans (ih tail)

/-- A store into another block can precede all the closure writes. -/
theorem closureSetMemory_store {chunk : Clight.MemoryChunk} {offset : Int} {value : Value}
    (other : block ≠ fresh)
    (stores : closureSetMemory fresh index values m = some stored)
    (update : stored.store chunk block offset value = some done) :
    ∃ mid, m.store chunk block offset value = some mid ∧
      closureSetMemory fresh index values mid = some done := by
  induction values generalizing index m with
  | nil =>
    cases stores
    exact ⟨done, update, rfl⟩
  | cons v vs ih =>
    obtain ⟨mid, first, tail⟩ := closureSetMemory_cons stores
    obtain ⟨_, later, rest⟩ := ih tail
    obtain ⟨_, before, second⟩ := Memory.State.swap_stores other.symm first later
    exact ⟨_, before, by simp only [closureSetMemory, second, Option.bind_some, rest]⟩

end Runtime
end CertiLean.CompCert.V318.Concrete
