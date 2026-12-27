/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Concrete.Closure
public import CertiLean.Simulation.Concrete.Body.Once.Mark

/-!
# A fresh closure under `lean_mark_persistent`

* `markFreshClosure`: after `lean_alloc_closure(function, arity, 0)` (`closureAllocationMemory`)
  into a block that is not a block of a global symbol, the walk of `lean_mark_persistent` stores 0
  at the count word by its `closure` rule and pushes nothing, for every memory, function and
  arity.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- **A fresh closure without fixed arguments is marked in one step.** After
`closureAllocationMemory memory function arity 0`, whose block `memory.nextBlock` is not a block of
a global symbol of `input`, the walk of `lean_mark_persistent` from that block runs to the empty
worklist with one step of its `closure` rule. -/
theorem markFreshClosure {input : Clight.ProgramInput} {memory finalMemory : Memory.State}
    {function : Value} {arity : Nat}
    (allocated : closureAllocationMemory memory function arity 0 = some finalMemory)
    (fresh : ∀ identifier, (Global.ofProgram input).findSymbol identifier ≠ some memory.nextBlock) :
    ∃ marked, finalMemory.store .int32 memory.nextBlock 0 (.int 0) = some marked ∧
      MarkPersistentMemoryRun input [.pointer memory.nextBlock Offset.zero] finalMemory [] marked := by
  have writable : finalMemory.validAccess .int32 memory.nextBlock 0 .writable = true := by
    rw [closureAllocationMemory_validAccess allocated]
    exact memory.allocate_validAccess (-8) (closureAllocationBytes 0) .int32 0 .writable
      (by decide) (by decide) (by decide)
  obtain ⟨marked, store⟩ := finalMemory.store_exists_of_validAccess _ _ _ (.int 0) writable
  have fixed : marked.load .int16Unsigned memory.nextBlock 18 = some (halfwordValue 0) := by
    rw [Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize])]
    exact closureAllocationMemory_fixedCountRead allocated
  refine ⟨marked, store, .tail (.closure (closureAllocationMemory_referenceCountRead allocated)
    (by decide) fresh (closureAllocationMemory_headerRead allocated) ?_ store ?_) (.refl _ _)⟩
  · rw [extractBitfield_closureHeaderWord] <;> rfl
  · simp [pushClosureChildren, fixed, halfwordValue, pushTrailingFields]

end CertiLean.CompCert.V318.Concrete.Runtime
