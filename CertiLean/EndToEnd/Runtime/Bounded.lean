/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Allocate
public import CertiLean.EndToEnd.Runtime.Completed

/-!
# A runtime with a bounded allocator

`Interface.bounded` is a runtime from which the calls do not return that would make a block above a limit.
It does not meet the contract of `lean_alloc_object` (`not_includesOf_bounded`), so it is no base runtime
of the claims. The theorems about any runtime (`SilentSteps.of_completed` and those of
`EndToEnd/Closing/Closure/Completed.lean`) hold for it.

Proof scope: facts of the runtime model, no claim about a source function.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-- **`runtime` with a bounded allocator**: the calls of `runtime` that make no new block with more than
`limit` bytes. From the other calls it does not return. -/
def Interface.bounded (runtime : Interface) (limit : Nat) : Interface where
  Trace := runtime.Trace
  emptyTrace := runtime.emptyTrace
  externalCall external arguments memory trace result finalMemory :=
    runtime.externalCall external arguments memory trace result finalMemory ∧
      ∀ (block : Block) (size : Nat), ¬ memory.validBlock block → Room finalMemory block size →
        size ≤ limit

/-- It has the calls of `runtime` that make no block above the limit. -/
theorem Interface.bounded_call {runtime : Interface} {limit : Nat}
    {external : Clight.ExternalFunction} {arguments : List Value} {memory finalMemory : Memory.State}
    {trace : runtime.Trace} {result : Value}
    (call : runtime.externalCall external arguments memory trace result finalMemory)
    (small : ∀ (block : Block) (size : Nat), ¬ memory.validBlock block → Room finalMemory block size →
      size ≤ limit) :
    (runtime.bounded limit).externalCall external arguments memory trace result finalMemory :=
  ⟨call, small⟩

/-- **No runtime with a bounded allocator meets the contract of `lean_alloc_object`**: the rule admits
every size below `2 ^ 64`. -/
theorem not_includesOf_bounded (runtime : Interface) {limit : Nat} (small : limit + 9 < UInt64.size)
    (ghost : MpzGhost) :
    ¬ ContractLayer.IncludesOf [allocObjectEntry] (runtime.bounded limit) ghost := by
  intro includes
  have fitsHeader : 8 ≤ limit + 9 := by omega
  obtain ⟨after, allocated, -⟩ := Allocated.exists Memory.empty fitsHeader 0 0
  have rule : allocObjectEntry.rule ghost [.long (UInt64.ofNat (limit + 9))] Memory.empty
      (.pointer Memory.empty.nextBlock Offset.zero) after :=
    ⟨_, rfl, fitsHeader, small, allocated⟩
  obtain ⟨value, later, ⟨size, arguments, large, fits, made⟩, -, bound⟩ :=
    includes.outcome List.mem_cons_self rule
  have same : size = limit + 9 := by
    have := congrArg UInt64.toNat (Value.long.inj (List.cons.inj arguments).1)
    rw [UInt64.toNat_ofNat_of_lt' small, UInt64.toNat_ofNat_of_lt' fits] at this
    exact this.symm
  subst same
  obtain ⟨-, -, room, -⟩ := made.fresh large
  have := bound _ _ (by simp [Memory.State.validBlock]) room
  omega

end CertiLean.CompCert.V318.Concrete.Runtime
