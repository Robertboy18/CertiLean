/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.ArrayPop
import CertiLean.Runtime.Contract.ArrayPush

/-!
# The contract of `lean_array_pop` on literals

* The contract row of `Array.pop` gives `Contract.arrayPopEntry` alone.
* `pop_singleton`: on the one-element literal of every scalar object `lean_box(k)`, built from
  every memory through the contracts of `lean_mk_empty_array_with_capacity` and `lean_array_push`
  (`Contract.arrayLiteral_exists`), the model `Contract.arrayPopModel` gives a call that the rule
  admits on the branch that lowers the size, and the result represents the empty list.
* `pop_empty`: on the empty array that the model of `lean_mk_empty_array_with_capacity` allocates
  in every memory, the rule admits the call that keeps the memory.
-/

namespace CertiLeanTest.Runtime.ArrayPop

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim (arrayDataOffset arrayRep valueRep arrayAllocationMemory
  arrayAllocationMemory_exists)

example : contract_rows% [Array.pop] = [Contract.arrayPopEntry] := rfl

theorem pop_singleton (memory : Memory.State) (k : Nat) :
    ∃ allocated pushed result finalMemory,
      arrayAllocationMemory memory 1 = some allocated ∧
        Contract.ArrayPushes (.pointer memory.nextBlock Offset.zero) [.long (taggedWord k)]
          allocated pushed ∧
        Contract.ArrayPopInPlace [.pointer memory.nextBlock Offset.zero] pushed result
          finalMemory ∧
        (arrayRep valueRep).holds finalMemory [] result := by
  obtain ⟨allocated, pushed, allocation, pushes, holds, -, fields, exclusive, writable⟩ :=
    Contract.arrayLiteral_exists memory [.long (taggedWord k)]
      (by simp [arrayDataOffset, UInt64.size]) (by simp; trivial)
  simp only [List.length_singleton] at fields
  have slot : pushed.load .int64 memory.nextBlock ((arrayDataOffset + 8 * (1 - 1) : Nat) : Int) =
      some (.long (taggedWord k)) := by
    obtain ⟨block, capacity, elements, same, -, length, slots, all⟩ := holds
    obtain rfl : memory.nextBlock = block := by simpa using same
    have first : elements[0]'(by simp [length]) = .long (taggedWord k) :=
      all 0 (by simp) (by simp [length])
    rw [← first]
    exact slots 0 (by simp [length])
  obtain ⟨result, finalMemory, -, call⟩ :=
    Contract.arrayPop_model fields exclusive (fun _ => ⟨k, slot⟩) writable.1
  exact ⟨allocated, pushed, result, finalMemory, allocation, pushes, call,
    call.result_rep holds fun same => same⟩

theorem pop_empty (memory : Memory.State) :
    ∃ allocated result,
      arrayAllocationMemory memory 0 = some allocated ∧
        Contract.ArrayPopInPlace [.pointer memory.nextBlock Offset.zero] allocated result
          allocated := by
  obtain ⟨allocated, equation, fields, exclusive, -, -⟩ :=
    arrayAllocationMemory_exists memory (capacity := 0)
      (by simp [arrayDataOffset, UInt64.size])
  exact ⟨allocated, _, equation, memory.nextBlock, 0, 0, rfl, fields, exclusive,
    Or.inl ⟨rfl, rfl⟩, rfl⟩

end CertiLeanTest.Runtime.ArrayPop
