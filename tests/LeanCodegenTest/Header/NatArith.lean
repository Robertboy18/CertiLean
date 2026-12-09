/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Contract.NatArith
import LeanCodegen.Simulation.Concrete.Body.Ground
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the `Nat` arithmetic of `lean.h` under its contracts (`Contract.NatArith`)

* Every declaration of `Contract.NatArith` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* The fast paths on concrete words: `3 + 5`, `5 - 3`, `3 - 5`, `6 * 7`, `7 / 0`, `7 % 0`,
  `12 &&& 10`, `12 ||| 10`, `12 ^^^ 10` and `12 >>> 2` return their tagged words; the sum and the
  product of two `2 ^ 62` and every `shiftLeft` call the runtime.
* The family theorem at one operation: `fastPath_tagged` at `div`.
* Non-vacuity: at the extension of every runtime by the contracts at `MpzGhost.ofExtent`, the
  inline `lean_nat_add` on the tagged `3` and `5` from every memory has an outcome that returns
  `8`, the inline `lean_nat_shiftl` on the tagged `1` and `1`, inside its guard, one that returns
  `2`, the inline `lean_nat_sub` on the big `2 ^ 63` and the tagged `0` one that returns `2 ^ 63`,
  a call of `lean_nat_big_sub`, and the inline `lean_nat_mod` on the same arguments one that
  retains the big argument, a call of `lean_nat_big_mod`.
* The guards of `lean_nat_shiftl` and `lean_nat_big_shiftr` hold at concrete numbers, and that of
  `lean_nat_shiftl` fails at a shift of `2 ^ 32`.
* The link to the source steps: from the empty state, the source step `Nat.add [3, 5]` and the
  inline `lean_nat_add` on the tagged `3` and `5` return `8` (`NatArith.inline_of_prim`).
* Non-vacuity on the contract route: at the route ghost `MpzGhost.withWord` over the entry world
  of the blocks of a memory, the family admits every call of its domains whose effect is ready
  (`Family.withWord_admits`).
-/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Runtime.Contract

#assert_axioms prefix LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.NatArith

/-! ## The fast paths on concrete words -/

example : NatArith.add.fastPath (taggedWord 3) (taggedWord 5) = some (taggedWord 8) := by decide
example : NatArith.sub.fastPath (taggedWord 5) (taggedWord 3) = some (taggedWord 2) := by decide
example : NatArith.sub.fastPath (taggedWord 3) (taggedWord 5) = some (taggedWord 0) := by decide
example : NatArith.mul.fastPath (taggedWord 6) (taggedWord 7) = some (taggedWord 42) := by decide
example : NatArith.div.fastPath (taggedWord 7) (taggedWord 0) = some (taggedWord 0) := by decide
example : NatArith.mod.fastPath (taggedWord 7) (taggedWord 0) = some (taggedWord 7) := by decide
example : NatArith.land.fastPath (taggedWord 12) (taggedWord 10) = some (taggedWord 8) := by
  decide
example : NatArith.lor.fastPath (taggedWord 12) (taggedWord 10) = some (taggedWord 14) := by
  decide
example : NatArith.xor.fastPath (taggedWord 12) (taggedWord 10) = some (taggedWord 6) := by
  decide
example : NatArith.shiftRight.fastPath (taggedWord 12) (taggedWord 2) = some (taggedWord 3) := by
  decide
example : NatArith.add.fastPath (taggedWord (2 ^ 62)) (taggedWord (2 ^ 62)) = none := by decide
example : NatArith.mul.fastPath (taggedWord (2 ^ 62)) (taggedWord 2) = none := by decide
example : NatArith.shiftLeft.fastPath (taggedWord 1) (taggedWord 1) = none := by decide

/-! ## The family theorem at one operation -/

example {a b : Nat} (fa : a < LeanCodegen.Source.Model.bound)
    (fb : b < LeanCodegen.Source.Model.bound) :
    NatArith.div.fastPath (taggedWord a) (taggedWord b) = some (taggedWord (a / b)) := by
  rw [NatArith.fastPath_tagged .div fa fb]
  exact ite_eq_left ⟨nofun, Nat.lt_of_le_of_lt (Nat.div_le_self a b) fa⟩

/-! ## Non-vacuity -/

/-- The extension of `base` by the contracts of the family at `MpzGhost.ofExtent`. -/
def arithRuntime (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (ContractLayer.Call NatArith.family.entries MpzGhost.ofExtent base)

example (base : Runtime.Interface) (memory : Memory.State) :
    ∃ result finalMemory,
      NatArith.add.Inline (arithRuntime base) (.long (taggedWord 3)) (.long (taggedWord 5)) memory
          result finalMemory ∧
        NatArith.Returns MpzGhost.ofExtent memory .built 8 result finalMemory :=
  NatArith.inline_returns (NatArith.family.includes_ofExtent base)
    (NatArith.family.ofExtent_admits memory) .add
    (MpzGhost.natOf_taggedWord _ _ (by decide)) (MpzGhost.natOf_taggedWord _ _ (by decide)) trivial
    trivial

/-! The guards of `lean_nat_shiftl` (a shift below `2 ^ 32`, or of `0`) and of
`lean_nat_big_shiftr` (a shift below `2 ^ 32`, or one to `0`). -/

example : NatArith.shiftLeft.Guard 1 1 := .inr (by decide)
example : NatArith.shiftLeft.Guard 0 (2 ^ 40) := .inl rfl
example : ¬ NatArith.shiftLeft.Guard 1 (2 ^ 32) := by unfold NatArith.Guard; decide
example : NatArith.shiftRight.Guard 1 (2 ^ 40) := .inr (by decide)
example : NatArith.shiftRight.Guard (2 ^ 40) (2 ^ 32) := .inr (by decide)

example (base : Runtime.Interface) (memory : Memory.State) :
    ∃ result finalMemory,
      NatArith.shiftLeft.Inline (arithRuntime base) (.long (taggedWord 1)) (.long (taggedWord 1))
          memory result finalMemory ∧
        NatArith.Returns MpzGhost.ofExtent memory .built 2 result finalMemory :=
  NatArith.inline_returns (NatArith.family.includes_ofExtent base)
    (NatArith.family.ofExtent_admits memory) .shiftLeft
    (MpzGhost.natOf_taggedWord _ _ (by decide)) (MpzGhost.natOf_taggedWord _ _ (by decide))
    (.inr (by decide)) trivial

/-- A memory with one block, which `MpzGhost.ofExtent` reads as `2 ^ 63`. -/
def bigMemory : Memory.State :=
  (Memory.empty.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1

theorem bigMemory_reads :
    MpzGhost.ofExtent.natOf bigMemory (.pointer Memory.empty.nextBlock Offset.zero) =
      some (2 ^ 63) := by
  simp only [MpzGhost.natOf, ite_true, bigMemory, MpzGhost.ofExtent_allocate]
  exact ite_eq_left (Nat.le_refl _)

example (base : Runtime.Interface) :
    ∃ result finalMemory,
      NatArith.sub.Inline (arithRuntime base) (.pointer Memory.empty.nextBlock Offset.zero)
          (.long (taggedWord 0)) bigMemory result finalMemory ∧
        NatArith.Returns MpzGhost.ofExtent bigMemory .built (2 ^ 63) result finalMemory :=
  NatArith.inline_returns (NatArith.family.includes_ofExtent base)
    (NatArith.family.ofExtent_admits bigMemory) .sub bigMemory_reads
    (MpzGhost.natOf_taggedWord _ _ (by decide)) trivial trivial

/-- The block of `bigMemory` has a writable count. -/
theorem bigMemory_writable :
    bigMemory.validAccess .int32 Memory.empty.nextBlock 0 .writable = true := by
  decide

/-- `bigMemory` with the count `1` stored in its block. -/
def countedMemory : Memory.State :=
  (bigMemory.store .int32 Memory.empty.nextBlock 0 (.int (1 : Int32).toUInt32)).get
    (Option.isSome_iff_exists.mpr (DecRef.store_some _ bigMemory_writable))

theorem countedMemory_stored :
    bigMemory.store .int32 Memory.empty.nextBlock 0 (.int (1 : Int32).toUInt32) =
      some countedMemory :=
  (Option.some_get _).symm

theorem countedMemory_ready :
    CountReady countedMemory (.pointer Memory.empty.nextBlock Offset.zero) :=
  ⟨_, 1, rfl, DecRef.CountAt.of_store countedMemory_stored,
    by rw [Memory.State.validAccess_store countedMemory_stored]; exact bigMemory_writable⟩

theorem countedMemory_reads :
    MpzGhost.ofExtent.natOf countedMemory (.pointer Memory.empty.nextBlock Offset.zero) =
      some (2 ^ 63) := by
  rw [← bigMemory_reads]
  simp only [MpzGhost.natOf, MpzGhost.ofExtent_store countedMemory_stored]

/-- The remainder of the big `2 ^ 63` by the tagged `0` retains its first argument: the result is
that pointer, and the memory changes only by the increment of its count. -/
example (base : Runtime.Interface) :
    ∃ result finalMemory,
      NatArith.mod.Inline (arithRuntime base) (.pointer Memory.empty.nextBlock Offset.zero)
          (.long (taggedWord 0)) countedMemory result finalMemory ∧
        NatArith.Returns MpzGhost.ofExtent countedMemory
          (.retained (.pointer Memory.empty.nextBlock Offset.zero)) (2 ^ 63) result finalMemory :=
  NatArith.inline_returns (NatArith.family.includes_ofExtent base)
    (NatArith.family.ofExtent_admits countedMemory) .mod countedMemory_reads
    (MpzGhost.natOf_taggedWord _ _ (by decide)) trivial countedMemory_ready

example {ghost : MpzGhost} {memory finalMemory : Memory.State} {v result : Value} {n : Nat}
    (returns : NatArith.Returns ghost memory (.retained v) n result finalMemory) : result = v :=
  returns.2.1

/-! ## Non-vacuity on the contract route -/

/-- At the ghost of the contract route over the entry world of the blocks of `memory`, the family
admits every call of its domains whose effect is ready from `memory`. -/
example (memory : Memory.State) (heap : LeanCodegen.Runtime.Heap) :
    NatArith.family.Admits (MpzGhost.withWord (BlockAllocation.identity memory) heap) memory :=
  NatArith.family.withWord_admits fun _ below =>
    (BlockAllocation.identity memory).embedding.maps_below below

/-! ## The link to the source steps -/

/-- A `Nat` literal that evaluates to the tagged `m` is `m`. -/
theorem tagged_of_evaluation {state finalState : LeanCodegen.Runtime.State} {n m : Nat}
    (evaluation : LeanCodegen.Runtime.LiteralEvaluation LeanCodegen.RuntimeLimits.lean64 (.nat n)
      state finalState (.tagged m)) : n = m := by
  generalize result : LeanCodegen.Runtime.Value.tagged m = value at evaluation
  cases evaluation with
  | natImmediate _ => cases result; rfl
  | natMPZ _ => cases result

/-- From the empty state, the source step `Nat.add [3, 5]` returns the tagged `8`, and the inline
`lean_nat_add` on the tagged words of `3` and `5` has an outcome that returns `8`, at the extension
of every runtime by the contracts at `MpzGhost.ofExtent`, from every memory. -/
example (base : Runtime.Interface) (memory : Memory.State) (allocation : BlockAllocation) :
    ∃ target finalMemory,
      NatArith.add.Inline (arithRuntime base) (.long (taggedWord 3)) (.long (taggedWord 5)) memory
          target finalMemory ∧
        NatArith.Returns MpzGhost.ofExtent memory .built 8 target finalMemory := by
  have ties : MpzGhost.ofExtent.Ties allocation LeanCodegen.Runtime.State.empty.heap memory :=
    fun _ _ _ _ found => by simp [LeanCodegen.Runtime.State.empty,
      LeanCodegen.Runtime.Heap.empty] at found
  have step : LeanCodegen.Source.Model.Prim NatArith.add.source [.tagged 3, .tagged 5]
      LeanCodegen.Runtime.State.empty LeanCodegen.Runtime.State.empty (.tagged 8) :=
    .natAdd (a := 3) (b := 5) (Or.inl ⟨by decide, rfl⟩) (Or.inl ⟨by decide, rfl⟩)
      (.natImmediate (by decide))
  obtain ⟨a, b, evaluation, target, finalMemory, inline, returns⟩ :=
    NatArith.inline_of_prim (NatArith.family.includes_ofExtent base) ties
      (NatArith.family.ofExtent_admits memory) (Or.inl rfl) step
      ⟨.tagged 3 (by decide), trivial⟩ ⟨.tagged 5 (by decide), trivial⟩
  exact ⟨target, finalMemory, inline, tagged_of_evaluation evaluation ▸ returns⟩
