/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Contract.IntArith
import LeanCodegen.Simulation.Concrete.Body.Ground
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the `Int` arithmetic of `lean.h` under its contracts (`Contract.IntArith`)

* Every declaration of `Contract.IntArith` and of the model ghost `MpzGhost.ofExtent` depends on
  no axiom outside `propext`, `Classical.choice` and `Quot.sound`.
* The fast paths on concrete words: `-3 + 5`, `3 - 5`, `-6 * 7`, `Int.tdiv (-7) 2 = -3`,
  `Int.tmod (-7) 2 = -1`, `-7 / 2 = -4`, `-7 % 2 = 1`, `-7 / -2 = 4`, `-7 % -2 = 1` and the
  divisions and remainders by zero return their tagged words; the sum of two `2 ^ 30`, the
  product of `2 ^ 20` and `2 ^ 20` and `Int.tdiv (-2 ^ 31) (-1)` call the runtime.
* The family theorem at one operation: `fastPath_tagged` at `ediv`.
* Non-vacuity: at the extension of every runtime by the contracts at `MpzGhost.ofExtent`, the
  inline `lean_int_add` on the tagged `-3` and `5` from every memory has an outcome that returns
  `2`, the inline `lean_int_mul` on the tagged `2 ^ 20` and `2 ^ 20` one that returns `2 ^ 40`, a
  call of `lean_big_int64_to_int`, and the inline `lean_int_sub` on the big `-2 ^ 40` and the
  tagged `0` one that returns `-2 ^ 40`, a call of `lean_int_big_sub`, and the inline
  `lean_int_emod` on the same arguments one that retains the big argument, a call of
  `lean_int_big_emod`.
* The source steps and the runtime calls retain together (`IntArith.retained?_iff_effect`):
  `Int.emod` and `Int.tmod` of a source heap argument by the tagged zero retain on both sides,
  `Int.tdiv` on the same arguments and `Int.emod` by the tagged `1` on neither.
* Non-vacuity on the contract route: at the route ghost `MpzGhost.withWord` over the entry world
  of the blocks of a memory, the family admits every call of its domains whose effect is ready
  (`Family.withWord_admits`).
-/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Runtime.Contract
open LeanCodegen.Source.Model (intPayload)

#assert_axioms prefix LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.IntArith
#assert_axioms prefix LeanCodegen.CompCert.V318.Concrete.Runtime.MpzGhost

/-- The tagged word of a small `Int`. -/
abbrev word (i : Int) : UInt64 := taggedWord (intPayload i)

/-! ## The fast paths on concrete words -/

example : IntArith.add.fastPath (word (-3)) (word 5) = some (word 2) := by decide
example : IntArith.sub.fastPath (word 3) (word 5) = some (word (-2)) := by decide
example : IntArith.mul.fastPath (word (-6)) (word 7) = some (word (-42)) := by decide
example : IntArith.tdiv.fastPath (word (-7)) (word 2) = some (word (-3)) := by decide
example : IntArith.tmod.fastPath (word (-7)) (word 2) = some (word (-1)) := by decide
example : IntArith.ediv.fastPath (word (-7)) (word 2) = some (word (-4)) := by decide
example : IntArith.emod.fastPath (word (-7)) (word 2) = some (word 1) := by decide
example : IntArith.ediv.fastPath (word (-7)) (word (-2)) = some (word 4) := by decide
example : IntArith.emod.fastPath (word (-7)) (word (-2)) = some (word 1) := by decide
example : IntArith.tdiv.fastPath (word (-7)) (word 0) = some (word 0) := by decide
example : IntArith.emod.fastPath (word (-7)) (word 0) = some (word (-7)) := by decide
example : IntArith.add.fastPath (word (2 ^ 30)) (word (2 ^ 30)) = none := by decide
example : IntArith.mul.fastPath (word (2 ^ 20)) (word (2 ^ 20)) = none := by decide
example : IntArith.tdiv.fastPath (word (-2 ^ 31)) (word (-1)) = none := by decide

/-! ## The family theorem at one operation -/

example {a b : Int} (fa : LeanCodegen.Source.Model.IntSmall a)
    (fb : LeanCodegen.Source.Model.IntSmall b) (small : LeanCodegen.Source.Model.IntSmall (a / b)) :
    IntArith.ediv.fastPath (word a) (word b) = some (word (a / b)) := by
  rw [IntArith.fastPath_tagged .ediv fa fb]
  exact ite_eq_left small

/-! ## Non-vacuity -/

/-- The extension of `base` by the contracts of the family at `MpzGhost.ofExtent`. -/
def arithRuntime (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (ContractLayer.Call IntArith.family.entries MpzGhost.ofExtent base)

example (base : Runtime.Interface) (memory : Memory.State) :
    ∃ result finalMemory,
      IntArith.add.Inline (arithRuntime base) (.long (word (-3))) (.long (word 5)) memory
          result finalMemory ∧
        IntArith.Returns MpzGhost.ofExtent memory .built 2 result finalMemory :=
  IntArith.inline_returns (IntArith.family.includes_ofExtent base)
    (IntArith.family.ofExtent_admits memory) .add
    (IntArith.intOf_tagged _ _ (by decide)) (IntArith.intOf_tagged _ _ (by decide)) trivial

example (base : Runtime.Interface) (memory : Memory.State) :
    ∃ result finalMemory,
      IntArith.mul.Inline (arithRuntime base) (.long (word (2 ^ 20))) (.long (word (2 ^ 20)))
          memory result finalMemory ∧
        IntArith.Returns MpzGhost.ofExtent memory .built (2 ^ 40) result finalMemory :=
  IntArith.inline_returns (IntArith.family.includes_ofExtent base)
    (IntArith.family.ofExtent_admits memory) .mul
    (IntArith.intOf_tagged _ _ (by decide)) (IntArith.intOf_tagged _ _ (by decide)) trivial

/-- A memory with one block, which `MpzGhost.ofExtent` reads as `-2 ^ 40`. -/
def bigMemory : Memory.State :=
  (Memory.empty.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1

theorem bigMemory_reads :
    MpzGhost.ofExtent.intOf bigMemory (.pointer Memory.empty.nextBlock Offset.zero) =
      some (-2 ^ 40) := by
  simp only [MpzGhost.intOf, ite_true, bigMemory, MpzGhost.ofExtent_allocate]
  exact ite_eq_right (by decide)

example (base : Runtime.Interface) :
    ∃ result finalMemory,
      IntArith.sub.Inline (arithRuntime base) (.pointer Memory.empty.nextBlock Offset.zero)
          (.long (word 0)) bigMemory result finalMemory ∧
        IntArith.Returns MpzGhost.ofExtent bigMemory .built (-2 ^ 40) result finalMemory :=
  IntArith.inline_returns (IntArith.family.includes_ofExtent base)
    (IntArith.family.ofExtent_admits bigMemory) .sub bigMemory_reads
    (IntArith.intOf_tagged _ _ (by decide)) trivial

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
    MpzGhost.ofExtent.intOf countedMemory (.pointer Memory.empty.nextBlock Offset.zero) =
      some (-2 ^ 40) := by
  rw [← bigMemory_reads]
  simp only [MpzGhost.intOf, MpzGhost.ofExtent_store countedMemory_stored]

/-- The remainder of the big `-2 ^ 40` by the tagged `0` retains its first argument. -/
example (base : Runtime.Interface) :
    ∃ result finalMemory,
      IntArith.emod.Inline (arithRuntime base) (.pointer Memory.empty.nextBlock Offset.zero)
          (.long (word 0)) countedMemory result finalMemory ∧
        IntArith.Returns MpzGhost.ofExtent countedMemory
          (.retained (.pointer Memory.empty.nextBlock Offset.zero)) (-2 ^ 40) result
          finalMemory :=
  IntArith.inline_returns (IntArith.family.includes_ofExtent base)
    (IntArith.family.ofExtent_admits countedMemory) .emod countedMemory_reads
    (IntArith.intOf_tagged _ _ (by decide)) countedMemory_ready

/-! ## The source steps and the runtime calls retain together -/

/-- On a source heap argument and the tagged zero, related to their runtime values, `Int.emod`
returns its first argument on both sides: the source step retains the address `0`
(`Source.Model.IntOp.retained?`), so the runtime call retains its pointer
(`IntArith.retained?_iff_effect`). The `Int` premise holds at the tagged zero. -/
example (allocation : BlockAllocation) (state : LeanCodegen.Runtime.State) {x y : Value}
    (rx : allocation.ValueRelation (.heap 0) x) (ry : allocation.ValueRelation (.tagged 0) y) :
    IntArith.emod.effect x y = .retained x :=
  ((IntArith.emod.retained?_iff_effect (state := state) (j := 0) rx ry
    (.inl ⟨by decide, rfl⟩)).mp rfl).2

/-- The same for `Int.tmod`, at the pointer of the block of the address `0`. -/
example (allocation : BlockAllocation) (state : LeanCodegen.Runtime.State)
    (ry : allocation.ValueRelation (.tagged 0) (.long (taggedWord 0)))
    (rx : allocation.ValueRelation (.heap 0)
      (.pointer (allocation.embedding.toBlock 0) Offset.zero)) :
    IntArith.tmod.effect (.pointer (allocation.embedding.toBlock 0) Offset.zero)
        (.long (taggedWord 0)) =
      .retained (.pointer (allocation.embedding.toBlock 0) Offset.zero) :=
  ((IntArith.tmod.retained?_iff_effect (state := state) (j := 0) rx ry
    (.inl ⟨by decide, rfl⟩)).mp rfl).2

/-- `Int.tdiv` on the same arguments retains on neither side: its source step builds the tagged
zero, so the runtime call builds its result too. -/
example (allocation : BlockAllocation) (state : LeanCodegen.Runtime.State) {x y : Value}
    (rx : allocation.ValueRelation (.heap 0) x) (ry : allocation.ValueRelation (.tagged 0) y) :
    IntArith.tdiv.effect x y ≠ .retained x := fun retained =>
  absurd ((IntArith.tdiv.retained?_iff_effect (state := state) (j := 0) (a := 0) rx ry
    (.inl ⟨by decide, rfl⟩)).mpr ⟨rfl, retained⟩) (by decide)

/-- `Int.emod` of a source heap argument by the tagged `1` retains on neither side. -/
example (allocation : BlockAllocation) (state : LeanCodegen.Runtime.State) {x y : Value}
    (rx : allocation.ValueRelation (.heap 0) x) (ry : allocation.ValueRelation (.tagged 1) y) :
    IntArith.emod.effect x y ≠ .retained x := fun retained =>
  absurd ((IntArith.emod.retained?_iff_effect (state := state) (j := 1) (a := 0) rx ry
    (.inl ⟨by decide, rfl⟩)).mpr ⟨rfl, retained⟩) (by decide)

/-! ## Non-vacuity on the contract route -/

/-- At the ghost of the contract route over the entry world of the blocks of `memory`, the family
admits every call of its domains whose effect is ready from `memory`. -/
example (memory : Memory.State) (heap : LeanCodegen.Runtime.Heap) :
    IntArith.family.Admits (MpzGhost.withWord (BlockAllocation.identity memory) heap) memory :=
  IntArith.family.withWord_admits fun _ below =>
    (BlockAllocation.identity memory).embedding.maps_below below
