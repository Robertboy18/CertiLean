/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Value

/-!
# Tables of digits

The runtime keeps the digits of a big number in a block of their own (GMP), and the `mpz_object` has a pointer to
it at byte 16. The model has only the block of the object. What the pointer stands for is said by a table: which
number has its digits at a block. A world has such a table (`BlockAllocation.digits`), so a claim for every entry
world is a claim for every table.

The table of an execution says which number was stored at each block of digits. CompCert never uses a block twice, so
one table serves for the whole run, over all its calls.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- **A table of digits**: `number place` is the number whose digits are at the block `place`, if there is one. The
only law is that every integer has a place, so that the runtime can make every number. Two places may have the same
number. -/
structure DigitTable where
  number : Block → Option Int
  places : ∀ i, ∃ place, number place = some i

/-- There is a table of digits: the block `n` has the digits of `n / 2` for an odd `n` and of `-(n / 2)` for an even
one. The constant is opaque, and no claim is about it. It is for witnesses, where any table will do. -/
opaque DigitTable.witness : DigitTable := {
  number := fun place => some (if place.toNat % 2 = 1 then (place.toNat / 2 : Nat) else -(place.toNat / 2 : Nat))
  places := fun i => by
    let n := if 0 ≤ i then 2 * i.toNat + 1 else 2 * (-i).toNat
    have large : 1 ≤ n := by simp only [n]; split <;> omega
    have value : (FrontendHelpers.positiveAdvance .one (n - 1)).toNat = n := by
      rw [FrontendHelpers.positiveAdvance_toNat, Clight.Positive.toNat]
      omega
    refine ⟨FrontendHelpers.positiveAdvance .one (n - 1), ?_⟩
    simp only [value, Option.some.injEq]
    simp only [n]
    split <;> split <;> omega }

end CertiLean.CompCert.V318.Concrete.Runtime
