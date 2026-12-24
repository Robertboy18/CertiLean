/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Int.Emod
import CertiLean.Tactic.Axioms

/-!
# The word arithmetic of `lean_int_emod` at concrete small `Int`s

Scope: `Tactic.Header.IntArith.emodFastPath_word`, `rem?_ofNat_emod`, `emodCorrection_word` and
`emod_small` (word arithmetic only).

* `emodFastPath_negative_positive`: `a = -7`, `b = 3` (`Int.tmod` is `-1`, corrected by `+ d`);
* `emodFastPath_negative_negative`: `a = -7`, `b = -3` (corrected by `- d`);
* `emodFastPath_positive_negative`: `a = 7`, `b = -3` (`Int.tmod` is `1`, no correction);
* `emod_values`: the three results are `2`, `2` and `1`.

The premises `IntSmall a`, `IntSmall b` and `b ≠ 0` hold at each (by `decide`), so the premises of
the family lemmas are satisfiable.
-/

namespace CertiLeanTest.Header.IntEmodWord

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Tactic.Header.IntArith
open CertiLean.Source.Model (IntSmall)

/-- The word `UInt64.ofNat (i % 2 ^ 64).toNat` of an `Int`. -/
abbrev word (i : Int) : UInt64 := UInt64.ofNat (i % 2 ^ 64).toNat

/-- The fast path of `lean_int_emod` on `a` and `b`, at the words of the model. -/
def FastPath (a b : Int) : Prop :=
  ∃ r, FixedWord.rem? .signed (word a) (word b) = some r ∧
    (if FixedWord.signedLess r Word64.zero then
      (if FixedWord.signedLess Word64.zero (word b) then FixedWord.add r (word b)
       else FixedWord.sub r (word b))
     else r) = word (a % b)

/-- The instance at `a = -7`, `b = 3`. -/
theorem emodFastPath_negative_positive : FastPath (-7) 3 :=
  emodFastPath_word (a := -7) (b := 3) (by decide) (by decide) (by decide)

/-- The instance at `a = -7`, `b = -3`. -/
theorem emodFastPath_negative_negative : FastPath (-7) (-3) :=
  emodFastPath_word (a := -7) (b := -3) (by decide) (by decide) (by decide)

/-- The instance at `a = 7`, `b = -3`. -/
theorem emodFastPath_positive_negative : FastPath 7 (-3) :=
  emodFastPath_word (a := 7) (b := -3) (by decide) (by decide) (by decide)

/-- The remainder at `a = -7`, `b = 3` is defined and its signed value is `Int.tmod (-7) 3`. -/
theorem rem_negative_positive :
    ∃ r, FixedWord.rem? .signed (word (-7)) (word 3) = some r ∧
      r.toBitVec.toInt = (-7 : Int).tmod 3 :=
  rem?_ofNat_emod (by decide) (by decide) (by decide)

/-- The values: `-7 % 3 = 2`, `-7 % -3 = 2`, `7 % -3 = 1`, and `Int.tmod (-7) 3 = -1`. -/
theorem emod_values :
    (-7 : Int) % 3 = 2 ∧ (-7 : Int) % (-3) = 2 ∧ (7 : Int) % (-3) = 1 ∧
      (-7 : Int).tmod 3 = -1 := by
  decide

/-- `emod_small` at `a = -7`, `b = 3`. -/
theorem emod_small_negative_positive : IntSmall ((-7 : Int) % 3) :=
  emod_small (by decide) (by decide)

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms emodFastPath_negative_positive emodFastPath_negative_negative
  emodFastPath_positive_negative rem_negative_positive emod_values emod_small_negative_positive

end CertiLeanTest.Header.IntEmodWord
