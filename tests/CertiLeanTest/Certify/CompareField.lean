/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Std.Data.ExtHashMap.Basic

/-!
# Predicates on numerical constructor fields

Both operand orders are exercised. A quotient must support the same
source predicate on every representative.
-/

namespace CertiLean.Tactic.CompareFieldTests

open EmitC

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ByteArray.Iterator.hasPrev

example (x : ByteArray.Iterator) :
    CompareField.Computes ByteArray.Iterator.hasPrev.certified.input
      ((CompareField.inspect ByteArray.Iterator.hasPrev.certified.function 0 1 true).get
        (by decide +kernel)) x.2 x.hasPrev :=
  ByteArray.Iterator.hasPrev.certified.total x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Rat.isInt

example (x : Rat) :
    CompareField.Computes Rat.isInt.certified.input
      ((CompareField.inspect Rat.isInt.certified.function 0 1 false).get
        (by decide +kernel)) x.den x.isInt :=
  Rat.isInt.certified.total x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.ExtHashMap.isEmpty

example (m : Std.ExtHashMap Nat Bool) := Std.ExtHashMap.isEmpty.certified.total m

end CertiLean.Tactic.CompareFieldTests
