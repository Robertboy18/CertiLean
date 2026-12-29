/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Std.Async.System
import Std.Time.Date.Unit.Month

/-!
# Short-circuiting comparisons

Check a derived order on a natural-valued structure and the signed order
of a type carrying a proof. Both use the full numerical input representation.
-/

namespace CertiLean.Tactic.OrderPairTests

open EmitC Header.Inline

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Async.System.instOrdUserId.ord

example (x y : Std.Async.System.UserId) :
    OrderPair.Computes Std.Async.System.instOrdUserId.ord.certified.input
      ((OrderPair.inspect Std.Async.System.instOrdUserId.ord.certified.function).get
        (by decide +kernel)) Numbers.nat x.toNat y.toNat (compare x y) :=
  Std.Async.System.instOrdUserId.ord.certified.total x y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Month.instOrdOrdinal._aux_1

example (x y : Std.Time.Month.Ordinal) :
    OrderPair.Computes Std.Time.Month.instOrdOrdinal._aux_1.certified.input
      ((OrderPair.inspect Std.Time.Month.instOrdOrdinal._aux_1.certified.function).get
        (by decide +kernel)) Numbers.int x.val y.val (compare x.val y.val) :=
  Std.Time.Month.instOrdOrdinal._aux_1.certified.total x y

-- The order test and the equality test must resolve to distinct functions.
example :
    let l := (OrderPair.inspect Std.Time.Month.instOrdOrdinal._aux_1.certified.function).get
      (by decide +kernel)
    l.first.dec ≠ l.second.dec := by
  decide +kernel

end CertiLean.Tactic.OrderPairTests
