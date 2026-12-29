/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Std.Time.DateTime.PlainDateTime
import Std.Time.DateTime.Timestamp

/-!
# A projected integer and a warm tagged operand

Check both operand orders, nested object slots, an ignored prefix and
the full dependent argument list. The supplied integer may be an MPZ
even when the installed constant must fit in a tagged word.
-/

namespace CertiLean.Tactic.StoredOperandTests

open Std.Time

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Int.Nonneg.num_cert

example (n : Int) := Int.Nonneg.num_cert.certified.total n
example := Int.Nonneg.num_cert.certified.total (-(2 ^ 130))

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Duration.toDays

example (d : Duration) := Duration.toDays.certified.total d
example := Duration.toDays.certified.total (.ofSeconds (.ofInt (2 ^ 130)))

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Timestamp.toMinutesSinceUnixEpoch

example (stamp : Timestamp) := Timestamp.toMinutesSinceUnixEpoch.certified.total stamp

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.PlainDateTime.millisecond

example (dt : PlainDateTime) := PlainDateTime.millisecond.certified.total dt

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Internal.Bounded.LE.succ

example {lo hi : Int} (x : Internal.Bounded.LE lo hi) (h : x.val < hi) :=
  @Internal.Bounded.LE.succ.certified.total lo hi x h

open CompCert.V318 EmitC
open Header.Inline.ObjectBody (object)

/-- Keep precisely the projected index and the two ABI argument names.
Ignore the addresses so the two negative controls work for all once cells. -/
private def uses : Clight.Statement → List UInt32 × List Clight.Ident
  | .label _ body => uses body
  | .sequence (.sequence (.sequence _ (.call _ _ [.variable _ _, .constInt n _])) _) next =>
    (n :: (uses next).1, (uses next).2)
  | .sequence (.sequence (.sequence _ (.call _ _ [.variable x _, .variable y _])) _) _ =>
    ([], [x, y])
  | .sequence _ next => uses next
  | _ => ([], [])

/-- The candidate sites below replace all three addresses, so these
initial values never enter the check. -/
private noncomputable def names : StoredOperand.Layout :=
  let i := Duration.toDays.certified.input
  (StoredOperand.inspect i.function 0 [0] false i.identifier i.identifier i.identifier).get
    (by decide +kernel)

-- Even with a correct warm read, the division cannot be reversed.
example (ids slot cell init fs) :
    ¬ StoredOperand.Checked Duration.toDays.certified.input
      { names with slot, cell, init, reverse := true } ids object fs := by
  intro ok
  have bad := congrArg (fun f => uses f.body) ok.shape
  change uses Duration.toDays.certified.input.function.body = ([0], [names.saved, names.site.arg])
    at bad
  revert bad
  decide +kernel

-- The second object field also represents an Int, but it is a different field.
example (ids slot cell init fs) :
    ¬ StoredOperand.Checked Duration.toDays.certified.input
      { names with slot, cell, init, fields := names.fields.map fun f => { f with field := 1 } }
      ids object fs := by
  intro ok
  have bad := congrArg (fun f => (uses f.body).1) ok.shape
  change (uses Duration.toDays.certified.input.function.body).1 = [1] at bad
  revert bad
  decide +kernel

end CertiLean.Tactic.StoredOperandTests
