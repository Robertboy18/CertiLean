/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Run
import Std.Data.ExtHashMap.Basic
import Std.Time.Duration
import Init.Data.String.Pattern.Basic

/-!
# Numerical reads from constructor arguments

These declarations exercise a nonzero index, a signed value, a dependent
match with two alternatives, and a size defined on a quotient.
-/

namespace CertiLean.Tactic.NumericFieldTests

open EmitC.NumericField

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ByteArray.Iterator.pos

-- The iterator's second object slot is a natural.
example (it : ByteArray.Iterator) :
    Computes ByteArray.Iterator.pos.certified.input
      ((inspect ByteArray.Iterator.pos.certified.function 0 1).get (by decide +kernel))
      .natural it.idx (fun n => n) (fun _ _ h => h) it.pos :=
  ByteArray.Iterator.pos.certified.total it

-- The first object slot would read the array instead.
example :
    ¬ ((inspect ByteArray.Iterator.pos.certified.function 0 0).get (by decide +kernel)).Matches
      ByteArray.Iterator.pos.certified.function := by
  intro h
  have bad := h.1
  revert bad
  decide +kernel

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Duration.toSeconds

-- Signed offsets can require MPZ storage.
example (d : Std.Time.Duration) :
    Computes Std.Time.Duration.toSeconds.certified.input
      ((inspect Std.Time.Duration.toSeconds.certified.function 0 0).get (by decide +kernel))
      .integer d.second.val (fun s : Std.Time.Second.Offset => s.val)
      (by intro a b h; cases a; cases b; cases h; rfl) d.toSeconds :=
  Std.Time.Duration.toSeconds.certified.total d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Slice.Pattern.SearchStep.endPos

-- The constructor layouts independently select the final position.
example {s : String.Slice} (step : String.Slice.Pattern.SearchStep s) :
    Computes String.Slice.Pattern.SearchStep.endPos.certified.input
      ((inspect String.Slice.Pattern.SearchStep.endPos.certified.function 1 1).get
        (by decide +kernel))
      .natural
      (String.Slice.Pattern.SearchStep.casesOn step
        (fun _ p => p.offset.byteIdx) (fun _ p => p.offset.byteIdx))
      (fun p : s.Pos => p.offset.byteIdx)
      (fun _ _ h => String.Slice.Pos.ext (String.Pos.Raw.ext h)) step.endPos :=
  String.Slice.Pattern.SearchStep.endPos.certified.total step

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.ExtHashMap.size

-- The underlying representative must give the same size for every choice.
example {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (m : Std.ExtHashMap α β) :
    Computes Std.ExtHashMap.size.certified.input
      ((inspect Std.ExtHashMap.size.certified.function 6 0).get (by decide +kernel))
      .natural m.size (fun n => n) (fun _ _ h => h) m.size :=
  Std.ExtHashMap.size.certified.total m

end CertiLean.Tactic.NumericFieldTests
