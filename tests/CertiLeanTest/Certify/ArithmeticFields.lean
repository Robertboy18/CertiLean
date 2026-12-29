/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Init.Data.String
import Init.Data.Float.Model
import Lean.Declaration

/-!
# Arithmetic and comparison on projected fields

The source telescope can include an implicit slice. Each theorem
quantifies over every digit table, including for large constructor fields.
-/

namespace CertiLean.Tactic.ArithmeticFieldTests

open EmitC CompCert.V318 Concrete Concrete.Runtime

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Slice.Pos.remainingBytes

example {s : String.Slice} (p : s.Pos) (d : DigitTable) :=
  @String.Slice.Pos.remainingBytes.certified.total s p d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.instDecidableIsAtEnd_1

example {s : String.Slice} (p : s.Pos) (d : DigitTable) :=
  @String.instDecidableIsAtEnd_1.certified.total s p d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Float.Model.Format.numBits

example (f : Float.Model.Format) (d : DigitTable) := Float.Model.Format.numBits.certified.total f d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.RecursorVal.getFirstIndexIdx

example (v : Lean.RecursorVal) (d : DigitTable) := Lean.RecursorVal.getFirstIndexIdx.certified.total v d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Substring.Raw.atEnd

example (s : Substring.Raw) (p : String.Pos.Raw) (d : DigitTable) :=
  Substring.Raw.atEnd.certified.total s p d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Slice.isEmpty

example (s : String.Slice) (d : DigitTable) := String.Slice.isEmpty.certified.total s d

-- Assigning two values to the same slot cannot meet the coverage check.
example (s : NaturalOperands.Slot) (a b c : Nat) (q : ArithmeticChain.Fields.Caller) :
    ¬ ArithmeticChain.Fields.Assignment q ⟨[(s, a), (s, b)], c⟩ a b c := by
  intro h
  exact (List.nodup_cons.mp h.distinct).1 (.head _)

end CertiLean.Tactic.ArithmeticFieldTests
