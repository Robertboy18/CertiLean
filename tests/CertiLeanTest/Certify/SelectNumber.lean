/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Init.Data.Nat.Basic
import Init.Data.String.PosRaw
import Std.Time.Internal.Bounded

/-!
# Selecting and retaining a number

The two polarities of the same numerical comparison retain different
operands. A forwarded signed comparison preserves all source indices.
The calls also permit two occurrences of the same heap number.
-/

namespace CertiLean.Tactic.SelectNumberTests

open CompCert.V318 Concrete Concrete.Runtime
open EmitC Header.Inline

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Nat.min

example (n : Nat) := Nat.min.certified.total n n

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Nat.max

example := Nat.max.certified.total (2 ^ 130) 5

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Pos.Raw.min

example (x y : String.Pos.Raw) := String.Pos.Raw.min.certified.total x y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Internal.Bounded.LE.max

example {n m : Int} (x : Std.Time.Internal.Bounded.LE n m) (y : Int) :=
  Std.Time.Internal.Bounded.LE.max.certified.total x y

-- One allocated number supplies both arguments, including above the tag limit.
example (p : CheckedProgram) (rt : Interface) (l : BinaryTest.Layout) (n : Nat) :
    ∃ m front v, (BinaryTest.inputs p rt l Numbers.nat n n).Rep ()
      ⟨front ++ [v, v], m, .stop⟩ := by
  obtain ⟨m, v, _, live, read⟩ := Numbers.nat.build (Numbers.extent.ready Memory.empty) n
  let front := List.replicate l.ignored.length v
  exact ⟨m, front, v, front, [v, v], rfl, (List.length_replicate ..).symm,
    .cons ⟨read, live⟩ (.cons ⟨read, live⟩ .nil)⟩

-- Reversing the selected branch cannot implement the same numerical order.
example (l : SelectNumber.Layout) (x y : Nat) (ne : x ≠ y) (test : Bool) :
    l.pick test x y ≠ l.pick (!test) x y := by
  cases test <;> cases pol : l.first <;> simp [SelectNumber.Layout.pick, pol, ne, Ne.symm ne]

end CertiLean.Tactic.SelectNumberTests
