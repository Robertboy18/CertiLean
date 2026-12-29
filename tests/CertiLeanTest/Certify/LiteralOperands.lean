/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Init
import Lean.Data.Markdown.Block

/-!
# Releasing an arithmetic intermediate after comparison

The examples cover a direct comparison, a worker with an unused
parameter, a reversed subtraction and a literal used twice.
-/

namespace CertiLean.Tactic.LiteralOperandTests

open EmitC CompCert.V318 Concrete Concrete.Runtime

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Nat.blt

example (x y : Nat) (d : DigitTable) := Nat.blt.certified.total x y d

-- The increment crosses the immediate range.
example (d : DigitTable) := Nat.blt.certified.total (2 ^ 63 - 1) (2 ^ 63) d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.instDecidableLtPos

example {s : String} (x y : s.Pos) (d : DigitTable) :=
  String.instDecidableLtPos.certified.total x y d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Fin.rev

example {n : Nat} (x : Fin n) (d : DigitTable) := Fin.rev.certified.total x d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Markdown.Columns.tabWidth

example (x : Lean.Markdown.Columns) (d : DigitTable) :=
  Lean.Markdown.Columns.tabWidth.certified.total x d

-- Switching the incremented and the compared arguments changes the checked slots.
example :
    ¬ (⟨2, [1, 0], rfl, by decide +kernel, by decide +kernel⟩ : DirectCall.Slots 2).Matches
      (((ArithmeticChain.LiteralOperands.inspect Nat.blt.certified.input.function false false).get
        (by decide +kernel)).selection false) := by
  intro h
  have bad := congrArg (fun xs => xs.map (Option.map Prod.fst)) h.2
  revert bad
  decide +kernel

end CertiLean.Tactic.LiteralOperandTests
