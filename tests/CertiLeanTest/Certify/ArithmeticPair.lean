/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Lean.Data.Lsp.LanguageFeatures
import Std.Time.Internal.Bounded

/-!
# A parameter used twice and a unary operation

The first example uses one parameter in both calls. The signed examples
negate one argument in the first call and add the other in the second.
All conclusions hold for an arbitrary table of MPZ digits.
-/

namespace CertiLean.Tactic.ArithmeticPairTests

open EmitC CompCert.V318 Concrete Concrete.Runtime
open Std.Time.Internal.Bounded

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Lsp.SemanticTokenModifiers.sdiff

example (x y : Lean.Lsp.SemanticTokenModifiers) (d : DigitTable) :=
  Lean.Lsp.SemanticTokenModifiers.sdiff.certified.total x y d

example (x : Lean.Lsp.SemanticTokenModifiers) (d : DigitTable) :=
  Lean.Lsp.SemanticTokenModifiers.sdiff.certified.total x x d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Internal.Bounded.LE.sub

example {n m : Int} (x : Std.Time.Internal.Bounded.LE n m) (a : Int) (d : DigitTable) :=
  Std.Time.Internal.Bounded.LE.sub.certified.total x a d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Internal.Bounded.LE.subBounds

example {n m i j : Int} (x : Std.Time.Internal.Bounded.LE n m)
    (y : Std.Time.Internal.Bounded.LE i j) (d : DigitTable) :=
  Std.Time.Internal.Bounded.LE.subBounds.certified.total x y d

-- The second call must use the same parameter supplied to the bitwise operation.
example :
    let l := (ArithmeticChain.Pair.inspect
      Lean.Lsp.SemanticTokenModifiers.sdiff.certified.input.function
      false true).get (by decide +kernel)
    l.other = l.left ∧ l.other ≠ l.right := by
  decide +kernel

end CertiLean.Tactic.ArithmeticPairTests
