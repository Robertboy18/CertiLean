/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Certify

/-! # Immediate ST results for a branch, an unboxed scalar and an erased world. -/

namespace CertiLeanTest.Certify.StateTotal

def flag (b : Bool) : ST Unit Nat := if b then pure 7 else pure 4
def byte (x : UInt8) : ST Unit UInt8 := pure x
def typed {σ : Type} (b : Bool) : ST σ Nat := pure (if b then 11 else 0)

certilean flag
certilean byte
certilean typed

#assert_axioms flag.certified.total byte.certified.total
#assert_axioms typed.certified.total

end CertiLeanTest.Certify.StateTotal
