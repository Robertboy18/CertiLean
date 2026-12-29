/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Lean.Compiler.LCNF.Basic

/-!
# Decisions on natural-number literals

Both a single comparison and a chain run on every represented natural.
The encoding must identify the original enumeration, including its last
constructor on an input above the final threshold.
-/

namespace CertiLean.Tactic.CompareTreeTests

open EmitC

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Ordering.ofNat

example (n : Nat) :
    CompareTree.Computes Ordering.ofNat.certified.input n
      (fun x : Ordering => x.ctorIdx.toUInt8)
      (by
        intro a b h
        cases a <;> cases b <;> first | rfl | (injection h with h; cases h))
      (Ordering.ofNat n) :=
  Ordering.ofNat.certified.total n

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Compiler.LCNF.Purity.ofNat

example (n : Nat) :
    CompareTree.Computes Lean.Compiler.LCNF.Purity.ofNat.certified.input n
      (fun x : Lean.Compiler.LCNF.Purity => x.ctorIdx.toUInt8)
      (by
        intro a b h
        cases a <;> cases b <;> first | rfl | (injection h with h; cases h))
      (Lean.Compiler.LCNF.Purity.ofNat n) :=
  Lean.Compiler.LCNF.Purity.ofNat.certified.total n

-- No restriction of the input to a tagged machine integer.
example := Ordering.ofNat.certified.total (2 ^ 130)

end CertiLean.Tactic.CompareTreeTests
