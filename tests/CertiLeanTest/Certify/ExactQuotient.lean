/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Contract.Nat.Scalar
import CertiLeanCertify.Claim
import CertiLeanTest.Certify.EarlierDecision

/-!
# Certifying exact quotients

The C call drops the divisibility proof. Each example checks the generated claim at
all arguments with the source step of the exact quotient.
-/

namespace CertiLeanTest.Certify.ExactQuotient

/-- Natural quotient with an erased witness. -/
def natural (a b : Nat) (h : b ∣ a) := Nat.divExact a b h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natural

/-- The automatic route proves the exact-quotient claim for the recorded body. -/
example : CertiLean.EndToEnd.ExactCallRefines natural.certified.program
    natural.certified.function natural.certified.declaration natural.certified.code :=
  natural.certified.refines

/-- Signed quotient with an erased witness. -/
def integer (a b : Int) (h : b ∣ a) := Int.divExact a b h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean integer

/-- The signed operation uses the same closing theorem. -/
example : CertiLean.EndToEnd.ExactCallRefines integer.certified.program
    integer.certified.function integer.certified.declaration integer.certified.code :=
  integer.certified.refines

/-- One body containing both operations must check both sets of dependencies. -/
def pair (a : Nat) (b : Int) :=
  (Nat.divExact a a (Nat.dvd_refl _), Int.divExact b b (Int.dvd_refl _))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pair

/-- The mixed body closes without a premise for a missing header definition. -/
example : CertiLean.EndToEnd.ExactCallRefines pair.certified.program
    pair.certified.function pair.certified.declaration pair.certified.code :=
  pair.certified.refines

/--
info: some #[]
---
info: EndToEnd.exactCallRuntime under the MPZ tie at the caller's word ghost, with the big-number contracts for exact division on divisible inputs; in a model that permits every outcome of each number contract
-/
#guard_msgs in
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  Lean.logInfo m!"{repr (CertiLeanCertify.claimPremises env ``natural.certified.refines)}"
  Lean.logInfo (CertiLeanCertify.claimScope env ``integer.certified.refines)

/-- A subsequent conversion has no step in the exact-quotient profile. -/
def badNat (a : Nat) := Int.ofNat (Nat.divExact a a (Nat.dvd_refl _))

/--
error: certilean: G (residual): callee: the array route with the exact quotients of `Nat` and `Int`:
the search with node checks under BodyProfile.exactAt leaves 1 hole (witness arrayCall (hole)): let
_x.3 := Int.ofNat _uniq.2
-/
#guard_msgs (drop warning, all) in
certilean_before_passes badNat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean badNat
example := (badNat.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ (.tables gives) (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.layerRegistry))

/-- The counted route can take an absolute value after the integer quotient. -/
def badInt (a : Int) := Int.natAbs (Int.divExact a a (Int.dvd_refl _))

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLeanTest.Certify.ExactQuotient.badInt (witness hole, without node checks): let _x.2 :=
Int.divExact a.1 a.1 ◾; the search has no case for this node, and the search with node checks leaves
a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes badInt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean badInt
example := (badInt.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ (.tables gives) false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry))

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Every natural-number extern rejects a missing operand list, including gcd
and log2 whose guards at the right arity are unrestricted. -/
theorem noEmptyCall (op : CertiLean.Source.Model.NatCallOp) (ghost : MpzGhost)
    (memory : Memory.State) (n : Nat) : ¬ Contract.NatCall.Domain op ghost memory [] n := by
  rintro ⟨ns, reads, guard, _⟩
  cases reads
  cases op <;> exact guard

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms noEmptyCall

/-- A nonzero shift or a power of two with an oversized exponent would panic. -/
example : ¬ CertiLean.Source.Model.NatCallOp.Guard .shiftLeft [1, 2 ^ 32] ∧
    ¬ CertiLean.Source.Model.NatCallOp.Guard .pow [2, 2 ^ 32] := by
  simp [CertiLean.Source.Model.NatCallOp.Guard]

/-- The word path rejects both an untaggable result and a shift wrapping to zero. -/
example : Contract.NatCall.shiftFast (.long (taggedWord (2 ^ 62))) (.long (taggedWord 1)) =
      none ∧
    Contract.NatCall.shiftFast (.long (taggedWord (2 ^ 62))) (.long (taggedWord 2)) = none :=
  ⟨rfl, rfl⟩

/-- Zero returns before any attempt to unbox a large count. -/
example (count : Value) :
    Contract.NatCall.shiftFast (.long (taggedWord 0)) count = some (.long (taggedWord 0)) := by
  cases count <;> rfl

/-- Above `UINT_MAX` only the constant powers can return. -/
example (e : Nat) (large : 2 ^ 32 ≤ e) :
    CertiLean.Source.Model.NatCallOp.pow.Guard [0, e] ∧
    CertiLean.Source.Model.NatCallOp.pow.Guard [1, e] ∧
      ¬ CertiLean.Source.Model.NatCallOp.pow.Guard [2, e] := by
  simp [CertiLean.Source.Model.NatCallOp.Guard, Nat.not_lt.mpr large]

end CertiLeanTest.Certify.ExactQuotient
