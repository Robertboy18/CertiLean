/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for `f.certified.total` at a `Nat` result

`certilean` states `f.certified.total` for a certified scalar body whose result type is `Nat`
(`Tactic.Certify.totalTheorem?`, `Source.Claim.totalCorrect_of_refines_denote_nat`): at every
runtime interface, every execution of a call of the Clight function ends, and every outcome is
the tagged word `.long (taggedWord n)` (`Source.Claim.MemRep.nat`) of the value `n` of the
function. The literals of these bodies call the header's `lean_unsigned_to_nat`, whose small
branch makes no external call
(`Concrete.Runtime.Clight1Literal.literalUnsignedToNat_internalSteps`).

* `five : UInt32 → Nat` (a constant) and `natOf : Bool → Nat` (a `cases` block on a `Bool`
  parameter);
* `Tone.ctorIdx : Tone → Nat` and `Tone.rank : Tone → Nat` (a `cases` block on an enumeration
  parameter);
* from `f.certified.total`, `certilean` also states `f.certified.returnsValue`, the call
  returning the tagged word `.uint64 (taggedWord (f x))` (`Returns.of_forall_totalValue`; tested
  at `five`);
* `wide : UInt8 → Nat` (the literal `2 ^ 32`, which the emitter builds with `lean_uint64_to_nat`):
  no `total`; the body validator leaves its literal as a hole, so `certilean` fails.
-/

namespace CertiLeanTest.Certify.TotalNat

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd

/-- The natural number `5`, ignoring a word. -/
def five (_ : UInt32) : Nat := 5

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean five

/-- Level 3 at Clight for `five`: every execution of a call of its Clight function on a word ends,
and every outcome is the tagged word of `5`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem five.certified.program runtime five.certified.function)
      (clightCallInputs five.certified.program runtime fun x : UInt32 =>
        List.map scalarValue [.uint32 x])
      (clightValueOutputs five.certified.program runtime
        (MemRep.nat.holds CompCert.V318.Concrete.Memory.empty)
        (MemRep.nat.functional CompCert.V318.Concrete.Memory.empty))
      five :=
  five.certified.total runtime

/-- The call of `five`'s Clight function on `x` returns the tagged word of `five x`:
`five.certified.returnsValue` (`Returns.of_forall_totalValue` on `five.certified.total`, whose
outcomes `MemRep.nat.holds` pin the word by `MemRep.nat_value`), with no `Returns` as a premise. -/
example (x : UInt32) :
    Returns five.certified.program five.certified.function [.uint32 x]
      (.uint64 (CompCert.V318.Concrete.Runtime.taggedWord (five x))) :=
  five.certified.returnsValue x

/-- `1` when `b` is true and `2` otherwise. -/
def natOf (b : Bool) : Nat := if b then 1 else 2

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natOf

/-- An enumeration of three tones. -/
inductive Tone where
  | low
  | mid
  | high

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Tone.ctorIdx

/-- `10`, `20` or `30` by tone. -/
def Tone.rank : Tone → Nat
  | .low => 10
  | .mid => 20
  | .high => 30

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Tone.rank

/-- The natural number `2 ^ 32`, ignoring a byte. -/
def wide (_ : UInt8) : Nat := 4294967296

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.TotalNat.wide (witness hole): let _x.2 := 4294967296;
-/
#guard_msgs (substring := true, drop warning, all) in
certilean wide

/-- The literal `2 ^ 32` has no `total`: the body is not certified, its literal is a hole. -/
example : True := by
  run_tac do
    if (← Lean.getEnv).contains `CertiLeanTest.Certify.TotalNat.wide.certified.total then
      Lean.throwError "wide.certified.total was added"
  trivial

#check @five.certified.total
#check @natOf.certified.total
#check @Tone.ctorIdx.certified.total
#check @Tone.rank.certified.total

/--
info: 'CertiLeanTest.Certify.TotalNat.five.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms five.certified.total

/--
info: 'CertiLeanTest.Certify.TotalNat.natOf.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms natOf.certified.total

/--
info: 'CertiLeanTest.Certify.TotalNat.Tone.ctorIdx.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tone.ctorIdx.certified.total

/--
info: 'CertiLeanTest.Certify.TotalNat.Tone.rank.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tone.rank.certified.total

end CertiLeanTest.Certify.TotalNat
