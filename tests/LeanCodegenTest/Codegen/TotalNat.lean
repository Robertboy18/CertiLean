/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for `f.codegen.total` at a `Nat` result

`certify_codegen` states `f.codegen.total` for a certified scalar body whose result type is `Nat`
(`Tactic.Codegen.totalTheorem?`, `Source.Claim.totalCorrect_of_refines_denote_nat`): at every
runtime interface, every execution of a call of the Clight function ends, and every outcome is
the tagged word `.long (taggedWord n)` (`Source.Claim.MemRep.nat`) of the value `n` of the
function. The literals of these bodies call the header's `lean_unsigned_to_nat`, whose small
branch makes no external call
(`Concrete.Runtime.Clight1Literal.literalUnsignedToNat_internalSteps`).

* `five : UInt32 → Nat` (a constant) and `natOf : Bool → Nat` (a `cases` block on a `Bool`
  parameter);
* `Tone.ctorIdx : Tone → Nat` and `Tone.rank : Tone → Nat` (a `cases` block on an enumeration
  parameter);
* from `f.codegen.total`, `certify_codegen` also states `f.codegen.returnsValue`, the call
  returning the tagged word `.uint64 (taggedWord (f x))` (`Returns.of_forall_totalValue`; tested
  at `five`);
* `wide : UInt8 → Nat` (the literal `2 ^ 32`, which the emitter builds with `lean_cstr_to_nat`):
  no `total`; the body validator leaves its literal as a hole, so `certify_codegen` fails.
-/

namespace LeanCodegenTest.Codegen.TotalNat

open LeanCodegen LeanCodegen.Source.Claim LeanCodegen.EndToEnd

/-- The natural number `5`, ignoring a word. -/
def five (_ : UInt32) : Nat := 5

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen five

/-- Level 3 at Clight for `five`: every execution of a call of its Clight function on a word ends,
and every outcome is the tagged word of `5`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem five.codegen.program runtime five.codegen.function)
      (clightCallInputs five.codegen.program runtime fun x : UInt32 =>
        List.map scalarValue [.uint32 x])
      (clightValueOutputs five.codegen.program runtime
        (MemRep.nat.holds CompCert.V318.Concrete.Memory.empty)
        (MemRep.nat.functional CompCert.V318.Concrete.Memory.empty))
      five :=
  five.codegen.total runtime

/-- The call of `five`'s Clight function on `x` returns the tagged word of `five x`:
`five.codegen.returnsValue` (`Returns.of_forall_totalValue` on `five.codegen.total`, whose
outcomes `MemRep.nat.holds` pin the word by `MemRep.nat_value`), with no `Returns` as a premise. -/
example (x : UInt32) :
    Returns five.codegen.program five.codegen.function [.uint32 x]
      (.uint64 (CompCert.V318.Concrete.Runtime.taggedWord (five x))) :=
  five.codegen.returnsValue x

/-- `1` when `b` is true and `2` otherwise. -/
def natOf (b : Bool) : Nat := if b then 1 else 2

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen natOf

/-- An enumeration of three tones. -/
inductive Tone where
  | low
  | mid
  | high

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen Tone.ctorIdx

/-- `10`, `20` or `30` by tone. -/
def Tone.rank : Tone → Nat
  | .low => 10
  | .mid => 20
  | .high => 30

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen Tone.rank

/-- The natural number `2 ^ 32`, ignoring a byte. -/
def wide (_ : UInt8) : Nat := 4294967296

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of LeanCodegenTest.Codegen.TotalNat.wide (witness hole): let _x.2 := 4294967296;
-/
#guard_msgs (substring := true, drop warning, all) in
certify_codegen wide

/-- The literal `2 ^ 32` has no `total`: the body is not certified, its literal is a hole. -/
example : True := by
  run_tac do
    if (← Lean.getEnv).contains `LeanCodegenTest.Codegen.TotalNat.wide.codegen.total then
      Lean.throwError "wide.codegen.total was added"
  trivial

#check @five.codegen.total
#check @natOf.codegen.total
#check @Tone.ctorIdx.codegen.total
#check @Tone.rank.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalNat.five.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms five.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalNat.natOf.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms natOf.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalNat.Tone.ctorIdx.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tone.ctorIdx.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalNat.Tone.rank.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tone.rank.codegen.total

end LeanCodegenTest.Codegen.TotalNat
