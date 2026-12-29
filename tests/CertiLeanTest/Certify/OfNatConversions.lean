/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Report.Claim.Report

/-!
# Total correctness of the conversions `Nat.toUInt8` to `Nat.toUInt64`

`certilean` certifies each of the four conversions on the call route at the dispatcher, with the
theorems `computes`, `total` and `returnsAtCalls`. Their C functions `lean_uintN_of_nat` call the
external function `lean_uintN_of_big_nat` in the branch for a big number, which the lowering
declares for `lean_uint64_of_nat` (`ToClight.ofNatBigKinds`): the contract of `UInt64.ofNatLT`
needs it. The total theorem takes a program that declares it since it is a big-number function of
`lean.h` (`EndToEnd.bignumName`), of which the dispatcher has no call. The first example states this
for the helper of every conversion from `Nat` and from `Int`, declared or not. The claims cover the numbers
below `2 ^ 63`, and the report states this domain. The last test is the refusal of an external function that
is neither known to the dispatcher nor a big-number function.
-/

namespace CertiLeanTest.Certify.OfNatConversions

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime (taggedWord)
open CertiLean.EmitC CertiLean.EndToEnd CertiLean.Runtime
open CertiLean.Tactic.Certify

/-- The helper of every conversion is a big-number function, so a program that declares it keeps
the total correctness claims of the functions that call the conversion. -/
example (kind : OfNatClight.Kind) :
    bignumName kind.bigSymbol = true ∧ bignumName kind.intBigSymbol = true := by
  cases kind <;> decide +kernel

/-- From every memory and call continuation of the dispatcher, the call of `function` on the tagged
word of a natural number below `2 ^ 63` returns the scalar `result` of the number. -/
abbrev Converts (program : CheckedProgram) (function : Clight.Function) (result : Nat → Scalar) :
    Prop :=
  ∀ n : { n : Nat // n < 2 ^ 63 },
    ReturnsAtCalls program (dispatcher program) function [.uint64 (taggedWord n.val)]
      (result n.val)

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Nat.toUInt8

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Nat.toUInt16

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Nat.toUInt32

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Nat.toUInt64

/-- A function that the C file keeps as a call. -/
@[noinline]
def addWords (a b : UInt32) : UInt32 := a + b

/-- A call of it on machine words. -/
def sumOfWords (a b c : UInt32) : UInt32 := addWords (addWords a b) c

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean sumOfWords

example : Converts Nat.toUInt8.certified.program Nat.toUInt8.certified.function
    (.uint8 ·.toUInt8) := Nat.toUInt8.certified.returnsAtCalls

example : Converts Nat.toUInt16.certified.program Nat.toUInt16.certified.function
    (.uint16 ·.toUInt16) := Nat.toUInt16.certified.returnsAtCalls

example : Converts Nat.toUInt32.certified.program Nat.toUInt32.certified.function
    (.uint32 ·.toUInt32) := Nat.toUInt32.certified.returnsAtCalls

example : Converts Nat.toUInt64.certified.program Nat.toUInt64.certified.function
    (.uint64 ·.toUInt64) := Nat.toUInt64.certified.returnsAtCalls

open Lean in
-- Each conversion has its `Computes` theorem and its total correctness claim at the dispatcher.
run_meta do
  for conversion in [``Nat.toUInt8, ``Nat.toUInt16, ``Nat.toUInt32, ``Nat.toUInt64] do
    let .thmInfo total ← getConstInfo (conversion ++ `certified ++ `total)
      | throwError "no level (3) claim of {conversion}"
    for used in [``CertiLean.Source.Claim.TotalCorrect, ``dispatcher] do
      unless total.type.getUsedConstants.contains used do
        throwError "the level (3) claim of {conversion} does not state {used}"
    unless total.value.getUsedConstants.contains (conversion ++ `certified ++ `computes) do
      throwError "the level (3) claim of {conversion} does not use its `Computes` theorem"

open CertiLeanCertify in
-- The claim of a conversion is at every memory, but for the numbers of a tagged word only, and the report says so. A
-- function on machine words has no such domain.
run_meta do
  for (function, expected) in [(``Nat.toUInt8, #[ArgumentDomain.reachedNumbers]), (``Nat.toUInt16, #[.reachedNumbers]),
      (``Nat.toUInt32, #[.reachedNumbers]), (``Nat.toUInt64, #[.reachedNumbers]), (``sumOfWords, #[])] do
    let claim ← reportedClaim function (function ++ `certified ++ `computes) #[function ++ `certified ++ `computes]
    unless claim.memories?.isNone && claim.premises? == some #[] do throwError "unexpected premises of {function}"
    unless claim.domains == expected do
      throwError "the report of {function} has the domains {claim.domains.map (·.name)}"

/-- The definitions of a function `caller` that calls the external function `name`. -/
private def callerOf (name : String) : List (Clight.Ident × Clight.GlobDef) :=
  let callee := LP64ClightContext.sourceIdentifier name
  [(LP64ClightContext.sourceIdentifier "caller", .function (.internal
      { returnType := .void, callingConvention := {}, parameters := [], variables := [],
        temporaries := [], body := .call none (.variable callee (.function [] .void {})) [] })),
    (callee, .function (.external (.external name { arguments := [], result := .void }) [] .void {}))]

/-- The number of big-number functions that `caller` calls in `callerOf name`. -/
private def bignumsOf (name : String) : Lean.MetaM Nat :=
  return (← Calls.calledBignums (callerOf name) [LP64ClightContext.sourceIdentifier "caller"]).length

/-- info: 1 -/
#guard_msgs in
#eval bignumsOf "lean_uint8_of_big_nat"

/-- error: the function caller calls the external function lean_nat_gcd, which is neither an external
of the dispatcher (`EndToEnd.dispatcherExternals`) nor a big-number function of lean.h
(`EndToEnd.bignumExternal`) -/
#guard_msgs (whitespace := lax) in
#eval bignumsOf "lean_nat_gcd"

end CertiLeanTest.Certify.OfNatConversions
