/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Examples
import CertiLean.EndToEnd.Examples.Cases
import CertiLeanTest.Certify.Calls
import CertiLeanTest.Header.OfNat

/-!
# The units of the `EntryCheck` instances declare no `Int` body

Scope: the pipeline inputs `certified.input` of `answer`, `identity` and `classify`
(`CertiLean.EndToEnd.Examples`) and of `nextTwice` (`CertiLeanTest.Certify.Calls`), which the
tests of tests/CertiLeanTest/EndToEnd/EntryCheck.lean and
tests/CertiLeanTest/EndToEnd/EntryCheck/Calls.lean read.

`noIntBodies cfg e` tests that neither unit that the evaluation `e` lowers (its function section
`e.unit` and its file unit `e.fileUnit cfg`) declares an `Int` arithmetic body
(`ToClight.intArithBodies`), a conversion `lean_intN_to_int` (`ToClight.toIntBodies`) or a large
branch `lean_intN_of_big_int` (`ToClight.intBigKinds`). `inputNoIntBodies input` tests it at the
evaluation the input holds and at the evaluation of its recording (the one `EntryCheck.inputOf`
computes). The kernel decides `inputNoIntBodies` at the four inputs (`answer_inputNoIntBodies`,
`identity_inputNoIntBodies`, `classify_inputNoIntBodies`, `nextTwice_inputNoIntBodies`), and
refuses it at `toInt8` of `CertiLeanTest.Header.OfNat` (`n.toInt8`, whose unit declares
`lean_int8_of_nat`, whose large branch calls `lean_int8_of_big_int`).
-/

namespace CertiLeanTest.EndToEnd.EntryCheck.NoIntBodies

open CertiLean.EmitC
open CertiLean.EndToEnd

/-- Whether neither unit that the evaluation `e` lowers under `cfg` (its function section
`e.unit` and its file unit `e.fileUnit cfg`) declares an `Int` arithmetic body, a conversion
`lean_intN_to_int` or a large branch `lean_intN_of_big_int`. -/
def noIntBodies (cfg : Config) (e : Evaluation) : Bool :=
  [e.unit, e.fileUnit cfg].all fun unit =>
    (ToClight.intArithBodies unit.items).isEmpty && (ToClight.toIntBodies unit.items).isEmpty &&
      (ToClight.intBigKinds unit.items).isEmpty

/-- Whether `noIntBodies` holds at the evaluation of `input` and at the evaluation of its
recording under `Config.lp64With input.inlineClosure` (`false` when that evaluation fails). -/
def inputNoIntBodies (input : Closing.Input) : Bool :=
  noIntBodies (Config.lp64With input.inlineClosure) input.evaluation &&
    match evaluate (Config.lp64With input.inlineClosure) input.recording with
    | .ok e => noIntBodies (Config.lp64With input.inlineClosure) e
    | .error _ => false

/-- `inputNoIntBodies` holds at the input of `answer`. -/
theorem answer_inputNoIntBodies :
    inputNoIntBodies CertiLean.EndToEnd.Examples.answer.certified.input = true := by
  decide +kernel

/-- `inputNoIntBodies` holds at the input of `identity`. -/
theorem identity_inputNoIntBodies :
    inputNoIntBodies CertiLean.EndToEnd.Examples.identity.certified.input = true := by
  decide +kernel

/-- `inputNoIntBodies` holds at the input of `classify`. -/
theorem classify_inputNoIntBodies :
    inputNoIntBodies CertiLean.EndToEnd.Examples.classify.certified.input = true := by
  decide +kernel

/-- `inputNoIntBodies` holds at the input of `nextTwice`. -/
theorem nextTwice_inputNoIntBodies :
    inputNoIntBodies CertiLeanTest.Certify.Calls.nextTwice.certified.input = true := by
  decide +kernel

/-- The test is not vacuous: it fails at the input of `toInt8` (`n.toInt8`), whose units declare
`lean_int8_of_nat`, whose large branch calls `lean_int8_of_big_int` (`ToClight.intBigKinds`). -/
example : inputNoIntBodies CertiLeanTest.Header.OfNat.toInt8.certified.input = false := by
  decide +kernel

/-- `answer`'s certificate and `nextTwice`'s read the evaluation of the input's recording under
`Config.lp64With false`. -/
example : CertiLean.EndToEnd.Examples.answer.certified.input.inlineClosure = false ∧
    CertiLeanTest.Certify.Calls.nextTwice.certified.input.inlineClosure = false := by
  decide +kernel

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms answer_inputNoIntBodies identity_inputNoIntBodies classify_inputNoIntBodies
  nextTwice_inputNoIntBodies

end CertiLeanTest.EndToEnd.EntryCheck.NoIntBodies
