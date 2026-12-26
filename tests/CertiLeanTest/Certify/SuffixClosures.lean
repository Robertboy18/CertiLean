/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Claim

/-!
# Closure calls before an operation without release evidence

`lean_task_pure` has a contract only without the release part of the tie, so a body that calls it
after a decrement is certified in two parts (`RouteSuffix.check`).

* `answered` applies a closure in the first part. Its claims keep the premise
  `RouteForeignClosuresAt` on the calls of the closure, and the one from the reached memories is a
  `∀` over the code maps of the program.
* `finished` has the same two parts and no closure. Its claim from the reached memories has no
  premise.
-/

namespace CertiLeanTest.Certify.SuffixClosures

open Lean
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime (CodePointers)

/-- Applies `f` and releases the pair before it makes the finished task. -/
def answered (f : Nat → Nat) (pair : Nat × Nat) : Task Nat := Task.pure (f pair.1)

/-- The same two parts without a closure. -/
def finished (pair : Nat × Nat) : Task Nat := Task.pure pair.1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean answered

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean finished

example := fun gives => (answered.certified.refines gives :
  HeaderSuffixClosuresRefines _ _ gives _ _ _ _ _)

example := fun gives => (finished.certified.refines gives : HeaderSuffixRefines _ _ gives _ _ _ _)

/-- The claim from every reached memory holds at each code map of the program and each nesting depth
at which the calls of the closure run. -/
example := fun gives (codes : Name → Concrete.Value)
    (named : CodePointers answered.certified.program
      (answered.certified.input.resolved.context answered.certified.input.runtime) codes)
    calls depth foreign =>
  (answered.certified.refines_reached gives codes named calls depth foreign :
    CountedStaticReachedRunsAt codes answered.certified.program _ _ _ _ _
      answered.certified.function answered.certified.declaration answered.certified.code)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms answered.certified.refines_reached finished.certified.refines_reached

run_meta do
  let env ← getEnv
  let premises (claim : Name) := (CertiLeanCertify.claimReportWithReached env claim).1.1
  let reached := premises ``answered.certified.refines_reached
  unless reached.any fun found => found.size == 1 &&
      found.all (·.startsWith "RouteForeignClosuresAt calls ") do
    throwError "answered: {reached}"
  let reached := premises ``finished.certified.refines_reached
  unless reached == some #[] do throwError "finished: {reached}"

end CertiLeanTest.Certify.SuffixClosures
