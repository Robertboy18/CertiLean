/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Report.ClosureRuns
import CertiLeanTest.Certify.AccumulatorWrapper
import CertiLeanTest.Certify.ApplyRelease
import CertiLeanTest.Certify.CountedClosures
import CertiLeanTest.Certify.ForwardArguments
import CertiLeanTest.Certify.PapHead

/-!
# What the report says of the runs of closures

A claim about a body that applies closures assumes that the calls of their functions are runs of C
functions. `CertiLeanCertify.closureRuns?` reads that hypothesis off the statement of the theorem.
The examples here have one function for each kind of statement.

* On the older closure routes the hypothesis is about every closure (`CalleesRun`). `applyOneProj`
  builds none. `liftA` partially applies its own lambda and `optionForM` a function of another
  module, and the field lists these functions.
* The claims of the wrapper `List.all` and of the accumulator wrapper have it too, also the ones
  under the stated assumption on the arguments and from argument trees.
* These claims also have conditions on the memory after such a call, one hypothesis for each, and the
  report states all of them (`callConditions`).
* On the counted route the hypothesis is about the closures of functions that the module does not
  certify and partially apply, once for each nesting depth (`RouteForeignClosuresAt`). `addTwice`
  certifies the function of its closure, so the list is empty. `appendTwice` partially applies a
  function of another module.
* `addersOf` applies no closure, so its claim has no such hypothesis.

The last check goes through every definition of the library: only the forms that the report knows
(`closureRunForms`), the predicates of claims that it unfolds (`closureRunClaims`) and the
certificates of bodies name a run of the function of a closure. So no other claim has such a
hypothesis inside the definition of its predicate, where the report would miss it.
-/

namespace CertiLeanTest.Certify.ClosuresRun

open Lean Meta CertiLeanCertify
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

/-- Applies `f` two times. -/
@[noinline] def twice (f : List Nat → List Nat) (xs : List Nat) : List Nat := f (f xs)

/-- Gives a closure of a function of another module to a member that applies it. -/
def appendTwice (xs ys : List Nat) : List Nat := twice (List.append xs) ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean appendTwice

-- The claims of `appendTwice` and of `twice`, the other function of its module.
/-- info: #assert_axioms: checked 8, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere appendTwice

/-- Checks what the statement of `claim` assumes about the runs of closures. -/
def expect (claim : Name) (runs? : Option ClosureRuns) : MetaM Unit := do
  let found? ← closureRuns? (← getConstInfo claim).type
  unless found? == runs? do throwError "{claim}: {repr found?}"

/-- The two conditions on the calls of closures that every claim of the older routes here has, in the words of
the report. -/
def callsReturn : Array String :=
  #["they keep the local variables of the caller", "they return objects"]

/-- The condition that a claim has beside these when its body releases an object after such a call. -/
def callsKeepReady : String :=
  "they keep the values of the caller ready to be owned (ApplicationsKeepReady)"

/-- The hypothesis of the older routes, with the functions `built` that the module builds closures
of and the conditions `more` beside `callsReturn`. -/
def everyClosure (built : Array Name := #[]) (more : Array String := #[]) : ClosureRuns :=
  { hypotheses := #[``CalleesRun], conditions := callsReturn ++ more, arguments := true, built? := some built }

/-- The hypothesis of the counted route, with the functions `built` that the module builds closures
of and does not certify. -/
def foreignClosures (built : Array Name := #[]) : ClosureRuns :=
  { hypotheses := #[``RouteForeignClosuresAt], arguments := true, built? := some built }

run_meta do
  expect `CertiLean.Tactic.ApplyReleaseTests.applyOneProj.certified.refines
    (everyClosure (more := #[callsKeepReady]))
  expect `CertiLean.Tactic.PapHeadTests.liftA.certified.refines
    (everyClosure #[`CertiLean.Tactic.PapHeadTests.liftA._redArg._lam_0])
  expect `CertiLean.Tactic.PapHeadTests.optionForM.certified.refines (everyClosure #[``Option.forM])
  for claim in [`refines, `refines_reached, `refines_reached_assumed, `refines_trees] do
    expect (`List.all.certified ++ claim) (everyClosure (more := #[callsKeepReady,
      "they keep the objects that they do not reach (ApplicationsKeepUnreached)",
      "they keep the contents of the objects of the caller (ApplicationsKeepFrameShapes)"]))
  let counted := `CertiLeanTest.Certify.CountedClosures
  for claim in [`refines, `refines_reached] do
    expect (counted ++ `applyAll.certified ++ claim) foreignClosures
    expect (counted ++ `addTwice.certified ++ claim) foreignClosures
    expect (counted ++ `addersOf.certified ++ claim) none
    expect (`CertiLeanTest.Certify.ClosuresRun.appendTwice.certified ++ claim)
      (foreignClosures #[``List.appendTR])
  -- The claim in every program that contains the C file has the hypothesis too.
  expect ``appendTwice.certified.refines_in (foreignClosures #[``List.appendTR])

/-- The row of a claim in the JSON report, and the line of the plain report. -/
def printed (claim : Name) : MetaM String := do
  let rows ← closureRunRows [("refines", claim)] claim
  return "\n".intercalate
    ((Json.mkObj (closureRunFields rows)).compress :: (closureRunLines rows).toList)

/--
info: {"closuresRun":[{"arguments":true,"built":["Option.forM"],"conditions":["they keep the local variables of the caller","they return objects"],"hypotheses":["CalleesRun"],"limit":"without the rules of lean_apply_n, so no call is covered whose function applies a closure itself","reported":true,"role":"refines","theorem":"CertiLean.Tactic.PapHeadTests.optionForM.certified.refines"}]}
  closures run (refines): every call of a closure that the module does not build and of the closures that it builds of Option.forM is a run of its C function without the rules of lean_apply_n, so no call is covered whose function applies a closure itself (CalleesRun); the claim also assumes of these calls: they keep the local variables of the caller; they return objects
-/
#guard_msgs in
run_meta logInfo (← printed `CertiLean.Tactic.PapHeadTests.optionForM.certified.refines)

/-- info: {} -/
#guard_msgs in
run_meta logInfo (← printed `CertiLeanTest.Certify.CountedClosures.addersOf.certified.refines)

/-! ## No other form -/

/-- The certificates of bodies that apply closures and the definitions of the interface over them. A
claim is proved from them, and its statement names none. -/
def certificates : List Name := [
  ``ClosureSignaturesAt, ``ClosureOwnedBodyReady, ``ClosureOwnedBodiesReturn,
  ``ClosureBigCasesReadyOn, ``ClosureCasesReadyOn, ``ClosureCasesReadyWith, ``ClosureCasesReady,
  ``ClosureOwnedCallsRefineAt, ``ClosureOwnedCallsRefine]

run_meta do
  let env ← getEnv
  let library := `CertiLean
  -- The definitions of the library with the constants of the library that they name.
  let users : Array (Name × Array Name) := env.constants.fold (init := #[]) fun users name info =>
    if !library.isPrefixOf name || info matches .thmInfo _ then users
    else users.push (name, (info.getUsedConstantsAsSet.toList.filter library.isPrefixOf).toArray)
  let known := closureRunForms.map (·.1) ++ closureRunClaims ++ certificates ++
    [``CountedStoppedCallRunWith, ``CountedStoppedCallRun]
  -- Without the parts that Lean generates for the inductive ones, such as `below`.
  -- `CertifiedIn` says that a function may be one of a world. It has the claim `RefinesIn` of this
  -- function, and the closed world proves the hypothesis of that claim.
  let others := users.filter fun (name, used) =>
    used.any known.contains && !known.contains name && !known.contains name.getPrefix &&
      name != ``RouteFunction.CertifiedIn &&
      (env.find? name).any fun info => info.type.getForallBody.isProp
  unless others.isEmpty do throwError "other predicates on the runs of closures: {others.map (·.1)}"

end CertiLeanTest.Certify.ClosuresRun
