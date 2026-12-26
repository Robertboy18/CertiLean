/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.ArrayCall.Counted
import CertiLeanTest.Certify.ArrayModule
import CertiLeanTest.Certify.CountedCalls
import CertiLeanTest.Certify.CountedMembers
import CertiLeanTest.Certify.CountedRead
import CertiLeanTest.Header.ApplyCallees
import CertiLeanTest.Heap.CoveredJoinsVoid

/-!
# Names of the modeled externs are excluded once

The entry check of a declaration decides that it does not have the name of a modeled extern
(`CalleeEntryReady.notExtern`). Every claim about a module asks for this fact about each member. Its proof
takes the fact from the readiness of the member (`Module.notExterns`), so the kernel compares the names once.

There is one function here for each place that states such a claim. A readiness of another declaration is no
proof: the kernel rejects it.
-/

namespace CertiLeanTest.Certify.EntryFacts

open Lean Meta CertiLean CertiLean.EndToEnd CertiLean.Tactic.Certify

/-- Whether the proof of the theorem `name` contains a decision about the names of the modeled externs, itself or
in an auxiliary theorem of it. -/
partial def decidesNames (name : Name) : MetaM Bool := do
  let some proof := (← getConstInfo name).value? (allowOpaque := true) | throwError "no proof of {name}"
  let decision (e : Expr) : Bool :=
    (e.isAppOf ``of_decide_eq_true || e.isAppOf ``Decidable.decide) &&
      (e.find? (·.isConstOf ``Source.primNames)).isSome
  if (proof.find? decision).isSome then return true
  (proof.getUsedConstants.filter fun c => c != name && (privateToUserName name).isPrefixOf (privateToUserName c)).anyM
    decidesNames

/-- A decision in the proof itself, so the search finds one when it is there. -/
theorem direct : `other ∉ Source.primNames := of_decide_eq_true (Eq.refl true)

/-- A decision in an auxiliary theorem. -/
theorem auxiliary : `other ∉ Source.primNames := by decide +kernel

run_meta
  for name in [``direct, ``auxiliary] do
    unless ← decidesNames name do throwError "the search misses the decision of {name}"

-- The fact excludes something.
example : ``Nat.add ∈ Source.primNames := by decide +kernel

run_meta
  for name in [
      -- the array module route
      ``ArrayModule.mkPair.certified.refines,
      -- the contract module route, with and without the reads of the `Array` table
      ``ArrayCall.getOr.certified.refines, ``CertiLean.Tactic.CountedMembersTests.quadOf.certified.refines,
      -- the module route under the counts, and its form that reads once cells
      ``CertiLean.Tactic.CountedCallsTests.callPair.certified.refines, ``CountedRead.lexPair.certified.refines,
      -- a module that applies a closure
      ``Header.ApplyCallees.pairThenApply.certified.refines,
      -- the covered route with reset blocks
      ``Heap.CoveredJoinsVoid.actionWrap.certified.refines] do
    if ← decidesNames name then throwError "{name} decides again that no member has the name of a modeled extern"

open CertiLean.Tactic.CountedMembersTests in
/-- What the claim about the module of `quadOf` asks for `quadOf` itself. -/
def Excluded : Prop := ∀ member ∈ [quadOf.certified.input], member.declaration.name ∉ Source.primNames

open CertiLean.Tactic.CountedMembersTests in
run_meta
  let some premise := (← getConstInfo ``Excluded).value? | throwError "no statement"
  let accepted (ready : Name) : MetaM Bool := do
    let proof ← Module.notExterns premise [(mkConst ``quadOf.certified.input, mkConst ready)]
    let checked := (← getEnv).addDeclCore 0 1000000
      (.thmDecl { name := `excluded, levelParams := [], type := premise, value := proof }) none
    return checked matches .ok _
  unless ← accepted ``quadOf.certified.ready do throwError "the readiness of `quadOf` is refused"
  if ← accepted ``quadOf.certified.callee.CertiLean.Tactic.CountedMembersTests.twice.ready then
    throwError "the readiness of `twice` is taken for `quadOf`"

end CertiLeanTest.Certify.EntryFacts
