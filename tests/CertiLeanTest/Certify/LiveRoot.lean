/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Counted.Route
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Report

open Lean Lean.Elab Lean.Meta
open CertiLean.Tactic.Certify CertiLean.EndToEnd CertiLeanCertify
open CertiLean.CompCert.V318.Concrete

namespace CertiLeanTest.Certify.LiveRoot

set_option certified.callerHeaps true

/-- Return an imported pointer and a caller object without inspecting the pointer. -/
def capture (n : Nat) : Nat × IO.Ref StdGen := (n, IO.stdGenRef)

/-- Only one branch calls the getter. Its persistent receiver has no get step. -/
def inspect (skip : Bool) (f : StdGen → IO Nat) : IO Nat := do
  if skip then return 0
  f (← IO.stdGenRef.get)

/-- A decimal cell forces startup on the original file before slot installation. -/
def ordered (n : Nat) (f : Nat → (Nat → Nat) → IO.Ref StdGen → Nat → IO Nat) : IO Nat :=
  f n Nat.succ IO.stdGenRef 18446744073709551616

run_cmd Command.liftTermElabM do
  for f in [``capture, ``inspect, ``ordered] do
    let access := f == ``inspect
    let startup := f == ``ordered
    let premises := if access || startup then #[nestedClosuresPremise] else #[]
    let ns := f ++ `certified
    let before ← getEnv
    let attempt : DecisionM Certified := do
      let (_, record) ← addRecorded (← recordingFor #[f]) (ns ++ `record)
      CountedRoute.build f record
    let .ok result ← attempt.run | throwError "could not certify {f}"
    let env ← getEnv
    let generated := addedTheorems before env
    let report ← reportedClaim f result.refines generated
    let name := ns ++ if access then `refines_imported_graph else `refines_graph
    let claim := (← getConstInfo name).type
    let some form := claimFormOf? env name claim | throwError "unrecognized claim of {f}"
    unless form.scope.contains "IO.stdGenRef" &&
        form.premises == premises &&
        (← closureRuns? claim) == (← closureRuns? (← getConstInfo result.refines).type) do
      throwError "wrong import or callback scope of {f}"
    if (claimForm? env (← mkArrow (mkConst ``False) claim)).isSome then
      throwError "extra premise of {f} went unreported"
    if access then
      unless report.reported != name && report.others.contains ("importedGraph", name) &&
          !generated.contains (ns ++ `refines_graph) && form.scope.contains "persistent receiver" do
        throwError "a direct access must remain supplemental"
      if (claimForm? env (claim.bindingBody!.instantiate1
          (mkConst ``CertiLean.Source.Model.ForeignAnswers.none))).isSome then
        throwError "the report accepted fixed foreign answers"
    else unless report.reported == name && report.premises? == some premises do
      throwError "the capture should have a caller graph proof"
    if startup then
      unless claim.getForallBody.isAppOfArity ``LiveRoot.Ordered 18 &&
          form.scope.contains "original file" && form.scope.contains "untouched" do
        throwError "the ordered claim must state where the initializers ran"

/-- A declaration alone has no pointer word. The checked link supplies a writable one. -/
theorem slot :
    ∃ orig slot linked, Global.initialMemory capture.certified.input.program.input = some orig ∧
      LiveRoot.Backed capture.certified.input.program.input
        (CertiLean.EmitC.LP64ClightContext.sourceIdentifier "l_IO_stdGenRef") slot orig linked ∧
      orig.load .int64 slot 0 = none ∧ linked.validAccess .int64 slot 0 .writable = true := by
  obtain ⟨orig, init⟩ := capture.certified.input.initialMemory_exists
  obtain ⟨slot, linked, h⟩ := LiveRoot.back
    (id := CertiLean.EmitC.LP64ClightContext.sourceIdentifier "l_IO_stdGenRef")
    capture.certified.input.programCertificate.definitionNamesNodup rfl init
  exact ⟨orig, slot, linked, init, h, h.noWord, h.writable⟩

#assert_axioms slot capture.certified.refines_graph inspect.certified.refines_imported_graph
  ordered.certified.refines_graph LiveRoot.no_get_beside

end CertiLeanTest.Certify.LiveRoot
