/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Counted.Route
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Report

open Lean Lean.Elab Lean.Meta
open CertiLean.Tactic.Certify CertiLean.EndToEnd CertiLeanCertify

namespace CertiLeanTest.Certify.FreshCell

set_option certified.callerHeaps true

/-- The initial value contains just its suspended closure. -/
def delayed : Thunk Nat := Thunk.mk fun _ => 23

/-- The other layout contains just its computed value. -/
def forced : Thunk Nat := Thunk.pure 23

/-- A single reader needs both cells, two direct initializers and the final pair. -/
def pair : Thunk Nat × Thunk Nat := (delayed, forced)

run_cmd Command.liftTermElabM do
  let ns := ``pair ++ `certified
  let before ← getEnv
  let attempt : DecisionM Certified := do
    let (_, record) ← addRecorded (← recordingFor #[``pair, ``delayed, ``forced]) (ns ++ `record)
    CountedRoute.build ``pair record
  let .ok result ← attempt.run | throwError "could not certify the nullary reader"
  let env ← getEnv
  let name := ns ++ `refines_graph
  let claim := (← getConstInfo name).type
  let run := claim.getForallBody
  let report ← reportedClaim ``pair result.refines (addedTheorems before env)
  unless run.isAppOfArity ``CellPublication.Runs 16 &&
      run.appArg!.isAppOfArity ``CellPublication.Returns 8 &&
      report.reported == name && report.premises? == some #[] &&
      report.scope.contains "5 ordered initializers" && report.scope.contains "MemoryMark" do
    throwError "missing startup or the checked reader execution"
  let fixed := claim.bindingBody!.instantiate1 (mkConst ``CertiLean.Source.Model.ForeignAnswers.none)
  if (claimForm? env fixed).isSome || (claimForm? env (← mkArrow (mkConst ``False) claim)).isSome then
    throwError "the report accepted a restricted statement"

open CertiLean.Runtime CertiLean.Source.Model

/-- The checked fresh-reference rule does not give an ordinary mark. -/
theorem distinct {s t : CertiLean.Runtime.State} {v : Value}
    (allocated : RefOp.Step (.make .ref) [.tagged 0, .tagged 0, .tagged 23, .tagged 0] s t v) :
    (∃ next, CellPublication.Mark v t next) ∧ ¬ ∃ next, MarkCell v t next := by
  refine ⟨CellPublication.Mark.of_make (by decide) allocated ?_, ?_⟩
  · rintro x ⟨_, _, _, h⟩
    cases h
    intro a impossible
    contradiction
  · rintro ⟨_, marked⟩
    exact CellPublication.not_markCell_of_make (by decide) allocated marked

#assert_axioms distinct pair.certified.refines_graph pair.certified.initializer_runs

end CertiLeanTest.Certify.FreshCell
