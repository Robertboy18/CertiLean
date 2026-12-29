/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Certify.Streams.Generate
import CertiLean.Tactic.Axioms
import CertiLeanCertify.Claim

open Lean Lean.Elab Lean.Meta CertiLeanCertify
open CertiLean.Tactic.Certify CertiLean.EndToEnd

namespace CertiLeanTest.Certify.StreamProgram

/-- Record an imported print caller, discover the actual members, and
run the same kernel checks as the generated certificate. -/
def checkCaller (f : Name) : TermElabM Unit := do
  let ns := f ++ `certified
  let recording ← Imported.recordImported #[f]
  let .ok e := evaluate CertiLean.EndToEnd.Config.lp64InlineClosure recording
    | throwError "evaluation failed for {f}"
  let some index := e.definitions.findIdx? (·.declaration.name == f)
    | throwError "no emitted definition for {f}"
  let members := CountedRoute.membersOf e index
  let attempt : DecisionM Unit := do
    discard <| addRecorded recording (ns ++ `record)
    discard <| Forward.checkMembers f ns "stream getters" e members
      fun hooks _ ctx input => do
        discard <| TableRoute.addStreams hooks ctx ns recording input
  if let .error bad ← attempt.run then throwError "{bad.phase} {bad.reason}"

/-- Verify the selected declaration and all three scopes by inspecting the
theorems in the same environment as the report. A further hypothesis
must prevent the exact stream form from matching. -/
def checkReport (f : Name) (stored : Bool) : TermElabM Unit := do
  let principal := f ++ `certified.refines
  let graph := f ++ `certified.refines_graph
  let methods := f ++ `certified.over_stream_methods
  let type := (← getConstInfo methods).type
  let_expr CertiLean.CompCert.V318.Concrete.Runtime.StdStream.ProgramMethods
      input file member data := type | throwError "unexpected method scope of {f}"
  let parts := (← getConstInfo graph).type.getAppArgs
  unless parts[:3].toArray == #[input, file, member] do
    throwError "different program or member for {methods}"
  if stored then
    let_expr Option.some _ table := data | throwError "missing static table of {f}"
    let_expr Prod.mk _ _ plan names := table | throwError "unexpected static table of {f}"
    unless parts[3:].toArray == #[plan, names] do throwError "different static placement of {f}"
  else
    unless data.isAppOf ``Option.none do throwError "unexpected static requirement of {f}"
  let env ← getEnv
  let takes ← takenBy f
  let warm ← readClaim f takes principal
  let placed ← readClaim f takes graph
  let some first := warm.premises? | throwError "no warm claim for {f}"
  let some second := placed.premises? | throwError "no graph claim for {f}"
  unless first.contains StreamClaim.placement && first.contains StreamClaim.callbacks &&
      first.contains placedAtPremise == stored && first.contains "CountsReady entry" do
    throwError "incomplete ordinary premises of {f} {first}"
  unless second == #[StreamClaim.callbacks] &&
      placed.memories? == some (.graph "HeapGraph.Extended" first) && placed.domains.isEmpty do
    throwError "unexpected graph scope of {f} {second} {repr placed.memories?}"
  for (name, claim) in [(principal, warm), (graph, placed)] do
    unless claim.closures?.any (fun c => c.arguments && c.built? == some #[]) do
      throwError "missing callbacks of {name}"
    let some runs := claim.closures? | throwError "no closure claim of {name}"
    let row : ClosureRunRow := ⟨"refines", name, name == graph, runs⟩
    unless runs.text.contains "chosen finite nesting depth" &&
        (row.json.getObjVal? "limit").toOption == some (toJson runs.limit) do
      throwError "wrong closure nesting of {name}"
    unless claim.scope.contains StreamClaim.scope do
      throwError "missing stream scope of {name}"
    let type := (← getConstInfo name).type
    if (claimForm? env (← mkArrow (mkConst ``True) type)).isSome then
      throwError "extra hypothesis hidden for {name}"
  let world ← readClaim f takes methods
  unless world.premises? == some #[StreamClaim.methodWorld] &&
      world.memories? == placed.memories? && world.scope.contains StreamClaim.scope &&
      (claimForm? env (← mkArrow (mkConst ``True) type)).isNone do
    throwError "unexpected scope for {methods}"
  let report ← reportedClaim f principal #[principal, graph, methods]
  unless report.others.contains ("streamMethods", methods) &&
      report.reported == graph && report.premises? == some second &&
      report.domains.isEmpty && report.memories? == placed.memories? do
    throwError "selected {report.reported} with {report.premises?} for {f}"

run_cmd Command.liftTermElabM do
  let f := ``IO.print
  checkCaller f
  checkReport f false

run_cmd Command.liftTermElabM do
  let f := ``IO.println
  checkCaller f
  checkReport f true

run_cmd Command.liftTermElabM do
  let f := ``IO.eprint
  checkCaller f
  checkReport f false

run_cmd Command.liftTermElabM do
  let f := ``IO.eprintln
  checkCaller f
  checkReport f true

run_cmd Command.liftTermElabM do
  let f := ((.num `_private.Init.System.IO 0 : Name) ++ `IO.eprintAux)
  checkCaller f
  checkReport f false

run_cmd Command.liftTermElabM do
  let f := ((.num `_private.Init.System.IO 0 : Name) ++ `IO.eprintlnAux)
  checkCaller f
  checkReport f false

run_cmd do
  let names := #[``IO.print, ``IO.println, ``IO.eprint, ``IO.eprintln,
    (.num `_private.Init.System.IO 0 : Name) ++ `IO.eprintAux,
    (.num `_private.Init.System.IO 0 : Name) ++ `IO.eprintlnAux]
  CertiLean.Tactic.Axioms.assertAxioms (names.map (· ++ `certified.over_stream_methods))
    CertiLean.Tactic.Axioms.defaultAllowed

end CertiLeanTest.Certify.StreamProgram
