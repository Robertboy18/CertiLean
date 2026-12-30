/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.Imported
public meta import CertiLean.Tactic.Certify.Streams.Generate
public import CertiLean.Tactic.Certify.Debug.PrintReached

/-!
# Check the linked debug trace

For a complete trace reader, check the source, declarations, bodies and
external names of the IO writer in a private namespace under the caller.
Keep both original files and check their link in the kernel.
-/

public meta section

namespace CertiLean.Tactic.Certify.Imported

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd
open TableRoute

/-- Bind the original message in the erased-argument check. -/
private def stderrProof (hooks : Module.Hooks) (ns : Name) (checked : Expr)
    (p : Prepared) : TermElabM Expr := do
  let (type, proof) ← finishChecks <| mkAppN (mkConst ``Debug.Print.Stderr.mk)
    #[p.first, p.file, checked, ← p.firstMem]
  let present ← forallTelescope type.bindingDomain! fun xs goal =>
    return ← mkLambdaFVars xs (← Counted.reflProof goal)
  let (type, proof) ← finishChecks (mkApp proof present)
  let key := ns ++ `writer
  discard <| hooks.addTheorem key type proof
    "The checked stderr export receives the message argument and returns one Lean object."
  return mkConst key

/-- Check the common definitions, build the link, then certify this specific pair. -/
private def addMerge (reached : Bool) (hooks : Module.Hooks) (ns : Name)
    (input file reader io stderr writer : Expr) : TermElabM Unit := do
  let pairName := ns ++ `stderr.pair
  let (type, proof) ← finishChecks (mkApp2 (mkConst ``Debug.Print.Pair.mk) input io)
  discard <| hooks.addTheorem pairName type proof
    "The two recorded files agree on shared declarations and code names."
  let rule := if reached then ``Debug.Print.mergedReached else ``Debug.Print.mergedRuns
  let (type, proof) ← finishChecks <| mkAppN (mkConst rule)
    #[input, io, file, stderr, reader, writer, mkConst pairName]
  discard <| hooks.addTheorem (ns ++ `refines_stderr) type proof
    "The checked caller runs in the merge with the checked stderr export. The result also \
      covers every compatible larger program under the same callback obligations."

/-- The private export used by the runtime's returning trace. -/
private def stderrRoot := Name.num `_private.Init.System.IO 0 ++ `IO.eprintlnAux

/-- Record the IO export independently and check both the recording and its LCNF source. -/
private def recordStderr (ns : Name) : DecisionM Recording := do
  let env ← getEnv
  let refusal : CoreM (Option String) := do
    if let .error reason := matchingCodeName env (← getEnv) stderrRoot then
      return some s!"record_imported: {reason}"
    kindRejection stderrRoot
  let recording ← inPhase "R (record)" (recordImported #[stderrRoot] refusal)
  if let some reason := Size.tooLarge? recording then reject "R (record)" reason
  let (_, result) ← addRecorded recording (ns ++ `record)
  return result

/-- Charge the stderr proof, merged theorem and full axiom audit to the caller. -/
private def merged (reached : Bool) (result : Certified) (ns : Name)
    (input file : Expr) : DecisionM Certified := do
  let io := ns ++ `stderr
  let mark ← Mark.now
  let recording ← recordStderr io
  let added ← StepCost.since mark "stderr.record" [io ++ `record]
  let .ok e := evaluate Config.lp64InlineClosure recording
    | reject "K (kernel evaluation)" "the stderr recording failed to lower with the inline header"
  let some index := e.definitions.findIdx? (·.declaration.name == stderrRoot)
    | reject "S (selection)" "missing the stderr export"
  let members := CountedRoute.membersOf e index
  let (axioms, beats, costs) ← Forward.checkMembers stderrRoot io "G (stderr merge)" e members
    fun hooks _ ctx out => do
      let adjust : RouteConfig → RouteConfig := if reached then storedTraceNeeds else id
      let (checked, p) ← checkStreamsWith adjust hooks ctx io recording out
      let writer ← stderrProof hooks io checked p
      addMerge reached hooks ns input file (mkConst result.refines) out p.file writer
  let name := ns ++ `refines_stderr
  let label (s : String) := if s == name.toString then "refines_stderr" else "stderr." ++ s
  return { result with
    refines := name
    axioms := result.axioms ++ axioms.filter (!result.axioms.contains ·)
    kernelHeartbeats := result.kernelHeartbeats ++ beats.map fun (step, time) => (label step, time)
    nodes := result.nodes + CountedRoute.rootNodes e members
    costs := result.costs.push added ++ costs.map fun cost => {cost with step := label cost.step} }

/-- Strengthen a principal trace claim without assuming a writer or a link.
If the files cannot be linked, preserve the original checked conditional
claim and its reason. An audit rejection is always fatal. -/
def withStderr (result : Certified) : DecisionM Certified := do
  let some info := (← getEnv).find? result.refines | return result
  let type := info.type.consumeMData
  let reached := type.isAppOfArity ``Debug.Print.ReachedRuns 3
  unless reached || type.isAppOfArity ``Debug.Print.ProgramRuns 3 do return result
  let ns := result.refines.modifyBase Name.getPrefix
  let input := type.getArg! 0
  let file := type.getArg! 1
  unless input.isConstOf (ns ++ `input) && file.isConstOf (ns ++ `checkedFile) &&
      type.appArg! == input do return result
  let before ← Before.now
  tryCatchThe Rejection (merged reached result ns input file) fun why => do
    if why.phase == "A (audit)" then throwThe Rejection why
    before.restore
    noteDropped (ns ++ `refines_stderr) why.summary
    return result

end CertiLean.Tactic.Certify.Imported
