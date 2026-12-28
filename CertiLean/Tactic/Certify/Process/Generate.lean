/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.Process.Check
public meta import CertiLean.Tactic.Certify.CheckedTable.WithTables
public import CertiLean.Tactic.Certify.Process.Installed
public import CertiLean.Tactic.Certify.Process.Reached

/-!
# Publishing checked process file theorems
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd
open CertiLean.Source.Model.Process
open CertiLean.Source.Model.FixedTask (Slots)
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Check the recorded declarations and every body once, then apply the
same evidence to the reached and graph claims. Both quantify over all
class identifiers, task slots, foreign answers, and runtime schedules. -/
def checkProcesses (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM (Expr × Prepared) := do
  let p ← prepare hooks ctx ns recording input (mkConst ``Action) collectorOp? collectorNeeds false
  if CountedRoute.closureUse p.targets.selected.plan.bodies == .applies then
    throwError "the process route requires a proof for calls through local closures"
  let program := mkApp (mkConst ``Closing.Input.program) input
  let linked ← processLinks p hooks ns
  let defined ← p.addDefined hooks ctx ns
  withLocalDeclD `cls (mkConst ``Classes) fun cls =>
  withLocalDeclD `slots (mkConst ``Slots) fun slots =>
  withLocalDeclD `gives Answers.typeE fun gives => do
    let layout ← processLayout p hooks ns cls gives
    let bodies ← processBodies p hooks ns cls slots gives
    let args := #[cls, slots, gives]
    let entries := mkAppN (mkConst ``ChildProcess.entries) args
    let asked ← Answers.appended #[p.targets.askedE, entries]
    let externs := mkApp (mkConst ``Source.Model.Externs.tables) gives
    Answers.withRuntime program externs asked fun rt => do
      let (tables, map) ← p.headerProofFor .headers rt gives defined
      let maps ← mkLambdaFVars (args ++ #[rt.base, rt.proof]) (← mkAppM ``And.intro #[tables, map])
      let file := #[input, p.file, input, p.targets.askedE]
      let tag := mkApp2 (mkConst ``CheckedTable.File.tag) input p.file
      let valid := mkAppN (mkConst ``ChildProcess.Verified.mk)
        (file ++ #[RunCheck.trueRefl, ← mkEqRefl tag, layout, bodies, linked, CountedRoute.falseE, maps,
          ← p.firstMem, ← p.lookup])
      let checked := ns ++ `verified
      discard <| hooks.addTheorem checked (mkAppN (mkConst ``ChildProcess.Verified) file) valid
        "All selected process helpers and their linked runtime operations pass the file checks."
      let verified := file.push (mkConst checked)
      discard <| hooks.addTheorem (ns ++ `refines_graph)
        (mkAppN (mkConst ``ChildProcess.GraphRuns) file)
        (mkAppN (mkConst ``ChildProcess.Verified.graphRuns) verified)
        "Construct every argument graph over a warm heap, retaining its registered fixed tasks."
      let some reached ← unfoldDefinition? (mkAppN (mkConst ``ChildProcess.Reached) file)
        | throwError "expected the process claim with its nonvoid argument map"
      discard <| hooks.addTheorem (ns ++ `refines) reached
        (mkAppN (mkConst ``ChildProcess.Verified.reached) verified)
        "Run each terminating call with typed warm cells and physical registered task slots."
      return (mkConst (ns ++ `refines), p)

/-- Publish just the warm reached and graph claims. -/
def addProcesses (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM Expr := do
  return (← checkProcesses hooks ctx ns recording input).1

/-- The initialized reader gets the postcondition from the same verified
file and the initializer configuration checked by the kernel. -/
def processStep (p : Prepared) (ns : Name) (order more ids : Expr) : MetaM Expr := do
  return mkApp (← p.readerStep ns ``ChildProcess.Verified.installed more ids) order

end CertiLean.Tactic.Certify.TableRoute
