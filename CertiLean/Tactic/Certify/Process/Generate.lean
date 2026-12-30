/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.Process.Action
public meta import CertiLean.Tactic.Certify.Process.Tables
public meta import CertiLean.Tactic.Certify.Process.Check
public meta import CertiLean.Tactic.Certify.CheckedTable.WithTables
public import CertiLean.Tactic.Certify.Process.CallbackStartup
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
  let invoke := CountedRoute.closureUse p.targets.selected.plan.bodies == .applies
  let callbacks ← if invoke then some <$> processCode p else pure none
  let program := mkApp (mkConst ``Closing.Input.program) input
  -- Keep every auxiliary declaration of the original complete collectors.
  -- The probes choose a proof only. Both paths check the recorded program.
  let selected := invoke || CountedRoute.callsObjectTag p.targets.selected.plan.bodies ||
    CountedRoute.definesSymbol ctx.evaluation FixedTask.unusedSymbols ||
    Action.all.any (fun a => !CountedRoute.definesSymbol ctx.evaluation [a.symbol])
  let linked ← if selected then processLinksFor true p hooks ns else processLinks p hooks ns
  let defined ← p.addDefined hooks ctx ns
  withLocalDeclD `cls (mkConst ``Classes) fun cls =>
  withLocalDeclD `slots (mkConst ``Slots) fun slots =>
  withLocalDeclD `gives Answers.typeE fun gives => do
    let layout ← processLayout p hooks ns cls gives
    let bodies ← if selected then processBodiesFor true p hooks ns cls slots gives
      else processBodies p hooks ns cls slots gives
    let args := #[cls, slots, gives]
    let entries := mkAppN (mkConst ``ChildProcess.entries) args
    let asked ← Answers.appended #[p.targets.askedE, entries]
    let externs := mkApp (mkConst ``Source.Model.Externs.tables) gives
    Answers.withRuntime program externs asked fun rt => do
      let (tables, map) ← p.headerProofFor .headers rt gives defined
      let maps ← mkLambdaFVars (args ++ #[rt.base, rt.proof]) (← mkAppM ``And.intro #[tables, map])
      let file := #[input, p.file, input, p.targets.askedE]
      let checked := ns ++ `verified
      let reading := file.push (mkConst ``True)
      let member ← p.firstMem
      let lookup ← p.lookup
      let core ← if selected then
          pure <| mkAppN (mkConst ``ChildProcess.Checked.mk)
            (reading ++ #[RunCheck.trueRefl, layout, linked, CountedRoute.falseE, maps, member, lookup, bodies])
        else do
          let tag := mkApp2 (mkConst ``CheckedTable.File.tag) input p.file
          pure <| mkAppN (mkConst ``ChildProcess.Verified.mk)
            (reading ++ #[RunCheck.trueRefl, ← mkEqRefl tag, layout, bodies, linked,
              CountedRoute.falseE, maps, member, lookup])
      if let some (built, code) := callbacks then
        let claim := file.push built
        let args := claim.push (mkConst ``True)
        let evidence := mkAppN (mkConst ``ChildProcess.WithCallbacks.mk)
          (args ++ #[core, RunCheck.trueRefl, code])
        discard <| hooks.addTheorem checked (mkAppN (mkConst ``ChildProcess.WithCallbacks) args)
          evidence "Check all process helpers, including each locally built closure and its C entry."
        discard <| hooks.addTheorem (ns ++ `refines_graph)
          (mkAppN (mkConst ``ChildProcess.CallbackGraphRuns) claim)
          (← mkAppM ``ChildProcess.WithCallbacks.graphRuns #[mkConst checked])
          "Construct every caller graph and preserve its registered tasks through nested calls."
        let some reached ← unfoldDefinition? (mkAppN (mkConst ``ChildProcess.CallbackReached) claim)
          | throwError "expected the process callback claim with its nonvoid argument map"
        discard <| hooks.addTheorem (ns ++ `refines) reached
          (← mkAppM ``ChildProcess.WithCallbacks.reached #[mkConst checked])
          "Run every terminating matched application at any depth. Outside callbacks must preserve \
            the warm frame, counted heap and registered task slots."
        return (mkConst (ns ++ `refines), p)
      let check := if selected then ``ChildProcess.Checked else ``ChildProcess.Verified
      let read := if selected then ``ChildProcess.Checked.reader else ``ChildProcess.Verified.reader
      discard <| hooks.addTheorem checked (mkAppN (mkConst check) reading) core
        "Each process call uses a checked declaration in this file."
      let reader ← mkAppM read #[mkConst checked]
      discard <| hooks.addTheorem (ns ++ `refines_graph)
        (mkAppN (mkConst ``ChildProcess.GraphRuns) file)
        (← mkAppM ``ChildProcess.Reader.graphRuns #[reader])
        "Construct every argument graph over a warm heap, retaining its registered fixed tasks."
      let some reached ← unfoldDefinition? (mkAppN (mkConst ``ChildProcess.Reached) file)
        | throwError "expected the process claim with its nonvoid argument map"
      discard <| hooks.addTheorem (ns ++ `refines) reached
        (← mkAppM ``ChildProcess.Reader.reached #[reader])
        "Run each terminating call with typed warm cells and physical registered task slots."
      return (mkConst (ns ++ `refines), p)

/-- Publish just the warm reached and graph claims. -/
def addProcesses (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM Expr := do
  return (← checkProcesses hooks ctx ns recording input).1

/-- The initialized reader gets the postcondition from the same verified
file and the initializer configuration checked by the kernel. -/
def processStep (p : Prepared) (ns : Name) (order more ids : Expr) : MetaM Expr := do
  -- Publication supplies only the ordinary string profile. Use it when
  -- its declaration check succeeds, independently of the reached proof.
  let args := #[p.first, p.file, p.first, p.targets.askedE]
  let program := mkApp (mkConst ``Closing.Input.program) p.first
  let strings := mkApp (mkConst ``RouteStrings) program
  let read := mkApp2 (mkConst ``DirectoryRead.strings_of_check) program RunCheck.trueRefl
  let checked := mkConst (ns ++ `verified)
  let evidence ← inferType checked
  if CountedRoute.closureUse p.targets.selected.plan.bodies == .applies then
    unless evidence.isAppOfArity ``ChildProcess.WithCallbacks 6 do
      throwError "expected the verified callback file"
    let args := args.push (evidence.getArg! 4)
    let verified := mkAppN (mkConst ``ChildProcess.WithCallbacks.forStrings)
      (args ++ #[checked, read])
    return mkAppN (mkConst ``ChildProcess.WithCallbacks.installed)
      (args ++ #[verified, more, ids, ← p.coversFile more, order])
  if evidence.isAppOfArity ``ChildProcess.Checked 5 then
    let verified := mkAppN (mkConst ``ChildProcess.Checked.forStrings) (args ++ #[checked, read])
    let reader := mkAppN (mkConst ``ChildProcess.Checked.reader) (args ++ #[strings, verified])
    return mkAppN (mkConst ``ChildProcess.Reader.installed)
      (args ++ #[reader, more, ids, ← p.coversFile more, order])
  let verified := mkAppN (mkConst ``ChildProcess.Verified.forStrings)
    (args ++ #[mkConst ``True, mkConst (ns ++ `verified), strings, read])
  return mkAppN (mkConst ``ChildProcess.Verified.installed)
    (args ++ #[verified, more, ids, ← p.coversFile more, order])

end CertiLean.Tactic.Certify.TableRoute
