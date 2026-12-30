/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.HeaderProof
public import CertiLean.Tactic.Certify.Sharing.Graphs

/-!
# Generating a certificate for calls of State.shareCommon

Check the file's actual calls, effect flags, exact host prototype and
stored values. Without stored terms the proof builds every caller graph.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

/-- The sole external operation handled by the sharing rule. -/
def sharingOp? (name : Name) : Option Expr :=
  if name == ``ShareCommon.State.shareCommon then some (mkConst ``Unit.unit) else none

/-- Verify the wrapper and all its callees under one checked callback map. -/
def addSharing (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM Expr := do
  let p ← prepare hooks ctx ns recording input (mkConst ``Unit) sharingOp?
    (fun need => { need with
      drops := true, closures := true, tags := true, scalars := true,
      arrays := true, bytes := true, byteWrites := true }) false
  let program := mkApp (mkConst ``Closing.Input.program) input
  let defined ← p.addDefined hooks ctx ns
  let op := mkConst ``Unit.unit
  let ops ← mkListLit p.opType [op]
  let member ← mkAppM ``List.mem_singleton_self #[op]
  let all := mkLambda `op .default p.opType member
  let outside := mkLambda `op .default p.opType (.proj ``And 1 (mkConst ``Sharing.outside))
  let actionType := mkApp2 (mkConst ``Sharing.Action)
    (mkConst ``CertiLean.Runtime.Value) (mkConst ``CertiLean.Runtime.State)
  let (layout, bodies) ← withLocalDeclD `action actionType fun action => do
    let table := mkApp (mkConst ``Sharing.tableFor) action
    let layout ← p.addLayout hooks ns #[action] table ops all outside
    withLocalDeclD `apply (mkConst ``CheckedTable.Application) fun app => do
      let bodies ← p.addBodies hooks ns #[action, app] table (mkConst ``Sharing.bindings) (some app)
      return (layout, bodies)
  withLocalDeclD `gives Answers.typeE fun gives => do
    let externs := mkApp (mkConst ``Source.Model.Externs.tables) gives
    Answers.withRuntime program externs p.targets.askedE fun rt => do
      let (tables, map) ← p.headerProofFor .headers rt gives defined
      let maps ← mkLambdaFVars #[gives, rt.base, rt.proof]
        (← mkAppM ``And.intro #[tables, map])
      let file := #[input, p.file, input, p.targets.askedE]
      let (_, head) ← finishChecks <| mkAppN (mkConst ``Sharing.Verified.mk)
        (file ++ #[RunCheck.trueRefl, layout, bodies])
      let proof := mkApp3 head maps (← p.firstMem) (← p.lookup)
      let checked := ns ++ `sharing_verified
      discard <| hooks.addTheorem checked (mkAppN (mkConst ``Sharing.Verified) file) proof
        "The sharing wrapper and its callees use the checked locations and exact external prototype."
      let methods := file.push (mkConst checked)
      let name := ns ++ `refines
      let reads := p.targets.selected.reads
      if !reads.statics.isEmpty || !reads.cells.isEmpty then
        discard <| hooks.addTheorem name (mkAppN (mkConst ``Sharing.ReachedRuns) file)
          (mkAppN (mkConst ``Sharing.Verified.reached) methods)
          "Sharing on a represented heap with the recorded globals and the factory callbacks."
        return mkConst name
      let (_, runs) ← finishChecks (mkAppN (mkConst ``Sharing.Verified.runs) methods)
      discard <| hooks.addTheorem name (mkAppN (mkConst ``Sharing.Runs) file) runs
        "Sharing graphs under the ordinary callback and memory obligations."
      -- Use the same checked index of all declared ordinary runtime functions.
      let need := p.adjust (CountedRoute.needsOf ctx.evaluation p.targets.selected.plan.bodies)
      if !need.writes && (CountedRoute.tableFunctions ctx.evaluation).isEmpty then
        let facts := methods.push (mkConst (ns ++ `table_functions))
        let (_, extended) ← finishChecks (mkAppN (mkConst ``Sharing.Verified.extendedRuns) facts)
        discard <| hooks.addTheorem (ns ++ `refines_sharing_graph)
          (mkAppN (mkConst ``Sharing.ExtendedRuns) file) extended
          "Methods preserving exact string and scalar data support all returning visit kinds."
      return mkConst name

end CertiLean.Tactic.Certify.TableRoute
