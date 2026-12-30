/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.HeaderProof
public import CertiLean.Tactic.Certify.Process.Choice

/-!
# Checking ordinary and process-specific calls in one recorded file
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd
open CertiLean.Source.Model.Process
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Only the child primitives select the process route. -/
def processOp? (name : Name) : Option Expr :=
  if name == ``IO.Process.spawn then some (mkApp (mkConst ``Action.child) (mkConst ``Op.spawn))
  else if name == ``IO.Process.Child.takeStdin then
    some (mkApp (mkConst ``Action.child) (mkConst ``Op.takeStdin))
  else if name == ``IO.Process.Child.wait then some (mkApp (mkConst ``Action.child) (mkConst ``Op.wait))
  else none

/-- Once selected, all gets in this file use the covering operation. -/
def collectorOp? (name : Name) : Option Expr :=
  if name == ``Task.get then some (mkConst ``Action.get) else processOp? name

/-- These are the attributes read by the source and C proofs. -/
def collectorNeeds (need : RouteConfig) : RouteConfig :=
  { need with
    handles := true
    drops := true
    arrays := true
    scalars := true
    tags := true
    tasks := true
    cells := true }

/-- Check each present process prototype against the actual program.
A complete file retains the original four-declaration evidence. -/
def processLinksFor (selected : Bool) (p : Prepared) (hooks : Module.Hooks) (ns : Name) : TermElabM Expr := do
  let program := mkApp (mkConst ``Closing.Input.program) p.first
  let need := mkApp2 (mkConst ``CheckedTable.File.need) p.first p.file
  let matcher := if selected then ``ChildProcess.MatchesPresent else ``ChildProcess.Matches
  let goal := mkApp (mkConst matcher) program
  let some check ← unfoldDefinition? goal | throwError "expected the process declaration check"
  -- A process call can be the only string reader in the entire file.
  let theoremName := if selected then ``ChildProcess.linkedPresent else ``ChildProcess.linkedWith
  let proof := mkAppN (mkConst theoremName)
    (#[need, program, mkConst ``True, mkConst ``True.intro, ← Calls.reflProof check] ++
      Array.replicate 5 RunCheck.trueRefl)
  let name := ns ++ `linked
  let expected := if selected then
      mkApp4 (mkConst ``ChildProcess.LinkedAt) program need (mkConst ``True)
        (mkApp (mkConst ``ChildProcess.present) program)
    else mkApp3 (mkConst ``ChildProcess.Linked) program need (mkConst ``True)
  discard <| hooks.addTheorem name expected proof
    "The enabled process operations have the required C signatures and heap access."
  return mkConst name

/-- The original collector requires all four declarations. -/
def processLinks (p : Prepared) (hooks : Module.Hooks) (ns : Name) : TermElabM Expr :=
  processLinksFor false p hooks ns

/-- Use the three disjoint child names in the ordinary layout check.
The overlap of get is handled separately by ChildProcess.choice. -/
def processLayout (p : Prepared) (hooks : Module.Hooks) (ns : Name)
    (cls gives : Expr) : TermElabM Expr := do
  let layout := { p with opType := mkConst ``Op }
  layout.addLayout hooks ns #[cls, gives] (mkApp2 (mkConst ``table) cls gives)
    (mkConst ``ChildProcess.operations) (mkConst ``ChildProcess.all)
    (mkApp2 (mkConst ``ChildProcess.apart) cls gives)

/-- Generate proofs of every body at every admissible source slot map,
with both ordinary and supplementary calls checked against the file. -/
def processBodiesFor (selected : Bool) (p : Prepared) (hooks : Module.Hooks) (ns : Name)
    (cls slots gives : Expr) : TermElabM Expr := do
  let table := mkApp3 (mkConst ``actions) cls slots gives
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``SourceValue)
  let program := mkApp (mkConst ``Closing.Input.program) p.first
  withLocalDeclD `value valueType fun value =>
    withLocalDeclD `apply (mkConst ``CheckedTable.Application) fun apply =>
    withLocalDecl `target .implicit (mkConst ``Interface) fun rt =>
    withLocalDecl `ghost .implicit (mkConst ``MpzGhost) fun g => do
      let layerType := mkApp4 (mkConst ``RouteLayers) program rt g (toExpr true)
      withLocalDeclD `layers layerType fun layers => do
        let application := if selected then apply else p.application
        let bindings := if selected then
            mkApp (mkConst ``ChildProcess.bindingsFor) (mkApp (mkConst ``ChildProcess.present) program)
          else mkConst ``ChildProcess.bindings
        let type := mkAppN (mkConst ``CheckedTable.File.SelectedBodies)
          #[p.first, p.opType, rt, g, p.file, table, bindings, value,
            application, RunCheck.trueRefl, layers, mkConst ``ChildProcess.keep]
        let (predicate, facts) ← p.bodyProofsAt type rt
        let args := #[cls, slots, gives, value]
        let binders := (if selected then args.push apply else args) ++ #[rt, g, layers]
        let proof ← Prepared.publishGroups hooks ns binders predicate facts
        let name := ns ++ `bodies
        discard <| hooks.addTheorem name (← mkForallFVars binders type)
          (← mkLambdaFVars binders proof)
          "The recorded process collector and all its selected helpers use the checked call sites."
        return mkConst name

/-- Preserve the first-order process checker and its generated binder list. -/
def processBodies (p : Prepared) (hooks : Module.Hooks) (ns : Name)
    (cls slots gives : Expr) : TermElabM Expr :=
  processBodiesFor false p hooks ns cls slots gives

/-- Every local partial application needs a body, a code pointer and the
C calling convention used by the application runtime. Retry with linked
definitions if an initial recording omitted any target. -/
def processCode (p : Prepared) : MetaM (Expr × Expr) := do
  let names := CountedRoute.partiallyApplied p.targets.selected.plan.bodies
  for name in names do
    unless p.members.any (·.name == name) do
      throwError "the checked process file needs the partially applied definition {name}"
  let built ← mkListLit (mkConst ``Name) (names.map toExpr)
  let program := mkApp (mkConst ``Closing.Input.program) p.first
  let context := mkApp2 (mkConst ``Resolve.FunctionSection.context)
    (mkApp (mkConst ``Closing.Input.resolved) p.first) (mkApp (mkConst ``Closing.Input.runtime) p.first)
  let codeType ← mkArrow (mkConst ``Name) (mkConst ``Value)
  let ty ← withLocalDeclD `codes codeType fun codes =>
    withLocalDeclD `pointers (mkApp3 (mkConst ``CodePointers) program context codes) fun pointers =>
      mkForallFVars #[codes, pointers] (mkAppN (mkConst ``Closing.BuiltCode)
        #[program, mkConst ``Interface.empty, p.targets.functionsE,
          p.targets.selected.plan.declarationsE, codes, built])
  return (built, ← CountedRoute.builtCode ty names p.members.toList p.targets.targetsE)

end CertiLean.Tactic.Certify.TableRoute
