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

/-- Check all three process prototypes, own-get and the ordinary heap
and scheduler requirements at the actual program. -/
def processLinks (p : Prepared) (hooks : Module.Hooks) (ns : Name) : TermElabM Expr := do
  let program := mkApp (mkConst ``Closing.Input.program) p.first
  let need := mkApp2 (mkConst ``CheckedTable.File.need) p.first p.file
  let goal := mkApp (mkConst ``ChildProcess.Matches) program
  let some check ← unfoldDefinition? goal | throwError "expected the process declaration check"
  let proof := mkAppN (mkConst ``ChildProcess.linked)
    (#[need, program, ← Calls.reflProof check] ++ Array.replicate 6 RunCheck.trueRefl)
  let name := ns ++ `linked
  discard <| hooks.addTheorem name (mkApp2 (mkConst ``ChildProcess.Linked) program need) proof
    "All four symbols match the real declarations and all required heap facts are enabled."
  return mkConst name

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
def processBodies (p : Prepared) (hooks : Module.Hooks) (ns : Name)
    (cls slots gives : Expr) : TermElabM Expr := do
  let table := mkApp3 (mkConst ``actions) cls slots gives
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``SourceValue)
  let program := mkApp (mkConst ``Closing.Input.program) p.first
  withLocalDeclD `value valueType fun value =>
    withLocalDecl `target .implicit (mkConst ``Interface) fun rt =>
    withLocalDecl `ghost .implicit (mkConst ``MpzGhost) fun g => do
      let layerType := mkApp4 (mkConst ``RouteLayers) program rt g (toExpr true)
      withLocalDeclD `layers layerType fun layers => do
        let type := mkAppN (mkConst ``CheckedTable.File.SelectedBodies)
          #[p.first, p.opType, rt, g, p.file, table, mkConst ``ChildProcess.bindings, value,
            p.application, RunCheck.trueRefl, layers, mkConst ``ChildProcess.keep]
        let (predicate, facts) ← p.bodyProofsAt type rt
        let binders := #[cls, slots, gives, value, rt, g, layers]
        let proof ← Prepared.publishGroups hooks ns binders predicate facts
        let name := ns ++ `bodies
        discard <| hooks.addTheorem name (← mkForallFVars binders type)
          (← mkLambdaFVars binders proof)
          "The recorded process collector and all its selected helpers use the checked call sites."
        return mkConst name

end CertiLean.Tactic.Certify.TableRoute
