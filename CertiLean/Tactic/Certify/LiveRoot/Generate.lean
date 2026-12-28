/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.LiveRoot.Access
public import CertiLean.Tactic.Certify.LiveRoot.Runs
public meta import CertiLean.Tactic.Certify.LiveRoot.Runs
public import CertiLean.Tactic.Certify.Built.Claim

/-!
# Recording a caller graph with one supplied pointer

The kernel checks the declaration and that the complete pointer table is
covered by this pointer and the decoded statics. Reuse the reader proof
at its original code map and base runtime.
-/

public meta section

namespace CertiLean.Tactic.Certify.CountedRoute

open Lean Meta Elab
open CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.EmitC.ToClight
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Select only a single unresolved, mutable pointer declaration.
The kernel rechecks its public visibility in the full program. -/
def importedSlot? (evaluation : Evaluation) (statics : Array (Name × String)) :
    Option (Name × String) := do
  let items := (evaluation.fileUnit Config.lp64InlineClosure).items
  let #[key] := statics.filter (fun x => (pointerPosition? items x.2).isNone)
    | none
  unless evaluation.lowered.definitions.any (fun d =>
      d.1 == (LiveRoot.entry key).2 && (d.2 matches .variable ⟨.pointer _ _, [], false, false⟩))
    do none
  return key

/-- A separately initialized pointer has a real definition in this file.
The kernel checks the extent of the slot and its permissions. -/
def definedSlot (evaluation : Evaluation) (recording : Recording) (key : Name × String) : Bool :=
  (recording.emitEnvironment.initFnName? key.1).isSome &&
  recording.localDeclarations.any (·.name == key.1) &&
  evaluation.lowered.definitions.any fun d =>
    d.1 == (LiveRoot.entry key).2 &&
      (d.2 matches .variable ⟨.pointer _ _, [_], false, false⟩)

/-- Select the unique pointer absent from the static plan. An unresolved
import and an object-valued initialized definition need different proofs. -/
def suppliedSlot? (evaluation : Evaluation) (recording : Recording)
    (statics : Array (Name × String)) : Option (Name × String) := do
  if let some key := importedSlot? evaluation statics then return key
  let items := (evaluation.fileUnit Config.lp64InlineClosure).items
  let #[key] := statics.filter (fun x => (pointerPosition? items x.2).isNone) | none
  guard (definedSlot evaluation recording key)
  return key

/-- Build the ground statics and place the remaining pointer using its
own checked definition or its checked external link. -/
def addExternalGraph (hooks : Module.Hooks) (evaluation : Evaluation) (recording : Recording)
    (ns : Name) (input : Expr) (statics : Array (Name × String))
    (members : List Nat) : TermElabM Unit := do
  let some key := suppliedSlot? evaluation recording statics | return
  let owns := definedSlot evaluation recording key
  let items := (evaluation.fileUnit Config.lp64InlineClosure).items
  let names := statics.filter (·.1 != key.1)
  let .ok plan := StaticInitial.planFor items evaluation recording names
    | throwError "the remaining globals have no static plan"
  let itemsE ← mkAppM ``Surface.TranslationUnit.items
    #[← mkAppM ``Program.Certificate.surfaceUnit
      #[mkApp (mkConst ``Closing.Input.programCertificate) input]]
  hooks.addDefinition (ns ++ `static_plan) (mkConst ``StaticPlan)
    (mkAppN (mkConst ``StaticPlan.ofTables)
      #[itemsE, toExpr plan.positions, toExpr plan.splits, toExpr plan.functions])
    s!"The reader's {plan.positions.length} static objects, apart from the supplied pointer."
  let start ← StaticInitial.applied hooks ns input names
  let some pointers ← StaticInitial.argument? start.claim `pointers
    | throwError "missing reader pointer table"
  let some memberList ← StaticInitial.argument? start.claim `members
    | throwError "missing reader members"
  let access := LiveRoot.directAccess (members.filterMap fun i =>
    (evaluation.definitions[i]?).map (·.declaration))
  let checked ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, memberList]
  let flag := mkApp (mkConst ``LiveRoot.directAccess) checked
  let witness := mkExpectedPropHint (← mkEqRefl (toExpr access)) (← mkEq flag (toExpr access))
  let program := mkApp (mkConst ``Closing.Input.program) input
  let keyE := toExpr key
  let idE ← mkAppM ``Prod.snd #[mkApp (mkConst ``LiveRoot.entry) keyE]
  let table := mkApp3 (mkConst ``LiveRoot.covers) pointers keyE (toExpr names.toList)
  let origin := mkConst ``LiveRoot.Origin.defined
  let file ← mkAppM ``CertiLean.CompCert.V318.Concrete.CheckedProgram.input #[program]
  let decl := if owns then
      mkApp4 (mkConst ``LiveRoot.Origin.checked) origin input keyE (toExpr names.toList)
    else mkApp2 (mkConst ``LiveRoot.declarationCheck) file idE
  let check (p : Expr) : MetaM Expr := do
    return mkExpectedPropHint RunCheck.trueRefl (← mkEq p (mkConst ``Bool.true))
  let built ← Answers.constE (ns ++ `refines_built)
  let proof ← withLocalDeclD `other (← mkArrow (mkConst ``Name)
      (mkConst ``CertiLean.CompCert.V318.Concrete.Value)) fun other => do
    let pointed := mkApp3 (mkConst ``codePointers_codePointerMap) program start.context other
    let map := mkApp3 (mkConst ``codePointerMap) program start.context other
    let coded ← mkAppM ``StaticPlan.Named.codesAt #[start.named, pointed]
    let reader ← cellReader built (mkConst ``RouteNeeds.all) other (some map)
    let args := [(`coded, coded), (`key, keyE), (`table, ← check table), (`decl, ← check decl),
      (`reader, reader), (`access, toExpr access), (`checked, witness)] ++ start.arguments
    let result ← if owns then StaticInitial.atChosen ``LiveRoot.Origin.run ((`origin, origin) :: args)
      else StaticInitial.atChosen ``LiveRoot.run args
    mkLambdaFVars #[other] (← instantiateMVars result)
  let suffix := if owns then `refines_defined_graph else if access then `refines_imported_graph else `refines_graph
  discard <| hooks.addTheorem (ns ++ suffix) (← inferType proof) proof
    s!"The checked slot of `{key.1}` holds a caller root or a fresh reference. Static objects, storage \
      and the slot store are constructed. The reader retains its runtime and callback \
      obligations. This claim does not execute the supplying initializer."

end CertiLean.Tactic.Certify.CountedRoute
