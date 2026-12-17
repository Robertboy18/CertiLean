/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.ObjectIndexPrefix
import CertiLean.Tactic.Certify.HeaderRoute
import CertiLean.Tactic.Certify.CodeName

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM withDeclName withoutErrToSorry elabTermEnsuringType
  synthesizeSyntheticMVarsNoPostponing exprToSyntax)

def hasBoxedIndexBody (recording : Recording) (root : Name) : Bool :=
  recording.internalized.declarations.any fun decl => Id.run do
    if decl.name != root then return false
    let some input := decl.params.back? | return false
    let .code (.let result (.return out)) := decl.value | return false
    let .fap name #[.erased, .fvar arg] := result.value | return false
    return name == ``getObjTagNat && input.fvarId == arg && out == result.fvarId

private def termFor (name : Name) (term : Term) (expected : Option Expr := none) : TermElabM Expr :=
  withDeclName name <| withOptions (Elab.async.set · false) <| withoutErrToSorry do
    let value ← elabTermEnsuringType term expected
    synthesizeSyntheticMVarsNoPostponing
    let value ← instantiateMVars value
    if value.hasMVar then throwError "unresolved metavariables in {name}"
    return value

def addObjectIndex (spec root ns : Name) : TermElabM KernelCost := do
  unless ctorIdxImplementation? (← getEnv) spec == some root do
    throwError "not the compiler-generated constructor index of {spec.getPrefix}"
  let add (suffix : Name) (term : Term) (doc : String) := do
    let name := ns ++ suffix
    let value ← termFor name term
    addDefinition name (← inferType value) value doc
  let prove (suffix : Name) (type term : Term) (doc : String) := do
    let name := ns ++ suffix
    let type ← termFor name type
    addTheorem name type (← termFor name term type) doc
  let ident (suffix : Name) := mkCIdent (ns ++ suffix)
  let recExpr := mkConst (ns ++ `record)
  let initCost ← addValue (ns ++ `initializers) (ns ++ `initializers_eq)
    (mkApp (mkConst ``List [.zero]) (mkConst ``String))
    (← mkAppM ``Recording.importedInitializers? #[recExpr]) none true
  let cfg ← mkAppM ``ObjectIndexTarget.config #[mkConst (ns ++ `initializers)]
  let evalCost ← addValue (ns ++ `evaluation) (ns ++ `evaluation_eq) (mkConst ``Evaluation)
    (← mkAppM ``evaluate #[cfg, recExpr]) none false
  let rootTerm ← exprToSyntax (toExpr root)
  let prepared := ident `objectIndex
  let layout := ident `objectIndexLayout
  let closure := ident `objectIndexClosure
  add `objectIndex (← `(ObjectIndex.Prepared.ofChecks $rootTerm $(ident `initializers_eq) $(ident `evaluation_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))) "The assembled recording and its unique requested row."
  add `objectIndexLayout (← `((ObjectIndexTarget.layout? ($prepared).chosen.row.lowered.function).get (by decide +kernel)))
    "The names recovered from the lowered caller's ABI and body."
  let arity ← termFor (ns ++ `objectIndexClosure) (← `(($prepared).entryDeclaration.params.size))
  let paired ← withTransparency .all <| isDefEq arity (mkNatLit 2)
  let closureTerm ← if paired then `(show ($prepared).Closure from
      ⟨$layout, ObjectIndexTarget.matches_of_layout? (by kernel_rfl) (by kernel_rfl), by kernel_rfl,
       ⟨by kernel_rfl, by kernel_rfl⟩, ⟨_, _, _, rfl, rfl, rfl⟩, rfl⟩)
    else `(show ($prepared).PrefixClosure from
      ⟨$layout, ObjectIndexTarget.matches_of_layout? (by kernel_rfl) (by kernel_rfl),
       ⟨by kernel_rfl, by kernel_rfl⟩, ($prepared).entryDeclaration.params.toList.dropLast,
       ($prepared).entryDeclaration.params.back?.get (by decide +kernel), _,
       by kernel_rfl, by kernel_rfl, rfl, rfl, rfl⟩)
  add `objectIndexClosure closureTerm
    "The exact source body, target caller, internal tag helper and reported return ABI."
  add `program (← `(($prepared).entryProgram)) "The checked program assembled from the recording."
  add `function (← `(($prepared).entryFunction)) "The lowered internal caller."
  add `declaration (← `(($prepared).entryDeclaration)) "The selected implementation declaration."
  let code ← if paired then `(($prepared).sourceCode $closure) else
    `(show Compiler.LCNF.Code .impure from .let ($closure).result (.return ($closure).result.fvarId))
  add `code code
    "The complete body of the selected impure declaration."
  add `runtime (← `(($prepared).runtime)) "The data runtime over this program and its inline-closure header."
  let runType ← if paired then `(∀ (ignored : CertiLean.Runtime.Value)
      {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value} {tag : Nat},
      CertiLean.Source.Model.objectTag? state value = some tag →
        Concrete.Runtime.ClightCallRun $(ident `program) $(ident `runtime) ObjectIndexTarget.headerIds.projection
          $(ident `function) (Concrete.Runtime.GeneratedValueType · ($(ident `declaration)).type)
          [ignored, value] state state (.tagged tag)) else
    `(∀ (front : List CertiLean.Runtime.Value), ($closure).earlier.length = front.length →
      ∀ {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value} {tag : Nat},
      CertiLean.Source.Model.objectTag? state value = some tag →
        Concrete.Runtime.ClightCallRun $(ident `program) $(ident `runtime) ObjectIndexTarget.headerIds.projection
          $(ident `function) (Concrete.Runtime.GeneratedValueType · ($(ident `declaration)).type)
          (front ++ [value]) state state (.tagged tag))
  let runTerm ← if paired then `(ObjectIndex.Prepared.callRun $prepared $closure) else `(($closure).callRun)
  let run ← prove `objectIndexCallRun runType runTerm
    "The physical caller returns every discriminant read in the source state."
  let refinement ← if paired then `(($prepared).refines $closure (fun _ => none)) else
    `(($closure).refines (fun _ => none) ($closure).value_eq)
  let refines ← prove `refines (← `(Concrete.Runtime.ShapedModuleCallRefines $(ident `program) $(ident `runtime)
    ObjectIndexTarget.headerIds.projection CertiLean.Source.Model.prims (fun _ => none) []
    $(ident `function) $(ident `declaration) $(ident `code)))
    refinement "Every run of the recorded implementation refines the actual C caller."
  return {
    heartbeats := initCost + evalCost + run.heartbeats + refines.heartbeats
    milliseconds := run.milliseconds + refines.milliseconds }

def objectIndexRoute (spec root : Name) : DecisionM Certified := do
  let mark ← Mark.now
  let ns := spec ++ `certified
  let refines := ns ++ `refines
  let kernel ← inPhase "K (kernel)" <| addObjectIndex spec root ns
  let cost ← StepCost.since mark "objectIndex" [refines] kernel
  let axioms ← auditedAxioms [refines]
  return {
    fragment := "objectIndex", refines, returns? := none, axioms
    kernelHeartbeats := #[("refines", kernel.heartbeats)], costs := #[cost] }

end CertiLean.Tactic.Certify
