/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Certify.CodeName
public import CertiLean.EndToEnd.Evaluation.ObjectIndexPrefix
public import CertiLean.EndToEnd.Evaluation.ObjectIndexTotal
public import CertiLean.Tactic.Certify.HeaderRoute

/-!
# The object index route of `certify`

The route for the constructor index `spec` of an inductive whose values are objects, implemented by
`root` with the body `let r := getObjTagNat ◾ x; return r` on its last parameter `x`
(`hasBoxedIndexBody`; `lean_obj_tag_nat` in `lean.h`). `addObjectIndex` evaluates the recording at
`ObjectIndexTarget.config` with its imported initializers and adds under `spec.certified` the
prepared recording `objectIndex`, the caller layout `objectIndexLayout`, the checked body and caller
`objectIndexClosure` (`ObjectIndex.Prepared.Closure` for two parameters, `PrefixClosure` otherwise),
`program`, `function`, `declaration`, `code`, `runtime`, `objectIndexCallRun` (from a state in which
the argument has an object tag, the caller returns that tag, tagged, in the same state) and
`refines`: `ShapedModuleCallRefines` of `function` to `code` at the data runtime over
`Source.Model.prims`. `objectIndexRoute` reports `refines`. `objectIndexTotal` then tries
`addObjectTotal`, the total correctness claim `spec.certified.total` at the dispatcher on the represented
constructors (`ObjectIndex.Prepared.total` with the closed call graph), and otherwise keeps
`refines` with the reason for the missing total.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)

/-- Whether the internalized declaration `root` of `recording` has the body
`let r := getObjTagNat ◾ x; return r` on its last parameter `x`, the boxed constructor index that
`objectIndexRoute` takes. -/
def hasBoxedIndexBody (recording : Recording) (root : Name) : Bool :=
  recording.internalized.declarations.any fun decl => Id.run do
    if decl.name != root then return false
    let some input := decl.params.back? | return false
    let .code (.let result (.return out)) := decl.value | return false
    let .fap name #[.erased, .fvar arg] := result.value | return false
    return name == ``getObjTagNat && input.fvarId == arg && out == result.fvarId

/-- Add the constants of the object index route under `ns` for the root `root`, which must be the
implementation that Lean selects for the constructor index `spec` (it throws an error otherwise),
from the recording `ns.record`: the imported initializers and the evaluation at
`ObjectIndexTarget.config`, the prepared recording, the layout and checked closure of the caller,
`program`, `function`, `declaration`, `code`, `runtime`, the call run `objectIndexCallRun` and the
refinement `ns.refines` (`ShapedModuleCallRefines` over `Source.Model.prims`). It returns the kernel
heartbeats of the initializer and evaluation equations and of the two theorems, and the
milliseconds of the two theorems only. -/
def addObjectIndex (spec root ns : Name) : TermElabM KernelCost := do
  unless ctorIdxImplementation? (← getEnv) spec == some root do
    throwError "not the compiler-generated constructor index of {spec.getPrefix}"
  let add (suffix : Name) := addElabDefinition (ns ++ suffix)
  let prove (suffix : Name) := addElabTheorem (ns ++ suffix)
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
  let arity ← elabClosed (ns ++ `objectIndexClosure) (← `(($prepared).entryDeclaration.params.size))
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

/-- Certify the boxed constructor index `spec` implemented by `root` by `addObjectIndex`, with the
principal claim `spec.certified.refines` and no total (`objectIndexTotal` tries to add it). -/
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

/-- Build a discriminant from the inductive declaration's constructor
ordinals. The kernel checks agreement with the safe definition separately. -/
private def constructorShape (x : Expr) : MetaM Expr := do
  let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``ObjectIndexTarget.Discriminant)
  for branch in ← goal.mvarId!.cases x.fvarId! do
    let some ctor := branch.ctorName | throwError "missing constructor"
    let info ← getConstInfoCtor ctor
    let n := mkRawNatLit info.cidx
    let fits ← mkDecideProof (← mkAppM ``LT.lt #[n, mkConst ``UInt32.size])
    branch.mvarId.assign (mkApp2 (mkConst ``ObjectIndexTarget.Discriminant.mk) n fits)
  mkLambdaFVars #[x] (← instantiateMVars goal)

/-- Certify the safe index on every represented constructor and every call
continuation. Parameters, indices and universes stay universally quantified. -/
def addObjectTotal (spec ns : Name) : TermElabM KernelCost := do
  let prepared := mkCIdent (ns ++ `objectIndex)
  let closure := mkCIdent (ns ++ `objectIndexClosure)
  let name := ns ++ `total
  let lemma ← elabClosed name (← `(($prepared).total ($closure).checks ($closure).matched
    (($prepared).callGraph ($closure).checks (by decide +kernel) (by decide +kernel))))
  let info ← getConstInfo spec
  let fn := mkConst spec (info.levelParams.map Level.param)
  let proof ← forallTelescope (← inferType fn) fun xs _ => do
    let some x := xs.back? | throwError "missing input to {spec}"
    let shape ← constructorShape x
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq
      (mkApp (mkConst ``ObjectIndexTarget.Discriminant.index) (mkApp shape x)) (mkAppN fn xs))
    for branch in ← goal.mvarId!.cases x.fvarId! do branch.mvarId.refl
    let same ← instantiateMVars goal
    let type ← inferType x
    if (← getLevel type) == Level.one then
      let agree ← mkLambdaFVars #[x] same
      let args := xs.pop
      mkLambdaFVars args (mkApp4 lemma type shape (mkAppN fn args) agree)
    else
      -- Inputs lives in Type 0. Quantify the source value outside the claim
      -- and keep every memory, representation and continuation inside it.
      let unit := mkConst ``Unit
      let fixed := fun e => mkLambda `u .default unit e
      mkLambdaFVars xs (mkApp4 lemma unit (fixed (mkApp shape x)) (fixed (mkAppN fn xs)) (fixed same))
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof s!"The compiled constructor index returns the tagged result of {spec}."

/-- Upgrade an imported object-index recording after its refinement has
passed the kernel. Unsupported call graphs or index eliminators leave
the independently checked refinement available with the reason for the gap. -/
def objectIndexTotal (spec : Name) (result : Certified) : DecisionM Certified := do
  let ns := spec ++ `certified
  let total := ns ++ `total
  let mark ← Mark.now
  let original ← getEnv
  let cost ← tryCatchThe Exception (some <$> addObjectTotal spec ns) fun error => do
    if error.isInterrupt || error.isRuntime then throw error
    setEnv original
    claimFails total error
    return none
  let some checked := cost | return { result with
    totalReason? := some "the source discriminant or the closed call graph could not be certified" }
  let step ← StepCost.since mark "objectIndexTotal" [total] checked
  let axioms ← auditedAxioms [result.refines, total]
  return { result with
    total? := some total, totalReason? := none, axioms
    totalScope? := some { runtime := .dispatcher, inputs := [.discriminant], output := .taggedNat }
    kernelHeartbeats := result.kernelHeartbeats.push ("total", checked.heartbeats)
    costs := result.costs.push step }

end CertiLean.Tactic.Certify
