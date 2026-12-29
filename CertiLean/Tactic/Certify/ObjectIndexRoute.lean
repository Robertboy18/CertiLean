/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Certify.CodeName
public import CertiLean.EndToEnd.Evaluation.ObjectIndexPrefix
public import CertiLean.EndToEnd.Evaluation.ObjectTest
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

`objectTestTotal` shares the constructor proof for Boolean tests of
the last argument. It can also follow a single field through structure
wrappers when the compiled code tests the enclosed object directly.
-/

namespace CertiLean.EmitC.TagTest
open CompCert.V318 Concrete EndToEnd Source.Claim ObjectIndexTarget

/-- A dependent decision is represented by the very byte computed by the
tag test. Fix the source argument first so both outputs decide the same
proposition. All calls and the termination guarantee stay unchanged. -/
public theorem decision {p : CheckedProgram} {fn : Clight.Function} {layout : Layout}
    {shape : Unit → Discriminant} {q : Prop} (d : Decidable q)
    (checked : Computes p fn layout shape (fun _ => @decide q d)) :
    TotalCorrect (clightSystem p (dispatcher p) fn)
      ((inputs p layout shape).atCalls fun _ _ h => h)
      (clightOutputs p (dispatcher p)
        (fun b : Decidable q => .int (@decide q b).toUInt8.toUInt32)
        (fun _ _ _ => Subsingleton.elim _ _))
      (fun _ => d) :=
  ⟨checked.1, checked.2⟩

end CertiLean.EmitC.TagTest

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

/-- Split on the source constructor. A test on a structure such as a
tree map can inspect the single field left after proof erasure. Follow
those projections through nonrecursive wrappers only. Both the tag
function and the agreement proof use the very same constructors. -/
private partial def constructorCases (unpack : Bool) (x : Expr) (goal : MVarId)
    (visit : MVarId → Name → MetaM Unit) : MetaM Unit := goal.withContext do
  let branches ← goal.cases x.fvarId!
  for branch in branches do
    let some ctor := branch.ctorName | throwError "missing constructor"
    if unpack && branches.size == 1 then
      let info ← getConstInfoInduct (← getConstInfoCtor ctor).induct
      -- Kernel copies of local inductives need not carry structure syntax.
      -- Lean's controlled compilation records which wrappers it erased.
      if !info.isRec && (isStructure (← getEnv) info.name ||
          (← hasTrivialStructure? info.name).isSome ||
          (← hasTrivialImpureStructure? info.name).isSome) then
        let fields ← branch.mvarId.withContext do
          branch.fields.filterM fun field => return !(← isProof field)
        if let #[field] := fields then
          constructorCases unpack field branch.mvarId visit
          continue
    visit branch.mvarId ctor

/-- Build a discriminant from the inductive declaration's constructor
ordinals. The kernel checks agreement with the safe definition separately. -/
private def constructorShape (unpack : Bool) (x : Expr) : MetaM Expr := do
  let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``ObjectIndexTarget.Discriminant)
  constructorCases unpack x goal.mvarId! fun branch ctor => do
    let info ← getConstInfoCtor ctor
    let n := mkRawNatLit info.cidx
    let fits ← mkDecideProof (← mkAppM ``LT.lt #[n, mkConst ``UInt32.size])
    branch.assign (mkApp2 (mkConst ``ObjectIndexTarget.Discriminant.mk) n fits)
  mkLambdaFVars #[x] (← instantiateMVars goal)

/-- Observe the tag after erasing structure wrappers and prove that its
fiber over the emitted constant is a singleton. Constructors with a
different ordinal impose no restriction on their fields. -/
def uniqueTag (result : Expr) (n : Nat) : MetaM (Expr × Expr) := do
  withLocalDeclD `b (← inferType result) fun b => do
    let shape ← constructorShape true b
    let index := mkApp (mkConst ``ObjectIndexTarget.Discriminant.index) (mkApp shape b)
    let same ← mkEq index (mkNatLit n)
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkArrow same (← mkEq b result))
    constructorCases true b goal.mvarId! fun branch ctor => do
      let (h, target) ← branch.intro1
      let tag := (← getConstInfoCtor ctor).cidx
      if tag == n then
        target.refl
      else target.withContext do
        let different ← mkDecideProof (mkNot (← mkEq (mkNatLit tag) (mkNatLit n)))
        target.assign (← mkFalseElim (← target.getType) (mkApp different (mkFVar h)))
    return (← mkLambdaFVars #[b] index, ← mkLambdaFVars #[b] (← instantiateMVars goal))

/-- A representation of the input with a proof that it covers every
source value. Only used for quotients and single-field wrappers of them. -/
structure Representatives where
  type : Expr
  pack : Expr
  onto : Expr

/-- Use `Quot.exists_rep` at a quotient. A single-field structure lifts
the result by composing with its constructor, whose right inverse is the
field projection. Multiple fields or recursion end the search. -/
partial def representatives? (type : Expr) : MetaM (Option Representatives) := do
  let t ← whnf type
  let .const name levels := t.getAppFn | return none
  let args := t.getAppArgs
  if name == ``Quot then
    let #[base, rel] := args | return none
    return some ⟨base, mkApp2 (.const ``Quot.mk levels) base rel,
      mkApp2 (.const ``Quot.exists_rep levels) base rel⟩
  unless isStructure (← getEnv) name do return none
  let ind ← getConstInfoInduct name
  if ind.isRec || ind.numIndices != 0 then return none
  let [ctor] := ind.ctors | return none
  unless (← getConstInfoCtor ctor).numFields == 1 do return none
  let wrap := mkAppN (.const ctor levels) args
  let .forallE _ field _ _ ← whnf (← inferType wrap) | return none
  let some rep ← representatives? field | return none
  let unwrap := mkLambda `x .default t (.proj name 0 (.bvar 0))
  let inverse ← withLocalDeclD `x t fun x => do mkLambdaFVars #[x] (← mkEqRefl x)
  let onto ← mkAppOptM ``Function.RightInverse.surjective
    #[none, none, some wrap, some unwrap, some inverse]
  let pack ← mkAppM ``Function.comp #[wrap, rep.pack]
  let all ← mkAppOptM ``Function.Surjective.comp
    #[none, none, none, some wrap, some rep.pack, some onto, some rep.onto]
  return some ⟨rep.type, pack, all⟩

/-- Recover the representative constructed by the source equation and its quotient map. -/
def representative? (value : Expr) : MetaM (Option (Expr × Expr)) := do
  let some rep ← representatives? (← inferType value) | return none
  let b ← mkFreshExprMVar rep.type
  unless ← isDefEq (mkApp rep.pack b) value do return none
  let known ← instantiateMVars b
  if known.hasMVar then return none
  return some (rep.pack, known)

/-- Compare the value of the test with the source by constructor reduction.
The caller may first map this representative into a quotient. -/
private def constructorAgreement (x : Expr) (result : Expr) (test? : Option Expr) :
    MetaM (Expr × Expr) := do
  let shape ← constructorShape test?.isSome x
  let tag := mkApp (mkConst ``ObjectIndexTarget.Discriminant.index) (mkApp shape x)
  let answer := match test? with
    | none => tag
    | some test => mkApp2 (mkConst ``TagTest.Test.answer) test tag
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq answer result)
  constructorCases test?.isSome x goal.mvarId! fun branch _ => branch.refl
  return (shape, ← instantiateMVars goal)

/-- Apply the call theorem at the ordinals of the actual source type.
Each branch must return the source value by reduction. A checked test can
use an unboxed field, while the boxed index reads the outer object. -/
private def addConstructorTotal (spec name : Name) (lemma : Expr)
    (test? : Option Expr) (doc : String) : TermElabM KernelCost := do
  let info ← getConstInfo spec
  let fn := mkConst spec (info.levelParams.map Level.param)
  let proof ← forallTelescope (← inferType fn) fun xs _ => do
    let some x := xs.back? | throwError "missing input to {spec}"
    let type ← inferType x
    let args := xs.pop
    let f := mkAppN fn args
    if test?.isSome then
      let result := mkApp f x
      if let (``Decidable, #[p]) := (← whnf (← inferType result)).getAppFnArgs then
        let bit := mkApp2 (mkConst ``Decidable.decide) p result
        let (shape, same) ← constructorAgreement x bit test?
        let unit := mkConst ``Unit
        let fixed := fun e => mkLambda `u .default unit e
        let run := mkApp4 lemma unit (fixed (mkApp shape x)) (fixed bit) (fixed same)
        return ← mkLambdaFVars xs (← mkAppM ``TagTest.decision #[result, run])
      if let some rep ← representatives? type then
        return ← withLocalDeclD `y rep.type fun y => do
          let (shape, same) ← constructorAgreement y (mkApp f (mkApp rep.pack y)) test?
          let claims ← mkAppM ``TagTest.covers
            #[lemma, rep.pack, rep.onto, shape, f, ← mkLambdaFVars #[y] same]
          mkLambdaFVars args claims
    let (shape, same) ← constructorAgreement x (mkApp f x) test?
    if (← getLevel type) == Level.one then
      let agree ← mkLambdaFVars #[x] same
      mkLambdaFVars args (mkApp4 lemma type shape f agree)
    else
      -- Inputs lives in Type 0. Quantify the source value outside the claim
      -- and keep every memory, representation and continuation inside it.
      let unit := mkConst ``Unit
      let fixed := fun e => mkLambda `u .default unit e
      mkLambdaFVars xs (mkApp4 lemma unit (fixed (mkApp shape x)) (fixed (mkApp f x)) (fixed same))
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof doc

/-- Certify the safe index on every represented constructor and every call
continuation. Parameters, indices and universes stay universally quantified. -/
def addObjectTotal (spec ns : Name) : TermElabM KernelCost := do
  let prepared := mkCIdent (ns ++ `objectIndex)
  let closure := mkCIdent (ns ++ `objectIndexClosure)
  let name := ns ++ `total
  let lemma ← elabClosed name (← `(($prepared).total ($closure).checks ($closure).matched
    (($prepared).callGraph ($closure).checks (by decide +kernel) (by decide +kernel))))
  addConstructorTotal spec name lemma none
    s!"The compiled constructor index returns the tagged result of {spec}."

/-- Add a Boolean result for the case split already certified by the
shaped route. The inferred caller is checked against the whole lowered
body, its entry in the linked program and the transitive calls. -/
def addTestTotal (worker? : Option Name) (spec ns : Name) : TermElabM KernelCost := do
  let name := ns ++ `total
  let input := mkCIdent (ns ++ `input)
  let closure := mkCIdent (ns ++ `inline_closure)
  let target := worker?.elim ns fun n => ns ++ `callee ++ n
  let fn := mkCIdent (target ++ `function)
  let caller ← elabClosed name (← `((TagTest.caller? $fn).get (by decide +kernel)))
  let c ← exprToSyntax caller
  let same ← `(TagTest.Caller.agrees rfl (by decide +kernel) rfl)
  let call ← match worker? with
    | none => `(TagTest.Call.direct $c $same)
    | some _ => do
      let entry := mkCIdent (ns ++ `function)
      let sub := mkCIdent (target ++ `input)
      `(TagTest.Call.forward ((ObjectIndexTarget.layout? $entry).get (by decide +kernel))
        $sub $c (by decide +kernel) rfl $same rfl rfl (by decide +kernel))
  let lemma ← elabClosed name (← `(TagTest.total $input $closure $call
    (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  addConstructorTotal spec name lemma (some (mkApp (mkConst ``TagTest.Caller.test) caller))
    s!"The compiled constructor test returns the byte encoding the result of {spec}."

/-- Two literal Boolean alternatives on the last object parameter are
candidates for `TagTest.total`. Reconstruction checks the lowered caller
and the safe definition independently, including the direction of the test. -/
private def testsTag (decl : Decl .impure) : Bool := Id.run do
  let some x := decl.params.back? | return false
  let .code (.cases c) := decl.value | return false
  if x.fvarId != c.discr || !EmitC.Direct.isObjectType x.type || c.alts.size != 2 then
    return false
  return c.alts.all fun alt => Id.run do
    let .let value (.return out) := alt.getCode | return false
    let .lit (.uint8 b) := value.value | return false
    return out == value.fvarId && b ≤ 1

/-- Look through a forwarding declaration only when its sole argument
is the last parameter and it returns the worker's result unchanged. -/
private def tagFunction? (recording : Recording) (root : Name) : Option Name := do
  let decls := recording.internalized.declarations
  let entry ← decls.find? (·.name == root)
  if testsTag entry then return root
  let x ← entry.params.back?
  let .code (.let v (.return out)) := entry.value | none
  let .fap f #[.fvar y] := v.value | none
  guard (v.fvarId == out && x.fvarId == y)
  let worker ← decls.find? (·.name == f)
  guard (testsTag worker)
  return f

/-- An additional total theorem for a function on objects. Check the
new proof and keep all the axioms recorded for the underlying claims.
Failure restores the environment and leaves the refinement intact. -/
def withObjectTotal (spec : Name) (result : Certified) (phase : String)
    (scope : TotalScope) (add : TermElabM KernelCost)
    (failure? : Option String := none) (extra? : Option Name := none) : DecisionM Certified := do
  let total := extra?.getD (spec ++ `certified.total)
  if extra?.isSome then
    if result.total?.isNone || result.total? == some total ||
        result.extraTotals.any (·.1 == total) || (← getEnv).contains total then return result
  let mark ← Mark.now
  let original ← getEnv
  let cost ← tryCatchThe Exception (some <$> add) fun error => do
    if error.isInterrupt || error.isRuntime then throw error
    setEnv original
    claimFails total error
    return none
  let some checked := cost | do
    if extra?.isSome then return result
    let some reason := failure? | return result
    return { result with totalReason? := some reason }
  let step ← StepCost.since mark phase [total] checked
  -- A source equation can depend on an axiom absent from the IR claim.
  -- Roll back the entire optional extension and audit the surviving refinement.
  tryCatchThe Rejection (do
    let used ← auditedAxioms [result.refines, total]
    let axioms := result.axioms.foldl (fun xs n => if xs.contains n then xs else xs.push n) used
    let stepName := if extra?.isSome then phase else "total"
    let recorded := { result with
      axioms
      kernelHeartbeats := result.kernelHeartbeats.push (stepName, checked.heartbeats)
      costs := result.costs.push step }
    if extra?.isSome then
      return { recorded with extraTotals := result.extraTotals.push (total, scope) }
    return { recorded with total? := some total, totalReason? := none, totalScope? := some scope }) fun why => do
    setEnv original
    discard <| auditedAxioms [result.refines]
    noteDropped total why.summary
    if extra?.isSome then return result
    return { result with totalReason? := some why.summary }

/-- The boxed natural number the compiler assigns to each constructor. -/
def objectIndexTotal (spec : Name) (result : Certified) : DecisionM Certified :=
  withObjectTotal spec result "objectIndexTotal"
    { runtime := .dispatcher, inputs := [.discriminant], output := .taggedNat }
    (addObjectTotal spec (spec ++ `certified))
    (some "the source discriminant or the closed call graph could not be certified")

/-- The Boolean returned by testing the tag of the represented object. -/
def objectTestTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some name := tagFunction? recording root | return result
  let worker? := if name == root then none else some name
  withObjectTotal spec result "objectTestTotal"
    { runtime := .dispatcher, inputs := [.discriminant], output := .scalar }
    (addTestTotal worker? spec (spec ++ `certified))

end CertiLean.Tactic.Certify
