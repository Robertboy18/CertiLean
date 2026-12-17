/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.CountedWrapper
import CertiLean.Simulation.Concrete.Heap.ShapeJoins
import CertiLean.Tactic.Header.NatArithJoin

/-!
# The callee premises of a body over a body with join points, under an entry premise

A body `f` may call a body `g` with join points whose claim holds under an entry premise `good`
(`ShapedCallRefinesAt good`, the claim of the contract and Nat arithmetic join routes at the tie of
every entry world and entry heap). When the runs of the body of `f` are runs under a restriction of
the closed calls of `[g]` whose typed calls refine, `JoinedCallee.shapedCallRunAt` runs it at the
module `[g]`:

* `ShapedModuleCallRefinesAt good program runtime projectionIds primitives shapes P function
  declaration code`: `ShapedModuleCallRefines` with a `ClightCallRunAt good`;
* `ShapedCallRefinesAt.moduleCallsRefineAt`: the typed calls of `moduleShapedCalls primitives
  shapes [g] g` refine under `good` (`CallsRefineAt`) over a function map that takes the name of
  `g` to its function, when that function has the claim `ShapedCallRefinesAt good` of `g`;
* `EndToEnd.HeaderContractShapedModuleCallRefines` and
  `EndToEnd.HeaderNatArithShapedModuleCallRefines`: that claim at the runtimes of the contract
  route and of the Nat arithmetic route;
* `Closing.Input.CalleeEntryReady.joinRestrictedRefinesOver`: under the premises
  `JoinCalleePremises` of the caller route, the claim of a body whose runs are runs under a
  restriction `R` of the closed calls of `[g]` whose typed calls refine; the calls of `g` keep the
  heap shapes (`CallsShaped`) by the knot of bodies with join points
  (`closedCall_callsShapedJoins`) once the body of `g` passes `joinShapeOk` (`ModuleJoinsShaped`).

Claim level (1) under the scope of the route of `g`, for every input, callee, shape context,
body and restriction that the premises accept.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/--
`ShapedModuleCallRefinesAt good program runtime projectionIds primitives shapes P function
declaration code`: for every list of arguments `arguments` with the generated types of the
parameters of `declaration` and the parameter shapes `shapes` claims, in the heap of a source
state `state`, every binding `entryState` of the parameters to `arguments` in the frame
`Source.Model.enter state` and every run of `code` from `entryState` to `result` in `bodyState`,
both in the model of the closed calls of the module `P` over `primitives`, give a
`ClightCallRunAt good` of `function` from `state` to `Source.Model.leave state bodyState` with
`result`, which has the generated type of `declaration.type`: from every caller world and memory
with `good`, to a final world and memory with `good`.
-/
def ShapedModuleCallRefinesAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives) (shapes : ShapeContext)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value)
    (state entryState bodyState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
        (.returned result bodyState) →
    ClightCallRunAt good program runtime projectionIds function
      (GeneratedValueType · declaration.type) arguments state (Source.Model.leave state bodyState)
      result

/-- The typed calls of `moduleShapedCalls primitives shapes [declaration] declaration` refine under
`good` (`CallsRefineAt`) over a call table `functions` that maps the name of `declaration` to
`function`, when `function` refines the body `code` of `declaration` under `good`
(`ShapedCallRefinesAt`) and no primitive call answers a name that `functions` maps: a call of a
mapped name is a run of the body of `declaration` (`Source.closedCall_cases`). -/
theorem ShapedCallRefinesAt.moduleCallsRefineAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {shapes : ShapeContext}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (claim :
      ShapedCallRefinesAt good program runtime projectionIds primitives shapes function
        declaration code)
    (value : declaration.value = .code code)
    {functions : Name → Option Clight.Function}
    (lookup : functions declaration.name = some function)
    (primitiveCalls : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → functions name = none) :
    CallsRefineAt good program runtime projectionIds [declaration] functions
      (moduleShapedCalls primitives shapes [declaration] declaration) := by
  intro name arguments state finalState result typedCall found mapped
  obtain ⟨typed, call, -, shaped, -⟩ := typedCall
  rcases Source.closedCall_cases call with
    primitive | ⟨d, member, rfl, body, bodyValue, entryState, bodyState, bound, execution, rfl⟩
  · rw [primitiveCalls _ _ _ _ _ primitive] at mapped
    cases mapped
  · rw [List.mem_singleton] at member
    subst member
    cases Option.some.inj (lookup.symm.trans mapped)
    cases value.symm.trans bodyValue
    refine ⟨fun _ => rfl, ?_⟩
    exact ClightCallRunAt.mono
      (fun resultTyped _ => ⟨d, List.mem_singleton_self _, rfl, resultTyped⟩)
      (claim arguments state entryState bodyState result
        (typed d (List.mem_singleton_self _) rfl) shaped
        ((Source.bindParams_withCall
          (rt := CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [d])))
          (primitives.closeCalls [d]).call _ _ _).trans bound)
        execution)

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Tactic.Header

/-- `ShapedModuleCallRefinesAt` over the data runtime layers over `dispatcherBase` at the
generated-main projection identifiers with the contracts of the slow paths
(`headerContractRuntime`), under the counts at headroom `0` and the tie
`MpzTied (MpzGhost.withWord entry entryHeap) entry`, at every entry world `entry` and entry heap
`entryHeap`: every terminating run of `code` from typed arguments with the parameter shapes of
`shapes`, in the model of the closed calls of the module `P`, is a `ClightCallRunAt` of
`function`. -/
def HeaderContractShapedModuleCallRefines (program : CheckedProgram) (shapes : ShapeContext)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ShapedModuleCallRefinesAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
      program (headerContractRuntime program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes P function
      declaration code

/-- `ShapedModuleCallRefinesAt` at the runtime `headerNatArithRuntime` (the contracts of
`Contract.NatArith.family` and of the slow paths), under the counts at headroom `0` and the tie
`MpzTied (MpzGhost.withWord entry entryHeap) entry`, at every entry world `entry` and entry heap
`entryHeap`: every terminating run of `code` from typed arguments with the parameter shapes of
`shapes`, in the model of the closed calls of the module `P`, is a `ClightCallRunAt` of
`function`. -/
def HeaderNatArithShapedModuleCallRefines (program : CheckedProgram) (shapes : ShapeContext)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ShapedModuleCallRefinesAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
      program (headerNatArithRuntime program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes P function
      declaration code

namespace Closing

namespace Input

variable {input : Input} {shapes : ShapeContext}

/-- The premises of the caller route over a body `g` with join points, for an input with the entry facts `CalleeEntryReady`: a runtime family `runtime` with an
object-tag layer (`layer`); the Clight function `gFunction` of `g` refines the body `gCode` of `g`
from the parameter shapes `calleeShapes` under the counts at headroom `0` and the tie of every entry
world and entry heap (`claim`, `value`); `functions` maps the name of `g` to `gFunction` and no
primitive call answers a name that `functions` maps (`lookup`, `primitiveCalls`); `signature`
claims no result shape for a modeled extern and the body of `g` passes `joinShapeOk` under it
(`results`, `moduleJoins`); the body of the input has the facts `JoinShapedCallsBody shapes` at the
`let` check `letCheck` (`body`), `JoinBodyReady.checkWith` accepts it with the call `let`s of `[g]`
under `signature` (`checked`), and every `let` that `letCheck` accepts is a call `let` of `[g]`
over `functions` or a projection or unbox `let` (`letSound`). -/
structure JoinCalleePremises (input : Input) (shapes : ShapeContext)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (g : Decl .impure) (gFunction : Clight.Function) (gCode : Code .impure)
    (calleeShapes : ShapeContext) (functions : Name → Option Clight.Function)
    (signature : ShapeSignature) (letCheck : LetDecl .impure → Bool) : Type where
  layer : ∀ entry entryHeap, ObjectTagLayer input.program (runtime entry entryHeap)
  claim : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ShapedCallRefinesAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
      input.program (runtime entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims calleeShapes
      gFunction g gCode
  value : g.value = .code gCode
  lookup : functions g.name = some gFunction
  primitiveCalls : ∀ name arguments state finalState result,
    Source.Model.prims.call name arguments state finalState result → functions name = none
  results : ∀ name, name ∈ Source.primNames → signature.result name = none
  moduleJoins : ModuleJoinsShaped [g] signature
  body : input.JoinShapedCallsBody shapes letCheck
  checked :
    JoinBodyReady.checkWith
        (fun declaration => declaration.params.toList.all fun parameter =>
          (shapes parameter.fvarId).isNone)
        (fun declaration =>
          letShapedWith [g] signature shapes true declaration.fvarId declaration.value)
        (constructorShaped shapes) input.directContext input.declaration.type
        (fun _ => false) letCheck [] input.code =
      true
  letSound : ∀ declaration, letCheck declaration = true →
    JoinCallStep input.program (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [g]))
        input.directContext input.function functions [g] declaration ∨
      JoinDataStep input.program Program.GeneratedMainInlineHeader.identifiers.projection
        declaration

/--
**A body over a body `g` with join points refines under a restriction of the closed calls of
`[g]` (claim level 1).** Under `JoinCalleePremises`, let `R` be calls of the closed calls of `[g]`
(`closed`) whose typed calls refine under the counts and the tie of every entry world and entry
heap (`refines`), such that every terminating run of the body of `input` in the model of the
closed calls of `[g]` from a heap that has the shapes `shapes` is a run in the model whose calls
are `R` (`restrict`). Then the Clight function of `input` refines its body in the model of the
closed calls of `[g]` (`ShapedModuleCallRefinesAt`): `JoinedCallee.shapedCallRunAt` at
`CalleeEntryReady.joinShapedCallsCallee`, with the heap shapes of the calls of `R` from
`closedCall_callsShapedJoins`. The caller route takes `R := shapedCalls`. For every such input, runtime family, callee, function map, `let` check,
body and call relation.
-/
theorem CalleeEntryReady.joinRestrictedRefinesOver (ready : input.CalleeEntryReady)
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {g : Decl .impure} {gFunction : Clight.Function} {gCode : Code .impure}
    {calleeShapes : ShapeContext} {functions : Name → Option Clight.Function}
    {signature : ShapeSignature} {letCheck : LetDecl .impure → Bool}
    (premises : JoinCalleePremises input shapes runtime g gFunction gCode calleeShapes functions
      signature letCheck)
    {R : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (closed : ∀ name arguments state finalState result, R name arguments state finalState result →
      (Source.Model.prims.closeCalls [g]).call name arguments state finalState result)
    (refines : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CallsRefineAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
        input.program (runtime entry entryHeap)
        Program.GeneratedMainInlineHeader.identifiers.projection [g] functions R)
    (restrict : ∀ {entryState bodyState : CertiLean.Runtime.State}
      {result : CertiLean.Runtime.Value}, HeapInvariant shapes entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [g])) JoinEnv.empty entryState
          input.code (.returned result bodyState) →
        Exec (Source.withCall (CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [g]))) R)
          JoinEnv.empty entryState input.code (.returned result bodyState))
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    ShapedModuleCallRefinesAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
      input.program (runtime entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes [g]
      input.function input.declaration input.code := by
  obtain ⟨layer, claim, value, lookup, primitiveCalls, results, moduleJoins, body, checked,
    letSound⟩ := premises
  have : SameInput input.program input.program := ⟨rfl⟩
  have framed := MpzGhost.withWord_framed entry entryHeap
  let callee := ready.joinShapedCallsCallee body
    (fun _ checked => (letSound _ checked).imp JoinCallStep.fap fun data =>
      data.shape.imp_right Or.inl)
    input.program (runtime entry entryHeap)
  let functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel input.program (runtime entry entryHeap))
        (clightContext := LP64ClightContext.context) callee.directContext
        callee.lowered.function := {
    code := callee.code
    lowered := callee.lowered
    continuation := .stop
    placement := callee.placement
    function_eq := rfl
    baseContext := callee.baseContext
    declaration := callee.declaration
    info := callee.info
    sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
    requireFunction := callee.functionInfo
    active := callee.active
    value_eq := callee.value
    emission := callee.functionEmission }
  let member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement :=
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
  intro values state entryState bodyState result typed shaped bound execution
  refine ClightCallRunAt.of_heapBelowNext fun below => ?_
  have invariant := HeapInvariant.bindParams_enter shaped below bound
  exact callee.shapedCallRunAt
    (primitives := Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [g]))
    (certified := input.programCertificate) (functionDeclaration := input.declaration)
    (P := [g]) (R := R) (signature := signature)
    ⟨rfl, rfl, functionNames⟩ (Classical.choice input.headerCertificates.1)
    (Classical.choice input.headerCertificates.2)
    (callee.jumpStructural input.valid.translationUnit.envelope.functionSection member
      (fun boxed => Nat.not_lt.mpr body.unboxed boxed.1) body.nonvoid)
    (programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl)
    ⟨rfl⟩ (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (layer entry entryHeap) functionNames
    (framed.joinLaws _ entry 0) closed (refines entry entryHeap)
    (CallsShaped.mono closed
      (closedCall_callsShapedJoins (fun _ _ _ _ evaluation => evaluation)
        ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
        (CallsShaped.prim results) moduleJoins))
    (other := fun _ => False) (fun impossible => False.elim impossible)
    (fun declaration accepted => (letSound declaration accepted).imp_right Or.inl) checked
    ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model (Source.Model.prims.closeCalls [g])) R _ _ _).trans bound)
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter _ _) bound)
    invariant (restrict invariant execution)

end Input

end Closing

end CertiLean.EndToEnd
