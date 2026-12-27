/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Join.Wrapper
public import CertiLean.Simulation.Concrete.Heap.ShapedCalls

/-!
# A body with join points over a body with join points, under an entry premise

A body may call a body `g` with join points whose claim holds under an entry premise. Every body
that the shape checker of bodies with join points accepts (`joinShapeOk`) makes all its calls on
arguments with the parameter shapes of the callee (`HeapInvariant.execJoins_shapedCalls`), so
`Closing.Input.CalleeEntryReady.joinRestrictedRefinesOver` runs every such body, with any number of
calls of `g`, join points, jumps and `cases` blocks; a wrapper `let y := g arguments; return x`
whose arguments have the parameter shapes of `g` and whose `y` has no shape is one of them:

* `ShapedCallRefinesAt.shapedCallsRefineAt`: the typed calls of the closed calls of `[g]` on
  shaped arguments (`shapedCalls`) refine under `good` (`CallsRefineAt`) over a function map that
  takes the name of `g` to its function, when that function has the claim `ShapedCallRefinesAt
  good` of `g` at the parameter shapes of the signature;
* `Closing.Input.CalleeEntryReady.joinCallerRefinesOver`: **the caller claim** at every runtime
  family with an object-tag layer, under the counts at headroom `0` and the tie of every entry
  world and entry heap, under `JoinCalleePremises`, for a body that passes `joinShapeOk` over
  `[g]` with no join point in scope (`joinRestrictedRefinesOver` at `R := shapedCalls`);
* `Closing.Input.CalleeEntryReady.joinHeaderCallerRefines`: the claim at a runtime of the
  inline-closure header, over the contract profile, at the signature that claims the parameter
  shapes of `g` at every name and no result shape, under `JoinHeaderPremises`; the wrapper route of
  the tactic closes its claims with it.

Compiler IR → C refinement under the scope of the route of `g`, for every input, callee, shape context and
body that the premises accept.
-/

@[expose] public section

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

/-- The typed calls of the closed calls of `[declaration]` over `primitives` on arguments with the
parameter shapes of `signature` (`shapedCalls`) refine under `good` (`CallsRefineAt`) over a call
table `functions` that maps the name of `declaration` to `function`, when `function` refines the
body `code` of `declaration` under `good` from the parameter shapes `shapes` that `signature`
claims for `declaration` (`ShapedCallRefinesAt`, `locals`) and no primitive call answers a name
that `functions` maps: a call of a mapped name is a call of `declaration`
(`Source.closedCall_cases`), so `ShapedCallRefinesAt.moduleCallsRefineAt` applies. -/
theorem ShapedCallRefinesAt.shapedCallsRefineAt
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
      primitives.call name arguments state finalState result → functions name = none)
    {signature : ShapeSignature} (locals : signature.locals declaration.name = shapes) :
    CallsRefineAt good program runtime projectionIds [declaration] functions
      (shapedCalls [declaration] signature (primitives.closeCalls [declaration]).call) := by
  intro name arguments state finalState result typedCall found mapped
  obtain ⟨typed, call, shaped, below⟩ := typedCall
  rcases Source.closedCall_cases call with primitive | ⟨d, member, rfl, -⟩
  · rw [primitiveCalls _ _ _ _ _ primitive] at mapped
    cases mapped
  · rw [List.mem_singleton] at member
    subst member
    have parameters := shaped d (List.mem_singleton_self _) rfl
    rw [locals] at parameters
    exact claim.moduleCallsRefineAt value lookup primitiveCalls _ arguments state finalState
      result ⟨typed, call, rfl, parameters, below⟩ found mapped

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

namespace Closing

namespace Input

variable {input : Input} {shapes : ShapeContext}

/--
**A body with join points over a body with join points refines under the counts and the tie of
every entry world and entry heap, at every runtime family (compiler IR → C refinement).** Under
`JoinCalleePremises`, at a signature that claims the parameter shapes `calleeShapes` for `g`
(`locals`), let the body of `input` be any body that passes `joinShapeOk` over `[g]` under
`signature` with no join point in scope (`bodyJoins`). Then the run of the body is a run under the
closed calls of `[g]` on shaped arguments (`HeapInvariant.execJoins_shapedCalls`), whose typed
calls refine by `ShapedCallRefinesAt.shapedCallsRefineAt`, and
`CalleeEntryReady.joinRestrictedRefinesOver` gives the claim. For every such input, runtime
family, callee, function map, `let` check and body.
-/
theorem CalleeEntryReady.joinCallerRefinesOver (ready : input.CalleeEntryReady)
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {g : Decl .impure} {gFunction : Clight.Function} {gCode : Code .impure}
    {calleeShapes : ShapeContext} {functions : Name → Option Clight.Function}
    {signature : ShapeSignature} {letCheck : LetDecl .impure → Bool}
    (premises : JoinCalleePremises input shapes runtime g gFunction gCode calleeShapes functions
      signature letCheck)
    (locals : signature.locals g.name = calleeShapes)
    (bodyJoins : joinShapeOk [g] signature [] shapes none input.code = true)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    ShapedModuleCallRefinesAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
      input.program (runtime entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes [g]
      input.function input.declaration input.code :=
  ready.joinRestrictedRefinesOver premises (fun _ _ _ _ _ call => call.1)
    (fun entry entryHeap => (premises.claim entry entryHeap).shapedCallsRefineAt premises.value
      premises.lookup premises.primitiveCalls locals)
    (fun invariant execution =>
      HeapInvariant.execJoins_shapedCalls (primitives := Source.Model.prims.closeCalls [g])
        (fun _ _ _ _ evaluation => evaluation)
        ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
        (closedCall_callsShapedJoins (fun _ _ _ _ evaluation => evaluation)
          ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
          (CallsShaped.prim premises.results) premises.moduleJoins)
        execution (frames := []) bodyJoins trivial (fun _ member => nomatch member) invariant)
    entry entryHeap

/-- The premises of the caller claim at a header runtime. These are a runtime family
`runtime` with an object-tag layer (`layer`) and the claim of `member` from the parameter shapes
`calleeShapes` at every entry world and entry heap (`claim`, `value`). No name of the two inputs
is a modeled extern (`notExtern`), and `moduleFunctions [input, member]` maps the name of `member`
to its function (`lookup`). The body of `member` passes `checkModuleJoins` under the signature that
claims `calleeShapes` at every name and no result shape (`moduleChecked`). At the `let` check
`joinStepCheck` of the contract profile `BodyProfile.headerContractOver` with the partial
applications of the arity of `[member.declaration]` at the call table `table`, the body of `input`
has the facts `JoinShapedCallsBody shapes` (`body`) and passes `JoinBodyReady.checkWith`
(`checked`). The wrapper route of `certilean` over a callee with join points builds one
instance for each wrapper it certifies, as the definition `f.certified.premises`, with `claim` the
certificate theorem of the callee and `moduleChecked`, `body` and `checked` decided by the
kernel. -/
structure JoinHeaderPremises (input : Input) (inline : input.inlineClosure = true)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (member : Input) (calleeShapes : ShapeContext)
    (table : BodyModule input.program (moduleFunctions [input, member]))
    (shapes : ShapeContext) : Type where
  layer : ∀ entry entryHeap, ObjectTagLayer input.program (runtime entry entryHeap)
  claim : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ShapedCallRefinesAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
      input.program (runtime entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims calleeShapes
      member.function member.declaration member.code
  value : member.declaration.value = .code member.code
  notExtern : ∀ other ∈ [input, member], other.declaration.name ∉ Source.primNames
  lookup : moduleFunctions [input, member] member.declaration.name = some member.function
  moduleChecked :
    checkModuleJoins [member.declaration] ⟨fun _ => calleeShapes, fun _ => none⟩ = true
  body : input.JoinShapedCallsBody shapes
    (joinStepCheck
      (BodyProfile.headerContractOver input inline (GlobalInfo.ofDecls [member.declaration])
        (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
          Program.GeneratedMainInlineHeader.identifiers.projection))
      table [member.declaration] input.directContext input.function)
  checked :
    JoinBodyReady.checkWith
        (fun declaration => declaration.params.toList.all fun parameter =>
          (shapes parameter.fvarId).isNone)
        (fun declaration =>
          letShapedWith [member.declaration] ⟨fun _ => calleeShapes, fun _ => none⟩ shapes true
            declaration.fvarId declaration.value)
        (constructorShaped shapes) input.directContext input.declaration.type
        (fun _ => false)
        (joinStepCheck
          (BodyProfile.headerContractOver input inline (GlobalInfo.ofDecls [member.declaration])
            (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
              Program.GeneratedMainInlineHeader.identifiers.projection))
          table [member.declaration] input.directContext input.function)
        [] input.code =
      true

/-- **The caller claim at a header runtime (compiler IR → C refinement under the scope of that runtime).**
`CalleeEntryReady.joinCallerRefinesOver` under `JoinHeaderPremises`, for a body of `input` that
passes `joinShapeOk` over the declaration of `member` (`bodyJoins`). It runs at the function map
`moduleFunctions` of the two inputs and the signature that claims `calleeShapes` at every name and
no result shape, and the `let`s of `joinStepCheck` are sound by `joinStepCheck_sound`. At
`headerContractRuntime` and `headerNatArithRuntime` the conclusion is
`HeaderContractShapedModuleCallRefines` or `HeaderNatArithShapedModuleCallRefines`. For every such pair of inputs, runtime family, shape
contexts, call table and body. -/
theorem CalleeEntryReady.joinHeaderCallerRefines (ready : input.CalleeEntryReady)
    {inline : input.inlineClosure = true}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface} {member : Input}
    {calleeShapes : ShapeContext}
    {table : BodyModule input.program (moduleFunctions [input, member])}
    (premises : JoinHeaderPremises input inline runtime member calleeShapes table shapes)
    (bodyJoins :
      joinShapeOk [member.declaration] ⟨fun _ => calleeShapes, fun _ => none⟩ [] shapes none
          input.code =
        true)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    ShapedModuleCallRefinesAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
      input.program (runtime entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      [member.declaration] input.function input.declaration input.code :=
  ready.joinCallerRefinesOver (signature := ⟨fun _ => calleeShapes, fun _ => none⟩)
    ⟨premises.layer, premises.claim, premises.value, premises.lookup,
      moduleFunctions_eq_none_of_prims_call premises.notExtern, fun _ _ => rfl,
      checkModuleJoins_sound premises.moduleChecked, premises.body, premises.checked,
      fun _ accepted => joinStepCheck_sound accepted⟩
    rfl bodyJoins entry entryHeap

end Input

end Closing

end CertiLean.EndToEnd
