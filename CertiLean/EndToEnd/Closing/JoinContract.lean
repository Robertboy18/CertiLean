/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.JoinShapedCalls
import CertiLean.Runtime.Contract.HeaderCountedShaped
import CertiLean.Runtime.Contract.JoinCounted

/-!
# The contract route of bodies with join points, object `cases` and calls

`Closing.Input.CalleeEntryReady.joinContractStepsRefines_linked` runs the shaped join route
with call `let`s at the data runtime layers over `EndToEnd.dispatcherBase` with the contracts of
the slow paths (`EndToEnd.headerContractRuntime`), under the counts at headroom `0` and the tie
`MpzTied` of the ghost `MpzGhost.withWord` of every entry world and entry heap
(`EndToEnd.HeaderContractShapedCallRefines`). The call `let`s of the body may name the contracts of
the registry (the function map `Closing.Input.contractCellFunctions`), so a join body that compares
`Nat`s or `Int`s through them refines. It is an instance of
`Closing.Input.CalleeEntryReady.joinCallsRefinesOver`, `JoinedCallee.shapedRefinesAt` at the laws
`MpzGhost.Framed.joinLaws` of that tie at every runtime family with an object-tag layer and every
function map whose closed calls refine. Claim level (1) under the contract scope, for every input,
shape context, list of links, selection and body that the premises accept.
`Closing.Input.CalleeEntryReady.joinContractDataRefines_linked` is its form at the `let` check
`joinStepCheck` of the contract profile `BodyProfile.headerContractOver` and a call table over the
function map of the contracts, which the kernel evaluates (`joinStepCheck_sound`).
-/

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

namespace Closing

namespace Input

variable {input : Input} {shapes : ShapeContext}

/--
**A body with join points, object `cases` and calls refines under the counts and the tie of every
entry world and entry heap, at every runtime family (claim level 1).** For an input with the entry
facts `CalleeEntryReady`, a runtime `runtime entry entryHeap` with an object-tag layer (`layer`)
at every entry world and entry heap, and a function map `functions` over which the closed calls of
the declaration refine under `WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)`
(`refined`), let the body have the facts `JoinShapedCallsBody shapes` at a `let` check `letCheck`
(`body`), every `let` of which is a call `let` of the declaration's module over `functions` at the
top-half primitives with the partial applications of its arity (`JoinCallStep`) or a projection or
unbox `let` at the projection identifiers of the generated-main inline header (`JoinDataStep`)
(`letSound`). Then at every entry world and entry heap the Clight function of the input refines its
body (`ShapedCallRefinesAt`): `JoinedCallee.shapedRefinesAt` at
`CalleeEntryReady.joinShapedCallsCallee`, the laws `MpzGhost.Framed.joinLaws` of the tie of
`MpzGhost.withWord_framed` at headroom `0` and no third kind of `let`. For every such input,
runtime family, function map, `let` check and body.
-/
theorem CalleeEntryReady.joinCallsRefinesOver (ready : input.CalleeEntryReady)
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    (layer : ∀ entry entryHeap, ObjectTagLayer input.program (runtime entry entryHeap))
    {functions : Name → Option Clight.Function}
    (refined : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CallsRefineAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
        input.program (runtime entry entryHeap)
        Program.GeneratedMainInlineHeader.identifiers.projection [input.declaration] functions
        (Source.Model.prims.closeCalls [input.declaration]).call)
    {letCheck : LetDecl .impure → Bool} (body : input.JoinShapedCallsBody shapes letCheck)
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep input.program
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.directContext input.function functions [input.declaration] declaration ∨
        JoinDataStep input.program Program.GeneratedMainInlineHeader.identifiers.projection
          declaration)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    ShapedCallRefinesAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
      input.program (runtime entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code := by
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
  intro arguments state entryState bodyState result typed shaped bound execution
  refine ClightCallRunAt.of_heapBelowNext fun below => ?_
  exact callee.shapedRefinesAt (primitives := Source.Model.prims)
    (certified := input.programCertificate)
    (functionDeclaration := input.declaration) (signature := ⟨fun _ => shapes, fun _ => none⟩)
    ⟨rfl, rfl, functionNames⟩ (Classical.choice input.headerCertificates.1)
    (Classical.choice input.headerCertificates.2)
    (callee.jumpStructural input.valid.translationUnit.envelope.functionSection member
      (fun boxed => Nat.not_lt.mpr body.unboxed boxed.1) body.nonvoid)
    (programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl)
    ⟨rfl⟩ (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (layer entry entryHeap) functionNames
    (framed.joinLaws _ entry 0) (other := fun _ => False)
    (fun impossible => False.elim impossible)
    (fun declaration checked => (letSound declaration checked).imp_right Or.inl)
    (refined entry entryHeap)
    (CallsShaped.prim fun _ _ => rfl) body.selfFree body.shapedBody arguments state entryState
    bodyState result typed shaped below bound execution

/--
**The contract claim of a body with join points, object `cases` and calls (claim level 1 under
the contract scope).** For an input evaluated with the inline-closure header (`inline`) with the
entry facts `CalleeEntryReady`, a list `links` of names and Clight functions with
`Header.ExternLink` of each (`linked`) and a contract selection that slices the program
(`sliced`), let the body have the facts `JoinShapedCallsBody shapes` at a `let` check `letCheck`
(`body`), every `let` of which is a call `let` of the declaration's module over the function map
`input.contractCellFunctions links selection false intIds (fun _ => none) []` at the top-half
primitives with the partial applications of its arity (`JoinCallStep`) or a projection or unbox
`let` at the projection identifiers of the generated-main inline header (`JoinDataStep`)
(`letSound`). Then the Clight function of the input refines its body with the calls of the
declaration closed under the contracts (`HeaderContractShapedCallRefines`):
`CalleeEntryReady.joinCallsRefinesOver` over `headerContractRuntime`, the object-tag layer
`headerContractObjectTagLayer` and the closed calls of
`closedCallsRefineAt_contractCellFunctions` over `CalleeEntryReady.countedPrimitivesRefineAt`.
For every such input, shape context, list of links, selection, `let` check and body.
-/
theorem CalleeEntryReady.joinContractStepsRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {letCheck : LetDecl .impure → Bool} (body : input.JoinShapedCallsBody shapes letCheck)
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep input.program
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.directContext input.function
          (input.contractCellFunctions links selection false intIds (fun _ => none) [])
          [input.declaration] declaration ∨
        JoinDataStep input.program Program.GeneratedMainInlineHeader.identifiers.projection
          declaration) :
    HeaderContractShapedCallRefines input.program shapes input.function input.declaration
      input.code :=
  ready.joinCallsRefinesOver (input.headerContractObjectTagLayer inline)
    (fun entry entryHeap =>
      closedCallsRefineAt_contractCellFunctions
        (ready.countedPrimitivesRefineAt links linked
          (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
            Program.GeneratedMainInlineHeader.identifiers.projection).isScalar
          sliced (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
          (intIds := intIds) (entry := entry) (MpzGhost.withWord_framed entry entryHeap))
        _ fun _ _ _ _ _ call => call)
    body letSound

/-- The contract claim of a body with join points, object `cases` and calls at the `let` check
`joinStepCheck` of the contract profile `BodyProfile.headerContractOver` of the inline-closure
header at the data runtime layers over `EndToEnd.dispatcherBase` and a call table `table` over the
function map `input.contractCellFunctions links selection false intIds (fun _ => none) []`:
`CalleeEntryReady.joinContractStepsRefines_linked`, whose `let`s are sound by
`joinStepCheck_sound` (the profile has the top-half primitives with the partial applications of
the declaration's arity and the projection identifiers of the generated-main inline header). For
every such input, shape context, list of links, selection, call table and body. -/
theorem CalleeEntryReady.joinContractDataRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    (table : BodyModule input.program
      (input.contractCellFunctions links selection false intIds (fun _ => none) []))
    (body : input.JoinShapedCallsBody shapes
      (joinStepCheck
        (BodyProfile.headerContractOver input inline (GlobalInfo.ofDecls [input.declaration])
          (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
            Program.GeneratedMainInlineHeader.identifiers.projection))
        table [input.declaration] input.directContext input.function)) :
    HeaderContractShapedCallRefines input.program shapes input.function input.declaration
      input.code :=
  ready.joinContractStepsRefines_linked inline links linked sliced body fun _ checked =>
    joinStepCheck_sound checked

end Input

end Closing

end CertiLean.EndToEnd
