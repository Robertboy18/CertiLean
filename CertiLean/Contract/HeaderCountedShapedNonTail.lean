/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.ShapedNonTail
public import CertiLean.Contract.HeaderCountedShaped
public import CertiLean.Contract.Module

/-!
# The contract route of counted self tail bodies with non-tail self calls, at the inline-closure header

A body whose arms call the declaration itself outside a tail position, as in
`| x :: xs => bif x < 5 then f xs + 1 else f xs`, makes a C call of its own generated function, so
its call table maps the declaration's name to that function. The function map
`Closing.Input.contractModuleFunctions [input]` of the module of the one member `input` does so,
and maps every other name as the contract route does (`Closing.Input.contractFunctionsTied`).

* `Closing.Input.contractModuleFunctions_self`: that map takes the declaration's name to the Clight
  function of the input;
* `Closing.Input.closedCallsRefineAt_contractModuleFunctions`: the closed calls of the declaration
  at names other than its own refine at that map under every predicate under which the primitive
  calls of the contract route refine;
* `Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_mapped`: the claim (compiler IR → C refinement
  under the contract scope) of a self tail recursive body with non-tail self calls whose witness
  passes `BodyModule.validateCountedShapedWith true` with the leaf check `ContractLine.checkCounted`
  at a function map that takes the declaration's name to the input's function;
* `Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_member`: that claim at the map
  `contractModuleFunctions [input]`.

The claim holds for every program.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
  (ShapeContext ShapeSignature checkModule checkModule_sound)

namespace Closing

namespace Input

variable {input : Input}

/-- The function map `input.contractModuleFunctions [input] links selection intSelected intIds` of
the module of the one member `input` takes the declaration's name to the Clight function of the
input. -/
theorem contractModuleFunctions_self {links : List (Name × Clight.Function)}
    {selection : ContractSelection} {intSelected : Bool} {intIds : NatToIntClight.Identifiers} :
    input.contractModuleFunctions [input] links selection intSelected intIds
        input.declaration.name = some input.function := by
  unfold contractModuleFunctions moduleFunctions
  rw [EmitC.Utf8.Name.bytesBEq_eq]
  simp

/-- The closed calls of the declaration of `input` at names other than its own refine at the
function map `input.contractModuleFunctions [input] links selection intSelected intIds` under every
predicate `good` under which the primitive calls of the contract route refine at
`input.contractFunctionsTied links selection intSelected intIds` (`primitives`), for every call
relation `R` whose calls are closed calls of the declaration at other names (`closed`): such a call
is a primitive call (`Source.closedCall_cases`), and at a name other than the declaration's the map
is `contractFunctionsTied` (`moduleFunctions_eq_none`). -/
theorem closedCallsRefineAt_contractModuleFunctions
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {links : List (Name × Clight.Function)} {selection : ContractSelection}
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (primitives :
      CallsRefineAt good input.program runtime projectionIds [input.declaration]
        (input.contractFunctionsTied links selection intSelected intIds) Source.Model.prims.call)
    (R : Source.CallRel
      (CertiLean.Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))))
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        name ≠ input.declaration.name ∧
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
            [input.declaration]
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) :
    CallsRefineAt good input.program runtime projectionIds [input.declaration]
      (input.contractModuleFunctions [input] links selection intSelected intIds) R := by
  intro name arguments state finalState result call function mapped
  obtain ⟨differs, closedCall⟩ := closed _ _ _ _ _ call.2
  rcases Source.closedCall_cases closedCall with primitive | ⟨d, member, named, -⟩
  · refine primitives name arguments state finalState result ⟨call.1, primitive⟩ function ?_
    unfold contractModuleFunctions at mapped
    rwa [moduleFunctions_eq_none fun member mem same =>
      differs (by rw [← same, List.mem_singleton.1 mem]), Option.none_or] at mapped
  · rw [List.mem_singleton] at member
    subst member
    exact absurd named.symm differs

/--
**The contract claim of a counted self tail recursive body with non-tail self calls, at the
inline-closure header, at a function map that takes the declaration's name to the input's
function (compiler IR → C refinement under the contract scope).**

For an input evaluated with the inline-closure header (`inline`) and a function map `functions`
that takes the declaration's name to `input.function` (`mapped`) and at whose other names the
closed calls of the declaration refine under the counts at headroom `0` and the tie of every entry
world and entry heap (`refined`), whose module passes `checkModule` at the shape signature
`signature` (`moduleChecked`) and claims no result shape for the modeled externs (`primResults`):
if for every entry world and entry heap the witness `witness` passes
`BodyModule.validateCountedShapedWith true` with the leaf check
`ContractLine.checkCounted excluded checked` for the profile `BodyProfile.headerContract`, the call
table `table` over `functions`, the object-tag layer `headerContractObjectTagLayer` and the
parameter shapes of the declaration under `signature`, at the generated callee of the declaration
over `headerContractRuntime` (`validated`), then the Clight function `input.function` refines the
body with the calls of the declaration closed under the contracts
(`HeaderContractShapedCallRefines`). The arms of the body may call the declaration outside a tail
position.

`SelfTailCallee.countedShapedCallRefinesAt_member` at the tie of the framed ghost
`MpzGhost.withWord entry entryHeap` (`MpzGhost.withWord_framed`).
-/
theorem CalleeEntryReady.headerContractShapedCallRefines_mapped (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (inline : input.inlineClosure = true)
    {functions : Name → Option Clight.Function}
    (refined : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
      (R : Source.CallRel
        (CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))),
      (∀ name arguments state finalState result, R name arguments state finalState result →
        name ≠ input.declaration.name ∧
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
            [input.declaration]
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        CallsRefineAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
          input.program (headerContractRuntime input.program entry entryHeap)
          Program.GeneratedMainInlineHeader.identifiers.projection [input.declaration] functions R)
    (mapped : functions input.declaration.name = some input.function)
    {signature : ShapeSignature}
    (moduleChecked : checkModule [input.declaration] signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    (table : BodyModule input.program functions)
    {excluded : List Name} {checked : List (Decl .impure)} {witness : ShapedWitness}
    (validated : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      BodyModule.validateCountedShapedWith true (ContractLine.checkCounted excluded checked)
          (BodyProfile.headerContract input inline (GlobalInfo.ofDecls [input.declaration]) entry
            entryHeap)
          table (some (input.headerContractObjectTagLayer inline entry entryHeap))
          (signature.locals input.declaration.name) [input.declaration]
          (ready.callee body input.program (headerContractRuntime input.program entry entryHeap))
          witness input.code = true) :
    HeaderContractShapedCallRefines input.program (signature.locals input.declaration.name)
      input.function input.declaration input.code := by
  intro entry entryHeap
  have framed := MpzGhost.withWord_framed entry entryHeap
  let f : SelfTailCallee input.program (headerContractRuntime input.program entry entryHeap) :=
    ⟨ready.callee body input.program (headerContractRuntime input.program entry entryHeap),
      ready.parametersNodup, ready.notExtern⟩
  exact f.countedShapedCallRefinesAt_member (certified := input.programCertificate)
    (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
    (primitives := Source.Model.prims) rfl rfl (signature := signature)
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
    (fun _ _ _ _ primitive => f.notPrimitive (Source.Model.Prim.mem_primNames primitive))
    (checkModule_sound moduleChecked) (framed.keeps _ entry) (framed.keepsIncrementZero entry)
    (framed.keepsReplaceStore entry) (framed.keepsPreserveTarget entry)
    (framed.keepsLetAssign entry) (framed.keepsJump entry) (fun _ _ _ _ tied => tied)
    (refined entry entryHeap) mapped
    (BodyModule.validateCountedShapedWith_sound (certified := input.programCertificate) witness
      input.code (validated entry entryHeap))

/--
**The contract claim of a counted self tail recursive body with non-tail self calls, at the
inline-closure header (compiler IR → C refinement under the contract scope).**

`CalleeEntryReady.headerContractShapedCallRefines_mapped` at the function map
`input.contractModuleFunctions [input] links selection false intIds` of the module of the one
member `input`: it takes the declaration's name to `input.function`
(`contractModuleFunctions_self`), and the closed calls at other names are primitive calls
(`closedCallsRefineAt_contractModuleFunctions`), which refine by
`CalleeEntryReady.countedPrimitivesRefineAt` at the `lean_is_scalar` layer of
`DataRuntimeIncludes.dataRuntime`, for links `links` of extern names with Clight functions
(`linked`) and the slices of the selected contracts (`sliced`).
-/
theorem CalleeEntryReady.headerContractShapedCallRefines_member (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {signature : ShapeSignature}
    (moduleChecked : checkModule [input.declaration] signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    (table :
      BodyModule input.program (input.contractModuleFunctions [input] links selection false intIds))
    {excluded : List Name} {checked : List (Decl .impure)} {witness : ShapedWitness}
    (validated : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      BodyModule.validateCountedShapedWith true (ContractLine.checkCounted excluded checked)
          (BodyProfile.headerContract input inline (GlobalInfo.ofDecls [input.declaration]) entry
            entryHeap)
          table (some (input.headerContractObjectTagLayer inline entry entryHeap))
          (signature.locals input.declaration.name) [input.declaration]
          (ready.callee body input.program (headerContractRuntime input.program entry entryHeap))
          witness input.code = true) :
    HeaderContractShapedCallRefines input.program (signature.locals input.declaration.name)
      input.function input.declaration input.code :=
  ready.headerContractShapedCallRefines_mapped body inline
    (fun entry entryHeap => closedCallsRefineAt_contractModuleFunctions
      (ready.countedPrimitivesRefineAt links linked
        (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
          Program.GeneratedMainInlineHeader.identifiers.projection).isScalar
        sliced (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
        (intIds := intIds) (entry := entry) (MpzGhost.withWord_framed entry entryHeap)))
    contractModuleFunctions_self moduleChecked primResults table validated

end Input

end Closing

end CertiLean.EndToEnd
