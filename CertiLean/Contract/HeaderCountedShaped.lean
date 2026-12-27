/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Shaped
public import CertiLean.Contract.Header

/-!
# The contract route of counted self tail bodies with object `cases`, at the inline-closure header

For an input evaluated with the inline-closure header (`input.inlineClosure = true`), the counted
self tail claim `SelfTailCallee.countedShapedCallRefinesAt` runs at the data runtime layers over
`EndToEnd.dispatcherBase` with the contracts of the slow paths (`EndToEnd.headerContractRuntime`),
at the tie `MpzTied` of the ghost `MpzGhost.withWord` of every entry world and entry heap:

* `Closing.Input.objectTagLayer`: the object-tag layer `ObjectTagLayer.header` at the program of the
  input, over every runtime with the adapted `lean_is_scalar`, and
  `Closing.Input.headerContractObjectTagLayer`, its case at that runtime;
* `EndToEnd.HeaderContractShapedCallRefines`: `ShapedCallRefinesAt` under the counts at headroom
  `0` and that tie, at every entry world and entry heap;
* `Closing.Input.contractCellFunctions_declaration`,
  `Closing.Input.closedCallsRefineAt_contractCellFunctions`: the function map
  `Closing.Input.contractCellFunctions` does not map the declaration, and at `intSelected = false`
  without further map and once cells its closed calls refine under every predicate under which
  the primitive calls of the contract route refine;
* `Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_linked`: the claim (claim level
  1 under the contract scope) of a self tail recursive body whose witness passes
  `BodyModule.validateCountedShapedWith true` with the leaf check `ContractLine.checkCounted` for
  the profile `BodyProfile.headerContract` and a call table over the function map
  `Closing.Input.contractCellFunctions` without once cells, whose primitive calls refine by
  `Closing.Input.CalleeEntryReady.countedPrimitivesRefineAt`.

The body arms of such a body may compare `Nat`s through the contracts of the registry, read object
fields and call the declaration itself in tail position. The claim holds for every program.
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

/-- `ShapedCallRefinesAt` over the data runtime layers over `dispatcherBase` at the generated-main
projection identifiers with the contracts of the slow paths, under the counts at headroom `0` and
the tie `MpzTied (MpzGhost.withWord entry entryHeap) entry`, at every entry world `entry` and entry
heap `entryHeap`: every terminating run of `code` from typed arguments with the parameter shapes
of `shapes`, in the model of the closed calls of `declaration`, is a `ClightCallRunAt` of `function` in
`clightModel program (headerContractRuntime program entry entryHeap)`. -/
def HeaderContractShapedCallRefines (program : CheckedProgram) (shapes : ShapeContext)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ShapedCallRefinesAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      (headerContractRuntime program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes function
      declaration code

namespace Closing

namespace Input

/-- The object-tag layer `ObjectTagLayer.header` at the program of an input evaluated with the
inline-closure header (`inline`), which is `input.headerProgram inline`
(`program_eq_headerProgram`), over every runtime with the adapted `lean_is_scalar` (`includes`). -/
def objectTagLayer (input : Input) (inline : input.inlineClosure = true)
    {runtime : Concrete.Runtime.Interface} (includes : IsScalarRuntimeLayer.Includes runtime) :
    ObjectTagLayer input.program runtime where
  includes := includes
  ids := Program.GeneratedMainInlineHeader.identifiers
  slice := input.program_eq_headerProgram inline ▸
    IsScalarRuntimeLayer.clight1ObjectTagSlice_of_certificate input.programCertificate []
      (input.inlineHeader_build_eq inline)
  identifier := IsScalarRuntimeLayer.objectTag_identifier
  leanObjectType := IsScalarRuntimeLayer.leanObjectType_eq_objectType

/-- `objectTagLayer` over the runtime `headerContractRuntime input.program entry entryHeap`, whose
`lean_is_scalar` layer is that of `DataRuntimeIncludes.dataRuntime`. -/
noncomputable def headerContractObjectTagLayer (input : Input) (inline : input.inlineClosure = true)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    ObjectTagLayer input.program (headerContractRuntime input.program entry entryHeap) :=
  input.objectTagLayer inline ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar

variable {input : Input}

/-- The function map `input.contractCellFunctions links selection intSelected intIds extra cells`
does not map the declaration of `input`. -/
theorem contractCellFunctions_declaration {links : List (Name × Clight.Function)}
    {selection : ContractSelection} {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    {extra : Name → Option Clight.Function}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} :
    input.contractCellFunctions links selection intSelected intIds extra cells
        input.declaration.name = none := by
  simp [contractCellFunctions]

/-- The closed calls of the declaration of `input` refine at the function map
`input.contractCellFunctions links selection false intIds extra []` under every predicate `good`
under which the primitive calls refine at the map that takes the function of
`input.contractFunctionsTied links selection false intIds` at every name it maps and the function
of `extra` at every other name (`primitives`), for every call relation `R` in the closed calls of
the declaration (`closed`) and every further map `extra`: the map does not map the declaration,
and at another name it is that map, so every call of `R` at a name that it maps is a primitive
call (`Source.closedCall_cases`). -/
theorem closedCallsRefineAt_contractCellFunctionsOr
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {links : List (Name × Clight.Function)} {selection : ContractSelection}
    {intIds : NatToIntClight.Identifiers} {extra : Name → Option Clight.Function}
    (primitives :
      CallsRefineAt good input.program runtime projectionIds [input.declaration]
        (fun name => (input.contractFunctionsTied links selection false intIds name).or
          (extra name))
        Source.Model.prims.call)
    (R : Source.CallRel
      (CertiLean.Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))))
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
          [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])).call
          Source.Model.enter Source.Model.leave name arguments state finalState result) :
    CallsRefineAt good input.program runtime projectionIds [input.declaration]
      (input.contractCellFunctions links selection false intIds extra []) R := by
  intro name arguments state finalState result call function mapped
  unfold contractCellFunctions at mapped
  split at mapped
  · cases mapped
  · rename_i fresh
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at fresh
    rcases Source.closedCall_cases (closed _ _ _ _ _ call.2) with
      primitive | ⟨d, member, named, -⟩
    · exact primitives name arguments state finalState result ⟨call.1, primitive⟩ function mapped
    · rw [List.mem_singleton] at member
      subst member
      exact absurd named.symm fresh.1

/-- The closed calls of the declaration of `input` refine at the function map
`input.contractCellFunctions links selection false intIds (fun _ => none) []` under every
predicate `good` under which the primitive calls of the contract route refine at
`input.contractFunctionsTied links selection false intIds` (`primitives`), for every call relation
`R` in the closed calls of the declaration (`closed`): `closedCallsRefineAt_contractCellFunctionsOr`
at the map that maps no name. -/
theorem closedCallsRefineAt_contractCellFunctions
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {links : List (Name × Clight.Function)} {selection : ContractSelection}
    {intIds : NatToIntClight.Identifiers}
    (primitives :
      CallsRefineAt good input.program runtime projectionIds [input.declaration]
        (input.contractFunctionsTied links selection false intIds) Source.Model.prims.call)
    (R : Source.CallRel
      (CertiLean.Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))))
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
          [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])).call
          Source.Model.enter Source.Model.leave name arguments state finalState result) :
    CallsRefineAt good input.program runtime projectionIds [input.declaration]
      (input.contractCellFunctions links selection false intIds (fun _ => none) []) R :=
  closedCallsRefineAt_contractCellFunctionsOr
    (fun name arguments state finalState result call function mapped =>
      primitives name arguments state finalState result call function
        (by simpa only [Option.or_none] using mapped))
    R closed

/--
**The contract claim of a counted self tail recursive body with object `cases`, at the
inline-closure header (compiler IR → C refinement under the contract scope).**

For an input evaluated with the inline-closure header (`inline`), whose module passes
`checkModule` at the shape signature `signature` (`moduleChecked`) and claims no result shape for the modeled externs (`primResults`): if for every entry world and
entry heap the witness `witness` passes `BodyModule.validateCountedShapedWith true` with the leaf
check `ContractLine.checkCounted excluded checked` for the profile `BodyProfile.headerContract`, the
call table `table` over the function map
`input.contractCellFunctions links selection false intIds (fun _ => none) []`, the object-tag
layer `headerContractObjectTagLayer` and the parameter shapes of the declaration under
`signature`, at the generated callee of the declaration over `headerContractRuntime`
(`validated`), then the Clight function `input.function` refines the body with the calls of the
declaration closed under the contracts (`HeaderContractShapedCallRefines`).

`SelfTailCallee.countedShapedCallRefinesAt` at the tie of the framed ghost
`MpzGhost.withWord entry entryHeap` (`MpzGhost.withWord_framed`): the function map does not map the
declaration (`contractCellFunctions_declaration`) and its closed calls are primitive calls
(`closedCallsRefineAt_contractCellFunctions`), which refine by
`CalleeEntryReady.countedPrimitivesRefineAt` at the `lean_is_scalar` layer of
`DataRuntimeIncludes.dataRuntime`.
-/
theorem CalleeEntryReady.headerContractShapedCallRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {signature : ShapeSignature}
    (moduleChecked : checkModule [input.declaration] signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    (table :
      BodyModule input.program
        (input.contractCellFunctions links selection false intIds (fun _ => none) []))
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
  have primitives :=
    ready.countedPrimitivesRefineAt links linked
      (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
        Program.GeneratedMainInlineHeader.identifiers.projection).isScalar
      sliced (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
      (intIds := intIds) (entry := entry) framed
  exact f.countedShapedCallRefinesAt (certified := input.programCertificate)
    (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
    (primitives := Source.Model.prims)
    (functions := input.contractCellFunctions links selection false intIds (fun _ => none) [])
    rfl rfl (signature := signature) (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
    (fun _ _ _ _ primitive => f.notPrimitive (Source.Model.Prim.mem_primNames primitive))
    (checkModule_sound moduleChecked) (framed.keeps _ entry) (framed.keepsIncrementZero entry)
    (framed.keepsReplaceStore entry) (framed.keepsPreserveTarget entry)
    (framed.keepsLetAssign entry) (framed.keepsJump entry) (fun _ _ _ _ tied => tied)
    (closedCallsRefineAt_contractCellFunctions primitives) contractCellFunctions_declaration
    (BodyModule.validateCountedShapedWith_sound (certified := input.programCertificate) witness
      input.code (validated entry entryHeap))

end Input

end Closing

end CertiLean.EndToEnd
