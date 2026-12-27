/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closing
public import CertiLean.EndToEnd.Closing.Shaped

/-!
# The contract route at the inline-closure header

The contract route of `Closing.Input.CalleeEntryReady.contractCallRefines_linked` runs at the
runtime of the closed theorems, whose profile `BodyProfile.contract` has no fact of the
generated-main projection helpers: a body that projects an object field (`proj[i]`) before it
calls a comparison of the contract registry, as `Rat.isInt`, `Std.HashMap.Raw.isEmpty` and the
`DecidableEq` instances of the structures of `Std.Time` do, is not certified there. For an input
evaluated with the inline-closure header (`input.inlineClosure = true`), whose program defines the
transparent helpers of the generated-main inline header, the route runs at the data runtime
layers over `EndToEnd.dispatcherBase` at the generated-main projection identifiers instead:

* `EndToEnd.headerContractRuntime`: those layers with the contracts of the slow paths at the
  ghost `MpzGhost.withWord` of the entry world and the entry heap;
* `BodyProfile.headerContractAt`: the profile at every program equal to the program of the
  header (`input.headerProgram inline`) and every runtime with the data layers, with the projection
  facts (`projectionHeader`, `emittedProgram`, `composites`) of `BodyProfile.header`;
  `BodyProfile.headerContractOver`, its instance at `input.program`, and
  `BodyProfile.headerContract`, its instance at that runtime;
* `EndToEnd.HeaderContractCallRefines`: `ContractCallRefinesTied` at those layers and identifiers;
* `Closing.Input.CalleeEntryReady.headerContractCallRefines_linked`: the claim, from
  `contractCallRefinesTied_linked` (compiler IR → C refinement under the contract scope);
* `EndToEnd.HeaderContractOnceCallRefines`: the same at a body that reads closed terms through
  their once cells, `ContractOnceCallRefinesOver` at those layers and identifiers, an instance of
  `Closing.Input.CalleeEntryReady.contractOnceCallRefinesOver_linked`.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The data runtime layers over `dispatcherBase` at the generated-main projection identifiers,
over `program`, with the contracts of the slow paths at the ghost `MpzGhost.withWord entry entryHeap`
of the entry world `entry` and the entry heap `entryHeap`. -/
noncomputable def headerContractRuntime (program : CheckedProgram) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Runtime.Interface :=
  ContractLayer.extend
    (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
    (MpzGhost.withWord entry entryHeap)

/-- `ContractCallRefinesTied` over the data runtime layers over `dispatcherBase` at the
generated-main projection identifiers: every terminating run of `code` is a
`ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of `function` in
`clightModel program (headerContractRuntime program entry entryHeap)`. -/
def HeaderContractCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractCallRefinesTied program
    (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
    Program.GeneratedMainInlineHeader.identifiers.projection function declaration code

/-- `ContractOnceCallRefinesOver` over the data runtime layers over `dispatcherBase` at the
generated-main projection identifiers: from the caller worlds whose once cells of `statics` are
warm, every terminating run of `code` with the cells read as their stored values is a
`ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of `function` in
`clightModel program (headerContractRuntime program entry entryHeap)`. -/
def HeaderContractOnceCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractOnceCallRefinesOver
    (fun _ => DataRuntime dispatcherBase program
      Program.GeneratedMainInlineHeader.identifiers.projection)
    program Program.GeneratedMainInlineHeader.identifiers.projection statics function declaration
    code

namespace Closing

namespace Input

variable {input : Input}

/--
**The body of a declaration refines under its closed calls and the contracts at the
generated-main projection identifiers (compiler IR → C refinement under the contract scope).**

`contractCallRefinesTied_linked` over the data runtime layers over `dispatcherBase` at the
generated-main projection identifiers, whose `lean_is_scalar` layer is
`DataRuntimeIncludes.dataRuntime`: if for every entry world and entry heap the body `input.code` is
certified over the generated callee of the declaration at `headerContractRuntime`
(`CalleeBodyReady`), and the body passes `ContractLine.check`, then the Clight function
`input.function` refines the body with the calls of the declaration closed under the contracts
(`HeaderContractCallRefines`).
-/
theorem CalleeEntryReady.headerContractCallRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReady input.programCertificate input.program
        (headerContractRuntime input.program entry entryHeap)
        Program.GeneratedMainInlineHeader.identifiers.projection [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsTied links selection intSelected intIds)
        (ready.callee body input.program (headerContractRuntime input.program entry entryHeap))
        input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    HeaderContractCallRefines input.program input.function input.declaration input.code :=
  ready.contractCallRefinesTied_linked body links linked
    (DataRuntimeIncludes.dataRuntime _ _ _).isScalar sliced intSliced bodyReady line

end Input

end Closing

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC

/--
The profile of the contract route at the inline-closure header, for an input evaluated with that
header (`inline`), at every program `program` equal to the program of the header
(`same : input.headerProgram inline = program`) and every runtime `runtime` that includes the
five data layers at the generated-main projection identifiers (`data`): the facts of
`BodyProfile.header` for the program of the input but the closure facts, with the
specialized-boxing, constructor, scalar-set and reference-count layers of `data`. The transparent
helpers of the header in the program (`EmittedProgram.Certificate.ofProgram`) and its composite
environment are those of `input.headerProgram inline`, moved to `program` by `same`.
-/
noncomputable def BodyProfile.headerContractAt (input : EndToEnd.Closing.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) {program : CheckedProgram}
    (same : input.headerProgram inline = program) {runtime : Runtime.Interface}
    (data : DataRuntimeIncludes runtime program
      Program.GeneratedMainInlineHeader.identifiers.projection) :
    BodyProfile program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      input.header (Source.Model.prims.withPartialApply globals) where
  literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
  boxing := some ⟨prims_withPartialApply_boxingRefinement globals⟩
  littleEndian := some ⟨rfl⟩
  boxHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
      (input.inlineHeader_build_eq inline)⟩
  literalHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _
      (input.inlineHeader_build_eq inline)⟩
  setterHeader :=
    some ⟨by
      obtain ⟨ids, initialization⟩ :=
        GeneratedMain.InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build _ _ _
          (input.inlineHeader_build_eq inline)
      exact ⟨{ ids, initialization }⟩⟩
  scalarBoxHeader :=
    some ⟨fun type =>
      GeneratedMain.InlineRuntimeHeaderClight.scalarBoxCertificate_of_build _ _ _ type
        (input.inlineHeader_build_eq inline)⟩
  unreachableHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (UnreachableHeaderClight.spec _)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
        (UnreachableHeaderClight.spec_mem_externalSpecs _) (by decide))
      (input.inlineHeader_build_eq inline)⟩
  scalarBoxingLayer := some ⟨data.scalarBoxing⟩
  constructorLayer := some ⟨data.constructor⟩
  setterLayer := some ⟨data.scalarSet⟩
  projectionHeader := some ⟨rfl⟩
  emittedProgram :=
    some ⟨same ▸
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram input.programCertificate
        [] (input.inlineHeader_build_eq inline)⟩
  composites := some ⟨same ▸ rfl⟩
  externCalls := some ⟨fun _ _ _ _ _ call => call⟩
  decrement := some ⟨prims_withPartialApply_decrementRefinement globals⟩
  counts :=
    some ⟨⟨data.refCount,
      EndToEnd.inlineOwnershipHeader (input.inlineHeader_build_eq inline)⟩⟩
  setters := some (ScalarSetters.ofInlineBuild (input.inlineHeader_build_eq inline))

/-- `BodyProfile.headerContractAt` at the program of the input, which is the program of the
header (`Closing.Input.program_eq_headerProgram`). -/
noncomputable def BodyProfile.headerContractOver (input : EndToEnd.Closing.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) {runtime : Runtime.Interface}
    (data : DataRuntimeIncludes runtime input.program
      Program.GeneratedMainInlineHeader.identifiers.projection) :
    BodyProfile input.program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      input.header (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.headerContractAt input inline globals (input.program_eq_headerProgram inline).symm
    data

/-- `BodyProfile.headerContractOver` at the runtime
`EndToEnd.headerContractRuntime input.program entry entryHeap`, the data runtime layers lifted to
the contract layer (`DataRuntimeIncludes.lift`): the profile of
`EndToEnd.HeaderContractCallRefines`. -/
noncomputable def BodyProfile.headerContract (input : EndToEnd.Closing.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    BodyProfile input.program (EndToEnd.headerContractRuntime input.program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.headerContractOver input inline globals
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _)

end CertiLean.CompCert.V318.Concrete.Runtime
