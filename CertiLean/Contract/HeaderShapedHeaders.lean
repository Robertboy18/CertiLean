/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.HeaderCountedShaped
public import CertiLean.Contract.ShapedHeaders

/-!
# The contract route of counted self tail bodies with object `cases` on every object shape, at the
inline-closure header

The claim of `Contract/HeaderCountedShaped.lean` at the validator that accepts an object
`cases` on a discriminant of every shape other than `live`
(`BodyModule.validateCountedShapedOnWith checkObjectCasesHeaders`), not only on the constructor
and tree shapes of `checkObjectCases`. The run of the `lean_obj_tag` callee on such a
discriminant needs the header tag of every heap object that is not a constructor
(`OtherHeaders`), so the claim holds under the counts, the tie and `OtherHeaders`:

* `EndToEnd.HeaderContractShapedHeadersCallRefines`: `ShapedCallRefinesAt` under the counts at
  headroom `0`, the tie `MpzTied (MpzGhost.withWord entry entryHeap) entry` and `OtherHeaders`,
  at every entry world and entry heap;
* `Closing.Input.CalleeEntryReady.headerContractShapedHeadersCallRefines_linked`: the claim (claim
  compiler IR → C refinement under the contract scope) of a self tail recursive body whose witness passes
  `BodyModule.validateCountedShapedOnWith checkObjectCasesHeaders true` with the leaf check
  `ContractLine.checkCounted`, at the profile, call table and object-tag layer of
  `CalleeEntryReady.headerContractShapedCallRefines_linked`.

`OtherHeaders` is assumed at the caller's memory, as a premise of the claim, and the call keeps it
to the return. It holds at the empty heap (`EmbeddedHeaderHeapRelation.empty`) and at every heap of
constructors, closures with a tag below 256 and big numbers tied by a headed ghost
(`EmbeddedHeaderHeapRelation.ofTies`), each by `EmbeddedHeaderHeapRelation.others`. The claim
holds for every program.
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
projection identifiers with the contracts of the slow paths, under the counts at headroom `0`, the
tie `MpzTied (MpzGhost.withWord entry entryHeap) entry` and the header tags of the heap objects
other than constructors (`OtherHeaders`), at every entry world `entry` and entry heap `entryHeap`:
every terminating run of `code` from typed arguments with the parameter shapes of `shapes`, in a
heap below its allocation frontier, in the model of the closed calls of `declaration`, is a
`ClightCallRunAt` of `function` in `clightModel program (headerContractRuntime program entry
entryHeap)` that keeps the three from the caller to the return. -/
def HeaderContractShapedHeadersCallRefines (program : CheckedProgram) (shapes : ShapeContext)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ShapedCallRefinesAt
      (WithCounts 0 fun allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
          OtherHeaders allocation.embedding state.heap memory)
      program (headerContractRuntime program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes function
      declaration code

namespace Closing

namespace Input

variable {input : Input}

/--
**The contract claim of a counted self tail recursive body with object `cases` on discriminants
of every shape other than `live`, at the inline-closure header (compiler IR → C refinement under the contract
scope).**

For an input evaluated with the inline-closure header (`inline`), whose module passes
`checkModule` at the shape signature `signature` (`moduleChecked`) and claims no result shape for
the modeled externs (`primResults`): if for every entry world and entry heap the witness `witness`
passes `BodyModule.validateCountedShapedOnWith checkObjectCasesHeaders true` with the leaf check
`ContractLine.checkCounted excluded checked` for the profile `BodyProfile.headerContract`, the
call table `table` over the function map
`input.contractCellFunctions links selection false intIds (fun _ => none) []`, the object-tag
layer `headerContractObjectTagLayer` and the parameter shapes of the declaration under
`signature`, at the generated callee of the declaration over `headerContractRuntime`
(`validated`), then the Clight function `input.function` refines the body with the calls of the
declaration closed under the contracts, the tie and `OtherHeaders`
(`HeaderContractShapedHeadersCallRefines`).

`SelfTailCallee.countedShapedCallRefinesAt_validateHeaders` at the tie of the framed ghost
`MpzGhost.withWord entry entryHeap` (`MpzGhost.withWord_framed`). The function map does not map
the declaration (`contractCellFunctions_declaration`) and its closed calls are primitive calls
(`closedCallsRefineAt_contractCellFunctions`), which refine under the tie and `OtherHeaders` by
`CalleeEntryReady.countedPrimitivesRefineAt_of`: each keeps every existing block at the same source
state, which keeps the tie (`MpzTied.of_preservesExistingBlocks`, `TieKeeps.preserve`) and
`OtherHeaders` (`OtherHeaders.keepsPreserveTarget`).
-/
theorem CalleeEntryReady.headerContractShapedHeadersCallRefines_linked
    (ready : input.CalleeEntryReady) (body : input.CalleeBody) (inline : input.inlineClosure = true)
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
      BodyModule.validateCountedShapedOnWith checkObjectCasesHeaders true
          (ContractLine.checkCounted excluded checked)
          (BodyProfile.headerContract input inline (GlobalInfo.ofDecls [input.declaration]) entry
            entryHeap)
          table (some (input.headerContractObjectTagLayer inline entry entryHeap))
          (signature.locals input.declaration.name) [input.declaration]
          (ready.callee body input.program (headerContractRuntime input.program entry entryHeap))
          witness input.code = true) :
    HeaderContractShapedHeadersCallRefines input.program (signature.locals input.declaration.name)
      input.function input.declaration input.code := by
  intro entry entryHeap
  have framed := MpzGhost.withWord_framed entry entryHeap
  let f : SelfTailCallee input.program (headerContractRuntime input.program entry entryHeap) :=
    ⟨ready.callee body input.program (headerContractRuntime input.program entry entryHeap),
      ready.parametersNodup, ready.notExtern⟩
  have primitives :=
    ready.countedPrimitivesRefineAt_of links linked
      (runtime := headerContractRuntime input.program entry entryHeap)
      ((DataRuntimeIncludes.dataRuntime dispatcherBase input.program
        Program.GeneratedMainInlineHeader.identifiers.projection).isScalar.lift _)
      (ContractLayer.includes_extend _ (MpzGhost.withWord entry entryHeap)) sliced
      (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
      (intIds := intIds) (headroom := 0)
      (good := fun allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
          OtherHeaders allocation.embedding state.heap memory)
      (fun _ _ _ _ _ relation both preserved =>
        (MpzTied.of_preservesExistingBlocks framed relation both.1
          (BlockAllocation.Extends.refl _) preserved).2)
      fun _ _ _ _ _ _ both relation extension preserved =>
        ⟨(framed.keeps _ entry).preserve both.1 relation extension preserved,
          OtherHeaders.keepsPreserveTarget relation extension preserved both.2⟩
  exact f.countedShapedCallRefinesAt_validateHeaders (certified := input.programCertificate)
    (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
    (primitives := Source.Model.prims)
    rfl rfl (signature := signature) (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
    (fun _ _ _ _ primitive => f.notPrimitive (Source.Model.Prim.mem_primNames primitive))
    (checkModule_sound moduleChecked) framed entry
    (closedCallsRefineAt_contractCellFunctions primitives) contractCellFunctions_declaration
    (validated entry entryHeap)

end Input

end Closing

end CertiLean.EndToEnd
