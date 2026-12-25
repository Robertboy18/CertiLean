/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Counted.Module
import CertiLean.Contract.Rows.Nat.ArithCounted
import CertiLean.Contract.Rows.Nat.ArithModule

/-!
# The contract module route with count steps and the Nat arithmetic of `lean.h`

The contract module route with count steps (`CertiLean.Contract.Counted.Module`) closes
the calls of a module whose bodies increment the objects they return; the calls of the Nat
arithmetic of `lean.h` refine under the counts (`NatArithRun.callsRefineAt_selected_withCounts`).
This file joins them, for every module and every selection of kinds:

* `EndToEnd.CountedNatArithModuleCallRefines`: `CountedContractModuleCallRefinesOver` at the base
  runtime `NatArithRun.extend (dispatcher program)` and `dispatcherIds`;
  `EndToEnd.HeaderCountedNatArithModuleCallRefines` the same at the base runtime of
  `HeaderNatArithModuleCallRefines`;
* `Closing.Input.CalleeEntryReady.countedNatArithPrimitivesRefineAt`: the primitive calls of such
  a module, the Nat arithmetic included, refine under the counts and the tie at every ghost of the
  route (`MpzGhost.Route`);
* `Closing.Input.CalleeEntryReady.countedNatArithModuleCallRefinesOver_linked`: for every base
  runtime with the adapted `lean_is_scalar`, if every declaration of the module is certified at
  `counted = true` at `ContractLayer.extend (NatArithRun.extend base ghost) ghost` over
  `Closing.Input.contractModuleFunctionsNat` at the ghost `MpzGhost.withWord entry entryHeap` of
  every entry world and entry heap, and every body passes `ContractLine.checkCounted`, then every
  member refines under the closed calls of the module, the counts and the contracts, those of
  `Contract.NatArith.family` included.

It holds for every program.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- `NatArithModuleCallRefines` under the counts: `CountedContractModuleCallRefinesOver` at the
base runtime `NatArithRun.extend (dispatcher program)` and `dispatcherIds`, so its runs are at
`natArithRuntime program entry entryHeap`. -/
def CountedNatArithModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedContractModuleCallRefinesOver (NatArithRun.extend (dispatcher program)) program
    dispatcherIds P function declaration code

/-- `HeaderNatArithModuleCallRefines` under the counts: `CountedContractModuleCallRefinesOver` at
the base runtime of `HeaderNatArithModuleCallRefines`, so its runs are at
`headerNatArithRuntime program entry entryHeap`. -/
def HeaderCountedNatArithModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedContractModuleCallRefinesOver
    (NatArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    program Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code

namespace Closing.Input

variable {input : Input}

/--
**The primitive calls of a module with count steps refine at every ghost of the route beside
every tie with the laws of the Nat arithmetic.** For every runtime `runtime` with the adapted
`lean_is_scalar` (`isScalar`) that includes the contracts of the layer and of
`Contract.NatArith.family` at a ghost of the route `ghost` at the entry world `entry`
(`contracts`, `natContracts`; `MpzGhost.Route`), every selection of contracts and list
`natSelected` of kinds whose slices are in `input.program` (`sliced`, `natSliced`), every module
`members` that declares no modeled extern (`notExtern`) and every tie `tie` with the laws
`NatArithRun.NatArithKeepsNext`, the calls of the modeled externs refine over
`input.contractModuleFunctionsNat members links selection false intIds natSelected` under
`WithCounts 0 (MpzTied ghost entry ∧ tie)`: `CalleeEntryReady.countedModulePrimitivesRefineAt_of`
(the tie of the ghost by `MpzTied.of_preservesExistingBlocks`, its law by the frame law and the
law `NatArithKeeps.keeps` of `tie`; `ContractLayer.extend_eq_of_includes`) joined with
`NatArithRun.callsRefineAt_selected_withCountsAnd` (`CallsRefineAt.or`).
-/
theorem CalleeEntryReady.countedNatArithPrimitivesRefineAtAnd (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    (contracts : ContractLayer.IncludesOf Contract.layerRegistry runtime ghost)
    (natContracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    {tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : NatArithRun.NatArithKeepsNext tie) :
    CallsRefineAt (WithCounts 0 fun allocation state memory =>
        MpzTied ghost entry allocation state memory ∧ tie allocation state memory)
      input.program runtime projectionIds (members.map Input.declaration)
      (input.contractModuleFunctionsNat members links selection false intIds natSelected)
      Source.Model.prims.call := by
  have contractRuns := ready.countedModulePrimitivesRefineAt_of notExtern links linked isScalar
    sliced (intIds := intIds) (ghost := ghost) (headroom := 0)
    (good := fun allocation state memory =>
      MpzTied ghost entry allocation state memory ∧ tie allocation state memory)
    (fun _ _ _ _ _ relation tied preserved =>
      (MpzTied.of_preservesExistingBlocks route.framed relation tied.1
        (BlockAllocation.Extends.refl _) preserved).2)
    (fun _ _ _ _ _ _ tied relation extension preserved =>
      ⟨(route.framed.keeps projectionIds entry).preserve tied.1 relation extension preserved,
        laws.keeps relation extension preserved tied.2⟩)
  rw [ContractLayer.extend_eq_of_includes contracts] at contractRuns
  exact contractRuns.or
    (NatArithRun.callsRefineAt_selected_withCountsAnd isScalar
      (contracts.mono Contract.mem_layerRegistry_of_mem_registry) natContracts laws natSliced
      fun d declarationMem kind _ =>
        canonical_ne_of_members notExtern (f := (NatArithRun.kindOp kind).source)
          (by cases kind <;> decide +kernel) d declarationMem)

/--
**The primitive calls of a module with count steps refine at every ghost of the route.** For every
base runtime `base` with the adapted `lean_is_scalar` (`isScalar`), every selection of contracts
and list `natSelected` of kinds whose slices are in `input.program` (`sliced`, `natSliced`), every
module `members` that declares no modeled extern (`notExtern`) and every ghost of the route
`ghost` at the entry world `entry` (`MpzGhost.Route`), the calls of the modeled externs refine
over `input.contractModuleFunctionsNat members links selection false intIds natSelected` under
`WithCounts 0 (MpzTied ghost entry)` at `ContractLayer.extend (NatArithRun.extend base ghost)
ghost`: `CalleeEntryReady.countedNatArithPrimitivesRefineAtAnd` at the tie that always holds
(`NatArithRun.NatArithKeeps.trivial.next`).
-/
theorem CalleeEntryReady.countedNatArithPrimitivesRefineAt (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry] :
    CallsRefineAt (WithCounts 0 (MpzTied ghost entry)) input.program
      (ContractLayer.extend (NatArithRun.extend base ghost) ghost) projectionIds
      (members.map Input.declaration)
      (input.contractModuleFunctionsNat members links selection false intIds natSelected)
      Source.Model.prims.call := by
  have contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries
      (ContractLayer.extend (NatArithRun.extend base ghost) ghost) ghost :=
    ⟨fun call => by
      cases call with
      | entry member external_eq trace_eq rule =>
          exact Or.inl (Or.inr (.entry member external_eq trace_eq rule))⟩
  simpa only [and_true] using
    ready.countedNatArithPrimitivesRefineAtAnd links linked ((isScalar.lift _).lift _) sliced
      natSliced notExtern (intIds := intIds) (route := route)
      (runtime := ContractLayer.extend (NatArithRun.extend base ghost) ghost)
      (ContractLayer.includesOf_extend _ _) contracts NatArithRun.NatArithKeeps.trivial.next

/--
**The members of a module with count steps refine under the closed calls of the module, the
counts and the contracts, the Nat arithmetic of `lean.h` included (compiler IR → C refinement under the
contract scope and the contracts of `Contract.NatArith.family`), at every base runtime.**

The premises of `CalleeEntryReady.countedContractModuleCallRefinesTied_linked` at a base runtime
`base` with the adapted `lean_is_scalar` (`isScalar`), with a list `natSelected` of kinds whose
slices are in `input.program` (`natSliced`), and every declaration of the module certified at
`counted = true` at `ContractLayer.extend (NatArithRun.extend base ghost) ghost` over the function
map `input.contractModuleFunctionsNat members links selection false intIds natSelected` at the
ghost `MpzGhost.withWord entry entryHeap` of every entry world and entry heap (`callees`), give
`CountedContractModuleCallRefinesOver (NatArithRun.extend base)` for every declaration of the
module. It is `countedModuleCallRefinesOver`, whose primitive calls are
`CalleeEntryReady.countedNatArithPrimitivesRefineAt` at `MpzGhost.withWord entry entryHeap`.
-/
theorem CalleeEntryReady.countedNatArithModuleCallRefinesOver_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (NatArithRun.extend base (MpzGhost.withWord entry entryHeap))
                (MpzGhost.withWord entry entryHeap)),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctionsNat members links selection false intIds natSelected
                d.name = some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate input.program
              (ContractLayer.extend (NatArithRun.extend base (MpzGhost.withWord entry entryHeap))
                (MpzGhost.withWord entry entryHeap)) projectionIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsNat members links selection false intIds natSelected)
              callee true [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCounted excluded checked code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection false intIds natSelected
        declaration.name = some function) :
    CountedContractModuleCallRefinesOver (NatArithRun.extend base) input.program projectionIds
      (members.map Input.declaration) function declaration code :=
  countedModuleCallRefinesOver
    (fun _ _ => ready.countedNatArithPrimitivesRefineAt links linked isScalar sliced natSliced
      notExtern)
    callees (fun _ declarationMem => by
      obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
      exact notExtern other otherMem)
    lines member value mapped

end Closing.Input

end CertiLean.EndToEnd
