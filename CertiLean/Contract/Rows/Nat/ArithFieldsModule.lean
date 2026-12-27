/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.FieldsModule
public import CertiLean.Contract.Rows.Nat.ArithCountedModule

/-!
# The contract module route with projected parameter fields and the Nat arithmetic of `lean.h`

A module with checked drops whose bodies project fields of their parameters, at any depth, into
locals that they pass to calls of the module (`deepSetsModule` at lists `sets` of locals and
depths) refines from the calls of
`deepSetsArguments` at `sets` at every framed ghost whose primitive calls refine from them
(`Closing.Input.deepSetsModuleCallRefinesOver`). The headed ghost of `MpzGhost.withMalloc` is
a ghost of the route (`MpzGhost.mallocHeaded_route`), so the calls of the Nat arithmetic of
`lean.h` refine there (`Closing.Input.CalleeEntryReady.countedNatArithPrimitivesRefineAt`).

`Closing.Input.CalleeEntryReady.deepSetsNatArithModuleCallRefinesOver_linked` joins them, for
every module, every `sets` and every selection of kinds: for every base runtime with the adapted
`lean_is_scalar`, if every declaration of the module is certified at `counted = true` and `drops`
at the headed ghost of `MpzGhost.withMalloc entry entryHeap` of every entry world and entry heap
over `Closing.Input.contractModuleFunctionsNat`, every body passes `ContractLine.checkCountedWith
drops`, the bodies of the names `names` return big numbers (`bigResultBody`) and the module passes
`deepSetsModule` at `sets` and `names`, then every member refines from the calls of
`deepSetsArguments` at `sets` under the closed calls of the module, the counts and the
contracts, those of `Contract.NatArith.family` included.
`EndToEnd.DeepSetsNatArithModuleCallRefines` and
`EndToEnd.HeaderDeepSetsNatArithModuleCallRefines` are the claim at the base runtimes of
`EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines` and
`EndToEnd.HeaderCountedDropsNatArithModuleCallRefines`. It holds for every program.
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
open CertiLean.Tactic.Header

/-- `DeepSetsContractModuleCallRefinesOver` at the Nat arithmetic over the runtime of the closed
theorems `dispatcher program`, the identifiers `dispatcherIds` and the ghost `MpzGhost.withMalloc`:
the claim of a module with checked drops, projected parameter fields and the Nat arithmetic. -/
def DeepSetsNatArithModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (sets : DeepSets) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  DeepSetsContractModuleCallRefinesOver (NatArithRun.extend (dispatcher program))
    MpzGhost.withMalloc program dispatcherIds P sets function declaration code

/-- `DeepSetsContractModuleCallRefinesOver` at the Nat arithmetic over the data runtime layers
of `dispatcherBase` at the generated-main projection identifiers and the ghost
`MpzGhost.withMalloc`: the claim of a module with checked drops, projected parameter fields and
the Nat arithmetic at the inline-closure header. -/
def HeaderDeepSetsNatArithModuleCallRefines (program : CheckedProgram)
    (P : List (Decl .impure)) (sets : DeepSets) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  DeepSetsContractModuleCallRefinesOver
    (NatArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    MpzGhost.withMalloc program Program.GeneratedMainInlineHeader.identifiers.projection P sets
    function declaration code

namespace Closing.Input

variable {input : Input}

/-- The generated callees of the members `members` of a module at the headed ghost of every entry
world and entry heap (`MpzGhost.withMalloc`, `MpzGhost.headed`) over the Nat arithmetic of the
base runtime `base` (`NatArithRun.extend`): for every declaration of the module, a callee of the
program of the input with that declaration, the base context of the input, the function of
`contractModuleFunctionsNat` at its name and a body ready with the drops flag `drops`
(`CalleeBodyReadyWith`). It is the premise `callees` of
`CalleeEntryReady.deepSetsNatArithModuleCallRefinesOver_linked`. -/
def NatModuleCallees (input : Input) (members : List Input)
    (links : List (Name × Clight.Function)) (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (selection : ContractSelection)
    (intIds : NatToIntClight.Identifiers) (natSelected : List NatArithClight.Kind) (drops : Bool) :
    Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ∀ d ∈ members.map Input.declaration,
      ∃ callee : GeneratedCallee input.program
          (ContractLayer.extend
            (NatArithRun.extend base (MpzGhost.withMalloc entry entryHeap).headed)
            (MpzGhost.withMalloc entry entryHeap).headed),
        callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
        input.contractModuleFunctionsNat members links selection false intIds natSelected
            d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith input.programCertificate input.program
          (ContractLayer.extend
            (NatArithRun.extend base (MpzGhost.withMalloc entry entryHeap).headed)
            (MpzGhost.withMalloc entry entryHeap).headed) projectionIds
          (members.map Input.declaration)
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          (input.contractModuleFunctionsNat members links selection false intIds natSelected)
          callee true [] [] false drops callee.code

/--
**The members of a module with checked drops, projected parameter fields and the Nat arithmetic
refine from the calls of `deepSetsArguments`.** For every base runtime `base` with the adapted
`lean_is_scalar` (`isScalar`), every selection of contracts and list `natSelected` of kinds whose
slices are in `input.program` (`sliced`, `natSliced`) and every module `members` that declares no
modeled extern (`notExtern`): if at the headed ghost of `MpzGhost.withMalloc entry entryHeap` of
every entry world and entry heap every declaration of the module has a generated callee whose
body is certified at `counted = true` and `drops` over
`input.contractModuleFunctionsNat members links selection false intIds natSelected` (`callees`),
every body passes `ContractLine.checkCountedWith drops excluded checked` (`lines`), the bodies of
the names `names` pass `bigResultBody` (`bodies`) and the module passes `deepSetsModule` at
lists `sets` and `names` (`fields`, decided by the kernel), then the function that the map gives
the name of a declaration of the module refines its body from the calls of `deepSetsArguments`
at `sets` (`DeepSetsContractModuleCallRefinesOver`). It is `deepSetsModuleCallRefinesOver` at
the frame law `MpzGhost.withMalloc_framed`, whose primitive calls are
`CalleeEntryReady.countedNatArithPrimitivesRefineAt` at the headed ghost
(`MpzGhost.mallocHeaded_route`) on every precondition (`CallsRefineAt.on`). It holds for every
program and every `sets`.
-/
theorem CalleeEntryReady.deepSetsNatArithModuleCallRefinesOver_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind) {drops : Bool}
    (callees :
      input.NatModuleCallees members links base projectionIds selection intIds natSelected drops)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ members.map Input.declaration, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody (members.map Input.declaration) names code = true)
    {sets : DeepSets}
    (fields : deepSetsModule (members.map Input.declaration) sets names = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection false intIds natSelected
        declaration.name = some function) :
    DeepSetsContractModuleCallRefinesOver (NatArithRun.extend base) MpzGhost.withMalloc
      input.program projectionIds (members.map Input.declaration) sets function declaration code :=
  deepSetsModuleCallRefinesOver (base := NatArithRun.extend base) MpzGhost.withMalloc_framed
    (fun _ _ => (ready.countedNatArithPrimitivesRefineAt links linked isScalar sliced natSliced
      notExtern).on)
    callees lines bodies fields
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    member value mapped

end Closing.Input

end CertiLean.EndToEnd
