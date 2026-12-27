/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.DropsModule

/-!
# The contract route with count steps and drops

`EndToEnd.CountedDropsModuleCallRefines` is the claim
`EndToEnd.CountedDropsContractModuleCallRefinesOver` of a module whose bodies drop objects (the
nonpersistent decrements `dec x 1` of `ContractLine.checkCountedWith drops`) at the runtime of the
closed theorems `dispatcher program`, the projection identifiers `dispatcherIds` and the ghost
`MpzGhost.withWord entry entryHeap` of the entry. `EndToEnd.HeaderCountedDropsModuleCallRefines`
is the same claim at the inline-closure header: at the data runtime layers over `dispatcherBase`
at the generated-main projection identifiers. `Closing.Input.CalleeEntryReady.
countedDropsModuleCallRefinesOver_linked` proves the claim at every base runtime with the
`lean_is_scalar` layer and all projection identifiers, for every module whose `let`s pass
`countedBigLetsModule P names` at names whose bodies pass `bigResultBody P names` (certify takes
`names = bigResultNames P`, `bigResultNames_members`), from
`Closing.Input.countedDropsModuleCallRefinesOver` with the primitive calls
`Closing.Input.CalleeEntryReady.countedModulePrimitivesRefineAt` at the headed ghost
(`MpzGhost.Framed.headed`): `CountedDropsModuleCallRefines` at `dispatcher program` and
`dispatcherIds`, `HeaderCountedDropsModuleCallRefines` at the data runtime layers. It holds for
every program. `Closing.Input.CalleeEntryReady.countedDropsModuleCallRefinesOverWithBoxes_linked`
is the same claim for a module whose `let`s pass `countedBigLetsModuleWithBoxes`, from
`Closing.Input.countedDropsModuleCallRefinesOverWithBoxes`; the claim at `countedBigLetsModule` is
its instance.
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

/-- `CountedDropsContractModuleCallRefinesOver` at the runtime of the closed theorems
`dispatcher program`, the projection identifiers `dispatcherIds` and the ghost
`MpzGhost.withWord entry entryHeap` of the entry world and entry heap. -/
def CountedDropsModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedDropsContractModuleCallRefinesOver (fun _ => dispatcher program) MpzGhost.withWord
    program dispatcherIds P function declaration code

/-- `CountedDropsContractModuleCallRefinesOver` at the data runtime layers over `dispatcherBase` at
the generated-main projection identifiers and the ghost `MpzGhost.withWord entry entryHeap` of the
entry: the claim of a module with checked drops at the inline-closure header, whose runs are at
`ContractLayer.extend (DataRuntime dispatcherBase program ids) (MpzGhost.withWord entry
entryHeap).headed`. -/
def HeaderCountedDropsModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedDropsContractModuleCallRefinesOver
    (fun _ => DataRuntime dispatcherBase program
      Program.GeneratedMainInlineHeader.identifiers.projection)
    MpzGhost.withWord program Program.GeneratedMainInlineHeader.identifiers.projection P function
    declaration code

namespace Closing

namespace Input

variable {input : Input}

/-- The linked contract route retains its exact claim while admitting tagged boxed locals. -/
theorem CalleeEntryReady.countedDropsModuleCallRefinesOverWithBoxes_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctions members links selection false intIds d.name =
              some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctions members links selection false intIds) callee true []
              [] false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ members.map Input.declaration, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody (members.map Input.declaration) names code = true)
    (bigLets : countedBigLetsModuleWithBoxes (members.map Input.declaration) names = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctions members links selection false intIds declaration.name =
        some function) :
    CountedDropsContractModuleCallRefinesOver (fun _ => runtime) MpzGhost.withWord input.program
      projectionIds (members.map Input.declaration) function declaration code :=
  countedDropsModuleCallRefinesOverWithBoxes MpzGhost.withWord_framed
    (fun entry entryHeap => (ready.countedModulePrimitivesRefineAt notExtern links linked isScalar
      sliced (MpzGhost.withWord_framed entry entryHeap).headed).on)
    callees lines bodies bigLets member value mapped
    (notExtern := fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)

/-- **`CountedDropsModuleCallRefines` and `HeaderCountedDropsModuleCallRefines` (compiler IR → C refinement
under the contract scope): the members of a module with checked drops refine from big arguments at
every base runtime.** `countedDropsModuleCallRefinesOver` at the base runtime
`runtime`, whose `lean_is_scalar` layer is `isScalar`, the projection identifiers
`projectionIds` and the ghost `MpzGhost.withWord` (`MpzGhost.withWord_framed`), with the primitive
calls `CalleeEntryReady.countedModulePrimitivesRefineAt` at its headed ghost
(`MpzGhost.Framed.headed`), for an input whose `CalleeEntryReady` holds, the links and selection of
`CalleeEntryReady.countedContractModuleCallRefines_linked`, members none of whose declarations is
named by a modeled extern (`notExtern`), every declaration of the module certified at
`counted = true` and at `drops` at `ContractLayer.extend runtime ghost` for the headed ghost of
every entry world and entry heap (`callees`), every body passing
`ContractLine.checkCountedWith drops excluded checked` (`lines`), the bodies of the names `names`
passing `bigResultBody` (`bodies`; `bigResultMembers_sound (bigResultNames_members _)` at
`names = bigResultNames P`, for every module) and the `let`s passing `countedBigLetsModule` at
`names` (`bigLets`). It is `CalleeEntryReady.countedDropsModuleCallRefinesOverWithBoxes_linked`
(`countedBigLetsModuleWithBoxes_of_countedBigLetsModule`). -/
theorem CalleeEntryReady.countedDropsModuleCallRefinesOver_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctions members links selection false intIds d.name =
              some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctions members links selection false intIds) callee true []
              [] false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ members.map Input.declaration, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody (members.map Input.declaration) names code = true)
    (bigLets : countedBigLetsModule (members.map Input.declaration) names = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctions members links selection false intIds declaration.name =
        some function) :
    CountedDropsContractModuleCallRefinesOver (fun _ => runtime) MpzGhost.withWord input.program
      projectionIds (members.map Input.declaration) function declaration code :=
  ready.countedDropsModuleCallRefinesOverWithBoxes_linked links linked isScalar sliced callees
    notExtern lines bodies (countedBigLetsModuleWithBoxes_of_countedBigLetsModule bigLets) member
    value mapped

end Input

end Closing

end CertiLean.EndToEnd
