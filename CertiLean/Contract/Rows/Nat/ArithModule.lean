/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Callee.Table
public import CertiLean.Contract.Rows.Nat.ArithClosing

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The contract route for a module with members and the Nat arithmetic of `lean.h`

The contract module route (`CertiLean.Contract.Module`) closes the calls of a module of
several declarations at the contract layer; the contract route with the Nat arithmetic
(`CertiLean.Contract.Rows.Nat.ArithClosing`) adds the contracts of `Contract.NatArith.family` for
one declaration. This file joins them, for every module and every selection of kinds:

* `EndToEnd.NatArithModuleCallRefines`: `ContractModuleCallRefinesOver` at the base runtime
  `NatArithRun.extend (dispatcher program)` and `dispatcherIds`, the claim of
  `NatArithCallRefines` with the calls of the module `P` closed (at `P = [declaration]` it is
  `NatArithCallRefines` by definition); `EndToEnd.HeaderNatArithModuleCallRefines` the same at the
  base runtime of `HeaderNatArithCallRefines`;
* `Closing.Input.contractModuleFunctionsNat`: the function map of the contract module route
  (`Closing.Input.contractModuleFunctions`) and at the other names the Clight1 bodies of the
  selected kinds (`NatArithRun.selectedFunctions`);
* `Closing.Input.canonical_ne_of_members`: no declaration of a module whose members are no
  primitives has the canonical name of a modeled extern;
* `Closing.Input.CalleeEntryReady.natArithModulePrimitivesRefineAt`: the typed primitive calls
  refine at that map, those of the contract module route joined with the selected kinds;
* `Closing.Input.CalleeEntryReady.natArithModuleCallRefinesOver_linked`: for every base runtime with
  the adapted `lean_is_scalar`, if every declaration of the module is a `ReadyCallee` at
  `ContractLayer.extend (NatArithRun.extend base ghost) ghost` over that map at the ghost
  `MpzGhost.withWord entry entryHeap` of every entry world and entry heap, and every body passes
  `ContractLine.check excluded []`, then every member refines under the closed calls of the module
  and the contracts, those of `Contract.NatArith.family` included
  (`ContractModuleCallRefinesOver (NatArithRun.extend base)`); `natArithModuleCallRefines_linked`
  is it at `dispatcher`.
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

/-- The claim of the contract module route with the Nat arithmetic of `lean.h`:
`ContractModuleCallRefinesOver` at the base runtime `NatArithRun.extend (dispatcher program)` and
`dispatcherIds`. For every entry world `entry` and entry heap `entryHeap`, every terminating run of
`code` in the model whose calls of a declaration of `P` run its body is a
`ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of `function` in
`clightModel program (natArithRuntime program entry entryHeap)`. At `P = [declaration]` it is
`NatArithCallRefines program function declaration code` by definition. -/
def NatArithModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractModuleCallRefinesOver (NatArithRun.extend (dispatcher program)) program dispatcherIds P
    function declaration code

/-- `NatArithModuleCallRefines` at the inline-closure header: `ContractModuleCallRefinesOver` at
the base runtime of `HeaderNatArithCallRefines`, the data runtime layers over `dispatcherBase` at
the generated-main projection identifiers with the contracts of `Contract.NatArith.family`; at
`P = [declaration]` it is `HeaderNatArithCallRefines program function declaration code` by
definition. -/
def HeaderNatArithModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractModuleCallRefinesOver
    (NatArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    program Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code

namespace Closing.Input

variable {input : Input}

variable (input) in
/-- `input.contractModuleFunctions members links selection intSelected intIds` and, at the other
names, the Clight1 bodies of the kinds `natSelected` at the LP64 identifiers
(`NatArithRun.selectedFunctions`): the function map of `natArithModuleCallRefinesOver_linked`. -/
def contractModuleFunctionsNat (members : List Input) (links : List (Name × Clight.Function))
    (selection : ContractSelection) (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (natSelected : List NatArithClight.Kind) : Name → Option Clight.Function :=
  fun name =>
    (input.contractModuleFunctions members links selection intSelected intIds name).or
      (NatArithRun.selectedFunctions natSelected name)

/-- No declaration of the module of members `members`, none of whose names is a primitive
(`notExtern`), has the canonical name of a modeled extern (`Source.externNames`). -/
theorem canonical_ne_of_members {members : List Input}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames) {f : Name}
    (extern : f ∈ Source.externNames) :
    ∀ d ∈ members.map Input.declaration, Source.canonical d.name ≠ f := by
  intro d declarationMem named
  obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp declarationMem
  apply notExtern member memberMem
  rcases Source.eq_or_mem_of_canonical named with same | mem
  · rw [same]
    exact List.mem_append_left _ extern
  · exact List.mem_append_left _ mem

/--
**The primitive calls of the contract module route with the Nat arithmetic of `lean.h` refine
under the tie of the ghost of every entry world and entry heap.**

At the ghost `MpzGhost.withWord entry entryHeap` and the runtime
`ContractLayer.extend (NatArithRun.extend base ghost) ghost` of every base runtime with the adapted
`lean_is_scalar`, the typed calls of the top-half primitives refine under
`MpzTied (MpzGhost.withWord entry entryHeap) entry` at the function map
`input.contractModuleFunctionsNat members links selection intSelected intIds natSelected`: those
of the contract module route (`CalleeEntryReady.contractModulePrimitivesRefineAt`) joined with those
of the selected kinds without `Nat.mod` (`NatArithRun.callsRefineAt_selected`, `CallsRefineAt.or`);
no declaration of the module is an operation of a kind (`canonical_ne_of_members`).
-/
theorem CalleeEntryReady.natArithModulePrimitivesRefineAt (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (noMod : NatArithClight.Kind.mod ∉ natSelected)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) input.program
      (ContractLayer.extend (NatArithRun.extend base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap))
      projectionIds (members.map Input.declaration)
      (input.contractModuleFunctionsNat members links selection intSelected intIds natSelected)
      Source.Model.prims.call := by
  have lifted : IsScalarRuntimeLayer.Includes
      (NatArithRun.extend base (MpzGhost.withWord entry entryHeap)) :=
    isScalar.lift _
  have contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries
      (ContractLayer.extend (NatArithRun.extend base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) (MpzGhost.withWord entry entryHeap) :=
    (ContractLayer.includesOf_union _ _ _).lift _
  exact (ready.contractModulePrimitivesRefineAt notExtern links linked lifted sliced intSliced
      (MpzGhost.withWord_framed entry entryHeap) fun _ => ⟨entryHeap, rfl⟩).or
    (NatArithRun.callsRefineAt_selected (lifted.lift _) (ContractLayer.includes_extend _ _)
      contracts noMod natSliced fun d declarationMem kind _ =>
        canonical_ne_of_members notExtern (f := (NatArithRun.kindOp kind).source)
          (by cases kind <;> decide +kernel) d declarationMem)

/--
**The members of a module refine under the closed calls of the module and the contracts, the Nat
arithmetic of `lean.h` included (compiler IR → C refinement under the contract scope and the contracts of
`Contract.NatArith.family`), at every base runtime.**

The premises of `CalleeEntryReady.contractModuleCallRefinesTied_linked` at a base runtime `base`
with the adapted `lean_is_scalar` (`isScalar`), with a list `natSelected` of kinds whose slices are
in `input.program` (`natSliced`) and that has no `Nat.mod` (`noMod`), and every declaration of the
module certified at `ContractLayer.extend (NatArithRun.extend base ghost) ghost` over the function
map `input.contractModuleFunctionsNat members links selection intSelected intIds natSelected` at
the ghost `MpzGhost.withWord entry entryHeap` of every entry world and entry heap (`callees`), give
`ContractModuleCallRefinesOver (NatArithRun.extend base)` for every declaration of the module: a
call of a member runs its body, a call of an operation of a selected kind (`Nat.add`, `Nat.sub`)
its Clight1 body, whose slow path calls the contract of its `lean_nat_big_*`. It is
`ReadyCallee.closedCallRunAt_mpzTied` at the primitive calls of
`CalleeEntryReady.natArithModulePrimitivesRefineAt`.
-/
theorem CalleeEntryReady.natArithModuleCallRefinesOver_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (noMod : NatArithClight.Kind.mod ∉ natSelected)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          Nonempty
            (ReadyCallee input.programCertificate input.program
              (ContractLayer.extend (NatArithRun.extend base (MpzGhost.withWord entry entryHeap))
                (MpzGhost.withWord entry entryHeap)) projectionIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsNat members links selection intSelected intIds
                natSelected) d))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.check excluded [] code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
        declaration.name = some function) :
    ContractModuleCallRefinesOver (NatArithRun.extend base) input.program projectionIds
      (members.map Input.declaration) function declaration code := by
  intro entry entryHeap
  exact ReadyCallee.closedCallRunAt_mpzTied (checked := []) (excluded := excluded) rfl
    (callees entry entryHeap) lines (MpzGhost.withWord_framed entry entryHeap)
    (primsCall_outside fun _ declarationMem => by
      obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
      exact notExtern other otherMem)
    (ready.natArithModulePrimitivesRefineAt links linked isScalar sliced intSliced natSliced noMod
      notExtern entry entryHeap)
    member value mapped

/-- **`NatArithModuleCallRefines` (compiler IR → C refinement under the contract scope and the contracts of
`Contract.NatArith.family`).** `natArithModuleCallRefinesOver_linked` at the runtime of the closed
theorems `dispatcher input.program`, whose `lean_is_scalar` layer is
`dataRuntimeIncludes_dispatcher`, and `dispatcherIds`, with every declaration of the module
certified at `natArithRuntime`. -/
theorem CalleeEntryReady.natArithModuleCallRefines_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (noMod : NatArithClight.Kind.mod ∉ natSelected)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          Nonempty
            (ReadyCallee input.programCertificate input.program
              (natArithRuntime input.program entry entryHeap) dispatcherIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsNat members links selection intSelected intIds
                natSelected) d))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.check excluded [] code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
        declaration.name = some function) :
    NatArithModuleCallRefines input.program (members.map Input.declaration) function declaration
      code :=
  ready.natArithModuleCallRefinesOver_linked links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced natSliced noMod
    callees
    notExtern lines member value mapped

end Closing.Input

end CertiLean.EndToEnd
