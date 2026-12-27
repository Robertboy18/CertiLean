/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.ArithClosing
public import CertiLean.Contract.Rows.Nat.ArithModule

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The contract module route with the `Int` arithmetic of `lean.h`

The contract module route (`CertiLean.Contract.Module`) closes the calls of a module of
several declarations at the contract layer; the contract route with the `Int` arithmetic
(`CertiLean.Contract.Rows.Int.ArithClosing`) adds the contracts of `Contract.IntArith.family` for
one declaration. This file joins them, for every module and every selection of kinds, as
`CertiLean.Contract.Rows.Nat.ArithModule` does for the Nat arithmetic:

* `EndToEnd.IntArithModuleCallRefines`: `ContractModuleCallRefinesOver` at the base runtime
  `IntArithRun.extend (dispatcher program)` and `dispatcherIds`, the claim of
  `IntArithCallRefines` with the calls of the module `P` closed;
* `Closing.Input.contractModuleFunctionsInt`: the function map of the contract module route
  (`Closing.Input.contractModuleFunctions`) and at the other names the Clight1 bodies of the
  selected kinds (`IntArithRun.selectedFunctions`);
* `Closing.Input.CalleeEntryReady.intArithModulePrimitivesRefineAt`: the typed primitive calls
  refine at that map under the tie of the ghost of every entry world and entry heap;
* `Closing.Input.CalleeEntryReady.intArithModuleCallRefinesOver_linked`: for every base runtime with
  the adapted `lean_is_scalar`, if every declaration of the module is a `ReadyCallee` at
  `ContractLayer.extend (IntArithRun.extend base ghost) ghost` over that map at the ghost
  `MpzGhost.withWord entry entryHeap` of every entry world and entry heap, and every body passes
  `ContractLine.check excluded []`, then every member refines under the closed calls of the module
  and the contracts, those of `Contract.IntArith.family` included
  (`ContractModuleCallRefinesOver (IntArithRun.extend base)`); `intArithModuleCallRefines_linked`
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

/-- The claim of the contract module route with the `Int` arithmetic of `lean.h`:
`ContractModuleCallRefinesOver` at the base runtime `IntArithRun.extend (dispatcher program)` and
`dispatcherIds`. For every entry world `entry` and entry heap `entryHeap`, every terminating run of
`code` in the model whose calls of a declaration of `P` run its body is a
`ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of `function` in
`clightModel program (intArithRuntime program entry entryHeap)`. -/
def IntArithModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractModuleCallRefinesOver (IntArithRun.extend (dispatcher program)) program dispatcherIds P
    function declaration code

namespace Closing.Input

variable {input : Input}

variable (input) in
/-- `input.contractModuleFunctions members links selection intSelected intIds` and, at the other
names, the Clight1 bodies of the kinds `arithSelected` at the LP64 identifiers
(`IntArithRun.selectedFunctions`): the function map of `intArithModuleCallRefinesOver_linked`. -/
def contractModuleFunctionsInt (members : List Input) (links : List (Name × Clight.Function))
    (selection : ContractSelection) (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (arithSelected : List IntArithClight.Kind) : Name → Option Clight.Function :=
  fun name =>
    (input.contractModuleFunctions members links selection intSelected intIds name).or
      (IntArithRun.selectedFunctions arithSelected name)

/--
**The primitive calls of the contract module route with the `Int` arithmetic of `lean.h` refine
under the tie of the ghost of every entry world and entry heap.**

At the ghost `MpzGhost.withWord entry entryHeap` and the runtime
`ContractLayer.extend (IntArithRun.extend base ghost) ghost` of every base runtime with the adapted
`lean_is_scalar`, the typed calls of the top-half primitives refine under
`MpzTied (MpzGhost.withWord entry entryHeap) entry` at the function map
`input.contractModuleFunctionsInt members links selection intSelected intIds arithSelected`: those
of the contract module route (`CalleeEntryReady.contractModulePrimitivesRefineAt`) joined with those
of the selected kinds (`IntArithRun.callsRefineAt_selected`, `CallsRefineAt.or`); no declaration of
the module is an operation of a kind (`canonical_ne_of_members`).
-/
theorem CalleeEntryReady.intArithModulePrimitivesRefineAt (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.Slice input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) input.program
      (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap))
      projectionIds (members.map Input.declaration)
      (input.contractModuleFunctionsInt members links selection intSelected intIds arithSelected)
      Source.Model.prims.call := by
  have lifted : IsScalarRuntimeLayer.Includes
      (IntArithRun.extend base (MpzGhost.withWord entry entryHeap)) :=
    isScalar.lift _
  have contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries
      (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) (MpzGhost.withWord entry entryHeap) :=
    (ContractLayer.includesOf_union _ _ _).lift _
  exact (ready.contractModulePrimitivesRefineAt notExtern links linked lifted sliced intSliced
      (MpzGhost.withWord_framed entry entryHeap) fun _ => ⟨entryHeap, rfl⟩).or
    (IntArithRun.callsRefineAt_selected (lifted.lift _) (ContractLayer.includes_extend _ _)
      contracts arithSliced fun d declarationMem kind _ =>
        canonical_ne_of_members notExtern (f := (IntArithRun.intOp kind).name)
          (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel)
          d declarationMem)

/--
**The members of a module refine under its closed calls and the contracts, the `Int` arithmetic of
`lean.h` included (compiler IR → C refinement under the contract scope and the contracts of
`Contract.IntArith.family`), at every base runtime.**

`ReadyCallee.closedCallRunAt_mpzTied` at the primitive calls of
`CalleeEntryReady.intArithModulePrimitivesRefineAt`.
-/
theorem CalleeEntryReady.intArithModuleCallRefinesOver_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.Slice input.program kind)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          Nonempty
            (ReadyCallee input.programCertificate input.program
              (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withWord entry entryHeap))
                (MpzGhost.withWord entry entryHeap)) projectionIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsInt members links selection intSelected intIds
                arithSelected) d))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.check excluded [] code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsInt members links selection intSelected intIds arithSelected
        declaration.name = some function) :
    ContractModuleCallRefinesOver (IntArithRun.extend base) input.program projectionIds
      (members.map Input.declaration) function declaration code := by
  intro entry entryHeap
  exact ReadyCallee.closedCallRunAt_mpzTied (checked := []) (excluded := excluded) rfl
    (callees entry entryHeap) lines (MpzGhost.withWord_framed entry entryHeap)
    (primsCall_outside fun _ declarationMem => by
      obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
      exact notExtern other otherMem)
    (ready.intArithModulePrimitivesRefineAt links linked isScalar sliced intSliced arithSliced
      notExtern entry entryHeap)
    member value mapped

/-- **`IntArithModuleCallRefines` (compiler IR → C refinement under the contract scope and the contracts of
`Contract.IntArith.family`).** `intArithModuleCallRefinesOver_linked` at the runtime of the closed
theorems `dispatcher input.program`, whose `lean_is_scalar` layer is
`dataRuntimeIncludes_dispatcher`, and `dispatcherIds`, with every declaration of the module
certified at `intArithRuntime`. -/
theorem CalleeEntryReady.intArithModuleCallRefines_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.Slice input.program kind)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          Nonempty
            (ReadyCallee input.programCertificate input.program
              (intArithRuntime input.program entry entryHeap) dispatcherIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsInt members links selection intSelected intIds
                arithSelected) d))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.check excluded [] code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsInt members links selection intSelected intIds arithSelected
        declaration.name = some function) :
    IntArithModuleCallRefines input.program (members.map Input.declaration) function declaration
      code :=
  ready.intArithModuleCallRefinesOver_linked links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced arithSliced callees
    notExtern lines member value mapped

end Closing.Input

end CertiLean.EndToEnd
