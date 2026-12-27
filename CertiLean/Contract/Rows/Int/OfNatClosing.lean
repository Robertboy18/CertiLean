/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.OfNatCounted

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The contract routes with count steps and `Int.ofNat`

* `Closing.Input.CalleeEntryReady.countedContractCallRefines_withInt`: a body with count steps
  certified over `input.contractFunctionsTied links selection intSelected intIds`, `Int.ofNat`
  selected or not, refines under the counts and the tie (`CountedContractCallRefines`), by
  `CalleeEntryReady.countedCallRunAt_withInt` without a further map;
  `Closing.Input.CalleeEntryReady.countedContractCallRefines_linked` is its instance at
  `intSelected = false`.
* `Closing.Input.CalleeEntryReady.countedNatArithCallRefines_withInt`: the same with the calls of
  the Nat arithmetic of `lean.h`, `Nat.mod` included (`CountedNatArithCallRefines`), the further
  map of `NatArithRun.callsRefineAt_selected_withCounts`;
  `Closing.Input.CalleeEntryReady.countedNatArithCallRefines_linked` is its instance at
  `intSelected = false`.

It holds for every program with the slice of `lean_nat_to_int` when `Int.ofNat` is selected,
every entry world and entry heap.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.Tactic.Header

namespace Closing.Input

variable {input : Input}

/--
**The body of a declaration with count steps, with or without calls of `Int.ofNat`, refines under
the counts and the tie (compiler IR → C refinement under the contract scope).**

For every selection `intSelected` of `Int.ofNat` whose slice is in `input.program` when selected
(`intSliced`): if for every entry world and entry heap the body `input.code` is certified at
`counted = true` over `contractRuntime` and the function map
`input.contractFunctionsTied links selection intSelected intIds` (`bodyReady`) and passes
`ContractLine.checkCounted`, the Clight function `input.function` refines the body
(`CountedContractCallRefines`), every fresh MPZ object of `Int.ofNat` with its count.
It is `CalleeEntryReady.countedCallRunAt_withInt` at the runtime `dispatcher input.program`
without a further map.
-/
theorem CalleeEntryReady.countedContractCallRefines_withInt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReadyAt input.programCertificate input.program
        (contractRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsTied links selection intSelected intIds)
        (ready.callee body input.program (contractRuntime input.program entry entryHeap)) true []
        input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    CountedContractCallRefines input.program input.function input.declaration input.code := by
  intro entry entryHeap
  exact ready.countedCallRunAt_withInt body links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced
    (extra := fun _ => none) (fun _ _ _ _ _ _ _ mapped => nomatch mapped)
    (by simp only [Option.or_none]; exact bodyReady entry entryHeap) line

/--
**The body of a declaration with count steps refines under its closed calls and the contracts at
the runtime of the closed theorems (compiler IR → C refinement under the contract scope).**

If for every entry world and entry heap the body `input.code` is certified at `counted = true`
over `contractRuntime` and the function map `input.contractFunctionsTied links selection false
intIds` (`bodyReady`) and passes `ContractLine.checkCounted`, the Clight function `input.function`
refines the body (`CountedContractCallRefines`):
`CalleeEntryReady.countedContractCallRefines_withInt` without `Int.ofNat`.
-/
theorem CalleeEntryReady.countedContractCallRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReadyAt input.programCertificate input.program
        (contractRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsTied links selection false intIds)
        (ready.callee body input.program (contractRuntime input.program entry entryHeap)) true []
        input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    CountedContractCallRefines input.program input.function input.declaration input.code :=
  ready.countedContractCallRefines_withInt body links linked sliced (intSelected := false)
    (fun unselected => nomatch unselected) bodyReady line

/--
**The body of a declaration with count steps, calls of the Nat arithmetic of `lean.h` and calls of
`Int.ofNat` or not refines under the counts and the tie (compiler IR → C refinement under the contract scope and
the contracts of `Contract.NatArith.family`).**

For every selection `intSelected` of `Int.ofNat` whose slice is in `input.program` when selected
(`intSliced`) and every list `natSelected` of kinds, `.mod` included, whose slices are in
`input.program` (`natSliced`): if for every entry world and entry heap the body `input.code` is
certified at `counted = true` over `natArithRuntime` and the function map
`input.contractFunctionsNat links selection intSelected intIds natSelected` (`bodyReady`) and
passes `ContractLine.checkCounted`, the Clight function `input.function` refines the body
(`CountedNatArithCallRefines`), every fresh MPZ object of `Int.ofNat` and of a large result with
its count. It is `CalleeEntryReady.countedCallRunAt_withInt` at the base runtime
`NatArithRun.extend (dispatcher input.program) ghost`, whose further calls are
`NatArithRun.callsRefineAt_selected_withCounts`.
-/
theorem CalleeEntryReady.countedNatArithCallRefines_withInt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReadyAt input.programCertificate input.program
        (natArithRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsNat links selection intSelected intIds natSelected)
        (ready.callee body input.program (natArithRuntime input.program entry entryHeap)) true []
        input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    CountedNatArithCallRefines input.program input.function input.declaration input.code := by
  intro entry entryHeap
  have lifted : IsScalarRuntimeLayer.Includes
      (NatArithRun.extend (dispatcher input.program) (MpzGhost.withWord entry entryHeap)) :=
    (dataRuntimeIncludes_dispatcher input.program).isScalar.lift _
  have contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries
      (natArithRuntime input.program entry entryHeap) (MpzGhost.withWord entry entryHeap) :=
    (ContractLayer.includesOf_union _ _ _).lift _
  exact ready.countedCallRunAt_withInt body links linked lifted sliced intSliced
    (NatArithRun.callsRefineAt_selected_withCounts (lifted.lift _)
      (ContractLayer.includes_extend _ _) contracts natSliced fun d member kind _ =>
        ready.canonical_ne (f := (NatArithRun.kindOp kind).source)
          (by cases kind <;> decide +kernel) d member)
    (bodyReady entry entryHeap) line

/--
**The body of a declaration with count steps and calls of the Nat arithmetic of `lean.h` refines
under the counts and the tie (compiler IR → C refinement under the contract scope and the contracts of
`Contract.NatArith.family`).**

For every list `natSelected` of kinds, `.mod` included, whose slices are in `input.program`
(`natSliced`): if for every entry world and entry heap the body `input.code` is certified at
`counted = true` over `natArithRuntime` and the function map
`input.contractFunctionsNat links selection false intIds natSelected` (`bodyReady`) and passes
`ContractLine.checkCounted`, the Clight function `input.function` refines the body
(`CountedNatArithCallRefines`). It is `countedNatArithCallRefines_withInt` without `Int.ofNat`.
-/
theorem CalleeEntryReady.countedNatArithCallRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReadyAt input.programCertificate input.program
        (natArithRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsNat links selection false intIds natSelected)
        (ready.callee body input.program (natArithRuntime input.program entry entryHeap)) true []
        input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    CountedNatArithCallRefines input.program input.function input.declaration input.code :=
  ready.countedNatArithCallRefines_withInt body links linked sliced (intSelected := false)
    (fun unselected => nomatch unselected) natSliced bodyReady line

end Closing.Input

end CertiLean.EndToEnd
