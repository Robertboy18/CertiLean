/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.FilteredInput
public import CertiLean.Contract.Header
public import CertiLean.Contract.Rows.Nat.ArithRoute

import all CertiLean.EndToEnd.Config
import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The contract route with the Nat arithmetic of `lean.h`

The contracts of the slow paths of the Nat arithmetic (`Contract.NatArith.family`:
`lean_nat_big_add`, `lean_nat_big_sub`, ... and `lean_big_usize_to_nat`) are not in the contract
layer (`ContractLayer.layerRegistry`). This module adds them to the claim of a declaration whose
body calls a kind of `NatArithClight.Kind`, and only to it; every other claim of the contract route
keeps its runtime `ContractLayer.extend runtime ghost`.

* `EndToEnd.natArithRuntime`: the runtime of the closed theorems `dispatcher program` with the
  contracts of `Contract.NatArith.family` (`NatArithRun.extend`) and then those of the layer
  (`ContractLayer.extend`), at the route ghost `MpzGhost.withWord entry entryHeap`.
* `EndToEnd.NatArithCallRefines`: `ContractCallRefinesOver` at that runtime and `dispatcherIds`:
  every terminating run of the body is a
  `ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of the function in
  `clightModel program (natArithRuntime program entry entryHeap)`, for every entry world and
  entry heap.
* `Closing.Input.contractFunctionsNat`: the function map of the contract route
  (`Closing.Input.contractFunctionsTied`) and at the other names the Clight1 bodies of the
  selected kinds at the LP64 identifiers (`NatArithRun.selectedFunctions`).
* `Closing.Input.CalleeEntryReady.natArithCallRefines_linked` (compiler IR → C refinement under the contract
  scope and the contracts of `Contract.NatArith.family`): for every list `natSelected` of kinds
  whose slices are in the program (`NatArithRun.Slice`), if the body is certified over the
  generated callee at `natArithRuntime` and the map `contractFunctionsNat` at every entry world and
  entry heap, and passes `ContractLine.check`, then `NatArithCallRefines` holds. It is
  `Closing.Input.CalleeEntryReady.contractCallRunAt_with` at the base runtime
  `NatArithRun.extend (dispatcher program) ghost`, with the calls of the selected kinds
  (`NatArithRun.callsRefineAt_selected`) as the further function map.

* `BodyProfile.natArithAt`: the body profile of the dispatcher at the Nat arithmetic runtime of a
  ghost; `BodyProfile.natArith` is it at `natArithRuntime`.
* `NatArithRun.Slice.ofInput`: the slice of a kind in the program of every input at the LP64
  header whose lowered unit defines the adapted `lean_is_scalar` and the external
  `lean_nat_big_<op>` of the kind, from the definitions of the header
  (`NatArithRun.lookup_sliceHeaderDefinitions`); certify proves the two lookups by `Eq.refl`.

The results hold for every declaration and every selection; the ghost's word reading is a
satisfiability model of the contracts, not the runtime MPZ layout (`MpzGhost.withWord`).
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

/-- The runtime of the closed theorems `dispatcher program` with the contracts of
`Contract.NatArith.family` (`NatArithRun.extend`) and of the contract layer
(`ContractLayer.extend`) at the route ghost `MpzGhost.withWord entry entryHeap`: the runtime of
`NatArithCallRefines`. -/
noncomputable def natArithRuntime (program : CheckedProgram) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Runtime.Interface :=
  ContractLayer.extend
    (NatArithRun.extend (dispatcher program) (MpzGhost.withWord entry entryHeap))
    (MpzGhost.withWord entry entryHeap)

/-- The claim of the contract route with the Nat arithmetic of `lean.h`: `ContractCallRefinesOver`
at the base runtime `NatArithRun.extend (dispatcher program)` and `dispatcherIds`. For every entry
world `entry` and entry heap `entryHeap`, every terminating run of `code` is a
`ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of `function` in
`clightModel program (natArithRuntime program entry entryHeap)`. -/
def NatArithCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractCallRefinesOver (NatArithRun.extend (dispatcher program)) program dispatcherIds function
    declaration code

/-- The runtime of `headerContractRuntime program entry entryHeap` with the contracts of
`Contract.NatArith.family` (`NatArithRun.extend`) below those of the contract layer: the data
runtime layers over `dispatcherBase` at the generated-main projection identifiers, the runtime of
`HeaderNatArithCallRefines`. -/
noncomputable def headerNatArithRuntime (program : CheckedProgram) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Runtime.Interface :=
  ContractLayer.extend
    (NatArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
      (MpzGhost.withWord entry entryHeap))
    (MpzGhost.withWord entry entryHeap)

/-- The claim of the contract route at the inline-closure header with the Nat arithmetic of
`lean.h`: `ContractCallRefinesOver` at the base runtime `NatArithRun.extend` of the data runtime
layers over `dispatcherBase` and at the generated-main projection identifiers. For every entry
world `entry` and entry heap `entryHeap`, every terminating run of `code` is a
`ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of `function` in
`clightModel program (headerNatArithRuntime program entry entryHeap)`. -/
def HeaderNatArithCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractCallRefinesOver
    (NatArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    program Program.GeneratedMainInlineHeader.identifiers.projection function declaration code

namespace Closing.Input

variable {input : Input}

variable (input) in
/-- `input.contractFunctionsTied links selection intSelected intIds` and, at the other names, the
Clight1 bodies of the kinds `natSelected` at the LP64 identifiers
(`NatArithRun.selectedFunctions`): the function map of `natArithCallRefines_linked`. -/
def contractFunctionsNat (links : List (Name × Clight.Function)) (selection : ContractSelection)
    (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (natSelected : List NatArithClight.Kind) : Name → Option Clight.Function :=
  fun name =>
    (input.contractFunctionsTied links selection intSelected intIds name).or
      (NatArithRun.selectedFunctions natSelected name)

/-- Close the selected Nat arithmetic functions under a single route ghost. Taking
`entry.digits.ghost` gives the headed digit-table model, including slow-path allocations. -/
theorem CalleeEntryReady.natArithCallAtRoute (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (noMod : NatArithClight.Kind.mod ∉ natSelected)
    (entry : BlockAllocation) (ghost : MpzGhost) [route : ghost.Route entry]
    (layer : ContractLayer.IncludesOf Contract.layerRegistry runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        runtime projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsNat links selection intSelected intIds natSelected)
        (ready.callee body input.program
          runtime)
        input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ContractCallRefinesAt entry ghost runtime input.program projectionIds input.function
      input.declaration input.code := by
  exact ready.contractCallAtRoute body links linked isScalar sliced intSliced
    route.framed (fun _ => route) layer
    (NatArithRun.selectedAtRoute isScalar
      (layer.mono Contract.mem_layerRegistry_of_mem_registry) contracts noMod natSliced fun d member kind _ =>
        ready.canonical_ne (f := (NatArithRun.kindOp kind).source)
          (by cases kind <;> decide +kernel) d member)
    bodyReady line

/--
**The body of a declaration refines under its closed calls and the contracts, the Nat arithmetic
of `lean.h` included (compiler IR → C refinement under the contract scope and the contracts of
`Contract.NatArith.family`), at every base runtime.**

The premises of `contractCallRefines_linked` at a base runtime `base` with the adapted
`lean_is_scalar` (`isScalar`) and the projection identifiers `projectionIds`, with a list
`natSelected` of kinds of `NatArithClight.Kind` without `.mod` (`noMod`) whose slices are in
`input.program` (`natSliced`, `NatArithRun.Slice`), and the body certified at
`ContractLayer.extend (NatArithRun.extend base ghost) ghost` over the function map
`input.contractFunctionsNat links selection intSelected intIds natSelected` at the ghost
`MpzGhost.withWord entry entryHeap` of every entry world and entry heap (`bodyReady`), give
`ContractCallRefinesOver (NatArithRun.extend base)`: the Clight function `input.function` refines
the body with the calls of the declaration closed, a call of an operation of a selected kind
(`Nat.add`, `Nat.sub`, `Nat.div`) running its Clight1 body, whose slow path calls the contract of its
`lean_nat_big_*` and may allocate an MPZ object. It is `contractCallRunAt_with` at the base runtime
`NatArithRun.extend base ghost`, whose further calls are `NatArithRun.callsRefineAt_selected` at
the contracts of the family lifted to the layer.
-/
theorem CalleeEntryReady.natArithCallRefinesOver_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (noMod : NatArithClight.Kind.mod ∉ natSelected)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReady input.programCertificate input.program
        (ContractLayer.extend (NatArithRun.extend base (MpzGhost.withWord entry entryHeap))
          (MpzGhost.withWord entry entryHeap)) projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsNat links selection intSelected intIds natSelected)
        (ready.callee body input.program
          (ContractLayer.extend (NatArithRun.extend base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap)))
        input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ContractCallRefinesOver (NatArithRun.extend base) input.program projectionIds input.function
      input.declaration input.code :=
  fun entry entryHeap => ready.natArithCallAtRoute body links linked
    ((isScalar.lift _).lift _) sliced intSliced
    natSliced noMod entry (MpzGhost.withWord entry entryHeap)
    (ContractLayer.includesOf_extend _ _) ((ContractLayer.includesOf_union _ _ _).lift _)
    (bodyReady entry entryHeap) line

/-- **`NatArithCallRefines` (compiler IR → C refinement under the contract scope and the contracts of
`Contract.NatArith.family`).** `natArithCallRefinesOver_linked` at the runtime of the closed
theorems `dispatcher input.program`, whose `lean_is_scalar` layer is
`dataRuntimeIncludes_dispatcher`, and `dispatcherIds`, with the body certified at
`natArithRuntime`. -/
theorem CalleeEntryReady.natArithCallRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (noMod : NatArithClight.Kind.mod ∉ natSelected)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReady input.programCertificate input.program
        (natArithRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsNat links selection intSelected intIds natSelected)
        (ready.callee body input.program (natArithRuntime input.program entry entryHeap))
        input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    NatArithCallRefines input.program input.function input.declaration input.code :=
  ready.natArithCallRefinesOver_linked body links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced natSliced noMod
    bodyReady line

end Closing.Input

/-- The `lean_is_scalar` layer of the data runtime layers over `dispatcherBase` at the
generated-main projection identifiers (`DataRuntimeIncludes.dataRuntime`), the base runtime of
`HeaderNatArithCallRefines`: `Closing.Input.CalleeEntryReady.natArithCallRefinesOver_linked` at
it, with the body certified at `headerNatArithRuntime`, states that claim. -/
theorem headerNatArith_isScalar (program : CheckedProgram) :
    IsScalarRuntimeLayer.Includes
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection) :=
  (DataRuntimeIncludes.dataRuntime _ _ _).isScalar

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC
open CertiLean.Tactic.Header

/-- The profile `BodyProfile.dispatcher program globals` at the runtime of the contracts of
`Contract.NatArith.family` and of the layer at the ghost `ghost` over `dispatcher program`:
`BodyProfile.contractOver` with the data layers of the dispatcher lifted to both. -/
noncomputable def BodyProfile.natArithAt (program : CheckedProgram) (globals : GlobalInfo)
    (ghost : MpzGhost) :
    BodyProfile program
      (ContractLayer.extend (NatArithRun.extend (EndToEnd.dispatcher program) ghost) ghost)
      EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.contractOver program globals
    (((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).lift _)

/-- The profile `BodyProfile.dispatcher program globals` at `EndToEnd.natArithRuntime program entry
entryHeap`, the runtime of `EndToEnd.NatArithCallRefines`: `BodyProfile.natArithAt` at the ghost
`MpzGhost.withWord entry entryHeap`. -/
noncomputable def BodyProfile.natArith (program : CheckedProgram) (globals : GlobalInfo)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    BodyProfile program (EndToEnd.natArithRuntime program entry entryHeap) EndToEnd.dispatcherIds
      EndToEnd.Config.lp64Facts.header (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.natArithAt program globals (MpzGhost.withWord entry entryHeap)

/-- The profile `BodyProfile.headerContractOver input inline globals` at
`EndToEnd.headerNatArithRuntime input.program entry entryHeap`, the runtime of
`EndToEnd.HeaderNatArithCallRefines`: the data runtime layers lifted to the contracts of
`Contract.NatArith.family` and of the layer. -/
noncomputable def BodyProfile.headerNatArith (input : EndToEnd.Closing.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    BodyProfile input.program (EndToEnd.headerNatArithRuntime input.program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.headerContractOver input inline globals
    (((DataRuntimeIncludes.dataRuntime _ _ _).lift _).lift _)

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Tactic.Header.NatArithRun

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- The definitions of the header that `Slice` takes, at the LP64 header (`inline = false`) or
the inline-closure header (`inline = true`): `lean_unbox` (`unboxDefinition inline`: the external
of `Contract.unboxEntry` or the Clight1 body of the inline header), `lean_usize_to_nat` and
`lean_box` (the Clight1 bodies over `lp64InitializationIds` and `lp64LiteralIds`) and the external
`lean_big_usize_to_nat` of the contract `Contract.NatArith.family.entry .usizeToNat`. -/
def sliceHeaderDefinitions (inline : Bool) : List (Clight.Ident × Clight.GlobDef) :=
  [(LP64ClightContext.sourceIdentifier NatCompareClight.unboxName, unboxDefinition inline),
    (lp64LiteralIds.usizeToNat, .function (.internal
      (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context lp64InitializationIds
        lp64LiteralIds))),
    (lp64InitializationIds.box, .function (.internal
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
        lp64InitializationIds))),
    (lp64LiteralIds.bigUSizeToNat, .function
      (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.NatArith.family.entry .usizeToNat).spec))]

/-- **Both headers define the header functions of `Slice`.** The header of
`Config.lp64WithFacts inline`, the header of every input with `inlineClosure = inline` that is not
filtered, defines each identifier of `sliceHeaderDefinitions inline` as its definition there. -/
theorem lookup_sliceHeaderDefinitions (inline : Bool) :
    ∀ definition ∈ sliceHeaderDefinitions inline,
      (Config.lp64WithFacts inline).header.definitions.lookup definition.1 =
        some definition.2 := by
  intro definition member
  simp only [sliceHeaderDefinitions, List.mem_cons, List.not_mem_nil, or_false] at member
  cases inline <;> rcases member with rfl | rfl | rfl | rfl <;> kernel_rfl

/-- Whether the lowered unit of `input` defines none of the declarations of
`sliceHeaderDefinitions input.inlineClosure` (`Program.definesDeclaration`), so that a filtered
input keeps them (`Closing.Input.header_mem_of_kept`). -/
def headerKept (input : Closing.Input) : Bool :=
  (sliceHeaderDefinitions input.inlineClosure).all fun definition =>
    !Program.definesDeclaration input.evaluation.lowered.definitions definition

/-- The definitions of `sliceHeaderDefinitions input.inlineClosure` are definitions of the program
of every input that is not filtered or whose lowered unit defines none of them (`headerKept`). A
filtered input is at the LP64 header (`Closing.Input.clight1`). -/
theorem mem_of_sliceHeaderDefinitions {input : Closing.Input}
    (kept : input.filtered = false ∨ headerKept input = true) :
    ∀ definition ∈ sliceHeaderDefinitions input.inlineClosure,
      definition ∈ input.program.input.definitions := by
  intro ⟨identifier, definition⟩ member
  have lookup := lookup_sliceHeaderDefinitions _ _ member
  cases filtered : input.filtered with
  | false =>
      have full := mem_of_lookup lookup
      rw [← input.header_of_unfiltered filtered] at full
      exact input.programCertificate.headerDefinition_mem full
  | true =>
      have lp64 := input.clight1 filtered
      have absent := List.all_eq_true.mp (kept.resolve_left (by simp [filtered])) _ member
      rw [lp64] at lookup
      exact input.header_mem_of_kept lp64 lookup (by simpa using absent)

/-- **The slice of a kind in the program of an input.** In the program of every input with
distinct definition names, whose lowered unit defines the adapted `lean_is_scalar` and the
external `lean_nat_big_<op>` of `kind` at their LP64 identifiers (`isScalarLookup`, `bigLookup`:
the lowered definitions of `lean_nat_add`, `lean_nat_sub`, `lean_nat_div` and `lean_nat_mod`,
`ToClight.natArithDefinitions` with `kindDefinitions_lp64`), for `.mul` also the external
`lean_nat_overflow_mul` (`overflowLookup`), and that is not filtered or keeps the
header definitions of the slice (`kept`), the slice of `kind` holds, at the LP64 header and at the inline-closure header: the
other memberships are those of `sliceHeaderDefinitions input.inlineClosure`. -/
theorem Slice.ofInput {input : Closing.Input} {kind : NatArithClight.Kind}
    (namesNodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (isScalarLookup : input.evaluation.lowered.definitions.lookup
        (LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName) =
      some (.function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)))
    (bigLookup : input.evaluation.lowered.definitions.lookup
        (LP64ClightContext.sourceIdentifier kind.bigName) =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.NatArith.family.entry (.big (kindOp kind))).spec)))
    (overflowLookup : kind ≠ .mul ∨
      input.evaluation.lowered.definitions.lookup overflowDefinition.1 =
        some overflowDefinition.2)
    (kept : input.filtered = false ∨ headerKept input = true) :
    Slice input.program kind :=
  have header := mem_of_sliceHeaderDefinitions kept
  { namesNodup
    isScalarMember := Closing.Input.lowered_mem isScalarLookup (.contract (by decide))
    unboxMember := ⟨_, header _ (.head _)⟩
    bigMember := Closing.Input.lowered_mem bigLookup (.named (by cases kind <;> decide))
    usizeToNatMember := header _ (.tail _ (.head _))
    boxMember := header _ (.tail _ (.tail _ (.head _)))
    bigUSizeToNatMember := header _ (.tail _ (.tail _ (.tail _ (.head _))))
    overflowMember := fun isMul =>
      Closing.Input.lowered_mem (overflowLookup.resolve_left (· isMul)) (.named (by decide)) }

end CertiLean.Tactic.Header.NatArithRun
