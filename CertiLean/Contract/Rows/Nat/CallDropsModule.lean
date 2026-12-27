/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.DropsModuleTails
public import CertiLean.Contract.Rows.Nat.ArithCounted
public import CertiLean.Contract.Rows.Nat.ArithDropsModule
public import CertiLean.Contract.Rows.Nat.Callees
public import CertiLean.Simulation.Concrete.Heap.Counted.ExternalUnion

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The contract module route with checked drops, the Nat arithmetic and the `Nat` table

A body of the contract module route with checked drops may mix the Nat arithmetic of `lean.h`
(`CertiLean.Contract.Rows.Nat.ArithDropsModule`) with calls of the table of the exported `Nat`
runtime functions (`Source.Model.NatCallOp`, the explicit trusted contracts
`Contract.NatCall.family` of docs/TRUST.md). This module joins the two:

* `NatExternal.CallInvariant.withCounts`: the counts beside the MPZ tie are an invariant of the
  calls of the table.
* `NatExternal.extend base ghost`: the runtime of the Nat arithmetic with the contracts of the table
  as external calls; `NatExternal.includesOf_extend` (its contract layer includes the table) and
  `NatExternal.callsRefineAt_extend` (calls that refine over the Nat arithmetic refine over it).
* `Closing.Input.CountedDropsNatCallModuleCallRefines` and
  `Closing.Input.CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked`: every member of a
  module whose callees are certified over `NatExternal.extend (dispatcher program)` refines its
  body over the closed calls of the module at the source primitives with the calls of the table
  (`CountedDropsModuleCallRefinesAtPrims Source.Model.prims.withNatCalls`), from
  `Closing.Input.countedDropsModuleCallRefinesOverNats`.
* `Closing.Input.CalleeEntryReady.countedDropsNatCallModuleTailsCallRefines_linked`: the same claim
  for a module whose bodies may make self tail calls (`Closing.Input.ContractModuleCalleesReady`
  at `tails = true`), with distinct declaration and parameter names, from
  `Closing.Input.countedDropsModuleTailsCallRefinesOverNats`.
* `Closing.Input.contractModuleFunctionsNat_eq_none`: the function map of the contract module
  route with the Nat arithmetic maps no name that no contract lookup finds, whose canonical name is
  not `Int.ofNat`, and that neither the declaration, nor a member, nor a link, nor a kind of the
  selection has.
* `Closing.Input.contractModuleFunctionsNat_natCallOp`: the premise `natFunctions` of that claim,
  for every function map of the contract module route with the Nat arithmetic whose declaration,
  members and links have no name of the table (`selectedFunctions_natCallOp`,
  `Closing.Input.contractSources_natCallOp`).
* `BodyProfile.natCallAt`: the body profile of the dispatcher at the runtime of that claim, with
  the calls of the table (`BodyProfile.natCalls`).

Every result holds for every program and every module.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The counts of the heap beside the MPZ tie (`WithCounts 0`) are an invariant of the calls of the
table of the exported `Nat` runtime functions, at every ghost of the route
(`NatArithRun.withCounts_keeps`, `NatArithRun.withCounts_growsObject`). -/
theorem CallInvariant.withCounts {projectionIds : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry] :
    CallInvariant projectionIds ghost entry (WithCounts 0 (MpzTied ghost entry)) where
  tie _ _ _ both := both.2
  keeps _ _ _ _ _ _ relation both extension preserved :=
    NatArithRun.withCounts_keeps relation both extension preserved
  grows i _ _ _ _ _ _ relation both extension laterNext preserved reading count writable :=
    NatArithRun.withCounts_growsObject (object := Source.Model.intObject i) (by decide) rfl rfl rfl
      relation both extension laterNext preserved reading count writable

/-- The runtime `NatArithRun.extend base ghost` with the contracts of `Contract.NatCall.family` at
`ghost` added as external calls (`ContractLayer.Call`). -/
def extend (base : Concrete.Runtime.Interface) (ghost : MpzGhost) : Concrete.Runtime.Interface :=
  externalUnion (NatArithRun.extend base ghost)
    (ContractLayer.Call Contract.NatCall.family.entries ghost (NatArithRun.extend base ghost))

/-- The contract layer over the extended runtime includes the contracts of
`Contract.NatCall.family` at the ghost. -/
theorem includesOf_extend (base : Concrete.Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf Contract.NatCall.family.entries
      (ContractLayer.extend (extend base ghost) ghost) ghost :=
  (ContractLayer.includesOf_union _ _ _).lift _

/-- The calls that refine over the contract layer of `NatArithRun.extend base ghost` refine over
that of `extend base ghost`, which has the same traces and more external calls
(`ClightCallRunBetween.withExternalCall`). -/
theorem callsRefineAt_extend
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface} {ghost : MpzGhost}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {functions : Lean.Name → Option Clight.Function}
    {calls :
      Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines :
      CallsRefineAt good program (ContractLayer.extend (NatArithRun.extend base ghost) ghost)
        projectionIds P functions calls) :
    CallsRefineAt good program (ContractLayer.extend (extend base ghost) ghost) projectionIds P
      functions calls := by
  intro name arguments state finalState result call function mapped
  obtain ⟨keeps, run⟩ := refines name arguments state finalState result call function mapped
  refine ⟨keeps, ClightCallRunBetween.withExternalCall
    (runtime := ContractLayer.extend (NatArithRun.extend base ghost) ghost) run
    (ContractLayer.extend (extend base ghost) ghost).externalCall
    fun {external arguments memory} {trace : (NatArithRun.extend base ghost).Trace}
      {result memory'} called => ?_⟩
  rcases called with inner | outer
  · exact Or.inl (Or.inl inner)
  · cases outer with
    | entry member external_eq trace_eq rule =>
        exact Or.inr (.entry member external_eq trace_eq rule)

end CertiLean.Tactic.Header.NatExternal

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- No operation of the table of the exported `Nat` runtime functions is mapped by the Clight1
bodies of a selection of kinds of the Nat arithmetic (`NatArithRun.selectedFunctions_eq_none`, by
kernel reduction over the operations and the kinds). -/
theorem selectedFunctions_natCallOp (selected : List NatArithClight.Kind)
    (op : Source.Model.NatCallOp) : NatArithRun.selectedFunctions selected op.name = none :=
  NatArithRun.selectedFunctions_eq_none (fun kind => by cases op <;> cases kind <;> decide +kernel)
    selected

namespace Closing.Input

variable {input : Input}

/-- No contract lookup of the contract route finds the name of an operation of the table of the
exported `Nat` runtime functions, and its canonical name is not `Int.ofNat` (kernel reduction over
the operations). -/
theorem contractSources_natCallOp (op : Source.Model.NatCallOp) :
    ((Contract.NatComparison.ofSource? op.name).isNone &&
      (Contract.OfNat.ofSource? op.name).isNone && (Contract.OfNat.intOfSource? op.name).isNone &&
      (Contract.OfNat.ofIntSource? op.name).isNone &&
      (Contract.OfBitVec.ofBitVecSource? op.name).isNone &&
      decide (Source.canonical op.name ≠ ``Int.ofNat)) = true := by
  cases op <;> decide +kernel

/-- **The function map of the contract module route with the Nat arithmetic at a name that nothing
has.** No contract lookup finds `name` and its canonical name is not `Int.ofNat` (`sources`, a
Boolean test), it is not the name of the declaration (`notOwn`) nor of a member (`notMember`), no
link has it (`unlinked`) and no kind of the selection `natSelected` maps it (`unselected`): the
function map maps it to nothing, for every selection and both values of `intSelected`. -/
theorem contractModuleFunctionsNat_eq_none {members : List Input}
    {links : List (Name × Clight.Function)} {selection : ContractSelection} {intSelected : Bool}
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind} {name : Name}
    (sources :
      ((Contract.NatComparison.ofSource? name).isNone &&
        (Contract.OfNat.ofSource? name).isNone && (Contract.OfNat.intOfSource? name).isNone &&
        (Contract.OfNat.ofIntSource? name).isNone &&
        (Contract.OfBitVec.ofBitVecSource? name).isNone &&
        decide (Source.canonical name ≠ ``Int.ofNat)) = true)
    (notOwn : name ≠ input.declaration.name)
    (notMember : ∀ member ∈ members, member.declaration.name ≠ name)
    (unlinked : links.lookup name = none)
    (unselected : NatArithRun.selectedFunctions natSelected name = none) :
    input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
      name = none := by
  obtain ⟨⟨⟨⟨⟨comparison, ofNat⟩, intOfNat⟩, ofInt⟩, ofBitVec⟩, notInt⟩ := by
    simpa only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] using sources
  have own : input.functions name = none := ite_eq_right fun same => notOwn same
  have member : moduleFunctions members name = none :=
    moduleFunctions_eq_none fun other otherMem same => notMember other otherMem same
  cases intSelected <;>
  simp only [contractModuleFunctionsNat, contractModuleFunctions, contractFunctionsTied,
    contractFunctions, Contract.NatComparison.functions, Contract.OfNat.functions,
    Contract.OfNat.ofIntFunctions, Contract.OfBitVec.ofBitVecFunctions,
    Contract.IntOfNat.functions, Bool.cond_true, Bool.cond_false, comparison, ofNat, intOfNat,
    ofInt, ofBitVec, notInt, Option.filter_none, Option.map_none, own, member, unlinked,
    unselected, Option.or_none, ↓reduceIte]

/-- The function map of the contract module route with the Nat arithmetic maps no operation of the
table of the exported `Nat` runtime functions when neither the declaration (`notOwn`), nor a member
(`notMember`), nor a link (`unlinked`, a Boolean test) has the name of one, for every selection and
both values of `intSelected` (`contractModuleFunctionsNat_eq_none`): the premise `natFunctions` of
`CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked`. -/
theorem contractModuleFunctionsNat_natCallOp {members : List Input}
    {links : List (Name × Clight.Function)} {selection : ContractSelection} {intSelected : Bool}
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    (notOwn : input.declaration.name ∉ Source.Model.NatCallOp.all.map Source.Model.NatCallOp.name)
    (notMember : ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.NatCallOp.all.map Source.Model.NatCallOp.name)
    (unlinked : (Source.Model.NatCallOp.all.all fun op => (links.lookup op.name).isNone) = true)
    (op : Source.Model.NatCallOp) :
    input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
      op.name = none :=
  have named : op.name ∈ Source.Model.NatCallOp.all.map Source.Model.NatCallOp.name :=
    List.mem_map.mpr ⟨op, Source.Model.NatCallOp.mem_all op, rfl⟩
  contractModuleFunctionsNat_eq_none (contractSources_natCallOp op)
    (fun same => notOwn (same ▸ named))
    (fun other otherMem same => notMember other otherMem (same ▸ named))
    (Option.isNone_iff_eq_none.mp
      (List.all_eq_true.mp unlinked op (Source.Model.NatCallOp.mem_all op)))
    (selectedFunctions_natCallOp natSelected op)

/-- `CountedDropsModuleCallRefinesAtPrims` at the source model with the calls of the table of the
exported `Nat` runtime functions over the runtime of the closed theorems `dispatcher program` with
the Nat arithmetic and the contracts of the table, the identifiers `dispatcherIds` and the ghost
`MpzGhost.withMalloc`: the claim of a module with checked drops and calls of the table. -/
def CountedDropsNatCallModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedDropsModuleCallRefinesAtPrims Source.Model.prims.withNatCalls
    (NatExternal.extend (dispatcher program)) MpzGhost.withMalloc program dispatcherIds P function
    declaration code

/--
**`CountedDropsNatCallModuleCallRefines` (compiler IR → C refinement under the contract scope): the members of a
module with checked drops, the Nat arithmetic and calls of the table of the exported `Nat` runtime
functions refine from big arguments.**

At the premises of `countedDropsNatArithModuleCallRefines_linked`, with the callees certified over
the runtime `NatExternal.extend (dispatcher input.program)` (the Nat arithmetic with the contracts
of `Contract.NatCall.family` as external calls), for a program whose definitions have distinct
names (`nodup`) and define the externals of the table (`externals`), and a function map that has
no name of the table (`natFunctions`): the function that the map gives the name of a declaration
of the module refines its body over the closed calls of the module at the source primitives with
the calls of the table. What is left are the certified callees (`callees`), the checked lines at
`drops = true` (`lines`), the Boolean test `countedBigLetsModule` of the `let`s at the names
`bigResultNames` of the module (`bigLets`; `bigResultMembers_sound`, `bigResultNames_members`),
the distinct names of the program, its externals of the table and the function map without names
of the table. It is `countedDropsModuleCallRefinesOverNats` at the frame law
`MpzGhost.withMalloc_framed`: the primitive calls are
`CalleeEntryReady.countedNatArithIntPrimitivesRefineAt` over the larger runtime
(`NatExternal.callsRefineAt_extend`, `dataRuntimeIncludes_dispatcher`), and the calls of the table
refine by `NatExternal.natCallsRefineAt` at the counts beside the tie
(`CallInvariant.withCounts`) and the contracts of the table (`NatExternal.includesOf_extend`). It
holds for every program and every module.
-/
theorem CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend
                (NatExternal.extend (dispatcher input.program)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
                d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend
                (NatExternal.extend (dispatcher input.program)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed) dispatcherIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsNat members links selection intSelected intIds
                natSelected)
              callee true [] [] false true callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith true excluded checked code = true)
    (bigLets :
      countedBigLetsModule (members.map Input.declaration)
        (bigResultNames (members.map Input.declaration)) = true)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : NatExternal.Externals input.program)
    (natFunctions :
      ∀ op : Source.Model.NatCallOp,
        input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
          op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
        declaration.name = some function) :
    CountedDropsNatCallModuleCallRefines input.program (members.map Input.declaration) function
      declaration code :=
  countedDropsModuleCallRefinesOverNats MpzGhost.withMalloc_framed
    (fun _ _ => (NatExternal.callsRefineAt_extend
      (ready.countedNatArithIntPrimitivesRefineAt links linked
        (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced natSliced
        notExtern)).on)
    callees lines (bigResultMembers_sound (bigResultNames_members _)) bigLets
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    natFunctions
    (fun _ _ _ closed _ _ =>
      NatExternal.natCallsRefineAt NatExternal.CallInvariant.withCounts
        (NatExternal.includesOf_extend _ _) (NatExternal.defines_of_externals nodup externals)
        closed)
    member value mapped

/-- The premise `callees` of the claims of the contract module route with checked drops over the
runtime `base` at the headed ghost of `MpzGhost.withMalloc`: at every entry world and entry heap,
every declaration of `members` has a generated callee at the base context of the input, whose
function the map `functions` gives its name and whose body is certified with the counts and checked
drops, with self tail calls if `tails` (`CalleeBodyReadyWith … true [] [] tails true`), over the
source primitives with the partial applications of the module. -/
def ContractModuleCalleesReady (input : Input) (members : List Input)
    (base : MpzGhost → Concrete.Runtime.Interface) (functions : Name → Option Clight.Function)
    (tails : Bool) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ∀ d ∈ members.map Input.declaration,
      ∃ callee : GeneratedCallee input.program
          (ContractLayer.extend (base (MpzGhost.withMalloc entry entryHeap).headed)
            (MpzGhost.withMalloc entry entryHeap).headed),
        callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith input.programCertificate input.program
          (ContractLayer.extend (base (MpzGhost.withMalloc entry entryHeap).headed)
            (MpzGhost.withMalloc entry entryHeap).headed) dispatcherIds
          (members.map Input.declaration)
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
          functions callee true [] [] tails true callee.code

/--
**`CountedDropsNatCallModuleCallRefines` of a module whose bodies may make self tail calls (claim
compiler IR → C refinement under the contract scope).** The premises of
`CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked`, with every body certified with
self tail calls (`ContractModuleCalleesReady` at `tails = true` in `callees`), distinct declaration
names (`namesNodup`) and distinct parameter names in every declaration (`parameterNamesNodup`):
the function that the map gives the name of a declaration of the module refines its body over the
closed calls of the module at the source primitives with the calls of the table of the exported
`Nat` runtime functions. A call of the body's own name in tail position restarts the body; any
other call of a member, its own name included, is a call of the member's function.

It is `countedDropsModuleTailsCallRefinesOverNats` at the frame law `MpzGhost.withMalloc_framed`,
with the primitive calls and the calls of the table of
`CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked`. It holds for every program and
every module.
-/
theorem CalleeEntryReady.countedDropsNatCallModuleTailsCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (callees :
      input.ContractModuleCalleesReady members (NatExternal.extend (dispatcher input.program))
        (input.contractModuleFunctionsNat members links selection intSelected intIds natSelected)
        true)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (namesNodup : (members.map fun member => member.declaration.name).Nodup)
    (parameterNamesNodup :
      ∀ member ∈ members,
        (member.declaration.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith true excluded checked code = true)
    (bigLets :
      countedBigLetsModule (members.map Input.declaration)
        (bigResultNames (members.map Input.declaration)) = true)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : NatExternal.Externals input.program)
    (natFunctions :
      ∀ op : Source.Model.NatCallOp,
        input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
          op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
        declaration.name = some function) :
    CountedDropsNatCallModuleCallRefines input.program (members.map Input.declaration) function
      declaration code :=
  have names : ((members.map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact namesNodup
  countedDropsModuleTailsCallRefinesOverNats MpzGhost.withMalloc_framed
    (fun _ found _ other named => Source.eq_of_mem_of_name_eq names found other named)
    (fun _ _ => (NatExternal.callsRefineAt_extend
      (ready.countedNatArithIntPrimitivesRefineAt links linked
        (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced natSliced
        notExtern)).on)
    callees
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact parameterNamesNodup entry entryMember)
    lines (bigResultMembers_sound (bigResultNames_members _)) bigLets
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    natFunctions
    (fun _ _ _ closed _ _ =>
      NatExternal.natCallsRefineAt NatExternal.CallInvariant.withCounts
        (NatExternal.includesOf_extend _ _) (NatExternal.defines_of_externals nodup externals)
        closed)
    member value mapped

end Closing.Input

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC
open CertiLean.Tactic.Header

/-- The profile `BodyProfile.dispatcher program globals` at the runtime of
`EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines` at the ghost `ghost` (the Nat
arithmetic and the contracts of the table of the exported `Nat` runtime functions over
`dispatcher program`, `NatExternal.extend`), with the calls of the table in the program with the
distinct definition names `definitionNamesNodup` (`BodyProfile.natCalls`), so that its `arrayCall`
node checks the calls of the table (`NatCallOp.checkCall`): `BodyProfile.contractOver` with the
data layers of the dispatcher lifted to the three layers. -/
noncomputable def BodyProfile.natCallAt (program : CheckedProgram) (globals : GlobalInfo)
    (ghost : MpzGhost) (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile program
      (ContractLayer.extend (NatExternal.extend (EndToEnd.dispatcher program) ghost) ghost)
      EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.contractOver program globals
      ((((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).lift _).lift _) with
    natCalls := some (.all definitionNamesNodup) }

end CertiLean.CompCert.V318.Concrete.Runtime
