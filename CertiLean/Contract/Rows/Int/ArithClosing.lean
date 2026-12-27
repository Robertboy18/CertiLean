/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.ArithRoute
public import CertiLean.Contract.Rows.Nat.ArithClosing

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The contract route with the `Int` arithmetic of `lean.h`

The contracts of the slow paths of the `Int` arithmetic (`Contract.IntArith.family`:
`lean_int_big_add`, `lean_int_big_sub`, `lean_int_big_mul`, ..., `lean_big_int64_to_int` and
`lean_int_big_neg`) are not in the contract layer (`ContractLayer.layerRegistry`). This module
adds them to the claim of a declaration whose body calls `Int.neg`, `Int.add`, `Int.sub`,
`Int.mul`, `Int.tdiv` or `Int.ediv`, and only to it; every other claim of the contract route
keeps its runtime.

* `EndToEnd.intArithRuntime`: the runtime of the closed theorems `dispatcher program` with the
  contracts of `Contract.IntArith.family` (`IntArithRun.extend`) and then those of the layer
  (`ContractLayer.extend`), at the route ghost `MpzGhost.withWord entry entryHeap`.
* `EndToEnd.IntArithCallRefines`: `ContractCallRefinesOver` at the base runtime
  `IntArithRun.extend (dispatcher program)` and `dispatcherIds`; `EndToEnd.headerIntArithRuntime`
  and `EndToEnd.HeaderIntArithCallRefines` are the same at the inline-closure header.
* `EndToEnd.IntArithOnceCallRefines` and `EndToEnd.HeaderIntArithOnceCallRefines`:
  `ContractOnceCallRefinesOver` at the same base runtimes and projection identifiers, at a body
  that reads closed terms through their once cells.
* `Closing.Input.contractFunctionsInt`: the function map of the contract route
  (`Closing.Input.contractFunctionsTied`) and at the other names the Clight1 bodies of the
  selected kinds at the LP64 identifiers (`IntArithRun.selectedFunctions`).
* `Closing.Input.CalleeEntryReady.intArithCallRefinesOver_linked` (compiler IR → C refinement under the
  contract scope and the contracts of `Contract.IntArith.family`): for every list `arithSelected`
  of kinds whose slices are in the program (`IntArithRun.Slice`), if the body is certified
  over the generated callee at the extended runtime and the map `contractFunctionsInt` at every
  entry world and entry heap, and passes `ContractLine.check`, then
  `ContractCallRefinesOver (IntArithRun.extend base)` holds. It is
  `Closing.Input.CalleeEntryReady.contractCallRunAt_with` at the base runtime
  `IntArithRun.extend base ghost`, with the calls of the selected kinds
  (`IntArithRun.callsRefineAt_selected`) as the further function map.
  `Closing.Input.CalleeEntryReady.intArithCallRefines_linked` is its instance at
  `dispatcher program`, `IntArithCallRefines`.
* `Closing.Input.CalleeEntryReady.intArithOnceCallRefinesOver_linked` (the same at once reads):
  for every base runtime with the adapted `lean_is_scalar` and every table of once cells, the body
  certified with the once reads of the table over `Closing.Input.contractCellFunctions` gives
  `ContractOnceCallRefinesOver (IntArithRun.extend base)`, under the premise that the cells are
  warm; at `dispatcher program` and `dispatcherIds` it states `IntArithOnceCallRefines`, and at the
  data runtime layers of the inline-closure header `HeaderIntArithOnceCallRefines`.
* `BodyProfile.intArith` and `BodyProfile.headerIntArith`: the body profiles at the two runtimes;
  `BodyProfile.intArithAt`: the profile at every ghost over `dispatcher program`.
* `IntArithRun.SliceCore.ofInput` and `IntArithRun.Slice.ofInput`: the program facts of every
  kind, the remainders included, and the slice of a kind whose calls build their results, in the
  program of every input whose lowered unit defines the adapted `lean_is_scalar`,
  `lean_scalar_to_int64`, `lean_int64_to_int`, the external `lean_big_int64_to_int`, the
  external slow path of the kind and, for a division function, `lean_scalar_to_int`, with the
  header's `lean_unbox` and `lean_box` (`NatArithRun.sliceHeaderDefinitions`); certify proves the
  lookups by `Eq.refl`.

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
`Contract.IntArith.family` (`IntArithRun.extend`) and of the contract layer
(`ContractLayer.extend`) at the route ghost `MpzGhost.withWord entry entryHeap`: the runtime of
`IntArithCallRefines`. -/
noncomputable def intArithRuntime (program : CheckedProgram) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Runtime.Interface :=
  ContractLayer.extend
    (IntArithRun.extend (dispatcher program) (MpzGhost.withWord entry entryHeap))
    (MpzGhost.withWord entry entryHeap)

/-- The claim of the contract route with the `Int` arithmetic of `lean.h`:
`ContractCallRefinesOver` at the base runtime `IntArithRun.extend (dispatcher program)` and
`dispatcherIds`. For every entry world `entry` and entry heap `entryHeap`, every terminating run of
`code` is a `ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of `function`
in `clightModel program (intArithRuntime program entry entryHeap)`. -/
def IntArithCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractCallRefinesOver (IntArithRun.extend (dispatcher program)) program dispatcherIds function
    declaration code

/-- The claim of the contract route at a body that reads closed terms through their once cells,
with the `Int` arithmetic of `lean.h`: `ContractOnceCallRefinesOver` at the base runtime
`IntArithRun.extend (dispatcher program)` and `dispatcherIds`, whose runs are in
`clightModel program (intArithRuntime program entry entryHeap)`. -/
def IntArithOnceCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractOnceCallRefinesOver (IntArithRun.extend (dispatcher program)) program dispatcherIds
    statics function declaration code

/-- The runtime of `headerContractRuntime program entry entryHeap` with the contracts of
`Contract.IntArith.family` (`IntArithRun.extend`) below those of the contract layer: the data
runtime layers over `dispatcherBase` at the generated-main projection identifiers, the runtime of
`HeaderIntArithCallRefines`. -/
noncomputable def headerIntArithRuntime (program : CheckedProgram) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Runtime.Interface :=
  ContractLayer.extend
    (IntArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
      (MpzGhost.withWord entry entryHeap))
    (MpzGhost.withWord entry entryHeap)

/-- The claim of the contract route at the inline-closure header with the `Int` arithmetic of
`lean.h`: `ContractCallRefinesOver` at the base runtime `IntArithRun.extend` of the data runtime
layers over `dispatcherBase` and at the generated-main projection identifiers. For every entry
world `entry` and entry heap `entryHeap`, every terminating run of `code` is a
`ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of `function` in
`clightModel program (headerIntArithRuntime program entry entryHeap)`. -/
def HeaderIntArithCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractCallRefinesOver
    (IntArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    program Program.GeneratedMainInlineHeader.identifiers.projection function declaration code

/-- The claim of the contract route at the inline-closure header at a body that reads closed terms
through their once cells, with the `Int` arithmetic of `lean.h`: `ContractOnceCallRefinesOver` at
the base runtime of `HeaderIntArithCallRefines` and the generated-main projection identifiers,
whose runs are in `clightModel program (headerIntArithRuntime program entry entryHeap)`. -/
def HeaderIntArithOnceCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractOnceCallRefinesOver
    (IntArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    program Program.GeneratedMainInlineHeader.identifiers.projection statics function declaration
    code

namespace Closing.Input

variable {input : Input}

variable (input) in
/-- `input.contractFunctionsTied links selection intSelected intIds` and, at the other names, the
Clight1 bodies of the kinds `arithSelected` at the LP64 identifiers
(`IntArithRun.selectedFunctions`): the function map of `intArithCallRefines_linked`. -/
def contractFunctionsInt (links : List (Name × Clight.Function)) (selection : ContractSelection)
    (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (arithSelected : List IntArithClight.Kind) : Name → Option Clight.Function :=
  fun name =>
    (input.contractFunctionsTied links selection intSelected intIds name).or
      (IntArithRun.selectedFunctions arithSelected name)

/-- The selected integer slices run at the same ghost as the rest of the declaration. -/
theorem CalleeEntryReady.intArithCallsAtRoute (ready : input.CalleeEntryReady)
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (entry : BlockAllocation) (ghost : MpzGhost) [ghost.Route entry]
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.IncludesOf Contract.layerRegistry runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.Slice input.program kind) :
    CallsRefineAt (MpzTied ghost entry) input.program
      runtime
      projectionIds [input.declaration] (IntArithRun.selectedFunctions arithSelected)
      Source.Model.prims.call := by
  exact IntArithRun.selectedAtRoute isScalar
    (layer.mono Contract.mem_layerRegistry_of_mem_registry) contracts arithSliced fun d member kind _ =>
      ready.canonical_ne (f := (IntArithRun.intOp kind).name)
        (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel) d member

/-- The typed calls of the kinds `arithSelected` of `IntArithClight.Kind`, whose slices are in
`input.program` (`arithSliced`), refine under `MpzTied (MpzGhost.withWord entry entryHeap) entry`
at `ContractLayer.extend (IntArithRun.extend base ghost) ghost` at that ghost over a base runtime
`base` with the adapted `lean_is_scalar` (`isScalar`) and the map
`IntArithRun.selectedFunctions arithSelected`: `IntArithRun.callsRefineAt_selected` at the
contracts of `Contract.IntArith.family` lifted to the layer, the declaration of the input being
none of the operations (`CalleeEntryReady.canonical_ne`).
-/
theorem CalleeEntryReady.intArithCallsRefineAt (ready : input.CalleeEntryReady)
    {base : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.Slice input.program kind) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) input.program
      (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap))
      projectionIds [input.declaration] (IntArithRun.selectedFunctions arithSelected)
      Source.Model.prims.call :=
  ready.intArithCallsAtRoute entry (MpzGhost.withWord entry entryHeap)
    ((isScalar.lift _).lift _) (ContractLayer.includesOf_extend _ _)
    ((ContractLayer.includesOf_union _ _ _).lift _) arithSliced

/-- Close the selected Int arithmetic functions under a single route ghost. Taking
`entry.digits.ghost` gives the headed digit-table model, including slow-path allocations. -/
theorem CalleeEntryReady.intArithCallAtRoute (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.Slice input.program kind)
    (entry : BlockAllocation) (ghost : MpzGhost) [route : ghost.Route entry]
    (layer : ContractLayer.IncludesOf Contract.layerRegistry runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        runtime projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsInt links selection intSelected intIds arithSelected)
        (ready.callee body input.program
          runtime)
        input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ContractCallRefinesAt entry ghost runtime input.program projectionIds input.function
      input.declaration input.code := by
  exact ready.contractCallAtRoute body links linked isScalar sliced intSliced
    route.framed (fun _ => route) layer
    (ready.intArithCallsAtRoute entry ghost isScalar layer contracts arithSliced)
    bodyReady line

/--
**The body of a declaration refines under its closed calls and the contracts, the `Int`
arithmetic of `lean.h` included (compiler IR → C refinement under the contract scope and the contracts of
`Contract.IntArith.family`), at every base runtime.**

The premises of `contractCallRefines_linked` at a base runtime `base` with the adapted
`lean_is_scalar` (`isScalar`) and the projection identifiers `projectionIds`, with a list
`arithSelected` of kinds of `IntArithClight.Kind` whose slices are in `input.program`
(`arithSliced`, `IntArithRun.Slice`), and the body certified at
`ContractLayer.extend (IntArithRun.extend base ghost) ghost` over the function map
`input.contractFunctionsInt links selection intSelected intIds arithSelected` at the ghost
`MpzGhost.withWord entry entryHeap` of every entry world and entry heap (`bodyReady`), give
`ContractCallRefinesOver (IntArithRun.extend base)`: the Clight function `input.function` refines
the body with the calls of the declaration closed, a call of a selected kind (`Int.neg`,
`Int.add`, `Int.sub`, `Int.mul`) running its Clight1 body, whose slow paths call the contracts of
`lean_int_big_*` and `lean_big_int64_to_int` and may allocate an MPZ object. It is
`contractCallRunAt_with` at the base runtime `IntArithRun.extend base ghost`, whose further calls
are `IntArithRun.callsRefineAt_selected` at the contracts of the family lifted to the layer.
-/
theorem CalleeEntryReady.intArithCallRefinesOver_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.Slice input.program kind)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReady input.programCertificate input.program
        (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withWord entry entryHeap))
          (MpzGhost.withWord entry entryHeap)) projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsInt links selection intSelected intIds arithSelected)
        (ready.callee body input.program
          (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap)))
        input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ContractCallRefinesOver (IntArithRun.extend base) input.program projectionIds input.function
      input.declaration input.code :=
  fun entry entryHeap => ready.intArithCallAtRoute body links linked
    ((isScalar.lift _).lift _) sliced intSliced
    arithSliced entry (MpzGhost.withWord entry entryHeap)
    (ContractLayer.includesOf_extend _ _) ((ContractLayer.includesOf_union _ _ _).lift _)
    (bodyReady entry entryHeap) line

/-- **`IntArithCallRefines` (compiler IR → C refinement under the contract scope and the contracts of
`Contract.IntArith.family`).** `intArithCallRefinesOver_linked` at the runtime of the closed
theorems `dispatcher input.program`, whose `lean_is_scalar` layer is
`dataRuntimeIncludes_dispatcher`, and `dispatcherIds`, with the body certified at
`intArithRuntime`. -/
theorem CalleeEntryReady.intArithCallRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.Slice input.program kind)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReady input.programCertificate input.program
        (intArithRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsInt links selection intSelected intIds arithSelected)
        (ready.callee body input.program (intArithRuntime input.program entry entryHeap))
        input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    IntArithCallRefines input.program input.function input.declaration input.code :=
  ready.intArithCallRefinesOver_linked body links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced arithSliced bodyReady
    line

/--
**The `Int` arithmetic after once reads at every base runtime (compiler IR → C refinement under the contract
scope and the contracts of `Contract.IntArith.family`).**
`contractOnceCallRefinesOver_with` at the base runtime `IntArithRun.extend base` of a base runtime
`base` with the adapted `lean_is_scalar` (`isScalar`, lifted) and the projection identifiers
`projectionIds`, with the further function map `IntArithRun.selectedFunctions arithSelected` of
the kinds whose slices are in the program (`arithSliced`), whose calls refine by
`intArithCallsRefineAt`; the body is certified at `ContractLayer.extend (IntArithRun.extend base
ghost) ghost` over `input.contractCellFunctions links selection intSelected intIds
(IntArithRun.selectedFunctions arithSelected) cells`. It holds for every declaration, every base
runtime, every table of once cells and every selection; at `dispatcher input.program`
(`dataRuntimeIncludes_dispatcher`) and `dispatcherIds` it states `IntArithOnceCallRefines`, at the
data runtime layers of the inline-closure header (`headerNatArith_isScalar`)
`HeaderIntArithOnceCallRefines`.
-/
theorem CalleeEntryReady.intArithOnceCallRefinesOver_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.Slice input.program kind)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (notOwn : ∀ entry ∈ cells, entry.1 ≠ input.declaration.name)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReadyWith input.programCertificate input.program
        (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withWord entry entryHeap))
          (MpzGhost.withWord entry entryHeap)) projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractCellFunctions links selection intSelected intIds
          (IntArithRun.selectedFunctions arithSelected) cells)
        (ready.callee body input.program
          (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap)))
        false [] cells false false input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    ContractOnceCallRefinesOver (IntArithRun.extend base) input.program projectionIds
      ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩ input.function input.declaration
      input.code :=
  ready.contractOnceCallRefinesOver_with (base := IntArithRun.extend base)
    (projectionIds := projectionIds) (extra := IntArithRun.selectedFunctions arithSelected) body
    links linked (fun _ => isScalar.lift _) sliced intSliced
    (fun entry entryHeap => ready.intArithCallsRefineAt entry entryHeap isScalar arithSliced)
    notOwn externs bodyReady line value valueTyped

end Closing.Input

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC

/-- The profile `BodyProfile.dispatcher program globals` at the runtime of the contracts of
`Contract.IntArith.family` and of the layer at the ghost `ghost` over `dispatcher program`:
`BodyProfile.contractOver` with the data layers of the dispatcher lifted to both. -/
noncomputable def BodyProfile.intArithAt (program : CheckedProgram) (globals : GlobalInfo)
    (ghost : MpzGhost) :
    BodyProfile program
      (ContractLayer.extend
        (CertiLean.Tactic.Header.IntArithRun.extend (EndToEnd.dispatcher program) ghost) ghost)
      EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.contractOver program globals
    (((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).lift _)

/-- The profile `BodyProfile.dispatcher program globals` at `EndToEnd.intArithRuntime program entry
entryHeap`, the runtime of `EndToEnd.IntArithCallRefines`: `BodyProfile.intArithAt` at the ghost
`MpzGhost.withWord entry entryHeap`. -/
noncomputable def BodyProfile.intArith (program : CheckedProgram) (globals : GlobalInfo)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    BodyProfile program (EndToEnd.intArithRuntime program entry entryHeap) EndToEnd.dispatcherIds
      EndToEnd.Config.lp64Facts.header (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.intArithAt program globals (MpzGhost.withWord entry entryHeap)

/-- The profile `BodyProfile.headerContractOver input inline globals` at
`EndToEnd.headerIntArithRuntime input.program entry entryHeap`, the runtime of
`EndToEnd.HeaderIntArithCallRefines`: the data runtime layers lifted to the contracts of
`Contract.IntArith.family` and of the layer. -/
noncomputable def BodyProfile.headerIntArith (input : EndToEnd.Closing.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    BodyProfile input.program (EndToEnd.headerIntArithRuntime input.program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.headerContractOver input inline globals
    (((DataRuntimeIncludes.dataRuntime _ _ _).lift _).lift _)

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Tactic.Header.IntArithRun

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- The identifier of `lean_box` in the `Int` arithmetic at LP64 is that of the initialization
slice of the header. -/
theorem lp64Identifiers_box : lp64Identifiers.box = NatArithRun.lp64InitializationIds.box := by
  kernel_rfl

/-- **The program facts of a kind in the program of an input.** In the program of every input
with distinct definition names, whose lowered unit defines the adapted `lean_is_scalar`,
`lean_scalar_to_int64`, `lean_int64_to_int`, the external `lean_big_int64_to_int` and the
external slow path of `kind` at their LP64 identifiers (`isScalarLookup`,
`scalarToInt64Lookup`, `int64ToIntLookup`, `bigInt64ToIntLookup`, `bigLookup`: the lowered
definitions of `IntArithClight.definitionsIn` with `kindDefinitions_lp64` and
`scalarToInt64Definitions_lp64`), that is not filtered or keeps the header definitions
(`kept`, `NatArithRun.headerKept`), and whose lowered unit defines `lean_scalar_to_int` when the
function of `kind` calls it (`scalarToIntLookup`), the program facts of `kind` (`SliceCore`)
hold, for every kind, the remainders included, at the LP64 header and at the inline-closure
header: `lean_unbox` and `lean_box` are those of
`NatArithRun.sliceHeaderDefinitions input.inlineClosure`. -/
theorem SliceCore.ofInput {input : Closing.Input} {kind : IntArithClight.Kind}
    (namesNodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (isScalarLookup : input.evaluation.lowered.definitions.lookup lp64Identifiers.isScalar =
      some (.function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)))
    (scalarToInt64Lookup :
      input.evaluation.lowered.definitions.lookup lp64Identifiers.scalarToInt64 =
        some (.function (.internal lp64ScalarToInt64Function)))
    (int64ToIntLookup : input.evaluation.lowered.definitions.lookup lp64Identifiers.int64ToInt =
      some (.function (.internal (IntArithClight.clight1Int64ToIntFunction
        Contract.NatComparison.objectPointer lp64Identifiers))))
    (bigInt64ToIntLookup :
      input.evaluation.lowered.definitions.lookup lp64Identifiers.bigInt64ToInt =
        some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.IntArith.family.entry .int64ToInt).spec)))
    (bigLookup : input.evaluation.lowered.definitions.lookup (lp64Big kind) =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.IntArith.family.entry (slow kind)).spec)))
    (kept : input.filtered = false ∨ NatArithRun.headerKept input = true)
    (scalarToIntLookup : kind.callsScalarToInt = true →
      input.evaluation.lowered.definitions.lookup
          (IntArithClight.divisionIdentifiersOf LP64ClightContext.context).scalarToInt =
        some (.function (.internal lp64ScalarToIntFunction))) :
    SliceCore input.program kind :=
  have header := NatArithRun.mem_of_sliceHeaderDefinitions kept
  { namesNodup
    isScalarMember := Closing.Input.lowered_mem isScalarLookup (.contract (by decide))
    scalarToInt64Member := Closing.Input.lowered_mem scalarToInt64Lookup (.inl rfl)
    unboxMember := ⟨_, header _ (.head _)⟩
    int64ToIntMember := Closing.Input.lowered_mem int64ToIntLookup (.inl rfl)
    boxMember := by rw [lp64Identifiers_box]; exact header _ (.tail _ (.tail _ (.head _)))
    bigInt64ToIntMember := Closing.Input.lowered_mem bigInt64ToIntLookup (.named (by decide))
    bigMember := Closing.Input.lowered_mem bigLookup (.named
      (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide))
    scalarToIntMember := fun calls =>
      Closing.Input.lowered_mem (scalarToIntLookup calls) (.inl rfl) }

/-- **The slice of a kind in the program of an input.** The premises of `SliceCore.ofInput`, for
a kind whose calls build their results (`builds`), give the slice of `kind`, at the LP64 header
and at the inline-closure header. -/
theorem Slice.ofInput {input : Closing.Input} {kind : IntArithClight.Kind}
    (namesNodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (isScalarLookup : input.evaluation.lowered.definitions.lookup lp64Identifiers.isScalar =
      some (.function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)))
    (scalarToInt64Lookup :
      input.evaluation.lowered.definitions.lookup lp64Identifiers.scalarToInt64 =
        some (.function (.internal lp64ScalarToInt64Function)))
    (int64ToIntLookup : input.evaluation.lowered.definitions.lookup lp64Identifiers.int64ToInt =
      some (.function (.internal (IntArithClight.clight1Int64ToIntFunction
        Contract.NatComparison.objectPointer lp64Identifiers))))
    (bigInt64ToIntLookup :
      input.evaluation.lowered.definitions.lookup lp64Identifiers.bigInt64ToInt =
        some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.IntArith.family.entry .int64ToInt).spec)))
    (bigLookup : input.evaluation.lowered.definitions.lookup (lp64Big kind) =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.IntArith.family.entry (slow kind)).spec)))
    (kept : input.filtered = false ∨ NatArithRun.headerKept input = true)
    (scalarToIntLookup : kind.callsScalarToInt = true →
      input.evaluation.lowered.definitions.lookup
          (IntArithClight.divisionIdentifiersOf LP64ClightContext.context).scalarToInt =
        some (.function (.internal lp64ScalarToIntFunction)))
    (builds : kind.builds = true) :
    Slice input.program kind :=
  { toSliceCore := SliceCore.ofInput namesNodup isScalarLookup scalarToInt64Lookup
      int64ToIntLookup bigInt64ToIntLookup bigLookup kept scalarToIntLookup
    builds }

end CertiLean.Tactic.Header.IntArithRun
