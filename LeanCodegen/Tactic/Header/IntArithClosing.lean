/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Tactic.Header.IntArithRoute
import LeanCodegen.Tactic.Header.NatArithClosing

/-!
# The contract route with the binary `Int` arithmetic of `lean.h`

The contracts of the slow paths of the `Int` arithmetic (`Contract.IntArith.family`:
`lean_int_big_add`, `lean_int_big_sub`, `lean_int_big_mul`, ... and `lean_big_int64_to_int`) are
not in the contract layer (`ContractLayer.layerRegistry`). This module adds them to the claim of a
declaration whose body calls `Int.add`, `Int.sub` or `Int.mul`, and only to it; every other claim
of the contract route keeps its runtime.

* `EndToEnd.intArithRuntime`: the runtime of the closed theorems `dispatcher program` with the
  contracts of `Contract.IntArith.family` (`IntArithRun.extend`) and then those of the layer
  (`ContractLayer.extend`), at the route ghost `MpzGhost.withWord entry entryHeap`.
* `EndToEnd.IntArithCallRefines`: `ContractCallRefinesOver` at the base runtime
  `IntArithRun.extend (dispatcher program)` and `dispatcherIds`; `EndToEnd.headerIntArithRuntime`
  and `EndToEnd.HeaderIntArithCallRefines` are the same at the inline-closure header.
* `Closing.Input.contractFunctionsInt`: the function map of the contract route
  (`Closing.Input.contractFunctionsTied`) and at the other names the Clight1 bodies of the
  selected operations at the LP64 identifiers (`IntArithRun.selectedFunctions`).
* `Closing.Input.CalleeEntryReady.intArithCallRefinesOver_linked` (claim level 1 under the
  contract scope and the contracts of `Contract.IntArith.family`): for every list `arithSelected`
  of operations whose slices are in the program (`IntArithRun.Slice`), if the body is certified
  over the generated callee at the extended runtime and the map `contractFunctionsInt` at every
  entry world and entry heap, and passes `ContractLine.check`, then
  `ContractCallRefinesOver (IntArithRun.extend base)` holds. It is
  `Closing.Input.CalleeEntryReady.contractCallRunAt_with` at the base runtime
  `IntArithRun.extend base ghost`, with the calls of the selected operations
  (`IntArithRun.callsRefineAt_selected`) as the further function map.
  `Closing.Input.CalleeEntryReady.intArithCallRefines_linked` is its instance at
  `dispatcher program`, `IntArithCallRefines`.
* `BodyProfile.intArith` and `BodyProfile.headerIntArith`: the body profiles at the two runtimes.
* `IntArithRun.Slice.ofInput`: the slice of an operation in the program of every input whose
  lowered unit defines the adapted `lean_is_scalar`, `lean_scalar_to_int64`, `lean_int64_to_int`,
  the external `lean_big_int64_to_int` and the external slow path of the operation, with the
  header's `lean_unbox` and `lean_box` (`NatArithRun.sliceHeaderDefinitions`); certify proves the
  five lookups by `Eq.refl`.

The results hold for every declaration and every selection; the ghost's word reading is a
satisfiability model of the contracts, not the runtime MPZ layout (`MpzGhost.withWord`).
-/

namespace LeanCodegen.EndToEnd

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Tactic.Header

/-- The runtime of the closed theorems `dispatcher program` with the contracts of
`Contract.IntArith.family` (`IntArithRun.extend`) and of the contract layer
(`ContractLayer.extend`) at the route ghost `MpzGhost.withWord entry entryHeap`: the runtime of
`IntArithCallRefines`. -/
noncomputable def intArithRuntime (program : CheckedProgram) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) : Runtime.Interface :=
  ContractLayer.extend
    (IntArithRun.extend (dispatcher program) (MpzGhost.withWord entry entryHeap))
    (MpzGhost.withWord entry entryHeap)

/-- The claim of the contract route with the binary `Int` arithmetic of `lean.h`:
`ContractCallRefinesOver` at the base runtime `IntArithRun.extend (dispatcher program)` and
`dispatcherIds`. For every entry world `entry` and entry heap `entryHeap`, every terminating run of
`code` is a `ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of `function`
in `clightModel program (intArithRuntime program entry entryHeap)`. -/
def IntArithCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractCallRefinesOver (IntArithRun.extend (dispatcher program)) program dispatcherIds function
    declaration code

/-- The runtime of `headerContractRuntime program entry entryHeap` with the contracts of
`Contract.IntArith.family` (`IntArithRun.extend`) below those of the contract layer: the data
runtime layers over `dispatcherBase` at the generated-main projection identifiers, the runtime of
`HeaderIntArithCallRefines`. -/
noncomputable def headerIntArithRuntime (program : CheckedProgram) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) : Runtime.Interface :=
  ContractLayer.extend
    (IntArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
      (MpzGhost.withWord entry entryHeap))
    (MpzGhost.withWord entry entryHeap)

/-- The claim of the contract route at the inline-closure header with the binary `Int` arithmetic
of `lean.h`: `ContractCallRefinesOver` at the base runtime `IntArithRun.extend` of the data runtime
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

namespace Closing.Input

variable {input : Input}

variable (input) in
/-- `input.contractFunctionsTied links selection intSelected intIds` and, at the other names, the
Clight1 bodies of the operations `arithSelected` at the LP64 identifiers
(`IntArithRun.selectedFunctions`): the function map of `intArithCallRefines_linked`. -/
def contractFunctionsInt (links : List (Name × Clight.Function)) (selection : ContractSelection)
    (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (arithSelected : List IntArithClight.Operation) : Name → Option Clight.Function :=
  fun name =>
    (input.contractFunctionsTied links selection intSelected intIds name).or
      (IntArithRun.selectedFunctions arithSelected name)

/--
**The body of a declaration refines under its closed calls and the contracts, the binary `Int`
arithmetic of `lean.h` included (claim level 1 under the contract scope and the contracts of
`Contract.IntArith.family`), at every base runtime.**

The premises of `contractCallRefines_linked` at a base runtime `base` with the adapted
`lean_is_scalar` (`isScalar`) and the projection identifiers `projectionIds`, with a list
`arithSelected` of operations of `IntArithClight.Operation` whose slices are in `input.program`
(`arithSliced`, `IntArithRun.Slice`), and the body certified at
`ContractLayer.extend (IntArithRun.extend base ghost) ghost` over the function map
`input.contractFunctionsInt links selection intSelected intIds arithSelected` at the ghost
`MpzGhost.withWord entry entryHeap` of every entry world and entry heap (`bodyReady`), give
`ContractCallRefinesOver (IntArithRun.extend base)`: the Clight function `input.function` refines
the body with the calls of the declaration closed, a call of a selected operation (`Int.add`,
`Int.sub`, `Int.mul`) running its Clight1 body, whose slow paths call the contracts of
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
    {arithSelected : List IntArithClight.Operation}
    (arithSliced : ∀ operation ∈ arithSelected, IntArithRun.Slice input.program operation)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : LeanCodegen.Runtime.Heap),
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
      input.declaration input.code := by
  intro entry entryHeap
  have lifted : IsScalarRuntimeLayer.Includes
      (IntArithRun.extend base (MpzGhost.withWord entry entryHeap)) :=
    isScalar.lift _
  have contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries
      (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) (MpzGhost.withWord entry entryHeap) :=
    ⟨fun call => by
      cases call with
      | entry member external_eq trace_eq rule =>
          exact Or.inl (Or.inr (.entry member external_eq trace_eq rule))⟩
  exact ready.contractCallRunAt_with body links linked lifted sliced intSliced
    (MpzGhost.withWord_framed entry entryHeap) (fun _ => ⟨entryHeap, rfl⟩)
    (IntArithRun.callsRefineAt_selected (lifted.lift _)
      (ContractLayer.includes_extend _ _) contracts arithSliced fun d member operation _ =>
        ready.canonical_ne (f := (IntArithBig.contractOp operation).source)
          (by cases operation <;> decide +kernel) d member)
    (bodyReady entry entryHeap) line

/-- **`IntArithCallRefines` (claim level 1 under the contract scope and the contracts of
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
    {arithSelected : List IntArithClight.Operation}
    (arithSliced : ∀ operation ∈ arithSelected, IntArithRun.Slice input.program operation)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : LeanCodegen.Runtime.Heap),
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

end Closing.Input

end LeanCodegen.EndToEnd

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.EmitC

/-- The profile `BodyProfile.dispatcher program globals` at `EndToEnd.intArithRuntime program entry
entryHeap`, the runtime of `EndToEnd.IntArithCallRefines`: `BodyProfile.contractOver` with the data
layers of the dispatcher lifted to the contracts of `Contract.IntArith.family` and of the layer. -/
noncomputable def BodyProfile.intArith (program : CheckedProgram) (globals : GlobalInfo)
    (entry : BlockAllocation) (entryHeap : LeanCodegen.Runtime.Heap) :
    BodyProfile program (EndToEnd.intArithRuntime program entry entryHeap) EndToEnd.dispatcherIds
      EndToEnd.Config.lp64Facts.header (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.contractOver program globals
    (((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).lift _)

/-- The profile `BodyProfile.headerContractOver input inline globals` at
`EndToEnd.headerIntArithRuntime input.program entry entryHeap`, the runtime of
`EndToEnd.HeaderIntArithCallRefines`: the data runtime layers lifted to the contracts of
`Contract.IntArith.family` and of the layer. -/
noncomputable def BodyProfile.headerIntArith (input : EndToEnd.Closing.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) :
    BodyProfile input.program (EndToEnd.headerIntArithRuntime input.program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.headerContractOver input inline globals
    (((DataRuntimeIncludes.dataRuntime _ _ _).lift _).lift _)

end LeanCodegen.CompCert.V318.Concrete.Runtime

namespace LeanCodegen.Tactic.Header.IntArithRun

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd

/-- The identifier of `lean_box` in the `Int` arithmetic at LP64 is that of the initialization
slice of the header. -/
theorem lp64Identifiers_box : lp64Identifiers.box = NatArithRun.lp64InitializationIds.box := by
  kernel_rfl

/-- **The slice of an operation in the program of an input.** In the program of every input with
distinct definition names, whose lowered unit defines the adapted `lean_is_scalar`,
`lean_scalar_to_int64`, `lean_int64_to_int`, the external `lean_big_int64_to_int` and the
external `lean_int_big_<op>` of `operation` at their LP64 identifiers (`isScalarLookup`,
`scalarToInt64Lookup`, `int64ToIntLookup`, `bigInt64ToIntLookup`, `bigLookup`: the lowered
definitions of `IntArithClight.definitionsIn` with `kindDefinitions_lp64` and
`scalarToInt64Definitions_lp64`) and that is not filtered or keeps the header definitions
(`kept`, `NatArithRun.headerKept`), the slice of `operation` holds, at the LP64 header and at the
inline-closure header: `lean_unbox` and `lean_box` are those of
`NatArithRun.sliceHeaderDefinitions input.inlineClosure`. -/
theorem Slice.ofInput {input : Closing.Input} {operation : IntArithClight.Operation}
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
    (bigLookup : input.evaluation.lowered.definitions.lookup (lp64Big operation) =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.IntArith.family.entry (.big (IntArithBig.contractOp operation))).spec)))
    (kept : input.filtered = false ∨ NatArithRun.headerKept input = true) :
    Slice input.program operation :=
  have header := NatArithRun.mem_of_sliceHeaderDefinitions kept
  { namesNodup
    isScalarMember := Closing.Input.lowered_mem isScalarLookup
    scalarToInt64Member := Closing.Input.lowered_mem scalarToInt64Lookup
    unboxMember := ⟨_, header _ (.head _)⟩
    int64ToIntMember := Closing.Input.lowered_mem int64ToIntLookup
    boxMember := by rw [lp64Identifiers_box]; exact header _ (.tail _ (.tail _ (.head _)))
    bigInt64ToIntMember := Closing.Input.lowered_mem bigInt64ToIntLookup
    bigMember := Closing.Input.lowered_mem bigLookup }

end LeanCodegen.Tactic.Header.IntArithRun
