/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Rows.Nat.AbsRoute
import CertiLean.Contract.Rows.Int.ArithCounted

/-!
# The counted route of a body that calls `Int.natAbs`

`NatAbs.callsRefineAt_countedRoute` runs every source step of `Int.natAbs` on the Clight1
`lean_nat_abs` at the invariant of the counted route, from the program facts of `lean_nat_abs`
and of the functions it calls. This module closes a body over it, for every program, every body
and every selection of the `Int` arithmetic of `lean.h` beside it:

* `NatAbs.extend`: the runtime with the contracts of `Contract.NatAbs.family` (the slow path
  `lean_big_int_to_nat`) as external calls.
* `NatAbs.Targets`: the program facts of `lean_nat_abs` (`Contract.NatAbs.Slice`), the call
  targets of the functions it calls, the slice of the comparison `lean_int_dec_lt` and the slice
  of the Clight1 `lean_int_neg` of the LP64 lowering (`IntArithRun.Slice`), which is the target of
  its negation.
* `NatAbs.Targets.callsRefineAt_counted`: with these facts, at every runtime that includes the
  adapted `lean_is_scalar`, the reference counts, the contracts of the layer and the contracts of
  `Contract.NatAbs.family` and of `Contract.IntArith.family`, the call route of `Int.natAbs`
  holds under `WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)`: the premise
  `negReturns` is `IntArithRun.Slice.returnsEval`.
* `EndToEnd.natAbsRuntime`, `EndToEnd.CountedNatAbsCallRefines`,
  `Closing.Input.contractFunctionsNatAbs`,
  `Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_withInt` and
  `Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_linked`: a body with count steps,
  calls of the `Int` arithmetic of `lean.h` and calls of `Int.natAbs`, with or without calls of
  `Int.ofNat`, refines under the counts and the tie (`CalleeEntryReady.countedCallRunAt_withInt`,
  the two call routes joined by `CallsRefineAt.or`).
* `NatAbs.Targets.ofInput` and `BodyProfile.natAbs`: the program facts of `lean_nat_abs` in the
  program of an input from the lookups of its lowered unit, and the body profile at
  `EndToEnd.natAbsRuntime`.
-/

namespace CertiLean.Tactic.Header.NatAbs

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The runtime `base` with the contracts of `Contract.NatAbs.family` at `ghost` added as external
calls (`ContractLayer.Call`). -/
def extend (base : Concrete.Runtime.Interface) (ghost : MpzGhost) :
    Concrete.Runtime.Interface :=
  externalUnion base (ContractLayer.Call Contract.NatAbs.family.entries ghost base)

/-- The program facts of the Clight1 `lean_nat_abs` at the identifiers `ids` in `program`: its
slice (`Contract.NatAbs.Slice`), the call targets of the functions it calls (`lean_big_int_to_nat`
from `lean_int_to_nat`, `lean_box` at the identifiers `boxIds`, `lean_int_dec_lt` at the
identifiers `compareIds` with the slice of that comparison, `lean_inc`, `lean_int_neg` and
`lean_int_to_nat`) and the slice of the Clight1 `lean_int_neg` of the LP64 lowering
(`IntArithRun.Slice`), the function of the target `ids.intNeg`. -/
structure Targets (program : CheckedProgram) (ids : NatAbsClight.Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers) (compareIds : NatCompareClight.Identifiers) :
    Prop where
  slice : Contract.NatAbs.Slice program ids
  bigTarget : ExternalTarget program
    (NatAbsClight.toNatFunction Contract.NatComparison.objectPointer ids)
    ids.big (Contract.NatAbs.family.entry .bigIntToNat).external
    [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
    Clight.defaultCallingConvention
  boxTarget : CallTarget program (NatAbsClight.function Contract.NatComparison.objectPointer ids)
    ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds)
  compareSlice : Contract.NatComparison.intLt.Slice program compareIds
  lessTarget : CallTarget program
    (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intLt
    (NatCompareClight.clight1CompareFunction Contract.NatComparison.intLt.fastPath
      Contract.NatComparison.intLt.operation Contract.NatComparison.objectPointer compareIds)
  incTarget : ExternalTarget program
    (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.inc
    (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
    [Contract.NatComparison.objectPointer] .void Clight.defaultCallingConvention
  negSlice : IntArithRun.Slice program .neg
  negTarget : CallTarget program
    (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intNeg
    (IntArithRun.lp64Function .neg)
  toNatTarget : CallTarget program
    (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.toNat
    (NatAbsClight.toNatFunction Contract.NatComparison.objectPointer ids)

/--
**`Int.natAbs` refines on the counted call route from the program facts, at every ghost of the
route.** In every program with the facts `targets` of `lean_nat_abs`, at every runtime that
includes the adapted `lean_is_scalar`, the reference counts, the contracts of the layer (`layer`)
and the contracts of `Contract.NatAbs.family` and of `Contract.IntArith.family` at a ghost of the
route `ghost` at the entry world `entry` (`MpzGhost.Route`), in every module `P` that declares no
name whose canonical name is `Int.natAbs` (`undeclared`), the typed calls of the modeled externs
refine over `functions` of the Clight1 `lean_nat_abs` under `WithCounts 0 (MpzTied ghost entry)`,
at every count of the argument: `callsRefineAt_countedRoute`, whose premise `negReturns` is
`IntArithRun.Slice.returnsEval` at the slice of `lean_int_neg` and the frame law
`MpzGhost.Route.framed`.
-/
theorem Targets.callsRefineAt_countedRoute {ids : NatAbsClight.Identifiers}
    {boxIds : InitializationHeaderClight.Identifiers} {compareIds : NatCompareClight.Identifiers}
    (targets : Targets program ids boxIds compareIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (refCounts : RefCountRuntimeLayer.Includes runtime)
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime ghost)
    (intContracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``Int.natAbs) :
    CallsRefineAt (WithCounts 0 (MpzTied ghost entry)) program runtime projectionIds P
      (functions (NatAbsClight.function Contract.NatComparison.objectPointer ids))
      Source.Model.prim :=
  NatAbs.callsRefineAt_countedRoute targets.slice isScalar refCounts targets.bigTarget
    targets.boxTarget targets.compareSlice targets.lessTarget targets.incTarget targets.negTarget
    rfl targets.toNatTarget layer contracts
    (targets.negSlice.returnsEval isScalar layer intContracts route.framed) undeclared

/--
**`Int.natAbs` refines on the counted call route from the program facts.** In every program with
the facts `targets` of `lean_nat_abs`, at every runtime that includes the adapted
`lean_is_scalar`, the reference counts, the contracts of the layer (`layer`) and the contracts of
`Contract.NatAbs.family` and of `Contract.IntArith.family` at the route ghost
`MpzGhost.withWord entry entryHeap`, in every module `P` that declares no name whose canonical name
is `Int.natAbs` (`undeclared`), the typed calls of the modeled externs refine over `functions` of
the Clight1 `lean_nat_abs` under `WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)`,
at every count of the argument: `Targets.callsRefineAt_countedRoute` at the ghost of the route
`MpzGhost.withWord entry entryHeap` (`MpzGhost.withWord_route`).
-/
theorem Targets.callsRefineAt_counted {ids : NatAbsClight.Identifiers}
    {boxIds : InitializationHeaderClight.Identifiers} {compareIds : NatCompareClight.Identifiers}
    (targets : Targets program ids boxIds compareIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (refCounts : RefCountRuntimeLayer.Includes runtime)
    {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    (layer : ContractLayer.Includes runtime (MpzGhost.withWord entry entryHeap))
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime
      (MpzGhost.withWord entry entryHeap))
    (intContracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime
      (MpzGhost.withWord entry entryHeap))
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``Int.natAbs) :
    CallsRefineAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      runtime projectionIds P
      (functions (NatAbsClight.function Contract.NatComparison.objectPointer ids))
      Source.Model.prim :=
  targets.callsRefineAt_countedRoute isScalar refCounts layer contracts intContracts undeclared

end CertiLean.Tactic.Header.NatAbs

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
`Contract.IntArith.family` (`IntArithRun.extend`), of `Contract.NatAbs.family` (`NatAbs.extend`)
and of the contract layer (`ContractLayer.extend`) at the route ghost
`MpzGhost.withWord entry entryHeap`: the runtime of `CountedNatAbsCallRefines`. -/
noncomputable def natAbsRuntime (program : CheckedProgram) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Runtime.Interface :=
  ContractLayer.extend
    (NatAbs.extend (IntArithRun.extend (dispatcher program) (MpzGhost.withWord entry entryHeap))
      (MpzGhost.withWord entry entryHeap))
    (MpzGhost.withWord entry entryHeap)

/--
`CountedIntArithCallRefines` with the calls of `Int.natAbs`: the Clight function `function` of the
checked program `program` refines the impure LCNF body `code` of the declaration `declaration`
with its calls closed under the contracts, the `Int` arithmetic of `lean.h` and `lean_nat_abs` at
the runtime `natAbsRuntime program entry entryHeap` of every entry world `entry` and entry heap
`entryHeap`: every terminating run of `code` entered with arguments of the parameter types, bound
in the frame `Source.Model.enter state`, to `result` in `bodyState` is a
`ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))` of `function`
from `state` to `Source.Model.leave state bodyState` with `result` of the generated type of the
result type of `declaration`.
-/
def CountedNatAbsCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration])) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      (natAbsRuntime program entry entryHeap) dispatcherIds function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

namespace Closing.Input

variable {input : Input}

variable (input) in
/-- `input.contractFunctionsTied links selection intSelected intIds` and, at the other names, the
Clight1 bodies of the kinds `arithSelected` at the LP64 identifiers
(`IntArithRun.selectedFunctions`) and then the Clight1 `lean_nat_abs` at the identifiers `ids` at
every name whose canonical name is `Int.natAbs` (`NatAbs.functions`): the function map of
`countedNatAbsCallRefines_withInt`, and at `intSelected = false` of
`countedNatAbsCallRefines_linked`. -/
def contractFunctionsNatAbs (links : List (Name × Clight.Function))
    (selection : ContractSelection) (intIds : NatToIntClight.Identifiers)
    (arithSelected : List IntArithClight.Kind) (ids : NatAbsClight.Identifiers)
    (intSelected : Bool := false) : Name → Option Clight.Function :=
  fun name =>
    (input.contractFunctionsTied links selection intSelected intIds name).or
      ((IntArithRun.selectedFunctions arithSelected name).or
        (NatAbs.functions (NatAbsClight.function Contract.NatComparison.objectPointer ids) name))

/--
**The body of a declaration with count steps, calls of the `Int` arithmetic of `lean.h`, calls
of `Int.natAbs` and calls of `Int.ofNat` refines under the counts and the tie (compiler IR → C refinement under
the contract scope and the contracts of `Contract.IntArith.family` and `Contract.NatAbs.family`).**

For every selection `intSelected` of `Int.ofNat` whose slice is in `input.program` when selected
(`intSliced`), every list `arithSelected` of kinds, the remainders included, whose program facts
are in `input.program` (`arithSliced`, `IntArithRun.SliceCore`), and every identifiers `ids` of
`lean_nat_abs` with its program facts (`targets`, `NatAbs.Targets`): if for every entry world and
entry heap the body `input.code` is certified at `counted = true` over `natAbsRuntime` and the
function map `input.contractFunctionsNatAbs links selection intIds arithSelected ids intSelected`
(`bodyReady`) and passes `ContractLine.checkCounted`, the Clight function `input.function` refines
the body (`CountedNatAbsCallRefines`), at every count of the argument of every call of
`Int.natAbs`, every fresh MPZ object of `Int.ofNat` with its count.
It is `CalleeEntryReady.countedCallRunAt_withInt` at the base runtime
`NatAbs.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost`, whose further calls
are `IntArithRun.callsRefineAt_selected_withCounts` joined with
`NatAbs.Targets.callsRefineAt_counted` (`CallsRefineAt.or`).
-/
theorem CalleeEntryReady.countedNatAbsCallRefines_withInt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReadyAt input.programCertificate input.program
        (natAbsRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsNatAbs links selection intIds arithSelected ids intSelected)
        (ready.callee body input.program (natAbsRuntime input.program entry entryHeap)) true []
        input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    CountedNatAbsCallRefines input.program input.function input.declaration input.code := by
  intro entry entryHeap
  have lifted : DataRuntimeIncludes
      (NatAbs.extend
        (IntArithRun.extend (dispatcher input.program) (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) input.program dispatcherIds :=
    ((dataRuntimeIncludes_dispatcher input.program).lift _).lift _
  have contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries
      (natAbsRuntime input.program entry entryHeap) (MpzGhost.withWord entry entryHeap) :=
    ⟨fun call => by
      cases call with
      | entry member external_eq trace_eq rule =>
          exact Or.inl (Or.inr (.entry member external_eq trace_eq rule))⟩
  have intContracts : ContractLayer.IncludesOf Contract.IntArith.family.entries
      (natAbsRuntime input.program entry entryHeap) (MpzGhost.withWord entry entryHeap) :=
    ⟨fun call => by
      cases call with
      | entry member external_eq trace_eq rule =>
          exact Or.inl (Or.inl (Or.inr (.entry member external_eq trace_eq rule)))⟩
  exact ready.countedCallRunAt_withInt body links linked lifted.isScalar sliced intSliced
    ((IntArithRun.callsRefineAt_selected_withCounts (lifted.isScalar.lift _)
      (ContractLayer.includes_extend _ _) intContracts arithSliced fun d member kind _ =>
        ready.canonical_ne (f := (IntArithRun.intOp kind).name)
          (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel) d member).or
      (targets.callsRefineAt_counted (lifted.isScalar.lift _) (lifted.refCount.lift _)
        (ContractLayer.includes_extend _ _) contracts intContracts
        (ready.canonical_ne (f := ``Int.natAbs) (by decide +kernel))))
    (bodyReady entry entryHeap) line

/--
**The body of a declaration with count steps, calls of the `Int` arithmetic of `lean.h` and calls
of `Int.natAbs` refines under the counts and the tie (compiler IR → C refinement under the contract scope and
the contracts of `Contract.IntArith.family` and `Contract.NatAbs.family`).**

For every list `arithSelected` of kinds, the remainders included, whose program facts are in
`input.program` (`arithSliced`, `IntArithRun.SliceCore`), and every identifiers `ids` of
`lean_nat_abs` with its program facts (`targets`, `NatAbs.Targets`): if for every entry world and
entry heap the body `input.code` is certified at `counted = true` over `natAbsRuntime` and the
function map `input.contractFunctionsNatAbs links selection intIds arithSelected ids`
(`bodyReady`) and passes `ContractLine.checkCounted`, the Clight function `input.function` refines
the body (`CountedNatAbsCallRefines`), at every count of the argument of every call of
`Int.natAbs`: `CalleeEntryReady.countedNatAbsCallRefines_withInt` without `Int.ofNat`.
-/
theorem CalleeEntryReady.countedNatAbsCallRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReadyAt input.programCertificate input.program
        (natAbsRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsNatAbs links selection intIds arithSelected ids)
        (ready.callee body input.program (natAbsRuntime input.program entry entryHeap)) true []
        input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    CountedNatAbsCallRefines input.program input.function input.declaration input.code :=
  ready.countedNatAbsCallRefines_withInt body links linked sliced (intSelected := false)
    (fun unselected => nomatch unselected) arithSliced targets bodyReady line

end Closing.Input

end CertiLean.EndToEnd

namespace CertiLean.Tactic.Header.NatAbs

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd

/--
**The program facts of `lean_nat_abs` in the program of an input.** In the program of every input
with distinct definition names, at the LP64 header and at the inline-closure header, that is not
filtered or keeps the header definitions of `NatArithRun.sliceHeaderDefinitions` (`kept`) and does
not define the LP64 `lean_inc` (`incKept`), whose lowered unit defines the adapted
`lean_is_scalar`, the external
`lean_big_int_to_nat`, the Clight1 `lean_int_to_nat` and the Clight1 `lean_int_neg` at their LP64
identifiers (`isScalarLookup`, `bigLookup`, `toNatLookup`, `negLookup`: the lowered definitions of
`NatAbsClight.definitionsIn` with `Contract.NatAbs.definitionsIn_lp64` and of
`IntArithClight.kindDefinitions` with `IntArithRun.kindDefinitions_lp64`), with the slice of the
comparison `lean_int_dec_lt` whose compare function is at the LP64 identifier of `lean_int_lt`
(`compareSlice`, `compare_eq`) and the slice of `lean_int_neg` (`negSlice`), the program facts of
`lean_nat_abs` at `Contract.NatAbs.lp64Identifiers` hold: `lean_box` is that of
`NatArithRun.sliceHeaderDefinitions input.inlineClosure` and `lean_inc` is the external that both
headers declare.
-/
theorem Targets.ofInput {input : Closing.Input} {compareIds : NatCompareClight.Identifiers}
    (namesNodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (kept : input.filtered = false ∨ NatArithRun.headerKept input = true)
    (isScalarLookup :
      input.evaluation.lowered.definitions.lookup Contract.NatAbs.lp64Identifiers.isScalar =
        some (.function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)))
    (bigLookup : input.evaluation.lowered.definitions.lookup Contract.NatAbs.lp64Identifiers.big =
      some (.function (NatAbsClight.bigFundef Contract.NatComparison.objectPointer
        (Contract.NatAbs.family.entry .bigIntToNat).external)))
    (toNatLookup :
      input.evaluation.lowered.definitions.lookup Contract.NatAbs.lp64Identifiers.toNat =
        some (.function (.internal (NatAbsClight.toNatFunction
          Contract.NatComparison.objectPointer Contract.NatAbs.lp64Identifiers))))
    (incKept : Program.definesDeclaration input.evaluation.lowered.definitions
      (Contract.NatAbs.lp64Identifiers.inc, .function (.external
        (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
        [Contract.NatComparison.objectPointer] .void Clight.defaultCallingConvention)) = false)
    (compareSlice : Contract.NatComparison.intLt.Slice input.program compareIds)
    (compare_eq : compareIds.compare = Contract.NatAbs.lp64Identifiers.intLt)
    (negSlice : IntArithRun.Slice input.program .neg)
    (negLookup :
      input.evaluation.lowered.definitions.lookup Contract.NatAbs.lp64Identifiers.intNeg =
        some (.function (.internal (IntArithRun.lp64Function .neg)))) :
    Targets input.program Contract.NatAbs.lp64Identifiers NatArithRun.lp64InitializationIds
      compareIds := by
  have box : Contract.NatAbs.lp64Identifiers.box = NatArithRun.lp64InitializationIds.box := by
    kernel_rfl
  have incLookup : ∀ inline, (Config.lp64WithFacts inline).header.definitions.lookup
      Contract.NatAbs.lp64Identifiers.inc =
      some (.function (.external
        (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
        [Contract.NatComparison.objectPointer] .void Clight.defaultCallingConvention)) := by
    intro inline
    cases inline <;> kernel_rfl
  have incMember := Program.HeaderBoundary.mem_withoutDefined
    (mem_of_lookup (incLookup input.inlineClosure)) incKept
  rw [input.header_eq] at incMember
  exact
    { slice := Contract.NatAbs.Slice.lp64 namesNodup
        (Closing.Input.lowered_mem isScalarLookup (.contract (by decide)))
      bigTarget := ⟨namesNodup, Closing.Input.lowered_mem bigLookup (.named (by decide)), by decide⟩
      boxTarget := ⟨namesNodup, by
        rw [box]
        exact NatArithRun.mem_of_sliceHeaderDefinitions kept _ (.tail _ (.tail _ (.head _))),
        by decide⟩
      compareSlice
      lessTarget := ⟨namesNodup, by
        rw [← compare_eq]
        exact compareSlice.compareMember, by decide⟩
      incTarget := ⟨namesNodup, input.programCertificate.headerDefinition_mem incMember, by decide⟩
      negSlice
      negTarget := ⟨namesNodup, Closing.Input.lowered_mem negLookup (.inl rfl), by decide⟩
      toNatTarget := ⟨namesNodup, Closing.Input.lowered_mem toNatLookup (.inl rfl), by decide⟩ }

end CertiLean.Tactic.Header.NatAbs

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC

/-- The profile `BodyProfile.dispatcher program globals` at the runtime of the contracts of
`Contract.IntArith.family`, of `Contract.NatAbs.family` and of the layer at the ghost `ghost` over
`dispatcher program`: `BodyProfile.contractOver` with the data layers of the dispatcher lifted to
the three. -/
noncomputable def BodyProfile.natAbsAt (program : CheckedProgram) (globals : GlobalInfo)
    (ghost : MpzGhost) :
    BodyProfile program
      (ContractLayer.extend
        (CertiLean.Tactic.Header.NatAbs.extend
          (CertiLean.Tactic.Header.IntArithRun.extend (EndToEnd.dispatcher program) ghost)
          ghost) ghost)
      EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.contractOver program globals
    ((((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).lift _).lift _)

/-- The profile `BodyProfile.dispatcher program globals` at `EndToEnd.natAbsRuntime program entry
entryHeap`, the runtime of `EndToEnd.CountedNatAbsCallRefines`: `BodyProfile.natAbsAt` at the
ghost `MpzGhost.withWord entry entryHeap`. -/
noncomputable def BodyProfile.natAbs (program : CheckedProgram) (globals : GlobalInfo)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    BodyProfile program (EndToEnd.natAbsRuntime program entry entryHeap) EndToEnd.dispatcherIds
      EndToEnd.Config.lp64Facts.header (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.natAbsAt program globals (MpzGhost.withWord entry entryHeap)

end CertiLean.CompCert.V318.Concrete.Runtime
