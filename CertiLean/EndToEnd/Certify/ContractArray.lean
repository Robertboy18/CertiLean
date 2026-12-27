/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Callee.Table
public import CertiLean.Contract.Counted.Closing
public import CertiLean.Contract.Rows.Nat.ArithClosing
public import CertiLean.EndToEnd.Certify.ArrayClosing

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The claim of a body with contract calls and reads of the `Array` table

The contract route closes a body whose calls are contract calls (the header rows, the comparisons
of `Nat`, the `ofNat`, `ofInt` and `ofBitVec` conversions, the Nat arithmetic) at the source model
`Source.Model.prims.closeCalls`, which has no call of an `Array` extern; the array route closes a
body whose calls are operations of the `Array` table at the source model with the `Array` calls.
This module joins them for a program that defines no operation of the table other than the reads
(`keptOp`): the claim `ArrayContractCallRefines` is at the source model with the `Array` calls,
`Source.Model.prims.withArrayCalls.closeCalls [declaration]`, under the joint tie
`MpzTied ghost entry ∧ RouteTie (StringsDefined program)` at the runtime
`contractArrayRuntime program ghost`, which includes the contracts of the registry, of
`arrayEntries` and of the Nat arithmetic. For an input evaluated with the inline-closure header,
whose program defines the transparent helpers of the generated-main inline header, the same
claim holds over the data runtime layers over `dispatcherBase` at the generated-main projection
identifiers (`HeaderArrayContractCallRefines`), whose profile has the facts of the projections
(`proj[i]`) that `BodyProfile.contractArray` lacks.

* `ArrayCall.ArrayTieAt.allocate`, `ArrayCall.RouteTieAt.allocate`: the ties of the array route
  at every count survive the allocation of an object that is no array (and no string);
  `RouteTieAt.allocateMPZ`: the allocation of an MPZ object (`HeapObject.initialMPZ`), the step of
  the slow path of the Nat arithmetic.
* `contractArrayRuntimeOver`: a base runtime with the calls of the contracts of
  `Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries` at a ghost;
  `contractArrayRuntime` over `dispatcher program`, `headerContractArrayRuntime` over the data
  runtime layers at the generated-main projection identifiers.
* `ArrayContractCallRefinesAt`: the claim at every entry world and entry heap over a base runtime
  and projection identifiers; `ArrayContractCallRefines` at `dispatcher program`,
  `HeaderArrayContractCallRefines` at the inline-closure header.
* `BodyProfile.contractArray`, `BodyProfile.headerContractArray`: the profiles of the route at
  `contractArrayRuntime` and `headerContractArrayRuntime`, with the callees of the `Array` table.
* `Closing.Input.CalleeEntryReady.contractArrayCallRunAt`: the run at one framed ghost over a
  runtime that includes both lists of contracts, for the function map of the contract route
  joined with a further map `extra` of calls that refine under the joint tie and map no
  operation of the table. The contract calls are
  `CalleeEntryReady.contractPrimitivesRefineAt_of` at the joint tie, the reads of the table are
  `TableCallsRefineAt.of_kept`, the bodies are `ReadyCallee.bodiesRefineAt_withArrayCalls` and the
  knot is `callsRefineEntriesAt_closeCalls` at the primitives with the `Array` calls, none of whose
  calls has the name of the declaration (`CalleeEntryReady.undeclared` and `notArray`).
* `selectedFunctions_arrayOp`: the Clight1 bodies of a selection of the Nat arithmetic map no
  operation of the table.
* `Closing.Input.CalleeEntryReady.contractArrayCallRefinesAt`: the claim over every base runtime
  with the `lean_is_scalar` layer, at `MpzGhost.withWord entry entryHeap`, with the Nat
  arithmetic of a selection without `.mod` as the further map
  (`NatArithRun.callsRefineAt_selected_and` at the tie of the array route);
  `contractArrayCallRefines`, its instance at `dispatcher program`; certify applies it at the
  inline-closure header directly (`HeaderArrayContractCallRefines`, at the `lean_is_scalar` layer
  of `DataRuntimeIncludes.dataRuntime`).

## Scope

Every input and every program that meets the premises: the theorems are not about one example.
`Int.ofNat` is not selected here.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

/-- The array tie at every count survives the allocation of an object whose payload is no array,
in every memory that preserves the existing blocks of `memory` and every world that extends
`allocation`. -/
theorem ArrayTieAt.allocate {reading : ObjectReading}
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    {object : CertiLean.Runtime.HeapObject}
    (tie : ArrayTieAt count allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation)
    (notArray : ∀ size capacity elements, object.payload ≠ .array size capacity elements) :
    ArrayTieAt count laterAllocation (state.allocate object).1 later := by
  intro address object' size capacity elements found payload
  by_cases fresh : address = state.next
  · subst fresh
    rw [CertiLean.Runtime.State.allocate_lookup] at found
    cases found
    exact absurd payload (notArray size capacity elements)
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address fresh] at found
    exact ArrayTieAt.preserveTarget relation tie preservation extension address object' size
      capacity elements found payload

/-- The tie of the array route at every count survives the allocation of an object whose payload
is neither an array, a string nor a forced thunk. -/
theorem RouteTieAt.allocate {reading : ObjectReading}
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    {strings : Prop} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    {object : CertiLean.Runtime.HeapObject}
    (tie : RouteTieAt count strings allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation)
    (notArray : ∀ size capacity elements, object.payload ≠ .array size capacity elements)
    (notString :
      ∀ size capacity length bytes, object.payload ≠ .string size capacity length bytes)
    (notThunk : ∀ value closure, object.payload ≠ .thunk (some value) closure) :
    RouteTieAt count strings laterAllocation (state.allocate object).1 later :=
  ⟨tie.1.allocate relation preservation extension notArray,
    fun used => ⟨(tie.2 used).1.allocate relation preservation extension notString,
      (tie.2 used).2.allocate relation preservation extension notThunk⟩⟩

/-- The tie of the array route at every count survives the allocation of an MPZ object. -/
theorem RouteTieAt.allocateMPZ {reading : ObjectReading}
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount} {strings : Prop}
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State} (n : Nat)
    (tie : RouteTieAt count strings allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation) :
    RouteTieAt count strings laterAllocation
      (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 later :=
  tie.allocate relation preservation extension
    (fun _ _ _ same => by
      first | cases same | simp [CertiLean.Runtime.HeapObject.initialMPZ] at same)
    (fun _ _ _ _ same => by
      first | cases same | simp [CertiLean.Runtime.HeapObject.initialMPZ] at same)
    fun _ _ same => by
      first | cases same | simp [CertiLean.Runtime.HeapObject.initialMPZ] at same

end CertiLean.Tactic.Certify.ArrayCall

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header
open CertiLean.Tactic.Certify.ArrayCall (ArrayTie RouteTie StringsDefined arrayEntries)

/-- The runtime `base` extended by the calls of the contracts of the registry, of `arrayEntries`
and of `Contract.NatArith.family` (the slow paths of the Nat arithmetic) at the ghost `ghost`
(`ContractLayer.Call`). -/
abbrev contractArrayRuntimeOver (base : Runtime.Interface) (ghost : MpzGhost) :
    Runtime.Interface :=
  externalUnion base
    (ContractLayer.Call (Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries)
      ghost base)

/-- The runtime of the closed theorems `dispatcher program` extended by the calls of the contracts
of the registry, of `arrayEntries` and of `Contract.NatArith.family` at the ghost `ghost`. -/
abbrev contractArrayRuntime (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  contractArrayRuntimeOver (dispatcher program) ghost

/-- The data runtime layers over `dispatcherBase` at the generated-main projection identifiers,
over `program`, extended by the calls of the contracts of the registry, of `arrayEntries` and of
`Contract.NatArith.family` at the ghost `ghost`: the runtime of the route at the inline-closure
header. -/
abbrev headerContractArrayRuntime (program : CheckedProgram) (ghost : MpzGhost) :
    Runtime.Interface :=
  contractArrayRuntimeOver
    (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
    ghost

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body `code`
of the declaration `declaration` with its calls closed at the source model with the `Array` calls,
under the contracts and the tie of the array route over the base runtime `base`, at the projection
identifiers `projectionIds`: for every entry world `entry` and entry heap `entryHeap`, in the model
of the top-half primitives with the calls of the `Array` table (`Primitives.withArrayCalls`) whose
calls of `declaration` run its body (`Primitives.closeCalls [declaration]`), every terminating run
of `code` entered with arguments of the parameter types of `declaration`, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState` is a `ClightCallRunAt` of `function` in
`clightModel program (contractArrayRuntimeOver base ghost)` at `ghost = MpzGhost.withWord entry
entryHeap`, from `state` to `Source.Model.leave state bodyState` with `result`, which has the
generated type of the result type of `declaration`: from every caller world that extends `entry`,
whose memory the ghost ties to the source heap (`MpzTied`) and whose array objects, and its string
objects when `program` defines the C function of an operation on strings (`StringsDefined`), are
tied to memory (`RouteTie`), to such a world.
-/
def ArrayContractCallRefinesAt (program : CheckedProgram) (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ClightCallRunAt (fun allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
          RouteTie (StringsDefined program) allocation state memory)
      program (contractArrayRuntimeOver base (MpzGhost.withWord entry entryHeap)) projectionIds
      function (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/-- `ArrayContractCallRefinesAt` over `dispatcher program` at `dispatcherIds`: every terminating
run of `code` at the source model with the `Array` calls is a `ClightCallRunAt` of `function` in
`clightModel program (contractArrayRuntime program (MpzGhost.withWord entry entryHeap))` under the
joint tie, at every entry world `entry` and entry heap `entryHeap`. -/
def ArrayContractCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ArrayContractCallRefinesAt program (dispatcher program) dispatcherIds function declaration code

/-- `ArrayContractCallRefinesAt` at the inline-closure header, over the data runtime layers over
`dispatcherBase` at the generated-main projection identifiers: every terminating run of `code` at
the source model with the `Array` calls is a `ClightCallRunAt` of `function` in
`clightModel program (headerContractArrayRuntime program (MpzGhost.withWord entry entryHeap))`
under the joint tie, at every entry world `entry` and entry heap `entryHeap`. -/
def HeaderArrayContractCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ArrayContractCallRefinesAt program
    (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
    Program.GeneratedMainInlineHeader.identifiers.projection function declaration code

/-- The profile `BodyProfile.dispatcher program globals` at `contractArrayRuntime program ghost`
(`BodyProfile.contractOver` with the data layers of the dispatcher lifted,
`DataRuntimeIncludes.lift`), with the callees of the `Array` table of `program`
(`ArrayCallees.ofNodup`), so that its `arrayCall` node checks the calls of the table. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.contractArray
    (program : CheckedProgram) (globals : GlobalInfo) (ghost : MpzGhost)
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile program (contractArrayRuntime program ghost) dispatcherIds Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.contractOver program globals ((dataRuntimeIncludes_dispatcher program).lift _) with
    arrayCallees := some (ArrayCallees.ofNodup program definitionNamesNodup) }

/-- The profile of the route at the inline-closure header, for an input evaluated with that
header (`inline`): `BodyProfile.headerContractOver input inline globals` at
`headerContractArrayRuntime input.program ghost`, with the data layers of
`DataRuntimeIncludes.dataRuntime` lifted (`DataRuntimeIncludes.lift`) and the projection facts of
`BodyProfile.header`, with the callees of the `Array` table of the program
(`ArrayCallees.ofNodup`). -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.headerContractArray
    (input : Closing.Input) (inline : input.inlineClosure = true) (globals : GlobalInfo)
    (ghost : MpzGhost)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile input.program (headerContractArrayRuntime input.program ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.headerContractOver input inline globals
      ((DataRuntimeIncludes.dataRuntime _ _ _).lift _) with
    arrayCallees := some (ArrayCallees.ofNodup input.program definitionNamesNodup) }

/-- No operation of the `Array` table is mapped by the Clight1 bodies of a selection of kinds of the
Nat arithmetic (`NatArithRun.selectedFunctions`): its canonical name is the source name of no kind
(`NatArithRun.selectedFunctions_eq_none`, by kernel reduction over the operations and the
kinds). -/
theorem selectedFunctions_arrayOp (selected : List NatArithClight.Kind)
    (op : Source.Model.ArrayOp) : NatArithRun.selectedFunctions selected op.name = none :=
  NatArithRun.selectedFunctions_eq_none (fun kind => by cases op <;> cases kind <;> decide +kernel)
    selected

namespace Closing.Input

variable {input : Input}

/-- No contract lookup of the contract route finds the name of an operation of the `Array` table:
neither a comparison, nor an `ofNat`, `ofInt` or `ofBitVec` conversion (kernel reduction over the
operations). -/
theorem contractSources_arrayOp (op : Source.Model.ArrayOp) :
    (Contract.NatComparison.ofSource? op.name).isNone &&
      (Contract.OfNat.ofSource? op.name).isNone && (Contract.OfNat.intOfSource? op.name).isNone &&
      (Contract.OfNat.ofIntSource? op.name).isNone &&
      (Contract.OfBitVec.ofBitVecSource? op.name).isNone = true := by
  cases op <;> decide +kernel

/--
**The body of a declaration with contract calls and reads of the `Array` table runs under the joint
tie at every framed ghost.**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body, links `links` of header
rows none of which names an operation of the table (`unlinked`), a selection `selection` of
contracts whose slices are in `input.program` (`sliced`), a ghost `ghost` with the frame law
(`framed`), a runtime with the `lean_is_scalar` layer (`isScalar`) that includes the contracts of
the registry (`contracts`) and of `arrayEntries` (`arrays`) at `ghost`, a program whose definitions
at the identifiers of the C names of the operations of the table are their callees (`defines`) and
that defines no operation of the table other than the reads (`changes`), a declaration whose
name is no name of an operation of the table (`notArray`), and a further function map `extra`
whose typed calls of the modeled externs refine under the joint tie (`extraRuns`) and that maps no
name of an operation of the table (`extraUnmapped`): if the body `input.code` is certified over
the generated callee of the declaration at `runtime` and `projectionIds` for the top-half
primitives with the partial applications at the arities of the declaration and the function map
`input.contractFunctionsTied links selection false intIds` joined with `extra` (`CalleeBodyReady`),
and passes `ContractLine.check excluded` for some list `excluded`, then every terminating run of
the body at the source model with the `Array` calls with the calls of the declaration closed,
entered with arguments of the parameter types, is a `ClightCallRunAt` of `input.function` under
`MpzTied ghost entry ∧ RouteTie (StringsDefined input.program)`.
-/
theorem CalleeEntryReady.contractArrayCallRunAt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (unlinked : ∀ op : Source.Model.ArrayOp, links.lookup op.name = none)
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {entry : BlockAllocation} {ghost : MpzGhost}
    (framed : ghost.Framed)
    (contracts : ContractLayer.IncludesOf Contract.layerRegistry runtime ghost)
    (arrays : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ input.program.input.definitions →
            fundef = Tactic.Certify.ArrayCall.callee op)
    (changes :
      Tactic.Certify.ArrayCall.definesOps (fun op => !Tactic.Certify.ArrayCall.keptOp op)
        input.program = false)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {extra : Name → Option Clight.Function}
    (extraRuns : CallsRefineAt (fun allocation state memory =>
        MpzTied ghost entry allocation state memory ∧
          RouteTie (StringsDefined input.program) allocation state memory)
      input.program runtime projectionIds [input.declaration] extra Source.Model.prims.call)
    (extraUnmapped : ∀ op : Source.Model.ArrayOp, extra op.name = none)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => (input.contractFunctionsTied links selection false intIds name).or
          (extra name))
        (ready.callee body input.program runtime) input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped input.declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            (Source.Model.prims.withArrayCalls.closeCalls [input.declaration]))
          input.declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec
          (CertiLean.Runtime.model
            (Source.Model.prims.withArrayCalls.closeCalls [input.declaration]))
          .empty entryState input.code (.returned result bodyState) →
      ClightCallRunAt (fun allocation state memory =>
          MpzTied ghost entry allocation state memory ∧
            RouteTie (StringsDefined input.program) allocation state memory)
        input.program runtime projectionIds input.function
        (GeneratedValueType · input.declaration.type) arguments state
        (Source.Model.leave state bodyState) result := by
  have own : (input.contractFunctionsTied links selection false intIds
      input.declaration.name).or (extra input.declaration.name) = some input.function := by
    change (((input.functions input.declaration.name).or _).or _).or _ = _
    rw [show input.functions input.declaration.name = some input.function from ite_eq_left rfl,
      Option.some_or, Option.some_or, Option.some_or]
  have keeps := (framed.keeps projectionIds entry).and
    (Tactic.Certify.ArrayCall.RouteTie.keeps (StringsDefined input.program) projectionIds)
  have unmapped (op : Source.Model.ArrayOp) :
      (input.contractFunctionsTied links selection false intIds op.name).or (extra op.name) =
        none := by
    obtain ⟨⟨⟨⟨comparison, ofNat⟩, intOfNat⟩, ofInt⟩, ofBitVec⟩ := by
      simpa only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] using
        contractSources_arrayOp op
    simp only [contractFunctionsTied, contractFunctions, Contract.NatComparison.functions,
      Contract.OfNat.functions, Contract.OfNat.ofIntFunctions,
      Contract.OfBitVec.ofBitVecFunctions, Bool.cond_true, Bool.cond_false, comparison, ofNat,
      intOfNat, ofInt, ofBitVec, Option.filter_none, Option.map_none,
      (ready.functions_unmapped notArray).2 op, unlinked op, extraUnmapped op, Option.or_none]
  have contractRuns := ready.contractPrimitivesRefineAt_of links linked isScalar
    (contracts.mono Contract.mem_layerRegistry_of_mem_registry) sliced
    (intSelected := false) (intIds := intIds)
    (good := fun allocation state memory => MpzTied ghost entry allocation state memory ∧
      RouteTie (StringsDefined input.program) allocation state memory)
    (fun _ _ _ _ _ relation tied preserved =>
      (MpzTied.of_preservesExistingBlocks framed relation tied.1 (BlockAllocation.Extends.refl _)
        preserved).2)
    (fun _ _ _ _ _ _ relation tied extension preserved =>
      keeps.preserve tied relation extension preserved)
    fun selected => nomatch selected
  have primitiveRuns := CallsRefineAt.orCalls (others := fun _ => none)
    (extra := Source.Model.ArrayOp.table.Call) (contractRuns.or extraRuns)
    (CallsRefineAt.of_eq_none fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    fun _ _ _ _ _ ⟨op, named, _⟩ => named ▸ unmapped op
  simp only [Option.or_none] at primitiveRuns
  have bodies :
      BodiesRefineAtEntries _ input.program runtime projectionIds [input.declaration]
        (Source.Model.prims.withArrayCalls.withPartialApply
          (GlobalInfo.ofDecls [input.declaration]))
        (fun name => (input.contractFunctionsTied links selection false intIds name).or
          (extra name)) :=
    ReadyCallee.bodiesRefineAt_withArrayCalls (certified := input.programCertificate)
      (primitives := Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      rfl
      (fun d member => by
        rw [List.mem_singleton] at member
        subst member
        exact ⟨⟨ready.callee body input.program runtime, rfl, rfl, own, bodyReady⟩⟩)
      (fun d member code value => by
        rw [List.mem_singleton] at member
        subst member
        cases value.symm.trans ready.value
        exact line)
      keeps fun _ closed _ _ =>
        TableCallsRefineAt.of_kept arrays defines closed changes (fun tied => tied.2.1)
          fun defined _ _ _ tied => (tied.2.2 defined).1
  have length : ∀ d ∈ [input.declaration], ∀ function,
      (input.contractFunctionsTied links selection false intIds d.name).or (extra d.name) =
          some function →
        (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length :=
    fun d member function mapped => by
      rw [List.mem_singleton] at member
      subst member
      cases Option.some.inj (own.symm.trans mapped)
      exact ready.parameters_length
  have outside :
      ∀ name arguments state finalState result,
        Source.Model.prims.withArrayCalls.call name arguments state finalState result →
          ∀ d ∈ [input.declaration], d.name ≠ name := by
    rintro name _ _ _ _ (call | ⟨op, rfl, -⟩) d member named
    · exact ready.undeclared d member (named ▸ Source.Model.Prim.mem_primNames call)
    · rw [List.mem_singleton] at member
      subst member
      exact notArray (named ▸ List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op))
  have entries := callsRefineEntriesAt_closeCalls
    (primitives := Source.Model.prims.withArrayCalls)
    (CallsRefineWith.entries (run := ClightCallRunAt _ input.program runtime projectionIds)
      outside primitiveRuns)
    length bodies
  intro arguments state entryState result bodyState typed bound execution
  exact ClightCallRunAt.allArguments (bindParams_length_eq_of_some bound) ready.parameters_length
    (bodies (Source.Model.prims.withArrayCalls.closeCalls [input.declaration]).call
      (fun _ _ _ _ _ call => call)
      (CallsRefineWith.ofEntries (run := ClightCallRunAt _ input.program runtime projectionIds)
        (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRunAt.allArguments length filtered ran)
        length entries)
      entries input.declaration (List.mem_singleton_self _)
      input.code ready.value input.function own arguments state entryState result bodyState typed
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withArrayCalls.withPartialApply
            (GlobalInfo.ofDecls [input.declaration])))
        (Source.Model.prims.withArrayCalls.closeCalls [input.declaration]).call _ _ _).symm.trans
          bound)
      execution)

/-- `CalleeEntryReady.contractArrayCallRunAt` at the runtime `contractArrayRuntimeOver base ghost`
over every base runtime `base` with the `lean_is_scalar` layer (`isScalar`), at the projection
identifiers `projectionIds`, at every ghost `MpzGhost.withWord entry entryHeap` (with the frame
law, `MpzGhost.withWord_framed`), which includes the contracts of the registry, of `arrayEntries`
and of `Contract.NatArith.family` (`ContractLayer.includesOf_union`), when the definitions of the
program at the operations are the externals of the table (`ArrayCallees.Externals`, which gives
`defines` by `ArrayCallees.Externals.defines`), with the further map of the Clight1 bodies of a
selection `natSelected` of kinds of the Nat arithmetic without `.mod` (`noMod`) whose slices are
in the program (`natSliced`): their calls refine under the joint tie
(`NatArithRun.callsRefineAt_selected_and` with `ArrayCall.RouteTieAt.allocateMPZ`) and map no
operation of the table (`selectedFunctions_arrayOp`). The body map is
`input.contractFunctionsNat links selection false intIds natSelected`; at `natSelected = []` the
body has no Nat arithmetic. The body refines (`ArrayContractCallRefinesAt`). -/
theorem CalleeEntryReady.contractArrayCallRefinesAt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (unlinked : ∀ op : Source.Model.ArrayOp, links.lookup op.name = none)
    {base : Runtime.Interface} (isScalar : IsScalarRuntimeLayer.Includes base)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (changes :
      Tactic.Certify.ArrayCall.definesOps (fun op => !Tactic.Certify.ArrayCall.keptOp op)
        input.program = false)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (noMod : NatArithClight.Kind.mod ∉ natSelected)
    (bodyReady :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CalleeBodyReady input.programCertificate input.program
          (contractArrayRuntimeOver base (MpzGhost.withWord entry entryHeap)) projectionIds
          [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          (input.contractFunctionsNat links selection false intIds natSelected)
          (ready.callee body input.program
            (contractArrayRuntimeOver base (MpzGhost.withWord entry entryHeap)))
          input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ArrayContractCallRefinesAt input.program base projectionIds input.function input.declaration
      input.code :=
  fun entry entryHeap =>
    have union := ContractLayer.includesOf_union
      (Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries)
      base (MpzGhost.withWord entry entryHeap)
    have contracts : ContractLayer.IncludesOf Contract.layerRegistry
        (contractArrayRuntimeOver base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap) :=
      union.mono fun _ member => List.mem_append_left _ (List.mem_append_left _ member)
    have isScalar : IsScalarRuntimeLayer.Includes
        (contractArrayRuntimeOver base (MpzGhost.withWord entry entryHeap)) :=
      isScalar.lift _
    ready.contractArrayCallRunAt body links linked unlinked isScalar sliced
      (MpzGhost.withWord_framed entry entryHeap) contracts
      (union.mono fun _ member => List.mem_append_left _ (List.mem_append_right _ member))
      externals.defines changes notArray (entry := entry)
      (NatArithRun.callsRefineAt_selected_and
        (Tactic.Certify.ArrayCall.RouteTie.keeps (StringsDefined input.program)
          projectionIds).preserve
        (fun n _ _ _ _ _ _ relation tie extension preserved =>
          Tactic.Certify.ArrayCall.RouteTieAt.allocateMPZ n tie relation preserved extension)
        isScalar (contracts.mono Contract.mem_layerRegistry_of_mem_registry)
        (union.mono fun _ member => List.mem_append_right _ member) noMod natSliced
        fun d member kind _ =>
          ready.canonical_ne (f := (NatArithRun.kindOp kind).source)
            (by cases kind <;> decide +kernel) d member)
      (selectedFunctions_arrayOp natSelected) (bodyReady entry entryHeap) line

/-- `CalleeEntryReady.contractArrayCallRefinesAt` over `dispatcher program` at `dispatcherIds`
(its `lean_is_scalar` layer by `dataRuntimeIncludes_dispatcher`): `ArrayContractCallRefines`. -/
theorem CalleeEntryReady.contractArrayCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (unlinked : ∀ op : Source.Model.ArrayOp, links.lookup op.name = none)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (changes :
      Tactic.Certify.ArrayCall.definesOps (fun op => !Tactic.Certify.ArrayCall.keptOp op)
        input.program = false)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (noMod : NatArithClight.Kind.mod ∉ natSelected)
    (bodyReady :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CalleeBodyReady input.programCertificate input.program
          (contractArrayRuntime input.program (MpzGhost.withWord entry entryHeap)) dispatcherIds
          [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          (input.contractFunctionsNat links selection false intIds natSelected)
          (ready.callee body input.program
            (contractArrayRuntime input.program (MpzGhost.withWord entry entryHeap)))
          input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ArrayContractCallRefines input.program input.function input.declaration input.code :=
  ready.contractArrayCallRefinesAt body links linked unlinked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced externals changes notArray
    natSliced noMod bodyReady line

end Closing.Input

end CertiLean.EndToEnd
