/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.Counted
import CertiLean.Runtime.Contract.Closing

/-!
# The contract route with count steps, closed

The closing theorems of the contract route (Runtime/Contract/Closing.lean) at the bodies of
`CalleeBodyReadyWith.countedFramedLocatedRecursive_at` (Runtime/Contract/Counted.lean): the bodies
certified at `counted = true` that pass `ContractLine.checkCounted`, with nonpersistent
increments. Their runs hold under `WithCounts 0 (MpzTied ghost entry)`: the tie of the ghost and
the counts of every heap object (`CountsReady 0`, stuck counts accepted).

* `MpzGhost.withCounts_withWord`: at the caller's own world, the premise of the claim is the
  counts of the caller (`CountsReady 0`).
* `ClightCallRunAt.withCounts_true_iff`, `CallsRefineAt.withCounts_true_iff`: under the counts
  alone, the runs and call relations are `CountedClightCallRun` and `CountedCallsRefine`.
  `CallsRefineAt.of_eq_none`: calls of names without a function impose nothing.
* `CalleeEntryReady.countedPrimitivesRefineAt_of`: the primitive calls of the contract route
  without `Int.ofNat` refine under `WithCounts headroom good` for every headroom and every `good`
  with the tie and the law `TieKeeps.preserve` (`CalleeEntryReady.contractPrimitivesRefineAt_of`:
  each keeps every existing block, so it keeps the counts). Its instances:
  `CalleeEntryReady.countedPrimitivesRefineAt` at `WithCounts 0 (MpzTied ghost entry)` and
  `CalleeEntryReady.countedPrimitivesRefineAt_fact` at the tie joined to a fact of the source state.
* `CalleeEntryReady.countedBodiesRefineAt`: the body of the declaration refines under it, as a
  module of one declaration (`countedFramedLocatedRecursive_at`,
  `ClightCallRunAt.of_locatedRecursive`; the counts reach the entry of the callee by
  `CountsReady.of_bindParams`).
* `CalleeEntryReady.countedCallRunAt_linked`: the body with the calls of the declaration closed
  runs under the contracts at every framed ghost; the claim `CountedContractCallRefines` of such a
  body, `CalleeEntryReady.countedContractCallRefines_linked`, is proved with the counted contract
  routes with `Int.ofNat`, as their instance without it.

All results are operational refinement statements (claim level (1)) for every program.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- At the caller's own world `entry` and heap, the tie of `MpzGhost.withWord entry state.heap`
holds (`MpzGhost.withWord_mpzTied`), so `WithCounts 0` of it is the counts of the caller. -/
theorem MpzGhost.withCounts_withWord {entry : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (counts : CountsReady 0 entry state memory) :
    WithCounts 0 (MpzTied (MpzGhost.withWord entry state.heap) entry) entry state memory :=
  ⟨counts, MpzGhost.withWord_mpzTied entry state memory⟩

/-- `ClightCallRunAt` under the counts at `headroom` alone (`WithCounts headroom` of the predicate
that always holds) is `CountedClightCallRun` from `headroom` to `headroom`. -/
theorem ClightCallRunAt.withCounts_true_iff {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    {headroom : Nat} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value} :
    ClightCallRunAt (WithCounts headroom fun _ _ _ => True) program runtime projectionIds function
        resultTyped arguments state finalState result ↔
      CountedClightCallRun program runtime projectionIds function resultTyped headroom headroom
        arguments state finalState result := by
  constructor
  · intro run reserved allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary relation counts valid related casted
    obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        ⟨finalCounts, _⟩, valueRelated, typed⟩ :=
      run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
        temporary relation ⟨counts, trivial⟩ valid related casted
    exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      finalCounts, valueRelated, typed⟩
  · intro run reserved allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary relation ready valid related casted
    obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        finalCounts, valueRelated, typed⟩ :=
      run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
        temporary relation ready.1 valid related casted
    exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      ⟨finalCounts, trivial⟩, valueRelated, typed⟩

/-- `CallsRefineAt` under the counts at `headroom` alone is `CountedCallsRefine` at `headroom`
(`ClightCallRunAt.withCounts_true_iff` at every mapped call). -/
theorem CallsRefineAt.withCounts_true_iff {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {functions : Lean.Name → Option Clight.Function}
    {headroom : Nat}
    {calls :
      Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop} :
    CallsRefineAt (WithCounts headroom fun _ _ _ => True) program runtime projectionIds P
        functions calls ↔
      CountedCallsRefine program runtime projectionIds P functions headroom calls := by
  simp only [CallsRefineAt, CallsRefineAtBy, ModuleCallRunAt, ModuleCallRunAtBy, ModuleCallRunWith,
    CountedCallsRefine, ClightCallRunAt.withCounts_true_iff]

/-- A call relation none of whose calls names a function of `functions` is `CallsRefineAt good`
over `functions` at every predicate `good`. -/
theorem CallsRefineAt.of_eq_none
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {functions : Lean.Name → Option Clight.Function}
    {calls :
      Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (unmapped : ∀ name arguments state finalState result,
      calls name arguments state finalState result → functions name = none) :
    CallsRefineAt good program runtime projectionIds P functions calls := by
  intro name arguments state finalState result call function mapped
  rw [unmapped name arguments state finalState result call.2] at mapped
  cases mapped

end CertiLean.CompCert.V318.Concrete.Runtime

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

/--
`ContractCallRefines` under the counts: the Clight function `function` of the checked program
`program` refines the impure LCNF body `code` of the declaration `declaration` with its calls
closed under the contracts at the runtime `contractRuntime program entry entryHeap` of every entry
world `entry` and entry heap `entryHeap`: every terminating run of `code` entered with arguments of
the parameter types, bound in the frame `Source.Model.enter state`, to `result` in `bodyState` is
a `ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))` of
`function` from `state` to `Source.Model.leave state bodyState` with `result` of the generated
type of the result type of `declaration`: from every caller world that extends `entry`, whose
memory the ghost ties to the source heap of the caller and holds the count of every heap object in
a writable count word (`CountsReady 0`, stuck counts accepted), to such a world. At the caller's
own world and heap the premise is the counts (`MpzGhost.withCounts_withWord`).
-/
def CountedContractCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration])) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      (contractRuntime program entry entryHeap) dispatcherIds function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

namespace Closing

namespace Input

variable {input : Input}

/-- The primitive calls of the contract route without `Int.ofNat` (`intSelected = false`) refine
under `WithCounts headroom good`, for every headroom and every predicate `good` that gives the tie
of `ghost` at every memory that keeps every existing block (`tied`) and survives a step that keeps
the source state and every existing block (`preserve`, the law `TieKeeps.preserve`):
`CalleeEntryReady.contractPrimitivesRefineAt_of`, where each call keeps the counts as it keeps every
existing block at the same source state (`CountsReady.preserveTarget`). A predicate of the source
state alone joined to the tie, as the fact of a run with decrements, has both laws. -/
theorem CalleeEntryReady.countedPrimitivesRefineAt_of (ready : input.CalleeEntryReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {ghost : MpzGhost} {headroom : Nat}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (tied :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → memory.PreservesExistingBlocks laterMemory →
            ghost.Ties allocation state.heap laterMemory)
    (preserve :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        good allocation state memory →
          AllocationStateRelation projectionIds reserved allocation state memory →
            allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
              good laterAllocation state laterMemory) :
    CallsRefineAt (WithCounts headroom good) input.program
      (ContractLayer.extend runtime ghost) projectionIds [input.declaration]
      (input.contractFunctionsTied links selection false intIds) Source.Model.prims.call :=
  ready.contractPrimitivesRefineAt_of links linked isScalar sliced
    (fun _ _ _ _ _ relation both preserved => tied relation both.2 preserved)
    (fun _ _ _ _ _ _ relation both extension preserved =>
      ⟨both.1.preserveTarget relation extension preserved,
        preserve both.2 relation extension preserved⟩)
    fun unselected => nomatch unselected

/-- The primitive calls of the contract route without `Int.ofNat` (`intSelected = false`) refine
under `WithCounts 0 (MpzTied ghost entry)`: `CalleeEntryReady.countedPrimitivesRefineAt_of`, with
the tie of `MpzTied.of_preservesExistingBlocks` and the law `TieKeeps.preserve` of the frame law. -/
theorem CalleeEntryReady.countedPrimitivesRefineAt (ready : input.CalleeEntryReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {entry : BlockAllocation} {ghost : MpzGhost}
    (framed : ghost.Framed) :
    CallsRefineAt (WithCounts 0 (MpzTied ghost entry)) input.program
      (ContractLayer.extend runtime ghost) projectionIds [input.declaration]
      (input.contractFunctionsTied links selection false intIds) Source.Model.prims.call :=
  ready.countedPrimitivesRefineAt_of links linked isScalar sliced
    (fun _ _ _ _ _ relation tiedNow preserved =>
      (MpzTied.of_preservesExistingBlocks framed relation tiedNow (BlockAllocation.Extends.refl _)
        preserved).2)
    (framed.keeps projectionIds entry).preserve

/-- The primitive calls of the contract route without `Int.ofNat` refine under the counts at every
headroom, a fact `fact` of the source state and the tie `MpzTied ghost entry`:
`CalleeEntryReady.countedPrimitivesRefineAt_of`, where a call keeps the source state, so `fact`,
and the tie as in `CalleeEntryReady.countedPrimitivesRefineAt`. -/
theorem CalleeEntryReady.countedPrimitivesRefineAt_fact (ready : input.CalleeEntryReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {entry : BlockAllocation} {ghost : MpzGhost}
    (framed : ghost.Framed) (headroom : Nat) (fact : CertiLean.Runtime.State → Prop) :
    CallsRefineAt (WithCounts headroom fun allocation state memory =>
        fact state ∧ MpzTied ghost entry allocation state memory) input.program
      (ContractLayer.extend runtime ghost) projectionIds [input.declaration]
      (input.contractFunctionsTied links selection false intIds) Source.Model.prims.call :=
  ready.countedPrimitivesRefineAt_of links linked isScalar sliced
    (fun _ _ _ _ _ relation both preserved =>
      (MpzTied.of_preservesExistingBlocks framed relation both.2 (BlockAllocation.Extends.refl _)
        preserved).2)
    fun _ _ _ _ _ _ both relation extension preserved =>
      ⟨both.1, (framed.keeps projectionIds entry).preserve both.2 relation extension preserved⟩

/--
**The bodies of a module with count steps refine under the counts and the tie.**

For a checked program assembled from `certified` (`checkedProgramInput`), a module `P` each of
whose declarations has a generated callee emitted in the context of `resolved`, whose lowered
function `functions` maps its name to, with a body certified at `counted = true`
(`CalleeBodyReadyAt … true []`, `callees`) that passes `ContractLine.checkCounted excluded
checked` (`lines`), and a ghost with the frame law: the bodies of `P` refine under
`WithCounts 0 (MpzTied ghost entry)` in both argument forms (`BodiesRefineAtEntries`). The body
simulation is `CalleeBodyReadyWith.countedFramedLocatedRecursive_at` at the laws of the tie
(`MpzGhost.Framed.keeps`, `.keepsIncrementZero`, `.keepsReplaceStore`,
`.keepsPreserveTarget`); the call is `ClightCallRunAt.of_locatedRecursive`: the counts reach the
entry of the callee (`CountsReady.of_bindParams`) and so does the tie
(`MpzTied.of_preservesExistingBlocks`). A body may call a declaration of `P`.
`Closing.Input.CalleeEntryReady.countedBodiesRefineAt` is the module of one declaration.
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost.Framed.countedBodiesRefineAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
          true [] callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCounted excluded checked code = true) :
    BodiesRefineAtEntries (WithCounts 0 (MpzTied ghost entry)) program runtime projectionIds P
      primitives functions := by
  intro R closed refined entries d member code value function mapped arguments state boundState
    result
    bodyState typed bound execution
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, bodyReady⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  have boundHeap : boundState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  exact
    ClightCallRunAt.of_locatedRecursive callee (primitives := { primitives with call := R })
      (fun _ _ _ _ _ _ _ _ =>
        CalleeBodyReadyWith.countedFramedLocatedRecursive_at checkedProgramInput baseContext_eq
          (fun _ _ _ _ _ called =>
            Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called))
          (framed.keeps projectionIds entry) (framed.keepsIncrementZero entry)
          (framed.keepsReplaceStore entry) (framed.keepsPreserveTarget entry) refined entries
          (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed) bodyReady
          (lines _ member _ callee.value)
          callee.returnTypesReady
          (StaticValues.placed_nil _ (fun _ => .erased) _ _ _) (fun _ static => nomatch static)
          (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
          (fun _ cell => nomatch cell))
      ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
        bound)
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      (fun _ _ _ _ _ relation both extension preserved => by
        obtain ⟨entryExtension, ties⟩ :=
          both.2.of_preservesExistingBlocks framed relation extension preserved
        exact ⟨both.1.of_bindParams relation bound extension preserved, entryExtension,
          boundHeap ▸ ties⟩)
      execution fun _ _ both => both

/--
**The body of a declaration with count steps refines under the counts and the tie, as a module of
one declaration.**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body, a function map that
maps the declaration to `input.function` and a ghost with the frame law: if the body `input.code`
is certified at `counted = true` (`CalleeBodyReadyAt … true []`) and passes
`ContractLine.checkCounted`, the declaration alone is a module whose body refines under
`WithCounts 0 (MpzTied ghost entry)` in both argument forms (`BodiesRefineAtEntries`):
`MpzGhost.Framed.countedBodiesRefineAt`
at the module `[input.declaration]` and the callee of the input.
-/
theorem CalleeEntryReady.countedBodiesRefineAt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (own : functions input.declaration.name = some input.function)
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program runtime projectionIds
        [input.declaration] primitives functions (ready.callee body input.program runtime) true []
        input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    BodiesRefineAtEntries (WithCounts 0 (MpzTied ghost entry)) input.program runtime projectionIds
      [input.declaration] primitives functions :=
  framed.countedBodiesRefineAt rfl
    (fun _ member => by
      rw [List.mem_singleton] at member
      subst member
      exact ⟨ready.callee body input.program runtime, rfl, rfl, own, bodyReady⟩)
    fun _ member _ value => by
      rw [List.mem_singleton] at member
      subst member
      cases value.symm.trans ready.value
      exact line

/--
**The body of a declaration with count steps runs under the counts and the tie at every framed
ghost, linked with header-row and conversion functions, the comparisons and the calls of a further
map (claim level 1 under the contract scope).**

`CalleeEntryReady.contractCallRunAt_with` without `Int.ofNat` at the bodies certified at
`counted = true` that pass `ContractLine.checkCounted`: if the typed primitive calls refine over a
map `extra` under `WithCounts 0 (MpzTied ghost entry)` (`extraRefined`) and the body is certified
over `input.contractFunctionsTied links selection false intIds` and, at the other names, `extra`,
every terminating run of the body with the calls of the declaration closed, entered with arguments
of the parameter types, is a `ClightCallRunAt (WithCounts 0 (MpzTied ghost entry))` of
`input.function` over `ContractLayer.extend runtime ghost`. The body is
`CalleeEntryReady.countedBodiesRefineAt`, the primitive calls
`CalleeEntryReady.countedPrimitivesRefineAt` joined with `extraRefined` (`CallsRefineAt.or`), the
knot `CalleeEntryReady.closedCallRunAt`. `countedCallRunAt_linked` is it at the map of no name.
-/
theorem CalleeEntryReady.countedCallRunAt_with (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {entry : BlockAllocation} {ghost : MpzGhost}
    (framed : ghost.Framed) {extra : Name → Option Clight.Function}
    (extraRefined :
      CallsRefineAt (WithCounts 0 (MpzTied ghost entry)) input.program
        (ContractLayer.extend runtime ghost) projectionIds [input.declaration] extra
        Source.Model.prims.call)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program
        (ContractLayer.extend runtime ghost) projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => (input.contractFunctionsTied links selection false intIds name).or
          (extra name))
        (ready.callee body input.program (ContractLayer.extend runtime ghost)) true [] input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped input.declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration]))
          input.declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration])) .empty
          entryState input.code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 (MpzTied ghost entry)) input.program
        (ContractLayer.extend runtime ghost) projectionIds input.function
        (GeneratedValueType · input.declaration.type) arguments state
        (Source.Model.leave state bodyState) result := by
  have own : (input.contractFunctionsTied links selection false intIds
      input.declaration.name).or (extra input.declaration.name) = some input.function := by
    change (((input.functions input.declaration.name).or _).or _).or _ = _
    rw [show input.functions input.declaration.name = some input.function from ite_eq_left rfl,
      Option.some_or, Option.some_or, Option.some_or]
  exact ready.closedCallRunAt own
    ((ready.countedPrimitivesRefineAt links linked isScalar sliced framed).or extraRefined)
    (ready.countedBodiesRefineAt body own framed (entry := entry) bodyReady line)

/--
**The body of a declaration with count steps runs under the counts and the tie at every framed
ghost, linked with header-row and conversion functions and the comparisons (claim level 1 under
the contract scope).**

`CalleeEntryReady.countedCallRunAt_with` at the map `extra` of no name: every terminating run of
the body with the calls of the declaration closed, entered with arguments of the parameter types,
is a `ClightCallRunAt (WithCounts 0 (MpzTied ghost entry))` of `input.function` over
`ContractLayer.extend runtime ghost`.
-/
theorem CalleeEntryReady.countedCallRunAt_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {entry : BlockAllocation} {ghost : MpzGhost}
    (framed : ghost.Framed)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program
        (ContractLayer.extend runtime ghost) projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsTied links selection false intIds)
        (ready.callee body input.program (ContractLayer.extend runtime ghost)) true [] input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped input.declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration]))
          input.declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration])) .empty
          entryState input.code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 (MpzTied ghost entry)) input.program
        (ContractLayer.extend runtime ghost) projectionIds input.function
        (GeneratedValueType · input.declaration.type) arguments state
        (Source.Model.leave state bodyState) result :=
  ready.countedCallRunAt_with body links linked isScalar sliced framed (extra := fun _ => none)
    (fun _ _ _ _ _ _ _ mapped => nomatch mapped) (by simpa only [Option.or_none] using bodyReady)
    line

end Input

end Closing

end CertiLean.EndToEnd
