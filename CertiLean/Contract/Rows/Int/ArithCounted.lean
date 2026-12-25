/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Rows.Int.ArithClosing
import CertiLean.Contract.Rows.Int.Remainder
import CertiLean.Contract.Rows.Nat.ArithCounted
import CertiLean.Contract.Rows.Int.OfNatCounted

/-!
# The call runs of the `Int` arithmetic of `lean.h` under the counts of the heap

`IntArithRun.clightCallRunAt` and `IntRemainder.intRemainder_clightCallRunAt` relate a call of an
operation of the `Int` arithmetic to its source step under every invariant that the call keeps
and that grows with the fresh MPZ object of a large result. This module gives the instances at the
invariant of the counted route, `WithCounts 0 (MpzTied ghost entry)` at every ghost `ghost` of the
route at `entry` (`MpzGhost.Route`), where the remainders `lean_int_mod` and `lean_int_emod` run as
well. The theorems with the suffix `Route` hold at every such ghost; the ones without it are their
instances at `MpzGhost.withWord entry entryHeap` (`MpzGhost.withWord_route`):

* `prim_arguments`: a source step of an operation of `Contract.IntArith` has two arguments.
* `clightCallRunAt_withCountsRoute`: a source step of an operation whose steps build their result
  has a `ClightCallRunAt` of every function that returns its value (`ReturnsEval`), for every
  `headroom` with room above the count 1: `NatArithRun.withCounts_keeps` and
  `NatArithRun.withCounts_growsObject` at the MPZ object of an `Int` (`Source.Model.intObject`).
* `withCountsCallRunAt_retainingRoute`: at `headroom = 0`, a source step of every operation of
  `Contract.IntArith` has a `ClightCallRunAt` of every function that returns its value on the
  built pairs and retains its first argument on the others: the retained result keeps the counts
  (`NatArithRun.countsReady_retained`) and the tie (`NatRemainder.MpzCounted.retainedKeeps`).
* `SliceCore.withCountsCallRunAtRoute` and `callsRefineAt_selected_withCountsRoute`: in every
  program with the program facts of each kind of a selection (`SliceCore`), the remainders
  included, the calls of the selection refine under that invariant.
* `CountedIntArithCallRefines`,
  `Closing.Input.CalleeEntryReady.countedIntArithCallRefines_withInt` and
  `Closing.Input.CalleeEntryReady.countedIntArithCallRefines_linked`: a body with count steps and
  calls of the `Int` arithmetic of `lean.h`, with or without calls of `Int.ofNat`, refines under
  the counts and the tie (`CalleeEntryReady.countedCallRunAt_withInt`).

It holds for every program, every operation, every selection of kinds and every function with
these runs.
-/

namespace CertiLean.Tactic.Header.IntArithRun

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.IntArithClight (Kind Division)
open CertiLean.Source.Model (IntSmall intObject)
open CertiLean.Tactic.Header.IntArithBig
open CertiLean.Tactic.Header.NatArithRun (withCounts_keeps withCounts_growsObject
  countsReady_retained mpzTied_reads)

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- A source step of an operation of `Contract.IntArith` has two arguments: the operation of the
source table is defined on two `Int`s only (`Source.Model.IntOp.eval`), and the arguments
represent them (`Source.Model.Prim.intArith_inv`). -/
theorem prim_arguments (op : Contract.IntArith) {vs : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : Source.Model.Prim op.intOp.name vs state finalState result) :
    ∃ va vb, vs = [va, vb] := by
  obtain ⟨is, i, reps, evaluation, -⟩ := Source.Model.Prim.intArith_inv step
  obtain ⟨a, b, rfl⟩ : ∃ a b, is = [a, b] := by
    rcases is with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · cases op <;> simp [Contract.IntArith.intOp, Source.Model.IntOp.eval] at evaluation
    · cases op <;> simp [Contract.IntArith.intOp, Source.Model.IntOp.eval] at evaluation
    · exact ⟨a, b, rfl⟩
    · cases op <;> simp [Contract.IntArith.intOp, Source.Model.IntOp.eval] at evaluation
  cases reps with
  | cons _ rest =>
      cases rest with
      | cons _ rest =>
          cases rest
          exact ⟨_, _, rfl⟩

/--
**A call of the `Int` arithmetic refines its source step under the counts of the heap.** For every
operation `op` of the source table whose steps build their result (`kept`) and every function that
returns the value of `op` on every list of `Int`s that the ghost of the route reads (`returns`), a
source step of `op` has a `ClightCallRunAt` of the function at the invariant
`WithCounts headroom (MpzTied ghost entry)` at every ghost `ghost` of the route at
`entry` (`MpzGhost.Route`), for every `headroom`
with room above the count 1 of a fresh object (`room`, which holds at `headroom = 0`).
-/
theorem clightCallRunAt_withCountsRoute {op : Source.Model.IntOp}
    (kept : ∀ vs, op.retained? vs = none) {function : Clight.Function} {ghost : MpzGhost}
    {entry : BlockAllocation} [route : ghost.Route entry]
    (returns : ReturnsEval program runtime ghost op function)
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {vs : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim op.name vs state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (WithCounts headroom (MpzTied ghost entry))
      program runtime projectionIds function resultTyped vs state finalState result :=
  clightCallRunAt kept returns
    (fun _ _ _ _ relation both preserved =>
      mpzTied_reads Contract.IntArith.family relation both.2 preserved)
    withCounts_keeps (fun i _ allocates => withCounts_growsObject
      (object := CertiLean.Source.Model.intObject i) room rfl rfl allocates) step
    typed

/-- `clightCallRunAt_withCountsRoute` at the ghost `MpzGhost.withWord entry entryHeap`
(the instance `MpzGhost.withWord_route entry entryHeap`). -/
theorem clightCallRunAt_withCounts {op : Source.Model.IntOp} (kept : ∀ vs, op.retained? vs = none)
    {function : Clight.Function} {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    (returns : ReturnsEval program runtime (MpzGhost.withWord entry entryHeap) op function)
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {vs : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim op.name vs state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (WithCounts headroom (MpzTied (MpzGhost.withWord entry entryHeap) entry))
      program runtime projectionIds function resultTyped vs state finalState result :=
  clightCallRunAt_withCountsRoute kept returns room step typed

/--
**A call of an operation of `Contract.IntArith` that may retain its first argument refines its
source step under the counts of the heap.** For every operation `op` and every function that
returns `op.apply a b` on every built pair that the ghost of the route reads (`returns`) and its
first argument itself by the tagged zero (`retains`), a source step of `op` has a
`ClightCallRunAt` of the function at the invariant
`WithCounts 0 (MpzTied ghost entry)` at every ghost `ghost` of the route at `entry`
(`MpzGhost.Route`): the built result as in
`clightCallRunAt_withCountsRoute`, the retained one by `NatRemainder.MpzCounted.intRetainedReads`,
`NatRemainder.MpzCounted.retainedKeeps` (the tie) and `NatArithRun.countsReady_retained` (the
counts).
-/
theorem withCountsCallRunAt_retainingRoute (op : Contract.IntArith) {function : Clight.Function}
    {ghost : MpzGhost}
    {entry : BlockAllocation} [route : ghost.Route entry]
    (returns : ∀ ⦃x y : Value⦄ ⦃a b : Int⦄ (memory : Memory.State), op.effect x y = .built →
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.IntArith.family.Admits ghost later ∧
          ghost.intOf later x = some a ∧
          ghost.intOf later y = some b) →
        CallReturnsInt program runtime ghost function [x, y] memory
          (op.apply a b))
    (retains : IntRemainder.IntRetainsApply program runtime ghost
      function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim op.intOp.name [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (WithCounts 0 (MpzTied ghost entry)) program
      runtime projectionIds function resultTyped [va, vb] state finalState result :=
  have framed := route.framed
  IntRemainder.intRemainder_clightCallRunAt op returns retains
    (fun _ _ _ _ relation both preserved =>
      mpzTied_reads Contract.IntArith.family relation both.2 preserved)
    withCounts_keeps (fun i _ allocates => withCounts_growsObject
      (object := CertiLean.Source.Model.intObject i) (by decide) rfl rfl allocates)
    (fun _ _ isHeap rep _ _ _ _ relation both preserved => by
      cases isHeap
      exact NatRemainder.MpzCounted.intRetainedReads framed rep relation
        (NatRemainder.MpzCounted.of_countsReady both.2 both.1) preserved
        (mpzTied_reads Contract.IntArith.family relation both.2 preserved).1)
    (fun _ isHeap increment _ _ _ _ _ _ _ relation both extension same body kept agrees _ _ => by
      cases isHeap
      exact ⟨countsReady_retained increment relation both.1 same body kept agrees,
        (NatRemainder.MpzCounted.retainedKeeps framed increment relation
          (NatRemainder.MpzCounted.of_countsReady both.2 both.1) extension body kept agrees).1⟩)
    step typed

/-- `withCountsCallRunAt_retainingRoute` at the ghost `MpzGhost.withWord entry entryHeap`
(the instance `MpzGhost.withWord_route entry entryHeap`). -/
theorem withCountsCallRunAt_retaining (op : Contract.IntArith) {function : Clight.Function}
    {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    (returns : ∀ ⦃x y : Value⦄ ⦃a b : Int⦄ (memory : Memory.State), op.effect x y = .built →
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.IntArith.family.Admits (MpzGhost.withWord entry entryHeap) later ∧
          (MpzGhost.withWord entry entryHeap).intOf later x = some a ∧
          (MpzGhost.withWord entry entryHeap).intOf later y = some b) →
        CallReturnsInt program runtime (MpzGhost.withWord entry entryHeap) function [x, y] memory
          (op.apply a b))
    (retains : IntRemainder.IntRetainsApply program runtime (MpzGhost.withWord entry entryHeap)
      function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim op.intOp.name [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      runtime projectionIds function resultTyped [va, vb] state finalState result :=
  withCountsCallRunAt_retainingRoute op returns retains step typed

/--
**A call of a kind refines its source step under the counts of the heap, from the program
facts.** In every program with the program facts of `kind` (`SliceCore`), at every runtime that
includes the adapted `lean_is_scalar`, the contracts of the layer and the contracts of
`Contract.IntArith.family` at the route ghost, a source step of the extern of `kind` has a
`ClightCallRunAt` of its Clight1 body at the LP64 identifiers at the invariant
`WithCounts 0 (MpzTied ghost entry)` at every ghost `ghost` of the route at `entry`
(`MpzGhost.Route`): a kind that builds its result
by `clightCallRunAt_withCountsRoute` at `Slice.returnsEval`, and a remainder by
`withCountsCallRunAt_retainingRoute` at `IntArithBig.DivisionTargets.callReturn` and
`IntRemainder.intRemainder_retainsApply` at the call targets of `SliceCore.divisionTargets`.
-/
theorem SliceCore.withCountsCallRunAtRoute {kind : Kind} (slice : SliceCore program kind)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry]
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime
      ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {vs : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim (intOp kind).name vs state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (WithCounts 0 (MpzTied ghost entry)) program
      runtime projectionIds (lp64Function kind) resultTyped vs state finalState result := by
  have framed := route.framed
  cases builds : kind.builds
  · obtain ⟨op, rfl, remainder⟩ : ∃ op, kind = .division op ∧ op.quotient = false := by
      rcases kind with _ | _ | op
      · simp [IntArithClight.Kind.builds] at builds
      · simp [IntArithClight.Kind.builds] at builds
      · exact ⟨op, rfl, builds⟩
    obtain ⟨va, vb, rfl⟩ := prim_arguments op.contract step
    have targets := slice.divisionTargets layer
    exact withCountsCallRunAt_retainingRoute op.contract
      (fun _ _ _ _ memory built reads =>
        targets.callReturn (divisionNames_nodup op) isScalar contracts framed built memory reads)
      (IntRemainder.intRemainder_retainsApply op remainder (divisionNames_nodup op)
        targets.isScalarTarget targets.bigTarget isScalar contracts)
      step typed
  · exact clightCallRunAt_withCountsRoute (retained?_intOp kind builds)
      (Slice.returnsEval { toSliceCore := slice, builds } isScalar layer contracts framed)
      (by decide) step typed

/-- `SliceCore.withCountsCallRunAtRoute` at the ghost `MpzGhost.withWord entry entryHeap`
(the instance `MpzGhost.withWord_route entry entryHeap`). -/
theorem SliceCore.withCountsCallRunAt {kind : Kind} (slice : SliceCore program kind)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {entry : BlockAllocation}
    {entryHeap : CertiLean.Runtime.Heap}
    (layer : ContractLayer.Includes runtime (MpzGhost.withWord entry entryHeap))
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime
      (MpzGhost.withWord entry entryHeap))
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {vs : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim (intOp kind).name vs state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      runtime projectionIds (lp64Function kind) resultTyped vs state finalState result :=
  slice.withCountsCallRunAtRoute isScalar layer contracts step typed

/--
**The calls of a selection refine under the counts of the heap.** For every list `selected` of
kinds, the remainders `lean_int_mod` and `lean_int_emod` included, in every program with the
program facts of each kind of `selected` (`sliced`), at every runtime that includes the adapted
`lean_is_scalar` (`isScalar`), the contracts of the layer (`layer`) and the contracts of
`Contract.IntArith.family` (`contracts`) at the route ghost, and for every module `P` that
declares no name whose canonical name is the extern of the source operation of a kind of
`selected` (`undeclared`), the typed calls of the modeled externs (`Source.Model.prim`) refine
over `selectedFunctions selected` under
`WithCounts 0 (MpzTied ghost entry)` at every ghost `ghost` of the route at `entry`
(`MpzGhost.Route`; `CallsRefineAt`):
`callsRefineAt_prim_of` at `SliceCore.withCountsCallRunAtRoute` for each kind.
-/
theorem callsRefineAt_selected_withCountsRoute {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry] {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost)
    (contracts :
      ContractLayer.IncludesOf Contract.IntArith.family.entries runtime
        ghost) :
    ∀ {selected : List Kind},
      (∀ kind ∈ selected, SliceCore program kind) →
      (∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (intOp kind).name) →
      CallsRefineAt (WithCounts 0 (MpzTied ghost entry))
        program runtime projectionIds P (selectedFunctions selected) Source.Model.prim :=
  fun sliced undeclared => NatArithRun.callsRefineAt_selectedMap fun kind selected =>
    callsRefineAt_prim_of
      (fun step typed => (sliced kind selected).withCountsCallRunAtRoute isScalar layer contracts
        step typed)
      fun d member => undeclared d member kind selected

/-- `callsRefineAt_selected_withCountsRoute` at the ghost `MpzGhost.withWord entry entryHeap`
(the instance `MpzGhost.withWord_route entry entryHeap`). -/
theorem callsRefineAt_selected_withCounts {entry : BlockAllocation}
    {entryHeap : CertiLean.Runtime.Heap} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime (MpzGhost.withWord entry entryHeap))
    (contracts :
      ContractLayer.IncludesOf Contract.IntArith.family.entries runtime
        (MpzGhost.withWord entry entryHeap)) :
    ∀ {selected : List Kind},
      (∀ kind ∈ selected, SliceCore program kind) →
      (∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (intOp kind).name) →
      CallsRefineAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
        program runtime projectionIds P (selectedFunctions selected) Source.Model.prim :=
  callsRefineAt_selected_withCountsRoute isScalar layer contracts

end CertiLean.Tactic.Header.IntArithRun

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/--
`IntArithCallRefines` under the counts: the Clight function `function` of the checked program
`program` refines the impure LCNF body `code` of the declaration `declaration` with its calls
closed under the contracts and the `Int` arithmetic of `lean.h` at the runtime
`intArithRuntime program entry entryHeap` of every entry world `entry` and entry heap
`entryHeap`: every terminating run of `code` entered with arguments of the parameter types, bound
in the frame `Source.Model.enter state`, to `result` in `bodyState` is a
`ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))` of `function`
from `state` to `Source.Model.leave state bodyState` with `result` of the generated type of the
result type of `declaration`.
-/
def CountedIntArithCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration])) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      (intArithRuntime program entry entryHeap) dispatcherIds function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

namespace Closing.Input

variable {input : Input}

/--
**The body of a declaration with count steps, calls of the `Int` arithmetic of `lean.h` and calls
of `Int.ofNat` refines under the counts and the tie (compiler IR → C refinement under the contract scope and
the contracts of `Contract.IntArith.family`).**

For every selection `intSelected` of `Int.ofNat` whose slice is in `input.program` when selected
(`intSliced`) and every list `arithSelected` of kinds, the remainders included, whose program
facts are in `input.program` (`arithSliced`, `IntArithRun.SliceCore`): if for every entry world
and entry heap the body `input.code` is certified at `counted = true` over `intArithRuntime` and
the function map `input.contractFunctionsInt links selection intSelected intIds arithSelected`
(`bodyReady`) and passes `ContractLine.checkCounted`, the Clight function `input.function` refines
the body (`CountedIntArithCallRefines`), every fresh MPZ object of `Int.ofNat` with its count. It
is `CalleeEntryReady.countedCallRunAt_withInt` at the base runtime
`IntArithRun.extend (dispatcher input.program) ghost`, whose further calls are
`IntArithRun.callsRefineAt_selected_withCounts`.
-/
theorem CalleeEntryReady.countedIntArithCallRefines_withInt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReadyAt input.programCertificate input.program
        (intArithRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsInt links selection intSelected intIds arithSelected)
        (ready.callee body input.program (intArithRuntime input.program entry entryHeap)) true []
        input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    CountedIntArithCallRefines input.program input.function input.declaration input.code := by
  intro entry entryHeap
  have lifted : IsScalarRuntimeLayer.Includes
      (IntArithRun.extend (dispatcher input.program) (MpzGhost.withWord entry entryHeap)) :=
    (dataRuntimeIncludes_dispatcher input.program).isScalar.lift _
  have contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries
      (intArithRuntime input.program entry entryHeap) (MpzGhost.withWord entry entryHeap) :=
    ⟨fun call => by
      cases call with
      | entry member external_eq trace_eq rule =>
          exact Or.inl (Or.inr (.entry member external_eq trace_eq rule))⟩
  exact ready.countedCallRunAt_withInt body links linked lifted sliced intSliced
    (IntArithRun.callsRefineAt_selected_withCounts (lifted.lift _)
      (ContractLayer.includes_extend _ _) contracts arithSliced fun d member kind _ =>
        ready.canonical_ne (f := (IntArithRun.intOp kind).name)
          (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel) d member)
    (bodyReady entry entryHeap) line

/--
**The body of a declaration with count steps and calls of the `Int` arithmetic of `lean.h`
refines under the counts and the tie (compiler IR → C refinement under the contract scope and the contracts of
`Contract.IntArith.family`).**

For every list `arithSelected` of kinds, the remainders included, whose program facts are in
`input.program` (`arithSliced`, `IntArithRun.SliceCore`): if for every entry world and entry heap
the body `input.code` is certified at `counted = true` over `intArithRuntime` and the function map
`input.contractFunctionsInt links selection false intIds arithSelected` (`bodyReady`) and passes
`ContractLine.checkCounted`, the Clight function `input.function` refines the body
(`CountedIntArithCallRefines`): `CalleeEntryReady.countedIntArithCallRefines_withInt` without
`Int.ofNat`.
-/
theorem CalleeEntryReady.countedIntArithCallRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReadyAt input.programCertificate input.program
        (intArithRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctionsInt links selection false intIds arithSelected)
        (ready.callee body input.program (intArithRuntime input.program entry entryHeap)) true []
        input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    CountedIntArithCallRefines input.program input.function input.declaration input.code :=
  ready.countedIntArithCallRefines_withInt body links linked sliced (intSelected := false)
    (fun unselected => nomatch unselected) arithSliced bodyReady line

end Closing.Input

end CertiLean.EndToEnd
