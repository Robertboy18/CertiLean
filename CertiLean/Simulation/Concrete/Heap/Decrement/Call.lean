/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ReleaseCascade
public import CertiLean.Simulation.Concrete.Heap.Run

/-!
# `lean_dec` and `lean_dec_ref` calls of the reference-count layer

The counted step of a nonpersistent single decrement `dec x 1 c false none`, as `LCNF.EmitC`
emits it (`emitDec` asserts `n == 1`), lowered to the external `lean_dec` (`c = true`) or
`lean_dec_ref` (`c = false`) declaration of the runtime header, under any runtime that includes the
reference-count layer (`RefCountRuntimeLayer.Includes`), whose rules are `Call.taggedDec` and
`Call.heapDec`:

* `OwnershipDecrement.singleCall_lowering`: the emitted statement is the void call of the
  `lean_dec` or `lean_dec_ref` designator on the local of `x`, and the designator lowers to the
  header identifier `OwnershipDecrement.selectedIdentifier header c none`;
* `OwnershipDecrementExecution.selectedExternal_eq`: the external payload that the header
  declaration resolves to is `RefCountRuntimeLayer.unaryExternal` of `lean_dec` or `lean_dec_ref`;
* `DecrementKept x`: a state where an object of `x` at a final count (single-threaded or
  thread-shared `1`) is a constructor whose object fields the source release keeps alive; it holds
  wherever the count is not final, so at a positive floor of `CountsAbove`
  (`DecrementKept.of_countsAbove`), and at a `PairCell` with a field count above 1
  (`DecrementKept.of_pairCell`).
* `DecrementReady x cells`: a state where an object of `x` at a final count is either such a
  constructor or of single-threaded count `1` with a `ReleaseReadyExcept cells` worklist, so that
  its release may free fields whose count reaches zero; the held-out `cells` are reuse cells whose
  references to the objects the release reaches are not counted, and at the default `cells := []`
  the worklist is `ReleaseReady`; with the flags `closures`, `bigs` and `scalars` (default `false`)
  the release may also reach closures, big numbers, and strings, scalar arrays, files and
  locks. `DecrementKept x` gives it (`DecrementKept.decrementReady`), and so do owned locals
  `OwnedLocalsReady` of which `x` is one (`DecrementReady.of_ownedLocalsReady`).
* `LocatedEntryRelation.countedDecCallRecursive`: the step at `CountedLocatedRecursiveWith`, at
  every result relation, headroom, frame and pair of facts, when every state of the fact is
  `DecrementReady x cells` (`live`), for every list `cells`; the object at the address of `x` is
  found by the source release.
  A tagged scalar takes `Call.taggedDec` (`lean_dec` only, since `lean_dec_ref` of a tagged value
  is not emitted: `ReferenceDecrement` has no such case) and keeps the state. An uncounted object
  (`m_rc = 0`) takes `Call.heapDec` with `DecRefRuntimeLayer.Release.persistent`, and a stuck one
  (`m_rc` at or below `LEAN_RC_STICKY_DROP`) `Call.heapDec` with the cold release
  `ColdRelease.retained`; both keep the memory, and the source release keeps the state
  (`SynchronousRelease.decrementNonfinal_of_not_final`). A single-threaded object above `1` takes
  `Call.heapDec` with `DecRefRuntimeLayer.Release.decrement`, the store of `rc - 1`, and a
  thread-shared one above `1` `Call.heapDec` with `ColdRelease.counted`, the store of `rc + 1`
  (`exists_nonfinalDecrementStep`). A constructor at a final count takes `Call.heapDec` with
  `DecRefRuntimeLayer.Release.cold`, whose `ColdRelease.released` drops the fields and frees the
  block (`exists_finalReleaseStep_of_keptFields`); the freed block is no source address after the
  release and no reserved block of the caller. Any other object of a final count whose release frees
  only objects of the kinds of the loop takes `Call.heapDec` with `DecRefRuntimeLayer.Release.cold`,
  whose `ColdRelease.released` runs the deletion loop of `lean_del_core` over every object whose
  count reaches zero (`GeneratedFunctionStateRelation.exists_coldRelease`); that loop is the
  external contract `RefCountRuntimeLayer.ColdRelease`, not a verified C++ implementation.

`DecrementReadyAt x allocation source memory closures cells` is `DecrementReady x cells` with a
third case: an object of `x` at a final count may be a big number (`Payload.mpz`) whose block, when
its address is below `allocation.sourceNext`, has the header of a big number (`MpzHeader`); it reads
the world and the target memory, so an entry premise `extra` may give it.
`DecrementFreesAt x allocation source memory closures` is weaker (`DecrementReadyAt.frees`): it asks
the kinds of the objects that the release may free (`ReleaseKinds`) and no bound on their counts, at
every final count, single-threaded or thread-shared.
`LocatedEntryRelation.countedDecCallAtRecursiveWith` is the step at such states: the big number
takes `Call.heapDec` with `DecRefRuntimeLayer.Release.cold`, whose deletion loop frees the block
with `lean_del_core` (`exists_finalReleaseStep_of_mpz`). `countedDecCallRecursiveWith` is its case
at the states that are `DecrementReady x` (`DecrementReady.readyAt`, `DecrementReadyAt.frees`).

All results are operational refinement statements (compiler IR → C refinement).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
On the LP64 context, the statement emitted for `dec x 1 check false none`, when `x` is emitted as
the Surface-C local `name` of type `surfaceType`, is the void call of the `lean_dec`
(`check = true`) or `lean_dec_ref` (`check = false`) designator on that local; under the decrement
declarations `header` of the runtime header the designator lowers, without setup and without
changing the lowering state, to the header identifier `selectedIdentifier header check none` at
the type `void (lean_object *)`.
-/
theorem _root_.CertiLean.EmitC.OwnershipDecrement.singleCall_lowering
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    {directContext : Direct.Context} {objectId : FVarId} {check : Bool} {name : String}
    {surfaceType : Surface.CType} {statement : Surface.Statement}
    (localEmission : directContext.local objectId = .ok (.local name surfaceType))
    (emission : Direct.emitDecrement directContext objectId 1 check none = .ok statement)
    (loweringState : ToClight.State) :
    statement =
        .expression
          (.call
            (Direct.runtimeFunctionWithPrototype (OwnershipDecrement.singleOperation check)
              .void Direct.objectParameterTypes)
            [.local name surfaceType] .void) ∧
      (ToClight.lowerExpr LP64ClightContext.context
          (Direct.runtimeFunctionWithPrototype (OwnershipDecrement.singleOperation check)
            .void Direct.objectParameterTypes)).run loweringState =
        .ok
          ({ setup := [],
             value :=
              .variable (OwnershipDecrement.selectedIdentifier header check none)
                (.function (OwnershipDecrement.clightParameters LP64ClightContext.context none)
                  .void Clight.defaultCallingConvention) },
            loweringState) := by
  simp only [Direct.emitDecrement, localEmission, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at emission
  cases emission
  refine ⟨by cases check <;> rfl, ?_⟩
  have typeLowering :
      ToClight.ofType LP64ClightContext.context
          (.function .void Direct.objectParameterTypes) =
        .ok (.function (OwnershipDecrement.clightParameters LP64ClightContext.context none)
          .void Clight.defaultCallingConvention) := by
    simp [Direct.objectParameterTypes, OwnershipDecrement.clightParameters,
      Delete.clightParameters, ToClight.ofType, ToClight.ofTypes,
      CertiLean.EmitC.RuntimeHeaderClight.ofType_leanObjectPointer, Bind.bind, Pure.pure,
      Except.bind, Except.pure]
  have identifierResolved :
      LP64ClightContext.context.identifier (OwnershipDecrement.singleOperation check) =
        some (OwnershipDecrement.selectedIdentifier header check none) :=
    OwnershipDecrement.selectedIdentifier_eq header check none
  simpa [Direct.runtimeFunctionWithPrototype, ToClight.decayArray, Clight.Expr.typeOf] using
    ToClight.lower_global_expression LP64ClightContext.context loweringState
      (OwnershipDecrement.singleOperation check)
      (.function .void Direct.objectParameterTypes)
      (OwnershipDecrement.selectedIdentifier header check none)
      (.function (OwnershipDecrement.clightParameters LP64ClightContext.context none)
        .void Clight.defaultCallingConvention) identifierResolved typeLowering

/--
The external payload of the header declaration that a single decrement `dec x 1 check false none`
calls is the one-argument `void` payload of `lean_dec` (`check = true`) or `lean_dec_ref`
(`check = false`), the payloads of the reference-count rules `Call.taggedDec` and `Call.heapDec`.
-/
theorem _root_.CertiLean.EmitC.OwnershipDecrementExecution.selectedExternal_eq
    (check : Bool) :
    (OwnershipDecrementExecution.selectedExternalCertificate LP64ClightContext.context check
        none).external =
      RefCountRuntimeLayer.unaryExternal LP64ClightContext.context
        (OwnershipDecrement.singleOperation check) := by
  cases check <;> rfl

/--
`DecrementKept objectId source`: when `source` binds `objectId` to a heap object at a final count
(single-threaded or thread-shared `1`), the object is a constructor whose object fields the source
release keeps alive (`KeptFields`). These are the states at which the final `dec` of `objectId`
has a counted step (`LocatedEntryRelation.countedDecCallRecursive`): the cold release of the
constructor drops its fields and frees its block, and no field reaches count zero. A state at
which `objectId` is tagged, unbound, or names an object at a count that is not final is
`DecrementKept objectId`, so a positive floor of `CountsAbove` gives it
(`DecrementKept.of_countsAbove`), as does a `PairCell` whose field count is above 1
(`DecrementKept.of_pairCell`).
-/
def DecrementKept (objectId : FVarId) (source : Runtime.State) : Prop :=
  ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
    source.read objectId = some (.heap address) → source.heap address = some object →
      object.header.references.Final →
        ∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes ∧
            CertiLean.Runtime.KeptFields source objectFields

/-- At a positive floor of `CountsAbove`, the count of the object of `objectId` is single-threaded
and above `1`, so not final: the fact `HeapInvariant shapes ∧ CountsAbove floor` of
`CountedBodyReady.countedFramedLocatedRecursive` at a `dec x` with `0 < floor x` is
`DecrementKept x`. -/
theorem DecrementKept.of_countsAbove {floor : FVarId → Nat} {objectId : FVarId}
    {source : Runtime.State} (above : CountsAbove floor source) (positive : 0 < floor objectId) :
    DecrementKept objectId source := by
  intro address object read lookup final
  obtain ⟨found, references, foundLookup, single, gt⟩ := above objectId address positive read
  obtain rfl := Option.some.inj (foundLookup.symm.trans lookup)
  rw [single] at final
  cases final
  omega

/-- At a `PairCell` whose field count is above `1`, the object of `objectId` is a constructor of
count `1` whose object fields the release keeps alive (`PairCell.keptFields`). -/
theorem DecrementKept.of_pairCell {objectId fieldId : FVarId} {fieldCount : Nat}
    {source : Runtime.State}
    (cell : CertiLean.Runtime.PairCell objectId fieldId fieldCount source)
    (fieldCount_gt : 1 < fieldCount) : DecrementKept objectId source := by
  intro address object read lookup _
  obtain ⟨found, objectFields, usizeFields, scalarBytes, foundLookup, _, payload, kept, _⟩ :=
    cell.keptFields fieldCount_gt address read
  obtain rfl := Option.some.inj (foundLookup.symm.trans lookup)
  exact ⟨objectFields, usizeFields, scalarBytes, payload, kept⟩

/--
`DecrementReady objectId source closures cells bigs scalars`: when `source` binds `objectId` to
a heap object at a final count (single-threaded or thread-shared `1`), either the object is a
constructor whose object fields the source release keeps alive (`KeptFields`), or its count is
single-threaded `1` and its worklist `[.heap address]` is `ReleaseReadyExcept cells ... closures`
(every object that the release reaches is outside `cells` and is uncounted or a single-threaded
constructor, or when `closures = true` a closure, whose count covers the references to it from the
worklist and from the objects outside `cells`), so that the release may free the fields whose
count reaches zero.
The held-out `cells` are reuse cells, which still name their fields until they are freed.
With the flags `bigs` and `scalars` the release may also reach big numbers, and strings,
scalar arrays, files and locks (`ReleaseReadyExcept cells ... closures bigs scalars`). The
three flags default to `false`; at the default `cells := []` the worklist is `ReleaseReady`
(`ReleaseReadyExcept.nil_iff`). These are the states at which the final `dec` of `objectId` has a
counted step (`LocatedEntryRelation.countedDecCallRecursive`). `DecrementKept objectId` gives it
(`DecrementKept.decrementReady`), and so does `OwnedLocalsReady` with `objectId` owned
(`DecrementReady.of_ownedLocalsReady`).
-/
def DecrementReady (objectId : FVarId) (source : Runtime.State) (closures : Bool := false)
    (cells : List CertiLean.Runtime.Address := []) (bigs scalars : Bool := false) : Prop :=
  ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
    source.read objectId = some (.heap address) → source.heap address = some object →
      object.header.references.Final →
        (∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes ∧
            CertiLean.Runtime.KeptFields source objectFields) ∨
          (object.header.references = .singleThreaded 1 ∧
            CertiLean.Runtime.ReleaseReadyExcept cells source [.heap address] closures bigs
              scalars)

/-- A state that is `DecrementKept objectId` is `DecrementReady objectId`. -/
theorem DecrementKept.decrementReady {objectId : FVarId} {source : Runtime.State}
    (kept : DecrementKept objectId source) : DecrementReady objectId source :=
  fun read lookup final => .inl (kept read lookup final)

/-- Owned locals that are `OwnedLocalsReady` are `DecrementReady`, at every value of the flags
`closures`, `bigs` and `scalars`: the object of an owned local is single-threaded or saturated,
a saturated count is never final, so at a final count it has count `1`, and its worklist is
`ReleaseReady` (`LocalsReady.releaseReady`). -/
theorem DecrementReady.of_ownedLocalsReady {closures bigs scalars : Bool}
    {owned borrowed : List FVarId} {objectId : FVarId} {source : Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures bigs scalars)
    (member : objectId ∈ owned) : DecrementReady objectId source closures [] bigs scalars := by
  intro address object read lookup final
  obtain ⟨found, foundLookup, counted⟩ := ready.singleOrStuck member read
  obtain rfl := Option.some.inj (foundLookup.symm.trans lookup)
  obtain stuck | ⟨references, single⟩ := counted
  · rw [stuck] at final
    cases final
  rw [single] at final
  cases final
  exact .inr ⟨single,
    CertiLean.Runtime.ReleaseReadyExcept.nil_iff.mpr (ready.1.releaseReady member read)⟩

/-- A state with `CountsAbove floor` is `DecrementReady objectId` when `0 < floor objectId`: the
object of `objectId` has a single-threaded count above `floor objectId`, which is not final. -/
theorem DecrementReady.of_countsAbove {floor : FVarId → Nat} {objectId : FVarId}
    {source : Runtime.State} (above : CountsAbove floor source)
    (positive : 0 < floor objectId) : DecrementReady objectId source :=
  DecrementKept.decrementReady (DecrementKept.of_countsAbove above positive)

/--
`DecrementReady objectId` at the world `allocation` and the target memory `memory`, with a third
case: an object of `objectId` at a final count may also be a big number (`Payload.mpz`) whose
block, when its address is below `allocation.sourceNext`, has the header of a big number
(`MpzHeader`), which the deletion loop of `lean_dec_ref_cold` frees with `lean_del_core`. With the
flag `bigs` (default `false`) the release of an object of count 1 may also reach big numbers
(`ReleaseReadyExcept cells source [.heap address] closures bigs`), and then every big number of the
heap has its header (`MpzHeaders`); with the flag `scalars` (default `false`) it may also reach
strings, scalar arrays, files and locks (`ReleaseReadyExcept ... closures bigs scalars`),
whose headers, with the word of a plain class at byte 8 of a file and a lock, the
counted step asks of its entry premise. These are the states at which the final `dec` of
`objectId` has a counted step through `lean_dec` or `lean_dec_ref`
(`LocatedEntryRelation.countedDecCallAtRecursiveWith`).
-/
def DecrementReadyAt (objectId : FVarId) (allocation : BlockAllocation) (source : Runtime.State)
    (memory : Memory.State) (closures : Bool := false)
    (cells : List CertiLean.Runtime.Address := []) (bigs : Bool := false)
    (scalars : Bool := false) : Prop :=
  ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
    source.read objectId = some (.heap address) → source.heap address = some object →
      object.header.references.Final →
        (∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes ∧
            CertiLean.Runtime.KeptFields source objectFields) ∨
          (object.header.references = .singleThreaded 1 ∧
            CertiLean.Runtime.ReleaseReadyExcept cells source [.heap address] closures bigs
                scalars ∧
              (bigs = true → MpzHeaders allocation source memory)) ∨
          ((∃ value, object.payload = .mpz value) ∧
            (address < allocation.sourceNext → MpzHeader memory (allocation.embedding address)))

/-- A state that is `DecrementReady objectId` is `DecrementReadyAt objectId` at every world and
target memory, at the same flags, when with `bigs = true` every big number of the heap has its
header (`headers`, which at the default `bigs := false` is `nofun`). -/
theorem DecrementReady.readyAt {objectId : FVarId} {source : Runtime.State}
    {closures bigs scalars : Bool} {cells : List CertiLean.Runtime.Address}
    (ready : DecrementReady objectId source closures cells bigs scalars)
    (allocation : BlockAllocation) (memory : Memory.State)
    (headers : bigs = true → MpzHeaders allocation source memory := by nofun) :
    DecrementReadyAt objectId allocation source memory closures cells bigs scalars :=
  fun read lookup final =>
    (ready read lookup final).imp_right fun released => .inl ⟨released.1, released.2, headers⟩

/--
`DecrementFreesAt objectId allocation source memory closures bigs scalars containers` is weaker
than `DecrementReadyAt` in the case of an object of count 1 (`DecrementReadyAt.frees`): at every
final count it asks only that the objects its release may free are of kinds that the deletion loop
frees (`ReleaseKindsAt`), with no bound on their counts, since the source decrement of the step says
that the release ends. With the flags `closures`, `bigs` and `scalars` (default `false`) the release
may also free closures, big numbers, and strings, scalar arrays and external objects of plain
classes. With `bigs` every big number of the heap then
has its header (`MpzHeaders`); the counted step asks the blocks of the closures and the headers of
the others of its entry premise. With the flag `containers` (default `false`) the release may also
free arrays, thunks and references, and those of the heap have their words at their blocks
(`ContainersHeld`). The final `dec` of `objectId` has a counted step through `lean_dec` or
`lean_dec_ref` at these states (`LocatedEntryRelation.countedDecCallAtRecursiveWith`).
-/
def DecrementFreesAt (objectId : FVarId) (allocation : BlockAllocation) (source : Runtime.State)
    (memory : Memory.State) (closures bigs scalars containers : Bool := false) : Prop :=
  ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
    source.read objectId = some (.heap address) → source.heap address = some object →
      object.header.references.Final →
        (∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes ∧
            CertiLean.Runtime.KeptFields source objectFields) ∨
          (ReleaseKindsAt allocation source memory [.heap address] closures bigs scalars
              containers ∧
            (bigs = true → MpzHeaders allocation source memory)) ∨
          ((∃ value, object.payload = .mpz value) ∧
            (address < allocation.sourceNext → MpzHeader memory (allocation.embedding address)))

/-- A local that is `DecrementReadyAt` is `DecrementFreesAt` at the same flags, for every list
`cells` of held-out reuse cells: the bounds on the counts give the kinds
(`ReleaseReadyExcept.kinds`). -/
theorem DecrementReadyAt.frees {objectId : FVarId} {allocation : BlockAllocation}
    {source : Runtime.State} {memory : Memory.State} {closures bigs scalars : Bool}
    {cells : List CertiLean.Runtime.Address}
    (ready : DecrementReadyAt objectId allocation source memory closures cells bigs scalars) :
    DecrementFreesAt objectId allocation source memory closures bigs scalars :=
  fun read lookup final =>
    (ready read lookup final).imp_right <| Or.imp_left fun ⟨_, released, headers⟩ =>
      ⟨released.kinds, headers⟩

/-- An object of a final count that a local which is `DecrementFreesAt` reads, at a world and memory
related to the state, is one that the final `lean_dec` frees alone (`Freeable`), or one whose
release frees only objects of the kinds of the deletion loop; at `bigs = true` the big numbers of
the heap have their headers in that case. -/
theorem DecrementFreesAt.freeable {objectId : FVarId} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {source : Runtime.State}
    {memory : Memory.State} {closures bigs scalars containers : Bool}
    {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (ready : DecrementFreesAt objectId allocation source memory closures bigs scalars containers)
    (read : source.read objectId = some (.heap address))
    (lookup : source.heap address = some object) (final : object.header.references.Final) :
    (∃ heapFields, Freeable allocation source memory heapFields address object) ∨
      ReleaseKindsAt allocation source memory [.heap address] closures bigs scalars
          containers ∧
        (bigs = true → MpzHeaders allocation source memory) := by
  rcases ready read lookup final with
    ⟨objectFields, usizeFields, scalarBytes, payload, kept⟩ | released | ⟨big, header⟩
  · exact .inl ⟨_, .inl ⟨objectFields, usizeFields, scalarBytes, payload, kept, Nat.le_refl _⟩⟩
  · exact .inr released
  · exact .inl ⟨0, .inr ⟨big, header (relation.heapAddressBelow lookup)⟩⟩

namespace LocatedEntryRelation

section CountedDecCallAtRecursiveWith

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/-- The checked decrement needs the laws for changing a count and releasing an object
only if the source operand can be a heap pointer. On tagged inputs `lean_dec` leaves memory
alone. This distinction lets a pending constructor retain its partial readback while the
compiler discards the box of a small scalar. -/
theorem countedDecCallGuarded
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {objectId : FVarId}
    {check : Bool}
    {next : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {closures bigs scalars containers : Bool}
    (live :
      ∀ {allocation : BlockAllocation} {source : Runtime.State} {memory : Memory.State},
        fact source → extra allocation source memory →
          DecrementFreesAt objectId allocation source memory closures bigs scalars containers)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            nextFact later)
    (heapLaws :
      ∀ {source : Runtime.State} {address}, fact source →
        source.read objectId = some (.heap address) → KeepsDecrement extra ∧ KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (closureHeap :
      closures = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra]))
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
      nofun) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 check false none next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, decrementStep, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  have reads : ∀ fvarId, laterState.read fvarId = sourceState.read fvarId :=
    decrementRefinement.decrement_preserves_read decrementStep
  have shape :
      (∃ payload, value = .tagged payload ∧ check = true ∧ laterState = sourceState) ∨
        ∃ address, value = .heap address ∧
          CertiLean.Runtime.SynchronousRelease [.heap address] sourceState [] laterState := by
    cases decrementRefinement.decrement decrementStep with
    | taggedChecked payload => exact .inl ⟨payload, rfl, rfl, rfl⟩
    | genericHeap _ release => exact .inr ⟨_, rfl, release⟩
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have inScope : lexicalEntry.scope.variables objectId := by
    cases lexicalEntry.ready
    assumption
  let read := lexicalEntry.capturedReads.capture inScope valueRead
  obtain
      ⟨decrementStatement, childStatements, decrementEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.nonpersistentDecrement
  have object : ∀ scalar, value ≠ .scalar scalar := by
    rcases shape with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> intro _ equality <;> cases equality
  have objectType : read.sourceSurfaceType = .leanObjectPointer :=
    sourceTyped.surfaceType_of_object valueRead object read.argumentEmission
  obtain ⟨statement_eq, functionLowering⟩ :=
    OwnershipDecrement.singleCall_lowering header read.argumentEmission decrementEmission
      loweringState
  subst statement_eq
  have argumentsLowering :=
    ToClight.lower_single_local_expression_list LP64ClightContext.context loweringState
      read.sourceBinding read.sourceName read.sourceSurfaceType read.sourceBindingLookup
  have key :
      ∃ finalMemory laterAllocation,
        runtime.externalCall
            (OwnershipDecrementExecution.selectedExternalCertificate LP64ClightContext.context
              check none).external
            [read.targetValue] targetMemory runtime.emptyTrace .undefined finalMemory ∧
          allocation.Extends laterAllocation ∧
          LocatedEntryRelation program runtime projectionIds
            directContext lowered.function lowered.stringTable
            functionContinuation loweringState targetLocals targetTemps laterAllocation
            finalMemory sourceJoins laterState next clightTail root ∧
          CountsReady headroom laterAllocation laterState finalMemory ∧
          (∀ reserved : Block → Prop,
            (∀ block, reserved block → targetMemory.validBlock block) →
            allocation.embedding.Avoids reserved →
            targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
          extra laterAllocation laterState finalMemory := by
    have unchanged :
        laterState = sourceState →
          runtime.externalCall
              (OwnershipDecrementExecution.selectedExternalCertificate LP64ClightContext.context
                check none).external
              [read.targetValue] targetMemory runtime.emptyTrace .undefined targetMemory →
          ∃ finalMemory laterAllocation,
            runtime.externalCall
                (OwnershipDecrementExecution.selectedExternalCertificate LP64ClightContext.context
                  check none).external
                [read.targetValue] targetMemory runtime.emptyTrace .undefined finalMemory ∧
              allocation.Extends laterAllocation ∧
              LocatedEntryRelation program runtime projectionIds
                directContext lowered.function lowered.stringTable
                functionContinuation loweringState targetLocals targetTemps laterAllocation
                finalMemory sourceJoins laterState next clightTail root ∧
              CountsReady headroom laterAllocation laterState finalMemory ∧
              (∀ reserved : Block → Prop,
                (∀ block, reserved block → targetMemory.validBlock block) →
                allocation.embedding.Avoids reserved →
                targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
              extra laterAllocation laterState finalMemory := by
      intro same call
      subst same
      have relation := located.entry.invariant.state
      have preservation := Memory.State.PreservesExistingBlocks.refl targetMemory
      obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
        relation.preserveTarget preservation
      exact
        ⟨targetMemory, laterAllocation, call, extension,
          located.afterDecrement reads (fun _ _ => .refl _ _) relation.callerLocals extension
            preservation laterRelation parentEmission childEmission functionLowering
            argumentsLowering,
          counts.preserveTarget relation.runtime extension preservation,
          fun reserved _ _ => Memory.State.PreservesReservedBlocks.refl reserved targetMemory,
          extraPreserve relation.runtime extension preservation extraHolds⟩
    rcases shape with ⟨payload, rfl, rfl, rfl⟩ | ⟨address, rfl, release⟩
    · have embedded :
          EmbeddedValueRelation allocation.embedding (.tagged payload) read.targetValue :=
        read.valueRelated
      have tagged : read.targetValue = .long (taggedWord payload) :=
        ValueRelation.eq_long_of_tagged embedded.representation
      refine unchanged rfl ?_
      rw [tagged, OwnershipDecrementExecution.selectedExternal_eq]
      exact includes.call (.taggedDec (taggedWord_mod_two payload))
    · obtain ⟨extraDecrement, extraRelease⟩ := heapLaws holds valueRead
      have pointer :
          read.targetValue = .pointer (allocation.embedding address) Offset.zero :=
        (EmbeddedValueRelation.heap_iff.mp read.valueRelated).2
      have external_eq :
          (OwnershipDecrementExecution.selectedExternalCertificate LP64ClightContext.context
              check none).external =
              RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec" ∨
            (OwnershipDecrementExecution.selectedExternalCertificate LP64ClightContext.context
              check none).external =
              RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec_ref" := by
        rw [OwnershipDecrementExecution.selectedExternal_eq]
        cases check
        · exact .inr rfl
        · exact .inl rfl
      obtain ⟨object, lookup⟩ : ∃ object, sourceState.heap address = some object := by
        cases release with
        | tail step _ =>
            cases step with
            | uncounted found _ => exact ⟨_, found⟩
            | nonfinal found _ => exact ⟨_, found⟩
            | final found _ _ => exact ⟨_, found⟩
      obtain ⟨rc, countRead, encodes⟩ := (counts address object lookup).1
      have countAt :
          DecRef.CountAt targetMemory (allocation.embedding address) Offset.zero rc :=
        countRead
      let Call := fun finalMemory =>
        runtime.externalCall
          (OwnershipDecrementExecution.selectedExternalCertificate LP64ClightContext.context
            check none).external
          [read.targetValue] targetMemory runtime.emptyTrace .undefined finalMemory
      by_cases final : object.header.references.Final
      · rcases live holds extraHolds valueRead lookup final with
            ⟨objectFields, usizeFields, scalarBytes, payload, kept⟩ |
              ⟨released, headers⟩ | ⟨⟨big, payload⟩, mpzHeader⟩
        rotate_left
        · have relation := located.entry.invariant.state
          obtain ⟨cascadeMemory, coldRelease, cascadeRelation, cascadeCounts, keeps, agree, frame,
              _, _⟩ :=
            relation.exists_coldRelease counts lookup final released.kinds.1 release
              (fun freed => closureHeap freed extraHolds) headers
              (fun scalar => scalarHeaders scalar extraHolds) released.kinds.2
          have preservation := Memory.State.PreservesExistingBlocks.refl cascadeMemory
          obtain ⟨laterAllocation, extension, _, laterRelation⟩ :=
            cascadeRelation.preserveTarget preservation
          have call : Call cascadeMemory := by
            show runtime.externalCall _ [read.targetValue] targetMemory runtime.emptyTrace
              .undefined cascadeMemory
            rw [pointer]
            rcases final.encodes_eq encodes with rfl | rfl <;>
              exact includes.call
                (.heapDec external_eq (.cold countAt (by decide) (by decide) coldRelease))
          exact
            ⟨cascadeMemory, laterAllocation, call, extension,
              located.afterDecrement reads agree cascadeRelation.callerLocals extension
                preservation laterRelation parentEmission childEmission functionLowering
                argumentsLowering,
              cascadeCounts.preserveTarget cascadeRelation.runtime extension preservation,
              fun reserved _ avoids => frame reserved (relation.runtime.avoidsLive avoids),
              extraPreserve cascadeRelation.runtime extension preservation
                (keeps extra extraDecrement extraRelease extraHolds)⟩
        · obtain ⟨finalMemory, laterAllocation, call, extension, childLocated, laterCounts, _,
              frame, keeps⟩ :=
            exists_finalReleaseStep_of_mpz (Call := Call)
              located counts (CountsAbove.zero sourceState) lookup final payload
              (mpzHeader (located.entry.invariant.state.runtime.heapAddressBelow lookup))
              release
              (fun finalEncodes _ finalCount _ coldRelease => by
                obtain ⟨released, cold, kept, _, _⟩ :=
                  coldRelease targetMemory
                    (Memory.State.PreservesExistingBlocks.refl targetMemory)
                refine ⟨released, ?_, kept⟩
                show runtime.externalCall _ [read.targetValue] targetMemory runtime.emptyTrace
                  .undefined released
                rw [pointer]
                rcases final.encodes_eq finalEncodes with rfl | rfl <;>
                  exact includes.call
                    (.heapDec external_eq (.cold finalCount (by decide) (by decide) cold)))
              parentEmission childEmission functionLowering argumentsLowering
          exact
            ⟨finalMemory, laterAllocation, call, extension, childLocated, laterCounts, frame,
              keeps extra extraRelease extraPreserve extraHolds⟩
        obtain ⟨finalMemory, laterAllocation, call, extension, childLocated, laterCounts, _,
            frame, keeps⟩ :=
          exists_finalReleaseStep_of_keptFields (Call := Call)
            located counts (CountsAbove.zero sourceState) lookup final payload kept release
            (fun finalEncodes _ finalCount _ coldRelease => by
              obtain ⟨released, cold, kept, _, _⟩ :=
                coldRelease targetMemory (Memory.State.PreservesExistingBlocks.refl targetMemory)
              refine ⟨released, ?_, kept⟩
              show runtime.externalCall _ [read.targetValue] targetMemory runtime.emptyTrace
                .undefined released
              rw [pointer]
              rcases final.encodes_eq finalEncodes with rfl | rfl <;>
                exact includes.call
                  (.heapDec external_eq (.cold finalCount (by decide) (by decide) cold)))
            parentEmission childEmission functionLowering argumentsLowering
        exact
          ⟨finalMemory, laterAllocation, call, extension, childLocated, laterCounts, frame,
            keeps extra extraDecrement extraRelease extraPreserve extraHolds⟩
      have step := release.decrementNonfinal_of_not_final lookup final check none
      have nonfinalStep :
          ∀ {rc' : Int32}, rc ≠ 0 → CertiLean.Runtime.RcModel.decRef rc = some rc' →
            (∀ stored,
              targetMemory.store .int32 (allocation.embedding address) 0 (.int rc'.toUInt32) =
                  some stored →
                Call stored) →
            ∃ finalMemory laterAllocation,
              Call finalMemory ∧
                allocation.Extends laterAllocation ∧
                LocatedEntryRelation program runtime projectionIds
                  directContext lowered.function lowered.stringTable
                  functionContinuation loweringState targetLocals targetTemps laterAllocation
                  finalMemory sourceJoins laterState next clightTail root ∧
                CountsReady headroom laterAllocation laterState finalMemory ∧
                (∀ reserved : Block → Prop,
                  (∀ block, reserved block → targetMemory.validBlock block) →
                  allocation.embedding.Avoids reserved →
                  targetMemory.PreservesReservedBlocks reserved finalMemory) ∧
                extra laterAllocation laterState finalMemory :=
        fun nonzero dropped storedCall => by
          obtain ⟨finalMemory, laterAllocation, call, extension, childLocated, laterCounts, frame,
              keeps⟩ :=
            exists_nonfinalDecrementStep (Call := Call) located counts step reads countAt nonzero
              dropped
              (fun _ stored storedEquation =>
                ⟨stored, storedCall stored storedEquation,
                  Memory.State.PreservesExistingBlocks.refl stored⟩)
              parentEmission childEmission functionLowering argumentsLowering
          exact
            ⟨finalMemory, laterAllocation, call, extension, childLocated, laterCounts, frame,
              keeps extra extraDecrement extraPreserve extraHolds⟩
      obtain ⟨references, hreferences⟩ : ∃ references, object.header.references = references :=
        ⟨_, rfl⟩
      rw [hreferences] at encodes final
      cases references with
      | uncounted =>
          have zero : rc = 0 := encodes
          subst zero
          refine unchanged
            (release.eq_of_decrementNonfinal_self lookup (by rw [hreferences]; rfl)
              (by rw [hreferences]; exact final)) ?_
          rw [pointer]
          exact includes.call (.heapDec external_eq (.persistent countAt))
      | singleThreaded references =>
          have notOne : references ≠ 1 := by
            rintro rfl
            exact final .singleThreaded
          obtain ⟨_, value⟩ := encodes
          have above : 1 < rc := by
            rw [Int32.lt_iff_toInt_lt]
            have one : (1 : Int32).toInt = 1 := by decide
            omega
          exact nonfinalStep (by rintro rfl; exact absurd above (by decide))
            (CertiLean.Runtime.RcModel.decRef_of_one_lt above)
            fun stored storedEquation => by
              show runtime.externalCall _ [read.targetValue] targetMemory runtime.emptyTrace
                .undefined stored
              rw [pointer]
              exact includes.call
                (.heapDec external_eq (.decrement_of_lt countAt above storedEquation))
      | multiThreaded references =>
          have notOne : references ≠ 1 := by
            rintro rfl
            exact final .multiThreaded
          obtain ⟨positive, bound, value⟩ := encodes
          have aboveDrop : CertiLean.Runtime.RcModel.LEAN_RC_STICKY_DROP < rc := by
            rw [Int32.lt_iff_toInt_lt, CertiLean.Runtime.RcModel.toInt_LEAN_RC_STICKY_DROP]
            omega
          have belowOne : rc < -1 := by
            rw [Int32.lt_iff_toInt_lt, CertiLean.Runtime.RcModel.toInt_neg_one]
            omega
          have dropped := CertiLean.Runtime.RcModel.decRef_of_live_mt aboveDrop belowOne
          have changed : rc + 1 ≠ rc := by
            intro equal
            have values := congrArg Int32.toInt equal
            rw [CertiLean.Runtime.RcModel.toInt_add_one belowOne] at values
            omega
          exact nonfinalStep (by rintro rfl; exact absurd belowOne (by decide)) dropped
            fun stored storedEquation => by
            show runtime.externalCall _ [read.targetValue] targetMemory runtime.emptyTrace
              .undefined stored
            rw [pointer]
            exact includes.call
              (.heapDec external_eq (.of_decRef countAt dropped (.inr ⟨changed, storedEquation⟩)))
      | stuck =>
          have stopped : CertiLean.Runtime.RcModel.isDropStopped rc = true := encodes
          refine unchanged
            (release.eq_of_decrementNonfinal_self lookup (by rw [hreferences]; rfl)
              (by rw [hreferences]; exact final)) ?_
          rw [pointer]
          exact includes.call
            (.heapDec external_eq
              (.of_decRef countAt (CertiLean.Runtime.RcModel.decRef_of_isDropStopped stopped)
                (.inl ⟨rfl, rfl⟩)))
  obtain ⟨finalMemory, laterAllocation, call, extension, childLocated, laterCounts, callFrame,
      laterExtra⟩ :=
    key
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      laterCounts (transport holds valueRead (decrementRefinement.decrement decrementStep))
      laterExtra (sourceTyped.ofReads reads)
      (rootExtension.trans extension)
      (rootFrame.trans
        (callFrame reserved
          (fun block member => rootFrame.validBlock (reservedValid block member))
          allocationAvoids))
      nextExecution
  have childStatements_eq : childStatements = child.simulation.surfaceStatements :=
    Except.ok.inj (childEmission.symm.trans child.simulation.emission)
  subst childStatements_eq
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        (clightModel program runtime) certified.program targetMemory := by
    rw [← checkedProgramInput]
    exact globalEnvironment program runtime targetMemory
  let selected :=
    OwnershipDecrementExecution.selectedExternalCertificate LP64ClightContext.context check none
  let target :=
    OwnershipDecrementExecution.resolvedDecrementTarget (temps := targetTemps)
      certified header globalLaws (functionClassification program runtime) check none
      (located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
        (functionNames.runtimeIdentifierAbsent (OwnershipDecrement.operation check none)
          (OwnershipDecrement.selectedIdentifier header check none)
          (OwnershipDecrementFunctionNames.generatedNameSeparation check none)
          (OwnershipDecrement.selectedIdentifier_eq header check none))))
  have findFunction :
      (clightModel program runtime).findFunction target.target.functionValue =
        some
          (.external selected.external
            (OwnershipDecrement.clightParameters LP64ClightContext.context none) .void
            Clight.defaultCallingConvention) := by
    rw [target.target.findFunction, target.calledFunction_eq]
    exact congrArg some selected.fundef_eq
  have arguments :
      ClightSemantics.EvalExprList (clightModel program runtime) targetLocals targetTemps
        targetMemory [ToClight.decayArray (ToClight.localExpr read.sourceBinding)]
        (OwnershipDecrement.clightParameters LP64ClightContext.context none)
        [read.targetValue] :=
    ClightSemantics.EvalExprList.cons read.evaluation
      (read.toTargetRead.objectPointerCast objectType)
      (ClightSemantics.EvalExprList.nil
        (model := clightModel program runtime) (locals := targetLocals)
        (temps := targetTemps) (memory := targetMemory))
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.externalCall child.simulation
      (.decrement valueRead decrementStep child.simulation.sourceExecution)
      parentEmission functionLowering argumentsLowering target.target.classify
      target.target.evaluateFunction arguments findFunction call
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation .decrement resources
    }⟩

/--
**The counted `lean_dec` and `lean_dec_ref` step at `DecrementFreesAt`.**
The decrement `dec x 1 check false none`, emitted as `lean_dec(x)` or `lean_dec_ref(x)` and lowered
to the external declarations of the runtime header, extends a simulation of its continuation
`next` under the entry premises `CountsReady headroom`, `nextFact` and `extra` to one of the `dec`
under `CountsReady headroom`, `fact` and `extra`, when `extra` is kept by count writes
(`KeepsDecrement`, `extraDecrement`), releases (`KeepsRelease`, `extraRelease`) and target-only
activity that preserves every existing block (`KeepsPreserveTarget`, `extraPreserve`). Every entry
with `fact` and `extra` is `DecrementFreesAt x` at its world and target memory (`live`): the
object of `x` at a final count is a constructor whose fields stay alive, an object whose release
frees only objects of the kinds of the loop, or a big number whose block has the
header of a big number; the target call of the last is `Call.heapDec` with the cold release, whose
deletion loop frees the block with `lean_del_core` (`exists_finalReleaseStep_of_mpz`); with
`bigs = true` the release of an object may free big numbers too (`exists_coldRelease`),
whose headers that case of `live` gives, with `scalars = true` strings, scalar arrays, files
and locks, when `extra` gives the headers of those not persistent, for a file and a lock with
the word of a plain class at byte 8 (`scalarHeaders`, `nofun` at `scalars = false`), and
with `containers = true` arrays, thunks and references, whose words `live` gives.
`closureHeap` is the premise of `countedDecCallRecursiveWith`, and so are the others. It holds for
every program, function, continuation, result relation and following Clight code
(`clightTail`).
-/
theorem countedDecCallAtRecursiveWith
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {objectId : FVarId}
    {check : Bool}
    {next : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {closures bigs scalars containers : Bool}
    (live :
      ∀ {allocation : BlockAllocation} {source : Runtime.State} {memory : Memory.State},
        fact source → extra allocation source memory →
          DecrementFreesAt objectId allocation source memory closures bigs scalars containers)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (closureHeap :
      closures = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra]))
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
      nofun) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 check false none next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedDecCallGuarded live includes decrementRefinement checkedProgramInput header functionNames
    transport (fun _ _ => ⟨extraDecrement, extraRelease⟩) extraPreserve closureHeap nextRecursive
    scalarHeaders

/--
`countedDecCallRecursive` with one further entry premise `extra`: the decrement
`dec x 1 check false none`, emitted as `lean_dec(x)` or `lean_dec_ref(x)` and lowered to the
external declarations of the runtime header, extends a simulation of its continuation `next` under
the entry premises `CountsReady headroom`, `nextFact` and `extra` to one of the `dec` under
`CountsReady headroom`, `fact` and `extra`, when `extra` is kept by count writes
(`KeepsDecrement`, `extraDecrement`), releases (`KeepsRelease`, `extraRelease`) and target-only
activity that preserves every existing block (`KeepsPreserveTarget`, `extraPreserve`): every
branch of the external call carries every such premise. For every `closures`: `live` gives
`DecrementReady objectId source closures cells`, and `closureHeap` asks, when `closures = true`,
that `extra` relate the source closures to their blocks (`EmbeddedClosureHeapRelation`), so that
the cascade may free closures (`exists_coldRelease`). At `closures := false` it is
`fun freed => nomatch freed`. The other premises are those of `countedDecCallRecursive`.
It is `countedDecCallAtRecursiveWith` at `DecrementReady.readyAt` and `DecrementReadyAt.frees`.
-/
theorem countedDecCallRecursiveWith
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {check : Bool}
    {next : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {closures : Bool}
    {cells : List CertiLean.Runtime.Address}
    (live : ∀ {source : Runtime.State}, fact source → DecrementReady objectId source closures cells)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            nextFact later)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (closureHeap :
      closures = true → ∀ {allocation : BlockAllocation} {source : Runtime.State}
        {memory : Memory.State}, extra allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 check false none next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedDecCallAtRecursiveWith (certified := certified)
    (fun holds _ => DecrementReadyAt.frees ((@live _ holds).readyAt _ _)) includes
    decrementRefinement checkedProgramInput header functionNames transport extraDecrement
    extraRelease extraPreserve closureHeap nextRecursive

/--
A nonpersistent single decrement `dec x 1 check false none`, emitted as `lean_dec(x)`
(`check = true`) or `lean_dec_ref(x)` (`check = false`) and lowered to the external declarations
`header` of the runtime header, extends a counted simulation of its continuation `next` at
`headroom` and the fact `nextFact` to one of `dec x 1 check false none; next` at `headroom` and the
fact `fact`, at every result relation `resultRelation` and frame, under any runtime that includes
the reference-count layer (`includes`), and at every list `cells` of held-out reuse cells. Every
state with `fact` is `DecrementReady x cells` (`live`): when it binds `x` to a heap object at a
final count (single-threaded or thread-shared `1`), the object is a constructor whose object fields
the source release keeps alive (each field is tagged, an uncounted object, or a single-threaded
object whose count is above the number of times the fields name it), or an object of
single-threaded count `1` whose worklist is `ReleaseReadyExcept cells` (`ReleaseReady` at
`cells := []`). The
premise asks nothing of the states where `x` is tagged or names an object at a count
that is not final, and the object at the address of `x` is not assumed: the source release finds
it. Every source decrement of the value of `x` from a state with `fact` reaches a
state with `nextFact` (`transport`). On a tagged scalar (`check = true` only) the target call is
`Call.taggedDec`; on an uncounted object it is `Call.heapDec` with `Release.persistent`, and on a
stuck one `Call.heapDec` with `ColdRelease.retained`; these three keep the memory and the source
state. On a single-threaded object above `1` it is `Call.heapDec` with the store of `rc - 1`, and
on a thread-shared one above `1` `Call.heapDec` with `ColdRelease.counted`, the store of `rc + 1`
(`exists_nonfinalDecrementStep`); on a constructor at a final count with kept fields it is
`Call.heapDec` with the cold release, which drops the fields and frees the block
(`exists_finalReleaseStep_of_keptFields`), and on a `ReleaseReadyExcept cells` object of count `1`
`Call.heapDec` with the cold release that frees every object whose count reaches zero
(`GeneratedFunctionStateRelation.exists_coldRelease`, the external contract
`RefCountRuntimeLayer.ColdRelease`).
The primitive decrement refines the concrete one (`decrementRefinement`), `checkedProgramInput`
fixes the checked program and `functionNames` the function's emitted names.
It is `countedDecCallRecursiveWith` at the premise `True`.
-/
theorem countedDecCallRecursive
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {check : Bool}
    {next : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {cells : List CertiLean.Runtime.Address}
    (live :
      ∀ {source : Runtime.State}, fact source → DecrementReady objectId source (cells := cells))
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.dec objectId 1 check false none next) root clightTail :=
  countedOfTrueStep
    (countedDecCallRecursiveWith (certified := certified) includes decrementRefinement
      checkedProgramInput header functionNames live transport (extra := fun _ _ _ => True)
      (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
      (by unfold KeepsPreserveTarget; intros; trivial) (fun freed => nomatch freed))
    nextRecursive

end CountedDecCallAtRecursiveWith

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
