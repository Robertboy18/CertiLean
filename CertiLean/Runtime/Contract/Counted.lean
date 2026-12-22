/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.CountedLine
import CertiLean.Runtime.Contract.Increment
import CertiLean.Runtime.Contract.Route
import CertiLean.Simulation.Concrete.Heap.CountedSteps
import CertiLean.Simulation.Concrete.Heap.CountedCascade
import CertiLean.Simulation.Concrete.Heap.CountedRelease
import CertiLean.Simulation.Concrete.Heap.DecrementMpz
import CertiLean.Simulation.Concrete.Call.OrdinaryWarm

/-!
# The bodies of the contract route with count steps

`ContractLine.check` (Runtime/Contract/Route.lean) takes the bodies of the contract route at
`counted = false`: its only count step is a persistent increment, which has no C statement.
This module extends the contract route to bodies with nonpersistent increments, which run with
the counts (`CountsReady 0`) next to the memory-reading invariant `good` of the route (for
instance the tie `MpzTied ghost entry`, Runtime/Contract/Increment.lean):

* `WithCounts headroom good`: `CountsReady headroom` and `good` at once;
* `TieKeeps.preserveCounts`, `TieKeeps.writeCounts` and
  `TieKeeps.freeListCounts`: the laws `preserve`, `write` and `freeList` of `TieKeeps` hold for
  `WithCounts headroom good` when they hold for `good` (the law `allocateConstructor` does not:
  the count word of a new object is written after the allocation; a constructor runs the counted
  step `countedReferenceConstructorLetRecursiveWith` with `good` as its further entry premise);
* `LocatedRecursiveWith.counted_of_withCounts` and `LocatedRecursiveWith.withCounts_of_counted`:
  a simulation at the invariant `invariant` and the one entry premise `WithCounts headroom good`
  is one at the three entry premises `CountsReady headroom`, `InvariantHolds invariant` and `good`
  of the counted steps, and back, at every generated return type of the root frame;
* `ContractLine.checkCountedWith drops`: the test of the bodies of the route. It is
  `ContractLine.check` with every `inc`, persistent or not, every scalar setter (`sset`, `uset`)
  and, when `drops` is `true`, every checked decrement `dec x 1 true false` of one reference;
  `ContractLine.checkCounted` is its instance at `drops = false`;
* `ContractLine.countedLets`: the `let` declarations of a body of the route, in the arms of its
  `cases` blocks too;
* `CountedDropReady`: the premises of a nonpersistent decrement of one reference that may be the
  last one, at one local: `good` kept by count writes and releases, at a final count an object
  that the checked `lean_dec` frees alone (`Freeable`) or a single-threaded object of count 1 whose
  worklist is `ReleaseReady` (freed with its release cascade), and a local that is
  `DecrementReadyAt` for the call of the runtime header's `lean_dec_ref` (a constructor whose
  fields stay alive, a count-1 object whose release cascade is a `ReleaseReadyExcept` worklist, or
  a big number), and the invariant kept; `CountedDropReady.of_mpz`: a local of big numbers under a
  ghost tie; with the flag `closures` the release cascade may reach closures, whose blocks `good`
  relates to the source closures, and `CountedDropReady.closures_true` lifts every drop to it;
* `CountedDropFrees`: the weaker premise that the steps of the route take
  (`CountedDropReady.frees`): a single-threaded object of count 1 asks only that its release reach
  objects of kinds that the deletion loop frees (`ReleaseKinds`), with no bound on their counts;
  `CountedDropSites` is `CountedSites` with it at the decrements (`CountedSites.frees`);
* `CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops`: the next result, with the calls of
  the table of the exported `Nat` runtime functions (`NatCallsRefineAt`), of the exact quotients
  (`TableCallsRefineAt Source.Model.ExactOp.table`) and of the reads of a byte array
  (`TableCallsRefineAt Source.Model.ByteArrayOp.table`), on the states of an invariant
  `invariant` of the source states that every `let` of the body keeps (`LetPreservesWith`) and every
  nonpersistent increment and scalar store keeps, for the bodies
  certified at every `drops`; at `drops = true` every decrement of the body (`countedDecIds`) is
  `CountedDropFrees` (`decs`), a checked one is
  `LocatedEntryRelation.countedCheckedDecFreeingRecursiveWith` and a call of the header's
  decrement `LocatedEntryRelation.countedDecCallAtRecursiveWith`;
  `CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` is its instance at the closed calls with
  the `Array` calls alone and locals of big numbers (`CountedDropFrees.of_mpz`);
* `CalleeBodyReadyWith.countedFramedLocatedRecursive_at`: every body certified at
  `counted = true` (`CalleeBodyReadyWith … true … false`) that passes `ContractLine.checkCounted`
  has a framed simulation at the entry premise `WithCounts 0 good` and the result relation
  `ResultRelationAt (WithCounts 0 good)`, for every `good` with the laws of `TieKeeps` that
  every nonpersistent increment keeps (`KeepsIncrementZero`), and a scalar store into an object
  (`KeepsReplaceStore`) and target activity that keeps every block (`KeepsPreserveTarget`) keep,
  whose typed calls refine under `WithCounts 0 good`. The increments are
  `countedIncRecursiveWith_zero`, the constructors of a heap object
  `countedReferenceConstructorLetRecursiveWith`, followed by their front chain of scalar setters
  (`ScalarSetChain.countedRecursiveWith`), the erased values and the constructors without fields
  `countedBoxedScalarLetRecursiveWith`; every other step is the step of
  `framedLocatedRecursive_at` at `WithCounts 0 good`.

All results are operational refinement statements (claim level (1)) for every program.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC.SemanticBridge

section CountedRoute

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- `WithCounts headroom good`: `CountsReady headroom` and `good` at the same world, source state
and memory. -/
abbrev WithCounts (headroom : Nat)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :
    BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
  fun allocation state memory =>
    CountsReady headroom allocation state memory ∧ good allocation state memory

/-- The law `preserve` of `TieKeeps` for `WithCounts headroom good`: a step that keeps the source
state and every existing block keeps the counts (`CountsReady.preserveTarget`) and `good`. -/
theorem TieKeeps.preserveCounts {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) {headroom : Nat} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    (both : WithCounts headroom good allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    WithCounts headroom good laterAllocation state laterMemory :=
  ⟨both.1.preserveTarget relation extension preserved,
    keeps.preserve both.2 relation extension preserved⟩

/-- The law `write` of `TieKeeps` for `WithCounts headroom good`: the write of a source local
keeps the heap, and the assignment of a local block keeps the block of every heap object, which
is no local block (`AllocationStateRelation.heapBlock_not_reserved`), with its count word and
its access rights (`Memory.assignLocation_agreesAt_of_ne`). -/
theorem TieKeeps.writeCounts {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) {headroom : Nat}
    {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State} {fvarId : FVarId}
    {value : CertiLean.Runtime.Value} {identifier : Clight.Ident} {block : Block}
    {localType assignedType : Clight.CType} {offset : Offset} {bitfield : Bitfield}
    {assigned : Value}
    (both : WithCounts headroom good allocation state memory)
    (laterRelation :
      GeneratedFunctionStateRelation projectionIds composites locals allocation
        (state.write fvarId value) laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield
        assigned = some laterMemory) :
    WithCounts headroom good allocation (state.write fvarId value) laterMemory := by
  refine ⟨fun address object found => ?_, keeps.write both.2 laterRelation lookup assignment⟩
  obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := both.1 address object found
  have different : allocation.embedding address ≠ block := fun equal =>
    laterRelation.runtime.heapBlock_not_reserved found
      (by rw [equal]; exact laterRelation.localBlock lookup)
  have agreement := Memory.assignLocation_agreesAt_of_ne different assignment
  refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
  · unfold DecRef.CountAt at count ⊢
    rw [← agreement.load]
    exact count
  · rw [← agreement.validAccess .int32 0 .writable]
    exact writable

/-- The law `freeList` of `TieKeeps` for `WithCounts headroom good`: the release of blocks of
`reserved`, which the world avoids, keeps the block of every heap object with its count word and
its access rights (`Memory.State.freeList_agreesAt_of_blocks_ne`). -/
theorem TieKeeps.freeListCounts {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) {headroom : Nat} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory freed : Memory.State} {ranges : List (Block × Int × Int)}
    (both : WithCounts headroom good allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    WithCounts headroom good allocation state freed := by
  refine ⟨fun address object found => ?_, keeps.freeList both.2 relation freedReserved
    freedEquation⟩
  obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := both.1 address object found
  have agreement :=
    memory.freeList_agreesAt_of_blocks_ne (observedBlock := allocation.embedding.toBlock address)
      (fun range member equal =>
        relation.avoidsReserved address (relation.heapAddressBelow found)
          (by rw [equal]; exact freedReserved range member)) freedEquation
  refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
  · unfold DecRef.CountAt at count ⊢
    rw [← agreement.load]
    exact count
  · rw [← agreement.validAccess .int32 0 .writable]
    exact writable

namespace LocatedRecursiveWith

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure}
    {headroom : Nat}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- A simulation at the invariant `invariant` and the one entry premise `WithCounts headroom good`
is one without invariant at the entry premises `CountsReady headroom`, `InvariantHolds invariant`
and `good` of the counted steps, at the root frame of the same reserved blocks and root memory and
every generated return type (the root premises do not read it). -/
theorem counted_of_withCounts {invariant : Option (CertiLean.Runtime.State → Prop)}
    {returnType otherType : Expr}
    (recursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation code [] none
        [WithCounts headroom good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, otherType⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation code
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => InvariantHolds invariant sourceState,
          good]) := by
  rcases invariant with _ | invariant <;>
    intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
      allocation targetMemory sourceState located counts holds tied
  · exact recursive reservedValid rootAvoids rootBelow localsUnreserved located ⟨counts, tied⟩
  · exact fun typed =>
      recursive reservedValid rootAvoids rootBelow localsUnreserved located ⟨counts, tied⟩ typed
        holds

/-- A simulation without invariant at the entry premises `CountsReady headroom`,
`InvariantHolds invariant` and `good` of the counted steps is one at the invariant `invariant` and
the one entry premise `WithCounts headroom good`, at the root frame of the same reserved blocks and
root memory and every generated return type. -/
theorem withCounts_of_counted {invariant : Option (CertiLean.Runtime.State → Prop)}
    {returnType otherType : Expr}
    (recursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, otherType⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation code
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => InvariantHolds invariant sourceState,
            good])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation code [] none
      [WithCounts headroom good] := by
  rcases invariant with _ | invariant <;>
    intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
      allocation targetMemory sourceState located both
  · exact recursive reservedValid rootAvoids rootBelow localsUnreserved located both.1 trivial
      both.2
  · exact fun typed holds =>
      recursive reservedValid rootAvoids rootBelow localsUnreserved located both.1 holds both.2
        typed

end LocatedRecursiveWith

/-- An invariant check at the entry weakens to a stronger one: a body that holds under
`withInvariant invariant` holds under `withInvariant stronger` when every state of `stronger` is
one of `invariant` (`InvariantHolds`), at every pair of optional invariants. -/
theorem withInvariant_mono {invariant stronger : Option (CertiLean.Runtime.State → Prop)}
    {state : CertiLean.Runtime.State} {body : Prop}
    (implies : InvariantHolds stronger state → InvariantHolds invariant state)
    (holds : withInvariant invariant state body) : withInvariant stronger state body := by
  rcases invariant with _ | invariant <;> rcases stronger with _ | stronger
  · exact holds
  · exact fun _ => holds
  · exact holds (implies trivial)
  · exact fun held => holds (implies held)

/-- A located simulation on the states of an optional invariant `invariant` is one on the states
of every optional invariant `stronger` whose states are states of `invariant` (`InvariantHolds`),
under every list of entry premises. Every frame, code, Clight tail and lexical root. -/
theorem LocatedRecursiveWith.mono_holds
    {frame : Option RootFrame} {invariant stronger : Option (CertiLean.Runtime.State → Prop)}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {premises : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation code clightTail root premises)
    (implies :
      ∀ ⦃state : CertiLean.Runtime.State⦄,
        InvariantHolds stronger state → InvariantHolds invariant state) :
    LocatedRecursiveWith frame stronger program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation code clightTail root premises := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · intro _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed =>
      withInvariant_mono (fun holds => implies holds)
        (withEntryPremises_iff.mp (recursive located) held typed)
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed =>
      withInvariant_mono (fun holds => implies holds)
        (withEntryPremises_iff.mp (recursive valid avoids below unreserved located) held typed)

/-- The calls of a `CallLetTarget` refine under `good` from the source states of the invariant
when the typed calls of the call relation refine under `good` from the calls of `pre`
(`CallsRefineOn`) and `pre` holds of the target's name, the values of its arguments and every
source state of the invariant (`callPre`). -/
theorem CallsRefineOn.callLetRefinesAt
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {primitives : Runtime.Primitives}
    {invariant : Option (Runtime.State → Prop)}
    (refines : CallsRefineOn pre good program runtime projectionIds P functions primitives.call)
    {directContext : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    (target : CallLetTarget program directContext caller functions declaration)
    (callPre :
      ∀ ⦃sourceState : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
        InvariantHolds invariant sourceState →
          EvalArgs (Runtime.model primitives) sourceState target.arguments.toList values →
            pre target.name values sourceState) :
    target.RefinesAt good runtime projectionIds P invariant primitives :=
  fun values state finalState result evaluated typed =>
    let ⟨reads, run⟩ :=
      refines target.name values state finalState result typed target.function
        target.functionLookup
    ⟨reads, fun holds => run (callPre holds evaluated)⟩

/-- Calls that refine under `good` from the calls of `pre` refine under `good` together with the
trivial predicate. -/
theorem CallsRefineOn.and_true
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : CallsRefineOn pre good program runtime projectionIds P functions calls) :
    CallsRefineOn pre (fun allocation state memory => good allocation state memory ∧ True)
      program runtime projectionIds P functions calls :=
  fun name arguments state finalState result typed function mapped =>
    let ⟨kept, run⟩ := refines name arguments state finalState result typed function mapped
    ⟨kept, fun called reserved allocation memory argumentValues caller callerLocals callerTemps
        continuation temporary relation holds valid related casted =>
      let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
          finalHolds, valueRelated, resultTyped⟩ :=
        run called reserved allocation memory argumentValues caller callerLocals callerTemps
          continuation temporary relation holds.1 valid related casted
      ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        ⟨finalHolds, trivial⟩, valueRelated, resultTyped⟩⟩

/--
`CountedDropReady projectionIds good invariant objectId bigs closures scalars`: the premises of a
nonpersistent single decrement of the local `objectId` on the contract route with count steps, where the
decrement may be the last reference. The invariant `good` is kept by count writes
(`KeepsDecrement`) and by the erasure of a heap object with the free of its block
(`KeepsRelease`); at every state of `invariant` and `good`, an object of a final count that
`objectId` reads is one that the final checked `lean_dec(x)` frees alone (`Freeable`: a constructor
whose object fields stay alive, or a big number whose block has its header) or a single-threaded
object of count 1 whose worklist `[.heap address]` is `ReleaseReady` (freed with every object of
its release cascade whose count reaches zero), and the local is
`DecrementReadyAt` for the call of the runtime header's `lean_dec_ref(x)` or `lean_dec(x)` (at a
final count: a constructor whose fields stay alive, a single-threaded object of count 1 whose
release cascade is a `ReleaseReadyExcept` worklist, or a big number with its header); every
decrement of the value of `objectId` from a state of `invariant` ends in a state of `after`
(`invariant` by default). With `closures` (default `false`) the
release cascade may reach closures (`ReleaseReady ... closures`, `DecrementReadyAt ... closures`),
whose blocks `good` relates to the source closures (`EmbeddedClosureHeapRelation`), so that the
deletion loop frees a closure and drops its fixed arguments; at `closures = false` the last
conjunct holds by `nofun`.
-/
def CountedDropReady (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (invariant : Option (CertiLean.Runtime.State → Prop)) (objectId : FVarId)
    (bigs : Bool := false) (after : Option (CertiLean.Runtime.State → Prop) := invariant)
    (closures scalars : Bool := false) : Prop :=
  KeepsDecrement good ∧ KeepsRelease good ∧
    (∀ {reservedBlocks : Block → Prop} {allocation : BlockAllocation}
      {source : CertiLean.Runtime.State} {memory : Memory.State}
      {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
      AllocationStateRelation projectionIds reservedBlocks allocation source memory →
        InvariantHolds invariant source → good allocation source memory →
          source.read objectId = some (.heap address) → source.heap address = some object →
            object.header.references.Final →
              (∃ heapFields, Freeable allocation source memory heapFields address object) ∨
                object.header.references = .singleThreaded 1 ∧
                  CertiLean.Runtime.ReleaseReady source [.heap address] closures false scalars) ∧
    (∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
      {memory : Memory.State},
      InvariantHolds invariant source → good allocation source memory →
        DecrementReadyAt objectId allocation source memory closures [] bigs scalars) ∧
    (∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
      {check : Bool},
      InvariantHolds invariant source → source.read objectId = some value →
        CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
          InvariantHolds after later) ∧
    (closures = true → ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
      {memory : Memory.State}, good allocation source memory →
        ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)

/-- **Drops of big numbers are `CountedDropReady`**: when `good` ties the source heap to a headed
ghost and every heap object that `objectId` reads at a state of `invariant` is a big number, the
tie gives the header of its block (`MpzGhost.Ties.mpzHeader`, `DecrementReadyAt.of_ties`). -/
theorem CountedDropReady.of_mpz {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {invariant : Option (CertiLean.Runtime.State → Prop)} {objectId : FVarId}
    (drops :
      (∃ ghost : MpzGhost,
        ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
          {memory : Memory.State},
          good allocation source memory → ghost.headed.Ties allocation source.heap memory) ∧
      KeepsDecrement good ∧ KeepsRelease good ∧
      (∀ {source : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
        {object : CertiLean.Runtime.HeapObject},
        InvariantHolds invariant source → source.read objectId = some (.heap address) →
          source.heap address = some object → ∃ value, object.payload = .mpz value) ∧
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {check : Bool},
        InvariantHolds invariant source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            InvariantHolds invariant later) :
    CountedDropReady projectionIds good invariant objectId := by
  obtain ⟨⟨_, ties⟩, keepsDecrement, keepsRelease, bigCells, decKeeps⟩ := drops
  refine ⟨keepsDecrement, keepsRelease, fun relation holds goodHolds read lookup _ => ?_,
    fun holds goodHolds => DecrementReadyAt.of_ties (ties goodHolds) (bigCells holds), decKeeps,
    nofun⟩
  obtain ⟨value, payload⟩ := bigCells holds read lookup
  exact .inl ⟨0, .inr ⟨⟨value, payload⟩,
    (ties goodHolds).mpzHeader (relation.heapAddressBelow lookup) lookup payload⟩⟩

/-- **Every `CountedDropReady` drop is one whose release may reach closures**, when `good` relates
the closures of the source heap to their blocks at every state: allowing closures in the release
cascade only adds a case (`ReleaseReady.closures_true`). -/
theorem CountedDropReady.closures_true {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {invariant : Option (CertiLean.Runtime.State → Prop)} {objectId : FVarId}
    {bigs closures scalars : Bool} {after : Option (CertiLean.Runtime.State → Prop)}
    (ready : CountedDropReady projectionIds good invariant objectId bigs after closures scalars)
    (closureHeap :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) :
    CountedDropReady projectionIds good invariant objectId bigs after true scalars := by
  obtain ⟨keepsDecrement, keepsRelease, freeable, live, decKeeps, _⟩ := ready
  refine ⟨keepsDecrement, keepsRelease, ?_, ?_, decKeeps, fun _ => closureHeap⟩
  · intro _ _ _ _ _ _ relation holds goodHolds read lookup final
    exact (freeable relation holds goodHolds read lookup final).imp_right
      fun ⟨single, releaseReady⟩ => ⟨single, releaseReady.closures_true⟩
  · intro _ _ _ holds goodHolds _ _ read lookup final
    exact (live holds goodHolds read lookup final).imp_right (Or.imp_left
      fun ⟨single, releaseReady, headers⟩ =>
        ⟨single, CertiLean.Runtime.ReleaseReadyExcept.nil_iff.mpr
          (CertiLean.Runtime.ReleaseReadyExcept.nil_iff.mp releaseReady).closures_true,
          headers⟩)

/--
`CountedDropFrees projectionIds good invariant objectId bigs after closures scalars` is weaker than
`CountedDropReady` (`CountedDropReady.frees`) and enough for every step of the route: `good` is kept
by count writes (`KeepsDecrement`) and releases (`KeepsRelease`); at every state of `invariant` and
`good` the local is `DecrementFreesAt` (at a final count: a constructor whose fields stay alive, a
single-threaded object of count 1 whose release reaches only objects of kinds that the deletion loop
frees, `ReleaseKinds`, or a big number with its header), with no bound on the counts of the objects
that the release reaches; every decrement of the value of `objectId` from a state of `invariant`
ends in a state of `after` (`invariant` by default). With `closures` (default `false`) the release
may reach closures, whose blocks `good` relates to the source closures
(`EmbeddedClosureHeapRelation`). With `bigs` it may reach big numbers, and `DecrementFreesAt` asks
their headers in that case only.
-/
def CountedDropFrees (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (invariant : Option (CertiLean.Runtime.State → Prop)) (objectId : FVarId)
    (bigs : Bool := false) (after : Option (CertiLean.Runtime.State → Prop) := invariant)
    (closures scalars : Bool := false) : Prop :=
  KeepsDecrement good ∧ KeepsRelease good ∧
    (∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
      {memory : Memory.State},
      InvariantHolds invariant source → good allocation source memory →
        DecrementFreesAt objectId allocation source memory closures bigs scalars) ∧
    (∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
      {check : Bool},
      InvariantHolds invariant source → source.read objectId = some value →
        CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
          InvariantHolds after later) ∧
    (closures = true → ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
      {memory : Memory.State}, good allocation source memory →
        ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)

/-- **Every `CountedDropReady` drop is `CountedDropFrees`** at the same flags: the bounds on the
counts give the kinds (`DecrementReadyAt.frees`). -/
theorem CountedDropReady.frees {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {invariant after : Option (CertiLean.Runtime.State → Prop)} {objectId : FVarId}
    {bigs closures scalars : Bool}
    (ready : CountedDropReady projectionIds good invariant objectId bigs after closures scalars) :
    CountedDropFrees projectionIds good invariant objectId bigs after closures scalars :=
  ⟨ready.1, ready.2.1, fun holds held => DecrementReadyAt.frees (ready.2.2.2.1 holds held),
    ready.2.2.2.2⟩

/-- Drops of big numbers are `CountedDropFrees`: `CountedDropReady.of_mpz` by
`CountedDropReady.frees`. -/
theorem CountedDropFrees.of_mpz {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {invariant : Option (CertiLean.Runtime.State → Prop)} {objectId : FVarId}
    (drops :
      (∃ ghost : MpzGhost,
        ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
          {memory : Memory.State},
          good allocation source memory → ghost.headed.Ties allocation source.heap memory) ∧
      KeepsDecrement good ∧ KeepsRelease good ∧
      (∀ {source : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
        {object : CertiLean.Runtime.HeapObject},
        InvariantHolds invariant source → source.read objectId = some (.heap address) →
          source.heap address = some object → ∃ value, object.payload = .mpz value) ∧
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {check : Bool},
        InvariantHolds invariant source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            InvariantHolds invariant later) :
    CountedDropFrees projectionIds good invariant objectId :=
  (CountedDropReady.of_mpz drops).frees

/-- `CountedSuffix code site`: `site` is `code` or the code after a `let`, an increment, a
decrement or a scalar setter of a suffix of `code`, or the arm of an alternative of a `cases`
block of a suffix of `code`: the codes that the contract route with count steps enters from
`code`. -/
inductive CountedSuffix : Code .impure → Code .impure → Prop where
  | refl {code : Code .impure} : CountedSuffix code code
  | letNext {declaration : LetDecl .impure} {next site : Code .impure} :
      CountedSuffix next site → CountedSuffix (.let declaration next) site
  | incNext {fvarId : FVarId} {count : Nat} {check persistent : Bool} {next site : Code .impure}
      {h} :
      CountedSuffix next site → CountedSuffix (.inc fvarId count check persistent next h) site
  | decNext {fvarId : FVarId} {count : Nat} {check persistent : Bool} {objects : Option Nat}
      {next site : Code .impure} {h} :
      CountedSuffix next site →
        CountedSuffix (.dec fvarId count check persistent objects next h) site
  | ssetNext {fvarId : FVarId} {index offset : Nat} {valueId : FVarId} {type : Expr}
      {next site : Code .impure} {h} :
      CountedSuffix next site → CountedSuffix (.sset fvarId index offset valueId type next h) site
  | usetNext {fvarId : FVarId} {index : Nat} {valueId : FVarId} {next site : Code .impure} {h} :
      CountedSuffix next site → CountedSuffix (.uset fvarId index valueId next h) site
  | arm {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)} {alternative : Alt .impure} {site : Code .impure} :
      alternative ∈ alternatives → CountedSuffix alternative.getCode site →
        CountedSuffix (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) site

/-- `CountedSuffix` is transitive. -/
theorem CountedSuffix.trans {code middle site : Code .impure}
    (first : CountedSuffix code middle) (second : CountedSuffix middle site) :
    CountedSuffix code site := by
  induction first with
  | refl => exact second
  | letNext _ induction => exact .letNext (induction second)
  | incNext _ induction => exact .incNext (induction second)
  | decNext _ induction => exact .decNext (induction second)
  | ssetNext _ induction => exact .ssetNext (induction second)
  | usetNext _ induction => exact .usetNext (induction second)
  | arm member _ induction => exact .arm member (induction second)

/-- The code after the front chain of scalar setters on `target` (`ScalarSetChain.strip`) is a
`CountedSuffix`. -/
theorem CountedSuffix.strip (target : FVarId) :
    ∀ code : Code .impure, CountedSuffix code (ScalarSetChain.strip target code)
  | .sset _ _ _ _ _ next _ => by
      simp only [ScalarSetChain.strip]
      split
      · exact .ssetNext (CountedSuffix.strip target next)
      · exact .refl
  | .uset _ _ _ next _ => by
      simp only [ScalarSetChain.strip]
      split
      · exact .usetNext (CountedSuffix.strip target next)
      · exact .refl
  | .let .. | .fun .. | .jp .. | .jmp .. | .cases .. | .return .. | .unreach .. | .oset ..
  | .setTag .. | .inc .. | .dec .. | .del .. => .refl

/-- The `let` declarations of a `CountedSuffix` are those of the code
(`ContractLine.countedLets`). -/
theorem CountedSuffix.countedLets_subset {code site : Code .impure}
    (suffix : CountedSuffix code site) {declaration : LetDecl .impure}
    (member : declaration ∈ ContractLine.countedLets site) :
    declaration ∈ ContractLine.countedLets code := by
  induction suffix with
  | refl => exact member
  | letNext _ induction =>
      simp only [ContractLine.countedLets]
      exact List.mem_cons_of_mem _ (induction member)
  | incNext _ induction | decNext _ induction | ssetNext _ induction | usetNext _ induction =>
      simp only [ContractLine.countedLets]
      exact induction member
  | arm found _ induction =>
      simp only [ContractLine.countedLets]
      exact ContractLine.countedLets_of_mem_alternatives found (induction member)

/-- The nonpersistent decrements of a `CountedSuffix` are those of the code (`countedDecIds`). -/
theorem CountedSuffix.countedDecIds_subset {code site : Code .impure}
    (suffix : CountedSuffix code site) {objectId : FVarId}
    (member : objectId ∈ countedDecIds site) : objectId ∈ countedDecIds code := by
  induction suffix with
  | refl => exact member
  | decNext _ induction =>
      simp only [countedDecIds]
      exact List.mem_append_right _ (induction member)
  | letNext _ induction | incNext _ induction | ssetNext _ induction | usetNext _ induction =>
      simp only [countedDecIds]
      exact induction member
  | arm found _ induction =>
      simp only [countedDecIds]
      exact mem_countedDecIdsList found (induction member)

/-- `CountedLetStep primitives here next declaration`: every evaluation of the value of
`declaration` over `primitives` from a source state of `here`, followed by the write of the
destination, ends in a source state of `next` (`InvariantHolds`). -/
def CountedLetStep (primitives : CertiLean.Runtime.Primitives)
    (here next : Option (CertiLean.Runtime.State → Prop)) (declaration : LetDecl .impure) :
    Prop :=
  ∀ ⦃state evaluatedState : CertiLean.Runtime.State⦄ ⦃value : CertiLean.Runtime.Value⦄,
    InvariantHolds here state →
      EvalLet (CertiLean.Runtime.model primitives) state declaration.type declaration.value
          evaluatedState value →
        InvariantHolds next
          ((CertiLean.Runtime.model primitives).write evaluatedState declaration.fvarId value)

/-- `CountedLetCall primitives pre here next declaration`: the `let` steps from `here` to `next`
(`CountedLetStep`), and a call `name arguments` of the value has `pre name values source` at every
source state of `here` and every evaluation `values` of its arguments. -/
def CountedLetCall (primitives : CertiLean.Runtime.Primitives)
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (here next : Option (CertiLean.Runtime.State → Prop)) (declaration : LetDecl .impure) :
    Prop :=
  CountedLetStep primitives here next declaration ∧
    ∀ name arguments, declaration.value = .fap name arguments →
      ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
        InvariantHolds here source →
          EvalArgs (CertiLean.Runtime.model primitives) source arguments.toList values →
            pre name values source

/-- `CountedLetSite primitives pre here next stripped declaration`: the premise of the contract
route with count steps at a `let declaration` whose code has the fact `here` and whose
continuation has the fact `next`. A constructor steps from `here` to `next` and to the fact
`stripped` of the code after its front chain of scalar setters, which those setters keep; an
erased value, a literal and a projection step from `here` to `next` (`CountedLetStep`); every
other value steps from `here` to `next` with the precondition `pre` of its call at the states of
`here` (`CountedLetCall`). -/
def CountedLetSite (primitives : CertiLean.Runtime.Primitives)
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (here next stripped : Option (CertiLean.Runtime.State → Prop))
    (declaration : LetDecl .impure) : Prop :=
  match declaration.value with
  | .ctor .. =>
      CountedLetStep primitives here next declaration ∧
        CountedLetStep primitives here stripped declaration ∧
        (∀ {source later : CertiLean.Runtime.State}
          {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
          {type : Expr},
          InvariantHolds stripped source →
            CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
                sourceValue type source later →
              InvariantHolds stripped later) ∧
        ∀ {source later : CertiLean.Runtime.State}
          {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat},
          InvariantHolds stripped source →
            CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
              InvariantHolds stripped later
  | .erased | .lit .. | .oproj .. => CountedLetStep primitives here next declaration
  | _ => CountedLetCall primitives pre here next declaration

/-- Every `CountedLetSite` steps from `here` to `next`. -/
theorem CountedLetSite.step {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {here next stripped : Option (CertiLean.Runtime.State → Prop)}
    {declaration : LetDecl .impure}
    (site : CountedLetSite primitives pre here next stripped declaration) :
    CountedLetStep primitives here next declaration := by
  unfold CountedLetSite at site
  split at site
  all_goals first
    | exact site
    | exact site.1

/-- A `CountedLetSite` at a constructor is its constructor premise. -/
theorem CountedLetSite.of_ctor {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {here next stripped : Option (CertiLean.Runtime.State → Prop)}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    (site : CountedLetSite primitives pre here next stripped declaration)
    (value : declaration.value = .ctor info arguments) :
    CountedLetStep primitives here next declaration ∧
      CountedLetStep primitives here stripped declaration ∧
      (∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr},
        InvariantHolds stripped source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            InvariantHolds stripped later) ∧
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat},
        InvariantHolds stripped source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            InvariantHolds stripped later := by
  unfold CountedLetSite at site
  rw [value] at site
  exact site

/-- A `CountedLetSite` at a call or a boxing is a `CountedLetCall`. -/
theorem CountedLetSite.call {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {here next stripped : Option (CertiLean.Runtime.State → Prop)}
    {declaration : LetDecl .impure}
    (site : CountedLetSite primitives pre here next stripped declaration)
    (value :
      (∃ name arguments, declaration.value = .fap name arguments) ∨
        ∃ type valueId, declaration.value = .box type valueId) :
    CountedLetCall primitives pre here next declaration := by
  unfold CountedLetSite at site
  rcases value with ⟨_, _, value⟩ | ⟨_, _, value⟩ <;> rw [value] at site <;> exact site

/--
`CountedSites projectionIds good primitives pre drops bigs facts code closures`: the premises of the
contract route with count steps at the nodes of `code`, each read at the fact `facts node` of the
code at that node and the fact of its continuation (every `CountedSuffix` of `code`): a `let`
is a `CountedLetSite`; a nonpersistent increment steps from its fact to the fact of its
continuation; the facts of a persistent increment and of a `cases` block are facts of their
continuation and arms; at `drops = true` a nonpersistent decrement is `CountedDropReady` from its
fact to the fact of its continuation, with the flag `closures` of its release cascade. With `scalars` enabled the cascade
may also release strings and scalar arrays. The body proof takes their headers from `good`.
-/
structure CountedSites (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (primitives : CertiLean.Runtime.Primitives)
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (drops bigs : Bool) (facts : Code .impure → Option (CertiLean.Runtime.State → Prop))
    (code : Code .impure) (closures scalars : Bool := false) : Prop where
  lets :
    ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix code (.let declaration next) →
        CountedLetSite primitives pre (facts (.let declaration next)) (facts next)
          (facts (ScalarSetChain.strip declaration.fvarId next)) declaration
  incs :
    ∀ {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure} {h},
      CountedSuffix code (.inc objectId count check false next h) →
        ∀ ⦃source later : CertiLean.Runtime.State⦄ ⦃value : CertiLean.Runtime.Value⦄,
          InvariantHolds (facts (.inc objectId count check false next h)) source →
            source.read objectId = some value →
              CertiLean.Runtime.Increment value count check false source later →
                InvariantHolds (facts next) later
  persistentIncs :
    ∀ {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure} {h},
      CountedSuffix code (.inc objectId count check true next h) →
        ∀ ⦃state : CertiLean.Runtime.State⦄,
          InvariantHolds (facts (.inc objectId count check true next h)) state →
            InvariantHolds (facts next) state
  arms :
    ∀ {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)},
      CountedSuffix code (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) →
        ∀ alternative ∈ alternatives, ∀ ⦃state : CertiLean.Runtime.State⦄,
          InvariantHolds (facts (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)))
              state →
            InvariantHolds (facts alternative.getCode) state
  decs :
    drops = true →
      ∀ {objectId : FVarId} {count : Nat} {check : Bool} {objects : Option Nat}
        {next : Code .impure} {h},
        CountedSuffix code (.dec objectId count check false objects next h) →
          CountedDropReady projectionIds good
            (facts (.dec objectId count check false objects next h)) objectId bigs (facts next)
            closures scalars

/-- The sites of a code are sites of every `CountedSuffix` of it. -/
theorem CountedSites.sub {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {drops bigs closures scalars : Bool}
    {facts : Code .impure → Option (CertiLean.Runtime.State → Prop)} {code sub : Code .impure}
    (sites : CountedSites projectionIds good primitives pre drops bigs facts code closures scalars)
    (suffix : CountedSuffix code sub) :
    CountedSites projectionIds good primitives pre drops bigs facts sub closures scalars :=
  ⟨fun found => sites.lets (suffix.trans found), fun found => sites.incs (suffix.trans found),
    fun found => sites.persistentIncs (suffix.trans found),
    fun found => sites.arms (suffix.trans found),
    fun dropping => fun found => sites.decs dropping (suffix.trans found)⟩

/-- **One invariant for the whole code gives the sites**: at the constant facts of `invariant`,
the premises of the contract route with count steps over the whole code (every increment, scalar
setter and `let` keeps `invariant`, the calls have `pre` at its states, and at `drops = true`
every nonpersistent decrement of `countedDecIds code` is `CountedDropReady`) are its
`CountedSites`. -/
theorem CountedSites.of_invariant {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {drops bigs closures scalars : Bool} {invariant : Option (CertiLean.Runtime.State → Prop)}
    {code : Code .impure}
    (incKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool},
        InvariantHolds invariant source →
          CertiLean.Runtime.Increment value count check false source later →
            InvariantHolds invariant later)
    (scalarKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr},
        InvariantHolds invariant source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            InvariantHolds invariant later)
    (usizeKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat},
        InvariantHolds invariant source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            InvariantHolds invariant later)
    (lets :
      ∀ declaration ∈ ContractLine.countedLets code,
        LetPreservesWith invariant primitives declaration)
    (callsPre :
      ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            InvariantHolds invariant source →
              EvalArgs (CertiLean.Runtime.model primitives) source arguments.toList values →
                pre name values source)
    (decs :
      drops = true → ∀ objectId ∈ countedDecIds code,
        CountedDropReady projectionIds good invariant objectId bigs
          (closures := closures) (scalars := scalars)) :
    CountedSites projectionIds good primitives pre drops bigs (fun _ => invariant) code
      closures scalars := by
  constructor
  · intro declaration next found
    have member := found.countedLets_subset (declaration := declaration)
      (by simp [ContractLine.countedLets])
    have step : CountedLetStep primitives invariant invariant declaration := by
      intro _ _ _ holds evaluation
      exact (lets _ member).holds holds evaluation
    unfold CountedLetSite
    split
    all_goals first
      | exact ⟨step, step, scalarKeeps, usizeKeeps⟩
      | exact step
      | exact ⟨step, callsPre _ member⟩
  · intro _ _ _ _ _ _ _ _ _ holds _ increment
    exact incKeeps holds increment
  · intro _ _ _ _ _ _ _ holds
    exact holds
  · intro _ _ _ _ _ _ _ _ holds
    exact holds
  · intro dropping _ _ _ _ _ _ found
    exact decs dropping _ (found.countedDecIds_subset (by simp [countedDecIds]))

/-- **Sites whose release cascades may reach closures**: when `good` relates the closures of the
source heap to their blocks at every state, the sites of a code at any flag are its sites at
`closures = true` (`CountedDropReady.closures_true` at every decrement). -/
theorem CountedSites.closures_true {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {drops bigs closures scalars : Bool}
    {facts : Code .impure → Option (CertiLean.Runtime.State → Prop)} {code : Code .impure}
    (sites : CountedSites projectionIds good primitives pre drops bigs facts code closures scalars)
    (closureHeap :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation source memory →
          ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) :
    CountedSites projectionIds good primitives pre drops bigs facts code true scalars :=
  ⟨sites.lets, sites.incs, sites.persistentIncs, sites.arms,
    fun dropping => fun found => (sites.decs dropping found).closures_true closureHeap⟩

/--
`CountedDropSites` is `CountedSites` with the weaker premise `CountedDropFrees` at the nonpersistent
decrements (`CountedSites.frees`): `steps` are the premises of every other node, and `decs` those of
the decrements at `drops = true`.
-/
structure CountedDropSites (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (primitives : CertiLean.Runtime.Primitives)
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (drops bigs : Bool) (facts : Code .impure → Option (CertiLean.Runtime.State → Prop))
    (code : Code .impure) (closures scalars : Bool := false) : Prop where
  /-- The premises of the nodes that are no nonpersistent decrement. -/
  steps : CountedSites projectionIds good primitives pre false bigs facts code closures scalars
  /-- Every nonpersistent decrement is `CountedDropFrees` from its fact to the next one. -/
  decs :
    drops = true →
      ∀ {objectId : FVarId} {count : Nat} {check : Bool} {objects : Option Nat}
        {next : Code .impure} {h},
        CountedSuffix code (.dec objectId count check false objects next h) →
          CountedDropFrees projectionIds good
            (facts (.dec objectId count check false objects next h)) objectId bigs (facts next)
            closures scalars

/-- The `CountedSites` of a code are its `CountedDropSites` (`CountedDropReady.frees`). -/
theorem CountedSites.frees {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {drops bigs closures scalars : Bool}
    {facts : Code .impure → Option (CertiLean.Runtime.State → Prop)} {code : Code .impure}
    (sites :
      CountedSites projectionIds good primitives pre drops bigs facts code closures scalars) :
    CountedDropSites projectionIds good primitives pre drops bigs facts code closures scalars :=
  ⟨⟨sites.lets, sites.incs, sites.persistentIncs, sites.arms, nofun⟩,
    fun dropping => fun found => (sites.decs dropping found).frees⟩

/-- The `CountedDropSites` of a code are those of every `CountedSuffix` of it. -/
theorem CountedDropSites.sub {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {drops bigs closures scalars : Bool}
    {facts : Code .impure → Option (CertiLean.Runtime.State → Prop)} {code sub : Code .impure}
    (sites :
      CountedDropSites projectionIds good primitives pre drops bigs facts code closures scalars)
    (suffix : CountedSuffix code sub) :
    CountedDropSites projectionIds good primitives pre drops bigs facts sub closures scalars :=
  ⟨sites.steps.sub suffix, fun dropping => fun found => sites.decs dropping (suffix.trans found)⟩

namespace CalleeBodyReadyWith

/--
**The body simulation of the contract route with count steps, on the facts of its nodes, with
the `Nat` calls, the reads of a byte array and final drops.**

`CalleeBodyReadyWith.framedLocatedRecursive_at` at the bodies certified at `counted = true` and
any `drops` that pass `ContractLine.checkCountedWith drops`: their count steps are nonpersistent
increments and, at `drops = true`, decrements of one reference that may be the last one: at every
dropped local, `CountedDropFrees` (`sites.decs`): a checked decrement `lean_dec(x)` is
`LocatedEntryRelation.countedCheckedDecFreeingRecursiveWith` (a final count frees a constructor
whose fields stay alive or a big number with its header, or a single-threaded object of count 1
together with its release cascade of `ReleaseKinds`) and a call `lean_dec_ref(x)` or
`lean_dec(x)` of the runtime header is `LocatedEntryRelation.countedDecCallAtRecursiveWith` (a
final count of 1 runs the release cascade of `ReleaseKinds`, `DecrementFreesAt`),
and every call refines under `WithCounts 0 good`, also, at a name that no declaration of `checked`
has, from the arguments that the C functions take (`entries`). For an invariant `good` with the
laws of the tie (`TieKeeps`), of an increment (`KeepsIncrementZero`), of a scalar store
(`KeepsReplaceStore`) and of target activity that keeps every block (`KeepsPreserveTarget`), the
body simulates under the one entry premise `WithCounts 0 good`: the counts of every heap object and
`good`. It does so at a fact `facts node` of the source states at each node of the body
(`CountedDropSites`, `sites`, at every `CountedSuffix` of the body), from the fact `facts code` of
the body: every `let` steps from its fact to the fact of its continuation, a call with its
precondition `pre` at its fact (`CountedLetSite`); a
nonpersistent increment steps from its fact to the fact of its continuation, a persistent
increment and a `cases` block carry their fact to their continuation and to their arms, the
scalar and `size_t` stores after a constructor keep the fact of the code after them, and at
`drops = true` a dropped local is `CountedDropFrees` from the fact of its decrement to the fact
of its continuation. The increment is
`LocatedEntryRelation.countedIncRecursiveWith_zero`; a constructor of a
heap object is `LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith` followed by the
scalar setters on it (`ScalarSetChain.countedRecursiveWith`), an erased value or a constructor
without fields `LocatedEntryRelation.countedBoxedScalarLetRecursiveWith`; the other steps keep the
counts (`TieKeeps.preserveCounts`, `TieKeeps.writeCounts`, `TieKeeps.freeListCounts`). A call
also carries a frame condition `within` of the caller's frame that the calls refine under, beside
`WithCounts 0 good`: it holds at the entry of every callee (`withinEntry`), outlives an extension of
the memory that keeps the caller's blocks (`withinExisting`) and the assignment of the call's result
(`withinAssign`); at `within = fun _ _ _ => True` these premises hold. The calls run in the closed
calls over `primitives` with the `Array` calls, the `Nat` calls, the exact quotients and the reads
of a byte array, as in `CalleeBodyReadyWith.framedLocatedRecursive_withinBytes`: a call of an
operation of the table of the exported `Nat` runtime functions refines under `WithCounts 0 good`
(`NatCallsRefineAt`), a call of an exact quotient or of a read of a byte array refines under it at
the present parameters (`TableCallsRefineAt Source.Model.ExactOp.table`, `bytes`), and a call of
a name of `functions` outside `P` is a call of `primitives` with the `Array` calls (`rows`).
When `tails = true`, a self tail call (direct or buffered) is `GeneratedCallee.selfTailLetWith`
(`selfTailBufferedLetWith`) from the restarts of the self tail calls at `_start` at every
continuation under the entry premise `WithCounts 0 good` and the fact of the self tail `let`
(`invariantPremises`, dropped again by `LocatedRecursiveWith.of_invariantPremises`), to the result
relation of the conclusion (`restarts`, `SelfTailRestartWith`), at the arguments of a call whose
values meet `pre` on every state of that fact (`sites.steps.lets` at the self tail `let`,
`SelfTailSite.value_eq`); at `tails = false`
there is no self tail call and `restarts` holds by default; a restart under `WithCounts 0 good`
alone is one under both (`SelfTailRestartWith.append_entryPremises`).
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops` is the instance at one invariant for
every node (`CountedSites.of_invariant`). It holds for every program.
-/
theorem countedFramedLocatedRecursiveOnSites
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          ((primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table).withTable
            Source.Model.ByteArrayOp.table).call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    {facts : Code .impure → Option (CertiLean.Runtime.State → Prop)}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refined :
      CallsRefineOn pre (fun allocation state memory =>
          WithCounts 0 good allocation state memory ∧ within allocation state memory)
        program runtime projectionIds P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext
        callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (exacts :
      TableCallsRefineAt Source.Model.ExactOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (bytes :
      TableCallsRefineAt Source.Model.ByteArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {drops tails : Bool}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails drops code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked code = true)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state ∧ (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun
              (ClightCallRunAt
                (fun allocation state memory =>
                  WithCounts 0 good allocation state memory ∧ within allocation state memory)
                program runtime projectionIds) P name
              function resultTyped arguments state finalState result) P functions R)
    {bigs closures scalars : Bool}
    (sites :
      CountedDropSites projectionIds good { primitives with call := R } pre drops bigs facts code
        closures scalars)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (withinExisting :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state laterState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          within allocation state memory → within laterAllocation laterState laterMemory)
    (withinAssign :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state laterState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃composites : CompositeEnvironment⦄
        ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄ ⦃localType type : Clight.CType⦄
        ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄ ⦃value : Value⦄,
        targetLocals identifier = some (block, localType) →
          Memory.assignLocation composites type memory block offset bitfield value =
            some laterMemory →
          within allocation state memory → within allocation laterState laterMemory)
    (withinEntry :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          within allocation state memory)
    (restarts :
      tails = true →
        ∀ (declaration : LetDecl .impure) (next : Code .impure)
          (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          (∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            InvariantHolds (facts (.let declaration next)) source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                argumentArray.toList values →
                pre callee.directContext.currentFunction values source) →
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            ([WithCounts 0 good] ++ invariantPremises (facts (.let declaration next)))
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation)) :=
      by exact fun allowed => absurd allowed Bool.false_ne_true)
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
      nofun) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (facts code) program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] := by
  have namesNodup : (program.input.definitions.map Prod.fst).Nodup := by
    rw [checkedProgramInput]
    exact certified.definitionNamesNodup
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  induction ready generalizing executionContinuation with
  | «return» fvarId =>
      exact LocatedRecursiveWith.returnLocal_at (fvarId := fvarId)
        (fun _ _ _ _ relation freedEquation tied =>
          keeps.freeListCounts tied relation
            (fun _ member => localBlock_of_mem_blocksOfLocals member)
            freedEquation)
        returnsReady.returned
  | unreachable type header =>
      exact LocatedRecursiveWith.unreachable_at (certified := certified)
        (primitives := { primitives with call := R })
        (functionDeclaration := callee.declaration)
        ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ header type
  | erased boxHeader literalRefinement valueShape objectType _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have next := nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement (.of_erased valueShape) (by decide) objectType
          (fact := InvariantHolds (facts _)) (nextFact := InvariantHolds (facts _))
          (fun holds evaluation => (sites.steps.lets .refl).step holds evaluation) (extra := good)
          (fun located edge holds =>
            keeps.write
              (keeps.preserve holds located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation)
              edge.child.entry.invariant.state
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
          (LocatedRecursiveWith.counted_of_withCounts next))
  | scalarConstructor boxHeader literalRefinement valueShape scalar fit objectType _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have next := nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement (by rw [valueShape]; exact .constructor scalar) fit objectType
          (fact := InvariantHolds (facts _)) (nextFact := InvariantHolds (facts _))
          (fun holds evaluation => (sites.steps.lets .refl).step holds evaluation) (extra := good)
          (fun located edge holds =>
            keeps.write
              (keeps.preserve holds located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation)
              edge.child.entry.invariant.state
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
          (LocatedRecursiveWith.counted_of_withCounts next))
  | natural literalHeader literalRefinement valueShape range objectType _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have next := nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed holds rootExtension preserved execution =>
          LocatedEntryRelation.naturalLetSimulation
            (certified := certified) (primitives := { primitives with call := R })
            (functionDeclaration := callee.declaration)
            ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
            literalRefinement valueShape range objectType located typed execution
            fun edge evaluation childTyped nextExecution =>
              next.elim_entryPremise premises edge.child
                (keeps.writeCounts
                  (keeps.preserveCounts tied located.entry.invariant.state.runtime
                    edge.execution.targetExecution.allocationExtension
                    edge.execution.targetExecution.callPreservation)
                  edge.child.entry.invariant.state
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult)
                childTyped ((sites.steps.lets .refl).step holds evaluation)
                (rootExtension.trans edge.execution.targetExecution.allocationExtension)
                ((preserved.existing premises
                    edge.execution.targetExecution.callPreservation).assignLocation
                  premises edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult)
                nextExecution
  | scalarLiteral literalRefinement valueShape scalarLiteral _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have next := nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed holds rootExtension preserved execution =>
          LocatedEntryRelation.scalarLiteralLetSimulation
            (certified := certified) (primitives := { primitives with call := R })
            (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
            valueShape scalarLiteral located typed execution
            fun edge evaluation childTyped nextExecution =>
              next.elim_entryPremise premises edge.child
                (keeps.writeCounts tied edge.child.entry.invariant.state
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment)
                childTyped ((sites.steps.lets .refl).step holds evaluation) rootExtension
                (preserved.assignLocation premises
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment)
                nextExecution
  | @box _ _ sourceType _ includes scalarBoxHeader boxingRefinement littleEndian valueShape _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have site := (sites.steps.lets .refl).call (.inr ⟨_, _, valueShape⟩)
      have tagged : taggedBoxType? sourceType = true := by
        simpa [ContractLine.checkValue, valueShape] using line.1
      have next := nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.taggedBoxLetStep_at (certified := certified)
        (primitives := { primitives with call := R }) (good := WithCounts 0 good)
        (fun _ _ _ _ _ _ both relation extension preserved =>
          keeps.preserveCounts both relation extension preserved)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ both laterRelation lookup assignment =>
          keeps.writeCounts both laterRelation lookup assignment)
        includes scalarBoxHeader checkedProgramInput callee.functionNames
        ⟨boxingRefinement.box, boxingRefinement.unbox⟩ littleEndian valueShape tagged site.1
        next
  | @constructor declaration _ info _ includes setterHeader valueShape reference _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have next := nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith
          (certified := certified) (functionDeclaration := callee.declaration) includes
          checkedProgramInput directContext_eq callee.functionNames setterHeader valueShape
          reference (by decide) (fact := InvariantHolds (facts _))
          (nextFact := InvariantHolds (facts _))
          (fun holds _ evaluation => (sites.steps.lets .refl).step holds evaluation) (extra := good)
          (fun allocated extension frames ⟨_, relation⟩ holds => by
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp allocated
            exact keeps.allocateConstructor holds relation extension
              fun address object found => (frames address object found).2)
          (LocatedRecursiveWith.counted_of_withCounts next))
  | @constructorSetters declaration code info _ includes setterIncludes setterHeader setters
      littleEndian valueShape reference _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have next := nextRecursive (ContractLine.checkCountedWith_strip declaration.fvarId line.2)
        (sites.sub (.letNext (CountedSuffix.strip declaration.fvarId code)))
        ((ScalarSetChain.strip_chain declaration.fvarId code).codeReady_tail
          returnsReady.letDecl_next)
        (executionContinuation := executionContinuation)
      have site := (sites.steps.lets .refl).of_ctor valueShape
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith
          (certified := certified) (functionDeclaration := callee.declaration) includes
          checkedProgramInput directContext_eq callee.functionNames setterHeader valueShape
          reference (by decide) (fact := InvariantHolds (facts _))
          (nextFact := fun state =>
            InvariantHolds (facts (ScalarSetChain.strip declaration.fvarId code)) state ∧
              LocalCount declaration.fvarId 1 state)
          (fun holds _ evaluation =>
            ⟨site.2.1 holds evaluation,
              LocalCount.constructorLet valueShape reference evaluation⟩)
          (extra := good)
          (fun allocated extension frames ⟨_, relation⟩ holds => by
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp allocated
            exact keeps.allocateConstructor holds relation extension
              fun address object found => (frames address object found).2)
          (ScalarSetChain.countedRecursiveWith (primitives := { primitives with call := R })
            setterIncludes ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ setters
            littleEndian keepsStore keepsPreserve
            (fun holds set => ⟨site.2.2.1 holds.1 set, holds.2.scalarSet set⟩)
            (fun holds set => ⟨site.2.2.2 holds.1 set, holds.2.usizeSet set⟩)
            (fun holds => holds.2.countedAt) (ScalarSetChain.strip_chain declaration.fvarId code)
            (fun valid avoids below unreserved _ _ _ _ _ located counts holds =>
              LocatedRecursiveWith.counted_of_withCounts next valid avoids below unreserved
                located counts holds.1)))
  | projection projectionIds_eq certificate composites_eq valueShape objectType _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      subst projectionIds_eq
      have next := nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed holds rootExtension preserved execution =>
          LocatedEntryRelation.projectionLetSimulation
            (primitives := { primitives with call := R }) certificate composites_eq
            callee.functionNames compatibility valueShape objectType located typed execution
            fun outcome _ _ evaluation preservation childLocated childTyped nextExecution =>
              next.elim_entryPremise premises childLocated
                (keeps.writeCounts
                  (keeps.preserveCounts tied located.entry.invariant.state.runtime
                    outcome.allocationExtension preservation)
                  childLocated.entry.invariant.state outcome.destinationLookup
                  outcome.assignment)
                childTyped ((sites.steps.lets .refl).step holds evaluation)
                (rootExtension.trans outcome.allocationExtension)
                ((preserved.existing premises preservation).assignLocation
                  (assignedMemory := outcome.finalMemory) premises outcome.destinationLookup
                  outcome.assignment)
                nextExecution
  | unboxUInt32 _ _ _ valueShape | unboxNarrow _ _ _ valueShape =>
      simp [ContractLine.checkCountedWith, ContractLine.checkValue,
        valueShape] at line
  | call call notTail parameterTypes variables resultType _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have site := (sites.steps.lets .refl).call (.inl ⟨_, _, call.toCallLetTarget.value_eq⟩)
      exact
        (LocatedRecursiveWith.callLetStepAt_of_lowering
          (good := fun allocation state memory =>
            WithCounts 0 good allocation state memory ∧ within allocation state memory)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨keeps.preserveCounts tied.1 relation.runtime extension preserved,
              withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          call.toCallLetTarget
          (refined.callLetRefinesAt call.toCallLetTarget
            (site.2 _ _ call.toCallLetTarget.value_eq))
          notTail (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ _ _ result _ => CallResultType.of_checkModule resultType result)
          site.1
          ((nextRecursive line.2 (sites.sub (.letNext .refl))
              returnsReady.letDecl_next).change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, withinEntry premises extension preserved⟩
  | rowCall call notTail outside variables resultTyped _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have site := (sites.steps.lets .refl).call (.inl ⟨_, _, call.toCallLetTarget.value_eq⟩)
      exact
        (LocatedRecursiveWith.callLetStepAt_of_lowering
          (good := fun allocation state memory =>
            WithCounts 0 good allocation state memory ∧ within allocation state memory)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨keeps.preserveCounts tied.1 relation.runtime extension preserved,
              withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          call.toCallLetTarget
          (refined.callLetRefinesAt call.toCallLetTarget
            (site.2 _ _ call.toCallLetTarget.value_eq))
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _ (rows call.functionLookup outside called))
          site.1
          ((nextRecursive line.2 (sites.sub (.letNext .refl))
              returnsReady.letDecl_next).change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, withinEntry premises extension preserved⟩
  | externCall call notTail parameterTypes variables externCalls resultType _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have site := (sites.steps.lets .refl).call (.inl ⟨_, _, call.toCallLetTarget.value_eq⟩)
      exact
        (LocatedRecursiveWith.callLetStepAt_of_lowering
          (good := fun allocation state memory =>
            WithCounts 0 good allocation state memory ∧ within allocation state memory)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨keeps.preserveCounts tied.1 relation.runtime extension preserved,
              withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          call.toCallLetTarget
          (refined.callLetRefinesAt call.toCallLetTarget
            (site.2 _ _ call.toCallLetTarget.value_eq))
          notTail (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength
              argumentsLowering fresh
            obtain rfl : surfaceArguments = call.surfaceArguments :=
              Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
            exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
          (fun _ _ _ _ called _ =>
            CallResultType.of_checkExtern_withArrayCalls resultType externCalls
              (CallResultType.closedCall_of_checkExtern resultType
                (CallResultType.closedCall_of_checkExtern_table (T := Source.Model.ExactOp.table)
                  CallResultType.externType?_exactOp resultType
                  (CallResultType.closedCall_of_checkExtern_table
                    (T := Source.Model.ByteArrayOp.table) CallResultType.externType?_byteArrayOp
                    resultType (closed _ _ _ _ _ called)))))
          site.1
          ((nextRecursive line.2 (sites.sub (.letNext .refl))
              returnsReady.letDecl_next).change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, withinEntry premises extension preserved⟩
  | persistentInc _ nextRecursive =>
      simp only [ContractLine.checkCountedWith] at line
      exact LocatedRecursiveWith.persistentInc_entryPremise
        ((nextRecursive line (sites.sub (.incNext .refl)) returnsReady.increment_next).mono_holds
          (sites.steps.persistentIncs .refl))
  | persistentDec => simp [ContractLine.checkCountedWith] at line
  | scalarIf discriminantType route armsReady armsRecursive =>
      simp only [ContractLine.checkCountedWith] at line
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed holds rootExtension preserved execution => by
          obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
          exact LocatedEntryRelation.scalarIfSimulation shape compatibility discriminantType
            (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
            located typed execution fun alternative member _ armLocated armExecution =>
              (armsRecursive alternative member
                  (ContractLine.checkCountedWith_of_alternativeList line alternative
                    member)
                  (sites.sub (.arm member .refl))
                  (returnsReady.alternative member)).elim_entryPremise premises armLocated tied
                typed (sites.steps.arms .refl alternative member holds) rootExtension preserved
                armExecution
  | scalarSwitch route lookup byte armsReady armsRecursive =>
      simp only [ContractLine.checkCountedWith] at line
      apply LocatedRecursiveWith.scalarSwitch_entryPremise route lookup byte
        (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
      intro alternative member armContinuation same
      have arm := armsRecursive alternative member (executionContinuation := armContinuation)
        (ContractLine.checkCountedWith_of_alternativeList line alternative member)
        (sites.sub (.arm member .refl)) (returnsReady.alternative member)
      rw [same] at arm
      exact arm.mono_holds (sites.steps.arms .refl alternative member)
  | inc _ includes header small _ nextRecursive =>
      simp only [ContractLine.checkCountedWith] at line
      have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
        rw [callee.context_eq, baseContext_eq]
        exact certified.clight.source.envelope.functionSection.directTarget_eq
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedIncRecursiveWith_zero (certified := certified) includes
          checkedProgramInput header directTarget callee.functionNames small
          (fact := InvariantHolds (facts _)) (nextFact := InvariantHolds (facts _))
          (fun holds read step => sites.steps.incs .refl holds read step) keepsIncrement
          (LocatedRecursiveWith.counted_of_withCounts
            (nextRecursive line (sites.sub (.incNext .refl)) returnsReady.increment_next)))
  | pap _ _ _ _ _ _ _ valueShape =>
      simp [ContractLine.checkCountedWith, ContractLine.checkValue,
        valueShape] at line
  | groundRead member valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution notLocal _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have site := (sites.steps.lets .refl).call (.inl ⟨_, _, valueShape⟩)
      exact LocatedRecursiveWith.groundReadLetStep_entryPremise
        (frame := some ⟨reserved, rootMemory, returnType⟩)
        (statics := ⟨pointers, staticValue⟩) valueShape objectType notCurrent infoRequired
        callMode referenceMode parameters signatureObject identifierResolution notLocal member
        placed (reads _ member) site.1
        (fun _ _ _ _ _ _ _ execution relation tied =>
          keeps.writeCounts tied relation execution.destinationLookup execution.assignment)
        (nextRecursive line.2 (sites.sub (.letNext .refl))
            returnsReady.letDecl_next)
  | onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
      callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
      cellResolution initResolution notLocal onceMember separated stateOffset initDefined _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have site := (sites.steps.lets .refl).call (.inl ⟨_, _, valueShape⟩)
      obtain ⟨_, initSymbol⟩ :=
        Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
          program.input.definitions _ initDefined
      exact LocatedRecursiveWith.onceReadLetStep_entryPremise (premise := WithCounts 0 good)
        valueShape (valueTyped _ member)
        surfaceEmission slotLowering readName notCurrent infoRequired callMode referenceMode
        parameters onceResolution cellIdentifiers slotResolution cellResolution initResolution
        notLocal namesNodup onceMember separated stateOffset (filled member initSymbol)
        (onceReads _ member)
        (fun _ _ _ _ _ relation extension preservation tied =>
          keeps.preserveCounts tied relation.runtime extension preservation)
        (fun _ _ _ _ _ outcome tied =>
          keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup outcome.assignment)
        site.1 (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | arrayCall op call named symbol notTail outside stuck dropped variables resultTyped _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have site := (sites.steps.lets .refl).call (.inl ⟨_, _, call.toPresentLetTarget.value_eq⟩)
      exact
        LocatedRecursiveWith.presentCallLetStep_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (afterStore := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserveCounts tied relation.runtime extension preserved)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => arrays call op named symbol outside stuck dropped _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (Source.Model.CallTable.step_of_closedCall (T := Source.Model.ArrayOp.table) named
                outside stuck
                (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.NatCallOp.table)
                  outside (fun op' same => op'.name_ne_arrayOp op (same.trans named))
                  (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.ExactOp.table)
                    outside (fun op' same => op'.name_ne_arrayOp op (same.trans named))
                    (Source.Model.CallTable.closedCall_of_withTable
                      (T := Source.Model.ByteArrayOp.table) outside
                      (fun op' same => op'.name_outside.2.1
                        ((show op'.name = op.name from same.trans named) ▸
                          List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op)))
                      (closed _ _ _ _ _ called))))))
          (fun _ _ _ _ _ _ _ outcome _ _ _ tied =>
            keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          site.1 (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | selfTail allowed site header =>
      exact LocatedRecursiveWith.of_invariantPremises
        (callee.selfTailLetWith checkedProgramInput baseContext_eq site header
          (restarts allowed _ _ _ _ _
            (((sites.steps.lets .refl).call (.inl ⟨_, _, site.value_eq⟩)).2 _ _ site.value_eq)))
  | scalarGroundRead member valueShape surfaceEmission slotLowering notCurrent infoRequired
      callMode referenceMode parameters signature identifierResolution notLocal _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have site := (sites.steps.lets .refl).call (.inl ⟨_, _, valueShape⟩)
      exact LocatedRecursiveWith.scalarGroundReadLetStep_entryPremise
        (frame := some ⟨reserved, rootMemory, returnType⟩)
        (statics := ⟨pointers, staticValue⟩) valueShape surfaceEmission slotLowering notCurrent
        infoRequired callMode referenceMode parameters signature identifierResolution notLocal
        member placed (reads _ member) site.1
        (fun _ _ _ _ _ _ _ execution relation tied =>
          keeps.writeCounts tied relation execution.destinationLookup execution.assignment)
        (nextRecursive line.2 (sites.sub (.letNext .refl))
            returnsReady.letDecl_next)
  | selfTailBuffered allowed site =>
      exact LocatedRecursiveWith.of_invariantPremises
        (callee.selfTailBufferedLetWith site
          (restarts allowed _ _ _ _ _
            (((sites.steps.lets .refl).call (.inl ⟨_, _, site.value_eq⟩)).2 _ _ site.value_eq)))
  | isShared _ _ _ _ _ _ valueShape =>
      simp [ContractLine.checkCountedWith, ContractLine.checkValue,
        valueShape] at line
  | setTag | objectSet => simp [ContractLine.checkCountedWith] at line
  | @checkedDec objectId next base ids allowed _ runtime_eq includes release projectionIds_eq
      objectLayout decrementRefinement _ nextRecursive =>
      subst allowed runtime_eq projectionIds_eq
      obtain ⟨keepsDecrement, keepsRelease, live, decKeeps, closureHeap⟩ :=
        sites.decs rfl .refl
      have next := nextRecursive (by simpa [ContractLine.checkCountedWith] using line)
        (sites.sub (.decNext .refl)) returnsReady.decrement_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedCheckedDecFreeingRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (extra := good)
          (fact := InvariantHolds (facts _)) (nextFact := InvariantHolds (facts _))
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput
          release includes objectLayout namesNodup callee.functionNames
          (fun relation holds held => DecrementFreesAt.freeable relation (live holds held))
          decKeeps
          keepsDecrement keepsRelease keepsPreserve closureHeap
          (LocatedRecursiveWith.counted_of_withCounts next) scalarHeaders)
  | @mixedDec objectId next base ids allowed _ runtime_eq includes site helper decrementRefinement _ nextRecursive =>
      subst allowed runtime_eq
      obtain ⟨keepsDecrement, keepsRelease, live, decKeeps, closureHeap⟩ :=
        sites.decs rfl .refl
      have next := nextRecursive (by simpa [ContractLine.checkCountedWith] using line)
        (sites.sub (.decNext .refl)) returnsReady.decrement_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedCheckedDecFreeingRecursiveOver (certified := certified)
          (primitives := { primitives with call := R }) (extra := good)
          (fact := InvariantHolds (facts _)) (nextFact := InvariantHolds (facts _))
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput
          (.external site helper) includes namesNodup callee.functionNames
          (fun relation holds held => DecrementFreesAt.freeable relation (live holds held))
          decKeeps
          keepsDecrement keepsRelease keepsPreserve closureHeap
          (LocatedRecursiveWith.counted_of_withCounts next) scalarHeaders)
  | @externalDec objectId check next allowed _ includes header decrementRefinement _
      nextRecursive =>
      subst allowed
      obtain ⟨keepsDecrement, keepsRelease, live, decKeeps, closureHeap⟩ :=
        sites.decs rfl .refl
      have next := nextRecursive (by simpa [ContractLine.checkCountedWith] using line)
        (sites.sub (.decNext .refl)) returnsReady.decrement_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedDecCallAtRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (extra := good)
          (fact := InvariantHolds (facts _)) (nextFact := InvariantHolds (facts _))
          (closures := closures)
          live
          includes ⟨decrementRefinement.decrement, decrementRefinement.delete⟩
          checkedProgramInput header callee.functionNames decKeeps keepsDecrement keepsRelease
          keepsPreserve closureHeap
          (LocatedRecursiveWith.counted_of_withCounts next) scalarHeaders)
  | ordinaryMemberCall call found internal notTail parameterTypes variables declared mask
      resultType caller other _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have outside : ∀ c ∈ checked, c.name ≠ call.name := fun c member named => by
        have value := line.1
        rw [call.value_eq] at value
        have hit : (checked.any fun d => d.name == call.name) = true :=
          List.any_eq_true.mpr ⟨c, member, by simp [named]⟩
        simp [ContractLine.checkValue, hit] at value
      have site := (sites.steps.lets .refl).call (.inl ⟨_, _, call.value_eq⟩)
      exact
        (LocatedRecursiveWith.ordinaryCallLetStepOn
          (precondition := fun name arguments state =>
            pre name arguments state ∧ ∀ c ∈ checked, c.name ≠ name)
          (good := fun allocation state memory =>
            WithCounts 0 good allocation state memory ∧ within allocation state memory)
          (primitives := { primitives with call := R })
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨keeps.preserveCounts tied.1 relation.runtime extension preserved,
              withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          entries call found internal notTail parameterTypes variables declared mask resultType
          (fun _ _ holds evaluated => ⟨site.2 _ _ call.value_eq holds evaluated, outside⟩)
          site.1
          ((nextRecursive line.2 (sites.sub (.letNext .refl))
              returnsReady.letDecl_next).change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, withinEntry premises extension preserved⟩
  | natCall op call named symbol notTail outside stuck present variables resultTyped _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have site := (sites.steps.lets .refl).call (.inl ⟨_, _, call.toPresentLetTarget.value_eq⟩)
      exact
        LocatedRecursiveWith.presentCallLetStep_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (afterStore := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserveCounts tied relation.runtime extension preserved)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => nats call op named symbol outside stuck present _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (Source.Model.CallTable.step_of_closedCall (T := Source.Model.NatCallOp.table)
                (p := primitives.withArrayCalls) named outside
                (fun _ _ _ _ withArrays =>
                  stuck _ _ _ _ (named ▸ op.call_of_withArrayCalls (named ▸ withArrays)))
                (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.ExactOp.table)
                  outside (fun op' same => op'.name_ne_natCallOp op (same.trans named))
                  (Source.Model.CallTable.closedCall_of_withTable
                    (T := Source.Model.ByteArrayOp.table) outside
                    (fun op' same => op'.name_outside.2.2.1
                      ((show op'.name = op.name from same.trans named) ▸
                        List.mem_map_of_mem (Source.Model.NatCallOp.mem_all op)))
                    (closed _ _ _ _ _ called)))))
          (fun _ _ _ _ _ _ _ outcome _ _ _ tied =>
            keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          site.1 (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | presentedPrimitiveCall _ _ call notTail outside variables semantic _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have site := (sites.steps.lets .refl).call (.inl ⟨_, _, call.toPresentLetTarget.value_eq⟩)
      exact
        LocatedRecursiveWith.presentCallLetStep_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (afterStore := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserveCounts tied relation.runtime extension preserved)
          call.toPresentLetTarget
          (fun _ _ _ _ _ typed =>
            semantic.runs (WithCounts 0 good)
              (fun {_ _ _ _ _ _} relation tied => keeps.preserveCounts tied relation)
              _ _ _ _ ⟨typed.1, semantic.sourceStepBytes outside
                (closed _ _ _ _ _ typed.2)⟩)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ => semantic.resultTyped _ _ _ _
            (semantic.sourceStepBytes outside (closed _ _ _ _ _ called)))
          (fun _ _ _ _ _ _ _ outcome _ _ _ tied =>
            keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          site.1 (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | exactCall op call named symbol notTail outside stuck dropped variables resultTyped _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have site := (sites.steps.lets .refl).call (.inl ⟨_, _, call.toPresentLetTarget.value_eq⟩)
      exact
        LocatedRecursiveWith.presentCallLetStep_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (afterStore := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserveCounts tied relation.runtime extension preserved)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => exacts call op named symbol outside stuck dropped _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (Source.Model.CallTable.step_of_closedCall (T := Source.Model.ExactOp.table)
                (p := primitives.withArrayCalls.withNatCalls) named outside
                (fun _ _ _ _ withNats =>
                  stuck _ _ _ _ (Source.Model.ExactOp.call_of_withNatCalls named withNats))
                (Source.Model.CallTable.closedCall_of_withTable
                  (T := Source.Model.ByteArrayOp.table) outside
                  (fun op' same => op'.name_outside.2.2.2.1 (by
                    rw [show op'.name = op.name from same.trans named]
                    cases op <;> simp))
                  (closed _ _ _ _ _ called))))
          (fun _ _ _ _ _ _ _ outcome _ _ _ tied =>
            keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          site.1 (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | byteArrayCall op call named symbol notTail outside stuck dropped variables resultTyped _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have site := (sites.steps.lets .refl).call (.inl ⟨_, _, call.toPresentLetTarget.value_eq⟩)
      exact
        LocatedRecursiveWith.presentCallLetStep_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (afterStore := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserveCounts tied relation.runtime extension preserved)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => bytes call op named symbol outside stuck dropped _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (Source.Model.CallTable.step_of_closedCall (T := Source.Model.ByteArrayOp.table)
                (p := primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table)
                named outside
                (fun _ _ _ _ withExacts =>
                  stuck _ _ _ _ (Source.Model.ByteArrayOp.call_of_withExacts named withExacts))
                (closed _ _ _ _ _ called)))
          (fun _ _ _ _ _ _ _ outcome _ _ _ tied =>
            keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          site.1 (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)

/--
**`countedFramedLocatedRecursiveOnSites` at one invariant for every node.** The body simulation of
the contract route with count steps on the states of every invariant `invariant` of the source
states that every `let` declaration of the body keeps (`LetPreservesWith`, `lets`) and every
nonpersistent increment (`incKeeps`), scalar store (`scalarKeeps`) and `size_t` store
(`usizeKeeps`) of a source state keeps, with `pre` at the calls on its states (`callsPre`) and,
at `drops = true`, every dropped local `CountedDropFrees` at it (`decs`): the constant facts of
`invariant` (`CountedSites.of_invariant`). At `invariant = none` the first four premises hold
(`CalleeBodyReadyWith.countedFramedLocatedRecursive_at`).
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` is the instance at the closed calls with the
`Array` calls alone and locals of big numbers (`CountedDropFrees.of_mpz`). It holds for every
program.
-/
theorem countedFramedLocatedRecursiveOnDrops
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          ((primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table).withTable
            Source.Model.ByteArrayOp.table).call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    (incKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool},
        InvariantHolds invariant source →
          CertiLean.Runtime.Increment value count check false source later →
            InvariantHolds invariant later)
    (scalarKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr},
        InvariantHolds invariant source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            InvariantHolds invariant later)
    (usizeKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat},
        InvariantHolds invariant source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            InvariantHolds invariant later)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refined :
      CallsRefineOn pre (fun allocation state memory =>
          WithCounts 0 good allocation state memory ∧ within allocation state memory)
        program runtime projectionIds P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext
        callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (exacts :
      TableCallsRefineAt Source.Model.ExactOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (bytes :
      TableCallsRefineAt Source.Model.ByteArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {drops tails : Bool}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails drops code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked code = true)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state ∧ (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun
              (ClightCallRunAt
                (fun allocation state memory =>
                  WithCounts 0 good allocation state memory ∧ within allocation state memory)
                program runtime projectionIds) P name
              function resultTyped arguments state finalState result) P functions R)
    (lets :
      ∀ declaration ∈ ContractLine.countedLets code,
        LetPreservesWith invariant { primitives with call := R } declaration)
    (callsPre :
      ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            InvariantHolds invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                arguments.toList values →
                pre name values source)
    {bigs closures scalars : Bool}
    (decs :
      drops = true → ∀ objectId ∈ countedDecIds code,
        CountedDropFrees projectionIds good invariant objectId bigs
          (closures := closures) (scalars := scalars))
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (withinExisting :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state laterState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          within allocation state memory → within laterAllocation laterState laterMemory)
    (withinAssign :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state laterState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃composites : CompositeEnvironment⦄
        ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄ ⦃localType type : Clight.CType⦄
        ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄ ⦃value : Value⦄,
        targetLocals identifier = some (block, localType) →
          Memory.assignLocation composites type memory block offset bitfield value =
            some laterMemory →
          within allocation state memory → within allocation laterState laterMemory)
    (withinEntry :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          within allocation state memory)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          (∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            InvariantHolds invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                argumentArray.toList values →
                pre callee.directContext.currentFunction values source) →
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            ([WithCounts 0 good] ++ invariantPremises invariant)
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation)) :=
      by exact fun allowed => absurd allowed Bool.false_ne_true)
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
      nofun) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] :=
  countedFramedLocatedRecursiveOnSites (facts := fun _ => invariant) checkedProgramInput
    baseContext_eq closed keeps keepsIncrement keepsStore keepsPreserve refined arrays nats exacts
    bytes rows ready line entries
    ⟨CountedSites.of_invariant (drops := false) incKeeps scalarKeeps usizeKeeps lets callsPre nofun,
      fun dropping => fun found =>
        decs dropping _ (found.countedDecIds_subset (by simp [countedDecIds]))⟩ returnsReady
    placed reads valueTyped filled onceReads withinExisting withinAssign withinEntry
    (fun allowed _ _ => restarts allowed) scalarHeaders

/--
**The body simulation of the contract route with count steps, on the states of an invariant.**
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops` at a call relation `R` contained in the
closed calls of `P` over `primitives` with the `Array` calls (`Primitives.withArrayCalls`) and at
drops of big numbers. Each call of `R` is a closed call with the `Nat` calls, the exact quotients
and the reads of a byte array as well (`Source.closedCall_of_le`); no operation of the table of the
exported `Nat` runtime functions, no exact quotient and no read of a byte array has a call there
(`TableCallsRefineAt.of_closedCall` at `Source.Model.NatCallOp.call_of_withArrayCalls`,
`Source.Model.ExactOp.call_of_withNatCalls` and `Source.Model.ByteArrayOp.call_of_withExacts`); a
call of a name that no declaration of `P` has is a call of `primitives` with the `Array` calls
(`Source.prim_of_closedCall_outside`); every object that a dropped local reads is a big number
(`Payload.mpz`) and `good` ties the source heap to a headed ghost, whose tie gives the header of
each big number (`CountedDropFrees.of_mpz`). It holds for every program.
-/
theorem countedFramedLocatedRecursiveOn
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    (incKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool},
        InvariantHolds invariant source →
          CertiLean.Runtime.Increment value count check false source later →
            InvariantHolds invariant later)
    (scalarKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr},
        InvariantHolds invariant source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            InvariantHolds invariant later)
    (usizeKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat},
        InvariantHolds invariant source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            InvariantHolds invariant later)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refined :
      CallsRefineOn pre (fun allocation state memory =>
          WithCounts 0 good allocation state memory ∧ within allocation state memory)
        program runtime projectionIds P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext
        callee.lowered.function R)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {drops tails : Bool}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails drops code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked code = true)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state ∧ (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun
              (ClightCallRunAt
                (fun allocation state memory =>
                  WithCounts 0 good allocation state memory ∧ within allocation state memory)
                program runtime projectionIds) P name
              function resultTyped arguments state finalState result) P functions R)
    (lets :
      ∀ declaration ∈ ContractLine.countedLets code,
        LetPreservesWith invariant { primitives with call := R } declaration)
    (callsPre :
      ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            InvariantHolds invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                arguments.toList values →
                pre name values source)
    (decs :
      drops = true → ∀ objectId ∈ countedDecIds code,
        (∃ ghost : MpzGhost,
          ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
            {memory : Memory.State},
            good allocation source memory → ghost.headed.Ties allocation source.heap memory) ∧
        KeepsDecrement good ∧ KeepsRelease good ∧
        (∀ {source : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
          {object : CertiLean.Runtime.HeapObject},
          InvariantHolds invariant source → source.read objectId = some (.heap address) →
            source.heap address = some object → ∃ value, object.payload = .mpz value) ∧
        ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
          {check : Bool},
          InvariantHolds invariant source → source.read objectId = some value →
            CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
              InvariantHolds invariant later)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (withinExisting :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state laterState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          within allocation state memory → within laterAllocation laterState laterMemory)
    (withinAssign :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state laterState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃composites : CompositeEnvironment⦄
        ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄ ⦃localType type : Clight.CType⦄
        ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄ ⦃value : Value⦄,
        targetLocals identifier = some (block, localType) →
          Memory.assignLocation composites type memory block offset bitfield value =
            some laterMemory →
          within allocation state memory → within allocation laterState laterMemory)
    (withinEntry :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          within allocation state memory)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [WithCounts 0 good]
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation)) :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] :=
  countedFramedLocatedRecursiveOnDrops
    checkedProgramInput baseContext_eq
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ withArrays => Or.inl (Or.inl (Or.inl withArrays)))
        (closed _ _ _ _ _ called))
    keeps keepsIncrement keepsStore keepsPreserve incKeeps scalarKeeps usizeKeeps refined arrays
    (TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
      (fun op _ _ _ _ withArrays => op.call_of_withArrayCalls withArrays) closed)
    (TableCallsRefineAt.of_closedCall
      (fun op _ _ _ _ withArrays =>
        Source.Model.ExactOp.call_of_withNatCalls (op := op) rfl (Or.inl withArrays))
      closed)
    (TableCallsRefineAt.of_closedCall
      (fun op _ _ _ _ withArrays =>
        Source.Model.ByteArrayOp.call_of_withExacts (op := op) rfl (Or.inl (Or.inl withArrays)))
      closed)
    (fun _ _ _ _ _ _ _ outside called =>
      Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
    ready line entries lets callsPre
    (fun dropping objectId member => CountedDropFrees.of_mpz (decs dropping objectId member))
    returnsReady placed reads valueTyped filled onceReads
    withinExisting withinAssign withinEntry fun allowed continuation argumentArray resultId _ =>
      (restarts allowed continuation argumentArray resultId).append_entryPremises _

/--
**The body simulation of the contract route with count steps.**

`CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` without invariant: every body certified at
`counted = true` that passes `ContractLine.checkCounted` simulates under the one entry premise
`WithCounts 0 good`, for every `good` with the laws of the tie (`TieKeeps`), of an increment
(`KeepsIncrementZero`), of a scalar store (`KeepsReplaceStore`) and of target activity that keeps
every block (`KeepsPreserveTarget`), whose typed calls refine under `WithCounts 0 good`, also from
the arguments that the C functions take (`entries`). It holds for every program.
-/
theorem countedFramedLocatedRecursive_at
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    (refined : CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name =>
          EntriesRun (ClightCallRunAt (WithCounts 0 good) program runtime projectionIds) P name)
        P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext
        callee.lowered.function R)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells false false code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCounted excluded checked code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] :=
  countedFramedLocatedRecursiveOn checkedProgramInput baseContext_eq closed keeps keepsIncrement
    keepsStore keepsPreserve (invariant := none) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) (within := fun _ _ _ => True)
    (CallsRefineAt.on (pre := fun _ _ _ => True) refined).and_true arrays ready line
    (entries.imp fun _ _ _ _ _ _ _ run _ =>
      run.imp fun _ ran =>
        ran.of_good (fun _ _ _ holds => holds.1) fun _ _ _ holds => ⟨holds, trivial⟩)
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun dropping => nomatch dropping)
    returnsReady placed reads valueTyped filled onceReads (by intros; trivial) (by intros; trivial)
    (by intros; trivial)

end CalleeBodyReadyWith

end CountedRoute

end CertiLean.CompCert.V318.Concrete.Runtime
