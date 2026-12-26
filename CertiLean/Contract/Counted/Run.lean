/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Contract.CountedLine
import CertiLean.Simulation.Contract.Increment
import CertiLean.Simulation.Contract.Route
import CertiLean.Simulation.Concrete.Call.AllTables
import CertiLean.Simulation.Concrete.Heap.Counted.Steps
import CertiLean.Simulation.Concrete.Heap.Counted.Cascade
import CertiLean.Simulation.Concrete.Heap.Counted.Release
import CertiLean.Simulation.Concrete.Heap.Decrement.Mpz
import CertiLean.Simulation.Concrete.Call.OrdinaryWarm

/-!
# The nodes of the contract route with count steps

`ContractLine.check` (Simulation/Contract/Route.lean) takes the bodies of the contract route at
`counted = false`: its only count step is a persistent increment, which has no C statement.
This module gives the premises and the steps of the nodes with counts: nonpersistent increments and
decrements run with the counts (`CountsReady 0`) next to the memory-reading invariant `good` of the
route (for instance the tie `MpzTied ghost entry`, Simulation/Contract/Increment.lean). The bodies are
in `Simulation/Contract/Counted.lean`.


* `WithCounts headroom good`: `CountsReady headroom` and `good` at once;
* `TieSteps.preserveCounts`, `TieSteps.writeCounts` and
  `TieSteps.freeListCounts`: the laws `preserve`, `write` and `freeList` of `TieKeeps` hold for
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
  (`CountedDropReady.frees`): an object of a final count asks only that its release free objects of
  the kinds of the deletion loop (`ReleaseKindsAt`), with no bound on their counts;
  `CountedDropSites` is `CountedSites` with it at the decrements (`CountedSites.frees`);
* `CountedRun`: what the steps ask of the program, the tie, the calls and the reads, beside the
  certificate of the node. `CountedRun.letStep`, `CountedRun.incStep` and `CountedRun.decStep` are the
  steps of one `let`, one nonpersistent increment and one nonpersistent decrement: from a certificate of the
  node before any code, they carry a simulation of the code that follows to the node, before every
  Clight tail, at every lexical root and for every result relation.

All results are operational refinement statements (compiler IR → C refinement) for every program.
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

/-- `KeepsConstructor projectionIds good info`: `good` survives the allocation of a constructor
object `info` with the write of its local, at every later world and every memory that keeps the
block of each allocated source address. The last hypothesis gives the scalar areas of the
constructor objects after the step from those before it, for a constructor with no `size_t` field
and fewer than eight scalar bytes: `lean_alloc_ctor` zeroes the last word of the block, so a wider
scalar area is undefined until its setters run. A predicate with the laws of `TieKeeps` has the law
at every constructor (`TieKeeps.keepsConstructor`). -/
def KeepsConstructor (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) (info : CtorInfo) :
    Prop :=
  ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
    ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄
    ⦃fields : List CertiLean.Runtime.Value⦄ ⦃fvarId : FVarId⦄ ⦃value : CertiLean.Runtime.Value⦄,
    good allocation state memory →
      AllocationStateRelation projectionIds reserved allocation state memory →
      allocation.Extends laterAllocation →
      (∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.PreservesReservedBlocks (· = allocation.embedding address) laterMemory) →
      (info.usize = 0 → info.ssize < 8 →
        EmbeddedConstructorScalarHeapRelation allocation.embedding state.heap memory →
          EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
            ((state.allocateConstructor info fields).1.write fvarId value).heap laterMemory) →
      good laterAllocation ((state.allocateConstructor info fields).1.write fvarId value)
        laterMemory

/-- A predicate with the laws of `TieKeeps` survives the allocation of every constructor. -/
theorem TieKeeps.keepsConstructor {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) (info : CtorInfo) :
    KeepsConstructor projectionIds good info :=
  fun _ _ _ _ _ _ _ _ _ holds relation extension frames _ =>
    keeps.allocateConstructor holds relation extension frames

/-- The law `preserve` of `TieSteps` for `WithCounts headroom good`: a step that keeps the source
state and every existing block keeps the counts (`CountsReady.preserveTarget`) and `good`. -/
theorem TieSteps.preserveCounts {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieSteps projectionIds good) {headroom : Nat} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    (both : WithCounts headroom good allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    WithCounts headroom good laterAllocation state laterMemory :=
  ⟨both.1.preserveTarget relation extension preserved,
    keeps.preserve both.2 relation extension preserved⟩

/-- The law `write` of `TieSteps` for `WithCounts headroom good`: the write of a source local
keeps the heap, and the assignment of a local block keeps the block of every heap object, which
is no local block (`AllocationStateRelation.heapBlock_not_reserved`), with its count word and
its access rights (`Memory.assignLocation_agreesAt_of_ne`). -/
theorem TieSteps.writeCounts {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieSteps projectionIds good) {headroom : Nat}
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

/-- The law `freeList` of `TieSteps` for `WithCounts headroom good`: the release of blocks of
`reserved`, which the world avoids, keeps the block of every heap object with its count word and
its access rights (`Memory.State.freeList_agreesAt_of_blocks_ne`). -/
theorem TieSteps.freeListCounts {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieSteps projectionIds good) {headroom : Nat} {reserved : Block → Prop}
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
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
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
        targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root
        [WithCounts headroom good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, otherType⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root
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
        targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => InvariantHolds invariant sourceState,
            good])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root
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
`CountedDropFrees projectionIds good invariant objectId bigs after closures scalars containers` is
weaker than `CountedDropReady` (`CountedDropReady.frees`) and enough for every step of the route:
`good` is kept by count writes (`KeepsDecrement`) and releases (`KeepsRelease`); at every state of
`invariant` and `good` the local is `DecrementFreesAt` (at a final count: a constructor whose fields
stay alive, an object whose release frees only objects of the kinds of the deletion loop,
`ReleaseKindsAt`, or a big number with its header), with no bound on the counts
of the objects that the release reaches; every decrement of the value of `objectId` from a state of
`invariant` ends in a state of `after` (`invariant` by default). With `closures` (default `false`)
the release may reach closures, whose blocks `good` relates to the source closures
(`EmbeddedClosureHeapRelation`). With `bigs` it may reach big numbers, and `DecrementFreesAt` asks
their headers in that case only. With `containers` (default `false`) it may reach counted arrays,
thunks and references, and `DecrementFreesAt` asks their words at their blocks.
-/
def CountedDropFrees (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (invariant : Option (CertiLean.Runtime.State → Prop)) (objectId : FVarId)
    (bigs : Bool := false) (after : Option (CertiLean.Runtime.State → Prop) := invariant)
    (closures scalars containers : Bool := false) : Prop :=
  KeepsDecrement good ∧ KeepsRelease good ∧
    (∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
      {memory : Memory.State},
      InvariantHolds invariant source → good allocation source memory →
        DecrementFreesAt objectId allocation source memory closures bigs scalars containers) ∧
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
fact to the fact of its continuation, with the flag `closures` of its release cascade. With
`scalars` enabled the cascade may also release strings, scalar arrays, files and locks. The body
proof takes their headers from `good`.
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
    (code : Code .impure) (closures scalars containers : Bool := false) : Prop where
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
            closures scalars containers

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
    {drops bigs closures scalars containers : Bool}
    {facts : Code .impure → Option (CertiLean.Runtime.State → Prop)} {code sub : Code .impure}
    (sites :
      CountedDropSites projectionIds good primitives pre drops bigs facts code closures scalars
        containers)
    (suffix : CountedSuffix code sub) :
    CountedDropSites projectionIds good primitives pre drops bigs facts sub closures scalars
      containers :=
  ⟨sites.steps.sub suffix, fun dropping => fun found => sites.decs dropping (suffix.trans found)⟩

/-- A `let` whose value is no full application is no self tail call. -/
theorem isTailCall_let_eq_false {context : Direct.Context} {declaration : LetDecl .impure}
    {next : Code .impure}
    (other : ∀ name arguments, declaration.value ≠ .fap name arguments) :
    Direct.isTailCall context (.let declaration next) = false :=
  Bool.eq_false_iff.mpr fun tail => other _ _ (isTailCall_decompose tail).declarationValue

/-- A read of a declaration other than the current one is no self tail call. -/
theorem notTail_of_read {context : Direct.Context} {declaration : LetDecl .impure}
    {next : Code .impure} {name : Name} (value : declaration.value = .fap name #[])
    (other : (context.currentFunction == name) = false) :
    Direct.isTailCall context (.let declaration next) = false := by
  refine Bool.eq_false_iff.mpr fun tail => ?_
  have same := (isTailCall_decompose tail).declarationValue
  rw [value] at same
  injection same with named
  exact absurd other (by simp [named])

/-- `CallResultType.of_checkExtern_withArrayCalls` over the primitives with the calls of all tables:
a name that `CallResultType.checkExtern` accepts is the name of no operation of a table, so its
closed calls are those over `primitives`. -/
theorem CallResultType.of_checkExtern_withTables {gives : Source.Model.ForeignAnswers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {name : Name} {type : Expr}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (checked : CallResultType.checkExtern P name type = true)
    (externCalls :
      ∀ arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (call :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTables gives).call Source.Model.enter Source.Model.leave name arguments
        state finalState result) :
    GeneratedValueType result type := by
  have other {candidate : Name} (absent : CallResultType.externType? candidate = none) :
      candidate ≠ name := by
    rintro rfl
    simp [CallResultType.checkExtern, absent] at checked
  have outside : ∀ d ∈ P, d.name ≠ name := fun d member named => by
    have parts := checked
    rw [CallResultType.checkExtern, Bool.and_eq_true] at parts
    have undeclared := List.all_eq_true.mp parts.1 d member
    simp [named] at undeclared
  exact CallResultType.of_prim checked (externCalls _ _ _ _
    (CertiLean.Runtime.Primitives.call_of_withTables
      (fun op => other (CallResultType.externType?_arrayOp op))
      (fun op => other (CallResultType.externType?_natCallOp op))
      (fun op => other (CallResultType.externType?_exactOp op))
      (fun kind op => other (CallResultType.externType?_familyOp kind op))
      (Source.prim_of_closedCall_outside outside call)))

/-- Every `CountedLetSite` is a `CountedLetCall`: a value that is no call has no precondition. -/
theorem CountedLetSite.letCall {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {here next stripped : Option (CertiLean.Runtime.State → Prop)}
    {declaration : LetDecl .impure}
    (site : CountedLetSite primitives pre here next stripped declaration) :
    CountedLetCall primitives pre here next declaration := by
  refine ⟨site.step, fun name arguments value => ?_⟩
  exact (site.call (.inl ⟨name, arguments, value⟩)).2 name arguments value

/--
**What the steps of the counted route ask beside the certificate of a node**, at the callee
`callee` of a program with the certificate `certified`: the program and context of the callee, the
tie `good` with the laws of the steps (`TieKeeps`, `KeepsIncrementZero`, `KeepsPreserveTarget`), and
the runs of the calls of `R`, the closed calls over `primitives` with the calls of all tables
(`Primitives.withTables`), where the foreign calls have the answers `gives`. Every call of
`functions` refines under `WithCounts 0 good` and the frame condition `within` (`refined`,
`entries`), and so do the calls of the tables (`arrays`, `nats`, `exacts`, `runtimeCalls`); `rows` types
the calls of the names outside `P`; the static values of `pointers` and the once cells `cells` hold
the values `staticValue` and `cellValue` that their reads return. `within` holds at the entry of
every callee and outlives the memory changes of the caller. None of these mentions a code, so one
`CountedRun` serves every node of the body, and its steps (`letStep`, `incStep`, `decStep`) hold
before every Clight tail, at every lexical root and for every result relation.
-/
structure CountedRun (gives : Source.Model.ForeignAnswers)
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : JoinedCallee program runtime)
    (R : Source.CallRel (CertiLean.Runtime.model primitives))
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (checked : List (Decl .impure))
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (returnType : Expr)
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (staticValue cellValue : Name → SourceValue) (excluded : List Name := []) : Prop where
  programInput : program.input = certified.program
  baseContext_eq : callee.baseContext = resolved.context runtimeBoundary
  closed :
    ∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTables gives).call Source.Model.enter Source.Model.leave name arguments
        state finalState result
  keeps : TieSteps projectionIds good
  keepsIncrement : KeepsIncrementZero good
  keepsPreserve : KeepsPreserveTarget good
  refined :
    CallsRefineOn pre (fun allocation state memory =>
        WithCounts 0 good allocation state memory ∧ within allocation state memory)
      program runtime projectionIds P functions R
  arrays :
    TableCallsRefineAt Source.Model.ArrayOp.countedTable (WithCounts 0 good) program runtime
      projectionIds P primitives callee.directContext
      callee.lowered.function R
  nats :
    NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
      callee.directContext callee.lowered.function R
  exacts :
    TableCallsRefineAt Source.Model.ExactOp.table (WithCounts 0 good) program runtime
      projectionIds P primitives callee.directContext callee.lowered.function R
  runtimeCalls :
    ∀ kind : Source.Model.CallFamily,
      TableCallsRefineAt (kind.table gives) (WithCounts 0 good) program runtime projectionIds P
        primitives callee.directContext callee.lowered.function R (checkedParameters excluded kind)
  rows :
    ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
      functions name = some function → (∀ d ∈ P, d.name ≠ name) →
        R name arguments state finalState result →
          primitives.withArrayCalls.call name arguments state finalState result
  entries :
    CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        pre name arguments state ∧ (∀ c ∈ checked, c.name ≠ name) →
          EntriesRun
            (ClightCallRunAt
              (fun allocation state memory =>
                WithCounts 0 good allocation state memory ∧ within allocation state memory)
              program runtime projectionIds) P name
            function resultTyped arguments state finalState result) P functions R
  placed :
    (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
      rootAllocation rootMemory
  reads :
    ∀ entry ∈ pointers, ∀ {arguments state finalState result},
      R entry.1 arguments state finalState result →
        finalState = state ∧ result = staticValue entry.1
  valueTyped : ∀ entry ∈ cells, GeneratedValueType (cellValue entry.1) entry.2.1
  filled :
    ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
      ∀ {init : Clight.Ident} {initBlock : Block},
        (Global.ofProgram program.input).findSymbol init = some initBlock →
          RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
            rootAllocation (cellValue name) slot cell init
  onceReads :
    ∀ entry ∈ cells, ∀ {arguments state finalState result},
      R entry.1 arguments state finalState result →
        finalState = state ∧ result = cellValue entry.1
  withinExisting :
    ∀ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state laterState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
      allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
        within allocation state memory → within laterAllocation laterState laterMemory
  withinAssign :
    ∀ ⦃allocation : BlockAllocation⦄ ⦃state laterState : CertiLean.Runtime.State⦄
      ⦃memory laterMemory : Memory.State⦄ ⦃composites : CompositeEnvironment⦄
      ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄ ⦃localType type : Clight.CType⦄
      ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄ ⦃value : Value⦄,
      targetLocals identifier = some (block, localType) →
        Memory.assignLocation composites type memory block offset bitfield value =
          some laterMemory →
        within allocation state memory → within allocation laterState laterMemory
  withinEntry :
    ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
      ⦃memory : Memory.State⦄,
      RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
          rootAllocation →
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
        within allocation state memory

namespace CountedRun

variable
    {gives : Source.Model.ForeignAnswers}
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
    {callee : JoinedCallee program runtime}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {checked : List (Decl .impure)}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {staticValue cellValue : Name → SourceValue} {excluded : List Name}
    (run :
      CountedRun gives certified program runtime projectionIds P primitives functions callee R good
        pre within pointers cells checked reserved rootMemory returnType targetLocals rootAllocation
        staticValue cellValue excluded)

include run

/-- The names of the definitions of the program are distinct. -/
theorem namesNodup : (program.input.definitions.map Prod.fst).Nodup := by
  rw [run.programInput]
  exact certified.definitionNamesNodup

/-- The context of the callee is that of the certified unit at its declaration. -/
theorem directContext_eq :
    callee.directContext = {
      resolved.context runtimeBoundary with
      currentFunction := callee.declaration.name
      currentParameters := callee.declaration.params
    } := by
  rw [callee.context_eq, run.baseContext_eq]

/-- The literals of the callee's context are those of the target. -/
theorem compatibility :
    NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
  programNatLiteralTargetCompatibilityAtDeclaration certified run.directContext_eq rfl

section Steps

variable {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model { primitives with call := R }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {here there : Option (CertiLean.Runtime.State → Prop)}
    {tails drops : Bool}

/-- An ordinary call in the counted module. A variable-only call needs no setup.
For erased arguments the caller resolves `lean_box` in the certified program and
uses the local allocation at this very entry to rule out shadowing. -/
theorem callStep {declaration : LetDecl .impure} {next : Code .impure}
    (call : CallLet program callee.directContext callee.lowered.function functions declaration)
    (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
    (parameterTypes :
      CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList = true)
    (resultType : CallResultType.checkModule P call.name declaration.type = true)
    (setup : (∀ argument ∈ call.arguments.toList, argument ≠ .erased) ∨
      Nonempty (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (site : CountedLetCall { primitives with call := R } pre here there declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) there program runtime
        { primitives with call := R } projectionIds callee.directContext callee.lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail root [WithCounts 0 good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) here program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) clightTail root [WithCounts 0 good] := by
  intro valid avoids below unreserved _ _ _ _ _ located
  have setups : CallArgumentsSetups { primitives with call := R } program runtime projectionIds
      callee.directContext targetLocals call.arguments.toList
      (call.function.parameters.map Prod.snd) := by
    rcases setup with variables | ⟨⟨header⟩⟩
    · exact AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes variables
    exact AllocationRemainingFVarReads.callArgumentsSetups header run.compatibility
      (fun temps memory =>
        Clight1.BoxCallExecution.resolvedTarget (temps := temps) certified header
          (run.programInput ▸ Laws.globalEnvironment program runtime memory)
          (Laws.functionClassification program runtime)
          (ClightSemantics.FunctionEntry1LocalAllocation.elim
            located.entry.invariant.localEntry.functionAllocation (·.localAbsent
              (callee.functionNames.runtimeIdentifierAbsent Clight1.BoxHeader.boxName
                header.boxIdentifier BoxFunctionNames.boxGeneratedNameSeparation
                header.runtime.initialization.boxIdentifier_eq))))
      call.argumentTypes
  exact (
    (LocatedRecursiveWith.callLetStepAt_of_lowering
      (good := fun allocation state memory =>
        WithCounts 0 good allocation state memory ∧ within allocation state memory)
      (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
        ⟨run.keeps.preserveCounts tied.1 relation.runtime extension preserved,
          run.withinExisting extension preserved tied.2⟩)
      (fun _ _ _ _ _ _ _ outcome _ _ tied =>
        ⟨run.keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
            outcome.assignment,
          run.withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
      call.toCallLetTarget
      (run.refined.callLetRefinesAt call.toCallLetTarget
        (site.2 _ _ call.toCallLetTarget.value_eq))
      notTail (CallParameterTypes.of_checkModule parameterTypes)
      setups
      (by
        intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
        exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
          argumentsLowering fresh⟩)
      (fun _ _ _ result _ => CallResultType.of_checkModule resultType result)
      site.1
      (nextRecursive.change_entryPremise
        fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
      fun _ _ _ premises extension preserved tied =>
        ⟨tied, run.withinEntry premises extension preserved⟩) valid avoids below unreserved located

/-- An ordinary call of a function of the module, from the arguments at its parameters that are not
void. The function may be the caller itself. -/
theorem memberStep {declaration : LetDecl .impure} {next : Code .impure}
    (call : OrdinaryCallLet program callee.directContext callee.lowered.function declaration)
    {function : Clight.Function} (found : functions call.name = some function)
    (internal : call.fundef = .internal function)
    (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
    (parameterTypes :
      CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList = true)
    (variables :
      ∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList, argument ≠ .erased)
    (declared : ∃ d ∈ P, d.name = call.name)
    (mask :
      ∀ d ∈ P, d.name = call.name →
        d.params.toList.map (fun parameter => parameter.type.isVoid) =
          call.parameters.map fun parameter => parameter.type.isVoid)
    (resultType : CallResultType.checkModule P call.name declaration.type = true)
    (checkedValue : ContractLine.checkValue excluded checked declaration.value = true)
    (site : CountedLetCall { primitives with call := R } pre here there declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) there program runtime
        { primitives with call := R } projectionIds callee.directContext callee.lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail root [WithCounts 0 good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) here program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) clightTail root [WithCounts 0 good] := by
  have outside : ∀ c ∈ checked, c.name ≠ call.name := fun c member named => by
    have value := checkedValue
    rw [call.value_eq] at value
    have hit : (checked.any fun d => d.name == call.name) = true :=
      List.any_eq_true.mpr ⟨c, member, by simp [named]⟩
    simp [ContractLine.checkValue, hit] at value
  exact
    (LocatedRecursiveWith.ordinaryCallLetStepOn
      (precondition := fun name arguments state =>
        pre name arguments state ∧ ∀ c ∈ checked, c.name ≠ name)
      (good := fun allocation state memory =>
        WithCounts 0 good allocation state memory ∧ within allocation state memory)
      (primitives := { primitives with call := R })
      (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
        ⟨run.keeps.preserveCounts tied.1 relation.runtime extension preserved,
          run.withinExisting extension preserved tied.2⟩)
      (fun _ _ _ _ _ _ _ outcome _ _ tied =>
        ⟨run.keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
            outcome.assignment,
          run.withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
      run.entries call found internal notTail parameterTypes variables declared mask resultType
      (fun _ _ holds evaluated => ⟨site.2 _ _ call.value_eq holds evaluated, outside⟩)
      site.1
      (nextRecursive.change_entryPremise
        fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
      fun _ _ _ premises extension preserved tied =>
        ⟨tied, run.withinEntry premises extension preserved⟩

/--
**One `let` of the counted route, before any code.** A certificate of the `let` before some code
`rest` (`CalleeBodyReadyWith … (.let declaration rest)`), whose value passes
`ContractLine.checkValue`, moves a simulation of any code `next` at the fact `there` to one of
`.let declaration next` at the fact `here`, both under the entry premise `WithCounts 0 good`, when
neither `let` is a self tail call and the `let` steps from `here` to `there`, with the
precondition of its call at `here` (`CountedLetCall`), and when `good` survives the allocation of
the constructor of the `let` (`constructors`, `TieKeeps.keepsConstructor` at every constructor).
The two codes are unrelated: the certificate of a `let` reads its code only to exclude a self tail
call. A constructor is the step of the allocation and its object fields; the scalar setters after
it are nodes of their own.
-/
theorem letStep {declaration : LetDecl .impure} {rest next : Code .impure}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails drops (.let declaration rest))
    (restNotTail : Direct.isTailCall callee.directContext (.let declaration rest) = false)
    (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
    (checkedValue : ContractLine.checkValue excluded checked declaration.value = true)
    (site : CountedLetCall { primitives with call := R } pre here there declaration)
    (constructors :
      ∀ ⦃info : CtorInfo⦄ ⦃arguments : Array (Arg .impure)⦄,
        declaration.value = .ctor info arguments → KeepsConstructor projectionIds good info)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) there program runtime
        { primitives with call := R } projectionIds callee.directContext callee.lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail root [WithCounts 0 good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) here program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) clightTail root [WithCounts 0 good] := by
  cases ready with
  | erased boxHeader literalRefinement valueShape objectType _ =>
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (functionDeclaration := callee.declaration)
          ⟨run.programInput, run.directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement (.of_erased valueShape) (by decide) objectType
          (fact := InvariantHolds here) (nextFact := InvariantHolds there)
          (fun holds evaluation => site.1 holds evaluation) (extra := good)
          (fun located edge holds =>
            run.keeps.write
              (run.keeps.preserve holds located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation)
              edge.child.entry.invariant.state
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
          (LocatedRecursiveWith.counted_of_withCounts nextRecursive))
  | scalarConstructor boxHeader literalRefinement valueShape scalar fit objectType _ =>
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (functionDeclaration := callee.declaration)
          ⟨run.programInput, run.directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement (by rw [valueShape]; exact .constructor scalar) fit objectType
          (fact := InvariantHolds here) (nextFact := InvariantHolds there)
          (fun holds evaluation => site.1 holds evaluation) (extra := good)
          (fun located edge holds =>
            run.keeps.write
              (run.keeps.preserve holds located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation)
              edge.child.entry.invariant.state
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
          (LocatedRecursiveWith.counted_of_withCounts nextRecursive))
  | natural literalHeader literalRefinement valueShape range objectType _ =>
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed holds rootExtension preserved execution =>
          LocatedEntryRelation.naturalLetSimulation
            (certified := certified) (primitives := { primitives with call := R })
            (functionDeclaration := callee.declaration)
            ⟨run.programInput, run.directContext_eq, callee.functionNames⟩ literalHeader
            literalRefinement valueShape range objectType located typed execution
            fun edge evaluation childTyped nextExecution =>
              nextRecursive.elim_entryPremise premises edge.child
                (run.keeps.writeCounts
                  (run.keeps.preserveCounts tied located.entry.invariant.state.runtime
                    edge.execution.targetExecution.allocationExtension
                    edge.execution.targetExecution.callPreservation)
                  edge.child.entry.invariant.state
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult)
                childTyped (site.1 holds evaluation)
                (rootExtension.trans edge.execution.targetExecution.allocationExtension)
                ((preserved.existing premises
                    edge.execution.targetExecution.callPreservation).assignLocation
                  premises edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult)
                nextExecution
  | scalarLiteral literalRefinement valueShape scalarLiteral _ =>
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed holds rootExtension preserved execution =>
          LocatedEntryRelation.scalarLiteralLetSimulation
            (certified := certified) (primitives := { primitives with call := R })
            (functionDeclaration := callee.declaration) ⟨run.directContext_eq⟩ literalRefinement
            valueShape scalarLiteral located typed execution
            fun edge evaluation childTyped nextExecution =>
              nextRecursive.elim_entryPremise premises edge.child
                (run.keeps.writeCounts tied edge.child.entry.invariant.state
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment)
                childTyped (site.1 holds evaluation) rootExtension
                (preserved.assignLocation premises
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment)
                nextExecution
  | @box _ _ sourceType _ includes scalarBoxHeader boxingRefinement littleEndian valueShape _ =>
      have tagged : taggedBoxType? sourceType = true := by
        simpa [ContractLine.checkValue, valueShape] using checkedValue
      exact LocatedRecursiveWith.taggedBoxLetStep_at (certified := certified)
        (primitives := { primitives with call := R }) (good := WithCounts 0 good)
        (fun _ _ _ _ _ _ both relation extension preserved =>
          run.keeps.preserveCounts both relation extension preserved)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ both laterRelation lookup assignment =>
          run.keeps.writeCounts both laterRelation lookup assignment)
        includes scalarBoxHeader run.programInput callee.functionNames
        ⟨boxingRefinement.box, boxingRefinement.unbox⟩ littleEndian valueShape tagged site.1
        nextRecursive
  | constructor includes setterHeader valueShape reference _ =>
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedReferenceConstructorLetRecursiveScalar
          (certified := certified) (functionDeclaration := callee.declaration) includes
          run.programInput run.directContext_eq callee.functionNames setterHeader valueShape
          reference (by decide) (fact := InvariantHolds here)
          (nextFact := InvariantHolds there)
          (fun holds _ evaluation => site.1 holds evaluation) (extra := good)
          (fun allocated extension frames ⟨_, relation⟩ scalarHeap holds => by
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp allocated
            exact constructors valueShape holds relation extension
              (fun address object found => (frames address object found).2) scalarHeap)
          (LocatedRecursiveWith.counted_of_withCounts nextRecursive))
  | constructorSetters includes _ setterHeader _ _ valueShape reference _ =>
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedReferenceConstructorLetRecursiveScalar
          (certified := certified) (functionDeclaration := callee.declaration) includes
          run.programInput run.directContext_eq callee.functionNames setterHeader valueShape
          reference (by decide) (fact := InvariantHolds here)
          (nextFact := InvariantHolds there)
          (fun holds _ evaluation => site.1 holds evaluation) (extra := good)
          (fun allocated extension frames ⟨_, relation⟩ scalarHeap holds => by
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp allocated
            exact constructors valueShape holds relation extension
              (fun address object found => (frames address object found).2) scalarHeap)
          (LocatedRecursiveWith.counted_of_withCounts nextRecursive))
  | projection projectionIds_eq certificate composites_eq valueShape objectType _ =>
      subst projectionIds_eq
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed holds rootExtension preserved execution =>
          LocatedEntryRelation.projectionLetSimulation
            (primitives := { primitives with call := R }) certificate composites_eq
            callee.functionNames run.compatibility valueShape objectType located typed execution
            fun outcome _ _ evaluation preservation childLocated childTyped nextExecution =>
              nextRecursive.elim_entryPremise premises childLocated
                (run.keeps.writeCounts
                  (run.keeps.preserveCounts tied located.entry.invariant.state.runtime
                    outcome.allocationExtension preservation)
                  childLocated.entry.invariant.state outcome.destinationLookup
                  outcome.assignment)
                childTyped (site.1 holds evaluation)
                (rootExtension.trans outcome.allocationExtension)
                ((preserved.existing premises preservation).assignLocation
                  (assignedMemory := outcome.finalMemory) premises outcome.destinationLookup
                  outcome.assignment)
                nextExecution
  | call call _ parameterTypes variables resultType _ =>
      exact run.callStep call notTail parameterTypes resultType (.inl variables) site nextRecursive
  | rowCall call _ outside variables resultTyped _ =>
      exact
        (LocatedRecursiveWith.callLetStepAt_of_lowering
          (good := fun allocation state memory =>
            WithCounts 0 good allocation state memory ∧ within allocation state memory)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨run.keeps.preserveCounts tied.1 relation.runtime extension preserved,
              run.withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨run.keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              run.withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          call.toCallLetTarget
          (run.refined.callLetRefinesAt call.toCallLetTarget
            (site.2 _ _ call.toCallLetTarget.value_eq))
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _ (run.rows call.functionLookup outside called))
          site.1
          (nextRecursive.change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, run.withinEntry premises extension preserved⟩
  | externCall call _ parameterTypes variables externCalls resultType _ =>
      exact
        (LocatedRecursiveWith.callLetStepAt_of_lowering
          (good := fun allocation state memory =>
            WithCounts 0 good allocation state memory ∧ within allocation state memory)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨run.keeps.preserveCounts tied.1 relation.runtime extension preserved,
              run.withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨run.keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              run.withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          call.toCallLetTarget
          (run.refined.callLetRefinesAt call.toCallLetTarget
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
            CallResultType.of_checkExtern_withTables resultType externCalls
              (run.closed _ _ _ _ _ called))
          site.1
          (nextRecursive.change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, run.withinEntry premises extension preserved⟩
  | groundRead member valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution notLocal _ =>
      exact LocatedRecursiveWith.groundReadLetStep_entryPremise
        (frame := some ⟨reserved, rootMemory, returnType⟩)
        (statics := ⟨pointers, staticValue⟩) valueShape objectType notCurrent infoRequired
        callMode referenceMode parameters signatureObject identifierResolution notLocal member
        run.placed (run.reads _ member) site.1
        (fun _ _ _ _ _ _ _ execution relation tied =>
          run.keeps.writeCounts tied relation execution.destinationLookup execution.assignment)
        nextRecursive
  | onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
      callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
      cellResolution initResolution notLocal onceMember separated stateOffset initDefined _ =>
      obtain ⟨_, initSymbol⟩ :=
        Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
          program.input.definitions _ initDefined
      exact LocatedRecursiveWith.onceReadLetStep_entryPremise (premise := WithCounts 0 good)
        valueShape (run.valueTyped _ member)
        surfaceEmission slotLowering readName notCurrent infoRequired callMode referenceMode
        parameters onceResolution cellIdentifiers slotResolution cellResolution initResolution
        notLocal run.namesNodup onceMember separated stateOffset (run.filled member initSymbol)
        (run.onceReads _ member)
        (fun _ _ _ _ _ relation extension preservation tied =>
          run.keeps.preserveCounts tied relation.runtime extension preservation)
        (fun _ _ _ _ _ outcome tied =>
          run.keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup outcome.assignment)
        site.1 nextRecursive
  | arrayCall op call named symbol _ outside stuck dropped variables resultTyped _ =>
      exact
        LocatedRecursiveWith.presentCallLetStep_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (afterStore := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            run.keeps.preserveCounts tied relation.runtime extension preserved)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => run.arrays call op named symbol outside stuck dropped
            call.member _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            have ⟨_, _, _, step⟩ := (Source.Model.ArrayOp.step_of_withTables named stuck
              (Source.prim_of_closedCall_outside outside
                (run.closed _ _ _ _ _ called))).exists_step
            resultTyped _ _ _ _ step)
          (fun _ _ _ _ _ _ _ outcome _ _ _ tied =>
            run.keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          site.1 nextRecursive
  | scalarGroundRead member valueShape surfaceEmission slotLowering notCurrent infoRequired
      callMode referenceMode parameters signature identifierResolution notLocal _ =>
      exact LocatedRecursiveWith.scalarGroundReadLetStep_entryPremise
        (frame := some ⟨reserved, rootMemory, returnType⟩)
        (statics := ⟨pointers, staticValue⟩) valueShape surfaceEmission slotLowering notCurrent
        infoRequired callMode referenceMode parameters signature identifierResolution notLocal
        member run.placed (run.reads _ member) site.1
        (fun _ _ _ _ _ _ _ execution relation tied =>
          run.keeps.writeCounts tied relation execution.destinationLookup execution.assignment)
        nextRecursive
  | ordinaryMemberCall call found internal _ parameterTypes variables declared mask
      resultType _ _ _ =>
      exact run.memberStep call found internal notTail parameterTypes variables declared mask
        resultType checkedValue site nextRecursive
  | natCall op call named symbol _ outside stuck present variables resultTyped _ =>
      exact
        LocatedRecursiveWith.presentCallLetStep_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (afterStore := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            run.keeps.preserveCounts tied relation.runtime extension preserved)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => run.nats call op named symbol outside stuck present
            call.member _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (Source.Model.NatCallOp.step_of_withTables named stuck
                (Source.prim_of_closedCall_outside outside (run.closed _ _ _ _ _ called))))
          (fun _ _ _ _ _ _ _ outcome _ _ _ tied =>
            run.keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          site.1 nextRecursive
  | presentedPrimitiveCall _ _ call _ outside variables semantic _ =>
      exact
        LocatedRecursiveWith.presentCallLetStep_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (afterStore := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            run.keeps.preserveCounts tied relation.runtime extension preserved)
          call.toPresentLetTarget
          (fun _ _ _ _ _ typed =>
            semantic.runs (WithCounts 0 good)
              (fun {_ _ _ _ _ _} relation tied => run.keeps.preserveCounts tied relation)
              _ _ _ _ ⟨typed.1, semantic.sourceStepTables outside
                (run.closed _ _ _ _ _ typed.2)⟩)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ => semantic.resultTyped _ _ _ _
            (semantic.sourceStepTables outside (run.closed _ _ _ _ _ called)))
          (fun _ _ _ _ _ _ _ outcome _ _ _ tied =>
            run.keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          site.1 nextRecursive
  | exactCall op call named symbol _ outside stuck dropped variables resultTyped _ =>
      exact
        LocatedRecursiveWith.presentCallLetStep_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (afterStore := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            run.keeps.preserveCounts tied relation.runtime extension preserved)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => run.exacts call op named symbol outside stuck dropped
            call.member _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (Source.Model.ExactOp.step_of_withTables named stuck
                (Source.prim_of_closedCall_outside outside (run.closed _ _ _ _ _ called))))
          (fun _ _ _ _ _ _ _ outcome _ _ _ tied =>
            run.keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          site.1 nextRecursive
  | runtimeCall row call named symbol _ outside stuck dropped variables resultTyped _ =>
      -- The validator checked this application, independently of unrelated declarations
      -- in the same C translation unit.
      have admitted : row.kind.name row.op ∉ excluded := by
        rw [← named]
        rw [call.value_eq] at checkedValue
        exact fun h => by simp [ContractLine.checkValue, h] at checkedValue
      exact
        LocatedRecursiveWith.presentCallLetStep_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (afterStore := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            run.keeps.preserveCounts tied relation.runtime extension preserved)
          call.toPresentLetTarget
          (fun _ _ _ _ _ =>
            run.runtimeCalls row.kind call row.op named symbol outside stuck ⟨dropped, admitted⟩
              call.member _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _ _
              (row.step_of_withTables named stuck
                (Source.prim_of_closedCall_outside outside (run.closed _ _ _ _ _ called))))
          (fun _ _ _ _ _ _ _ outcome _ _ _ tied =>
            run.keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          site.1 nextRecursive

  | apply allowed => exact absurd allowed Bool.false_ne_true
  | selfTail _ site _ | selfTailBuffered _ site =>
      exact absurd (site.selected.symm.trans restNotTail) (by decide)
  | unboxUInt32 _ _ _ valueShape | unboxNarrow _ _ _ valueShape
  | pap _ _ _ _ _ _ _ valueShape | isShared _ _ _ _ _ _ valueShape =>
      simp [ContractLine.checkValue, valueShape] at checkedValue

/-- **One nonpersistent increment of the counted route, before any code**: from a certificate of
the increment before some code `rest`, when an increment of the value of the local from a state of
`here` ends in a state of `there` (`steps`)
(`LocatedEntryRelation.countedIncRecursiveWith_zero`). -/
theorem incStep {objectId : FVarId} {count : Nat} {check : Bool} {rest next : Code .impure}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails drops (.inc objectId count check false rest))
    (steps :
      ∀ ⦃source later : CertiLean.Runtime.State⦄ ⦃value : CertiLean.Runtime.Value⦄,
        InvariantHolds here source → source.read objectId = some value →
          CertiLean.Runtime.Increment value count check false source later →
            InvariantHolds there later)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) there program runtime
        { primitives with call := R } projectionIds callee.directContext callee.lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail root [WithCounts 0 good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) here program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.inc objectId count check false next) clightTail root
      [WithCounts 0 good] := by
  cases ready with
  | inc _ includes header small _ =>
      have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
        rw [callee.context_eq, run.baseContext_eq]
        exact certified.clight.source.envelope.functionSection.directTarget_eq
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedIncRecursiveWith_zero (certified := certified) includes
          run.programInput header directTarget callee.functionNames small
          (fact := InvariantHolds here) (nextFact := InvariantHolds there)
          (fun holds read step => steps holds read step) run.keepsIncrement
          (LocatedRecursiveWith.counted_of_withCounts nextRecursive))

/-- **One nonpersistent decrement of the counted route, before any code**: from a certificate of
the decrement before some code `rest`, at a local that is `CountedDropFrees` from the fact `here` to
the fact `there`, in each of the three forms of the runtime header: the checked `lean_dec` with its
heap helper in the unit (`LocatedEntryRelation.countedCheckedDecFreeingRecursiveWith`) or external
(`countedCheckedDecFreeingRecursiveOver`), and the call of an external decrement
(`countedDecCallAtRecursiveWith`). -/
theorem decStep {objectId : FVarId} {count : Nat} {check : Bool} {objects : Option Nat}
    {rest next : Code .impure} {bigs closures scalars containers : Bool}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails drops (.dec objectId count check false objects rest))
    (frees :
      CountedDropFrees projectionIds good here objectId bigs there closures scalars containers)
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) there program runtime
        { primitives with call := R } projectionIds callee.directContext callee.lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail root [WithCounts 0 good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) here program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.dec objectId count check false objects next) clightTail root
      [WithCounts 0 good] := by
  obtain ⟨keepsDecrement, keepsRelease, live, decKeeps, closureHeap⟩ := frees
  have next := LocatedRecursiveWith.counted_of_withCounts (otherType := default) nextRecursive
  cases ready with
  | checkedDec _ _ runtime_eq includes release projectionIds_eq objectLayout
      decrementRefinement _ =>
      subst runtime_eq projectionIds_eq
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedCheckedDecFreeingRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (extra := good)
          (fact := InvariantHolds here) (nextFact := InvariantHolds there)
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ run.programInput
          release includes objectLayout run.namesNodup callee.functionNames
          (fun relation holds held => DecrementFreesAt.freeable relation (live holds held))
          decKeeps keepsDecrement keepsRelease run.keepsPreserve closureHeap next scalarHeaders)
  | mixedDec _ _ runtime_eq includes site helper decrementRefinement _ =>
      subst runtime_eq
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedCheckedDecFreeingRecursiveOver (certified := certified)
          (primitives := { primitives with call := R }) (extra := good)
          (fact := InvariantHolds here) (nextFact := InvariantHolds there)
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ run.programInput
          (.external site helper) includes run.namesNodup callee.functionNames
          (fun relation holds held => DecrementFreesAt.freeable relation (live holds held))
          decKeeps keepsDecrement keepsRelease run.keepsPreserve closureHeap next scalarHeaders)
  | externalDec _ _ includes header decrementRefinement _ =>
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedDecCallAtRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (extra := good)
          (fact := InvariantHolds here) (nextFact := InvariantHolds there)
          (closures := closures) live includes
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ run.programInput header
          callee.functionNames decKeeps keepsDecrement keepsRelease run.keepsPreserve closureHeap
          next scalarHeaders)

end Steps

end CountedRun

end CountedRoute

end CertiLean.CompCert.V318.Concrete.Runtime
