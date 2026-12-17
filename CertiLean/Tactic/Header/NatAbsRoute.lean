/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Header.NatAbs
import CertiLean.Tactic.Header.NatArithCounted

/-!
# The source step of `Int.natAbs` on the call route

`Source.Model.Prim.intNatAbs` steps `Int.natAbs` on an argument that represents the integer `i`
(`Source.Model.IntRep`) by the reference of `lean_nat_abs` to the argument
(`Source.Model.NatAbsKept`: on a nonnegative heap argument one increment and one drop of its count)
and then the literal evaluation of the natural `i.natAbs`. For every program, every runtime and
every invariant (all programs, not one example):
* `prim_inv`: a source step of `Int.natAbs` has one argument, which represents an integer `i`,
  and its result is the literal evaluation of `i.natAbs` after `NatAbsKept`;
* `clightCallRunAt`: a source step of `Int.natAbs` has a `ClightCallRunAt good` of every
  function whose call, on every value related to the argument, returns `i.natAbs` past a memory
  related to the state after `NatAbsKept` (`NatArithRun.CallReturnsNatAfter`), for every
  invariant `good` with the premises `keeps` and `grows` of
  `NatArithRun.clightCallRunAt_ofLiteral` at that state;
* `callsRefineAt`: when every source step of `Int.natAbs` has a `ClightCallRunAt good` of
  `function`, the typed calls of the modeled externs refine over `functions function` under
  `good` in every module that declares no name whose canonical name is `Int.natAbs`;
* `reads_of_mpzTied` and `admits_of_mpzTied`: the premises `reads` and `admits` of
  `natAbs_callReturn` at the tie `MpzTied`;
* `natAbsKept_dropped`: at `CountsReady 0` and the tie `MpzTied` of a ghost with the frame law,
  at every count of the argument (a count without room included, which becomes `stuck`), the
  state after `NatAbsKept` is related, with the counts and the tie, to the memory `dropped` of the
  C reference (the dropped count word stored on a nonnegative heap argument, the memory itself
  otherwise), which meets the premises `counted` and `otherwise` of `natAbs_callReturn`;
* `returns_of_withCounts`: the premise `returns` of `clightCallRunAt` for the Clight1
  `lean_nat_abs` at `WithCounts 0` of the tie, at every count of the argument;
* `clightCallRunAt_counted` and `callsRefineAt_counted`: every source step of `Int.natAbs` runs
  on the Clight1 `lean_nat_abs`, and the call route holds, at the invariant
  `WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of the counted route.
-/

namespace CertiLean.Tactic.Header.NatAbs

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- A source step of `Int.natAbs` has one argument, which represents an integer `i` at the
state, and its result is the literal evaluation of the natural `i.natAbs` from the state `kept`
after the reference of `lean_nat_abs` to the argument (`Source.Model.NatAbsKept`). -/
theorem prim_inv {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : Source.Model.Prim ``Int.natAbs arguments state finalState result) :
    ∃ va i kept, arguments = [va] ∧ Source.Model.IntRep state i va ∧
      Source.Model.NatAbsKept i va state kept ∧
      CertiLean.Runtime.LiteralEvaluation CertiLean.RuntimeLimits.lean64 (.nat i.natAbs)
        kept finalState result := by
  generalize named : ``Int.natAbs = name at step
  cases step with
  | intNatAbs representation kept evaluation =>
    exact ⟨_, _, _, rfl, representation, kept, evaluation⟩
  | row call =>
    subst named
    exact absurd (Source.Model.rowCall?_mem call) (by decide +kernel)
  | cAlias aliased ne _ =>
    subst named aliased
    exact absurd (by decide +kernel) ne
  | uintToNat kind =>
    subst named
    exact absurd (Source.ScalarKind.mem_narrowToNatNames kind) (by decide +kernel)
  | uintOfNat kind =>
    subst named
    exact absurd (Source.ScalarKind.ofNatName_mem kind) (by decide +kernel)
  | intOfInt kind =>
    subst named
    exact absurd (Source.ScalarKind.ofIntName_mem kind) (by decide +kernel)
  | intArith => exact absurd named (Source.Model.IntOp.name_ne (by decide +kernel))
  | _ =>
    first
      | exact absurd named (by decide)
      | (subst named
         cases ‹Source.ScalarKind› <;> exact absurd ‹_ = ``Int.natAbs› (by decide +kernel))

/--
**A Clight function of `Int.natAbs` refines its source step under every invariant that the call
keeps.** Let the call of `function` on every value related to an argument `va` that represents
`i` at `state`, from every memory related to `state` at which `good` holds, return `i.natAbs`
past a memory `dropped` (`returns`, `NatArithRun.CallReturnsNatAfter`) that is related to the
state `kept` after the reference of `lean_nat_abs` (`Source.Model.NatAbsKept`), where `good`
holds and which keeps the reserved blocks of the call memory. Then a source step of
`Int.natAbs` on `va` from `state` to `finalState` with the result `result` has a
`ClightCallRunAt good` of `function`, for every invariant `good` with the premises `keeps` and
`grows` of `NatArithRun.clightCallRunAt_ofLiteral` at every such `kept`: `prim_inv`, then that
theorem at the one related argument.
-/
theorem clightCallRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {ghost : MpzGhost}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (returns : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃memory : Memory.State⦄ ⦃x : Value⦄ ⦃i : Int⦄ ⦃kept : CertiLean.Runtime.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.ValueRelation va x →
          Source.Model.IntRep state i va → Source.Model.NatAbsKept i va state kept →
            ∃ dropped : Memory.State,
              AllocationStateRelation projectionIds reserved allocation kept dropped ∧
              good allocation kept dropped ∧ memory.PreservesReservedBlocks reserved dropped ∧
              NatArithRun.CallReturnsNatAfter program runtime ghost function [x] memory dropped
                i.natAbs)
    (keeps : ∀ ⦃i : Int⦄ ⦃kept : CertiLean.Runtime.State⦄,
      Source.Model.NatAbsKept i va state kept →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation kept memory →
          good allocation kept memory → allocation.Extends laterAllocation →
            memory.PreservesExistingBlocks laterMemory → good laterAllocation kept laterMemory)
    (grows : ∀ ⦃i : Int⦄ ⦃kept : CertiLean.Runtime.State⦄,
      Source.Model.NatAbsKept i va state kept →
      ∀ ⦃n : Nat⦄, Source.Model.bound ≤ n →
      finalState = (kept.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation kept memory →
          good allocation kept memory → allocation.Extends laterAllocation →
            laterAllocation.sourceNext = allocation.sourceNext + 1 →
              memory.PreservesExistingBlocks laterMemory →
                ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) =
                  some (n : Int) →
                DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                  Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  good laterAllocation finalState laterMemory)
    (step : Source.Model.Prim ``Int.natAbs [va] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped [va] state
      finalState result := by
  obtain ⟨_, i, kept, same, representation, keptStep, evaluation⟩ := prim_inv step
  cases same
  exact NatArithRun.clightCallRunAt_ofLiteral (kept := kept)
    (fun _ _ _ _ relation holds related => by
      cases related with
      | cons relatedX rest =>
          cases rest
          exact returns relation holds relatedX representation keptStep)
    (keeps keptStep) (grows keptStep) evaluation typed

/-- The Clight function of `Int.natAbs`: every name whose canonical name (`Source.canonical`) is
`Int.natAbs` maps to `function`, and no other name maps to a function. -/
def functions (function : Clight.Function) : Lean.Name → Option Clight.Function :=
  fun name => if Source.canonical name = ``Int.natAbs then some function else none

/--
**`Int.natAbs` refines on the call route under every invariant at which its steps run.** For
every invariant `good`, if every source step of `Int.natAbs` on one argument has a
`ClightCallRunAt good` of `function` (`run`), then for every module `P` that declares no name
whose canonical name is `Int.natAbs` (`undeclared`), the typed calls of the modeled externs refine
over `functions function` under `good` (`CallsRefineAt`): a call keeps the locals of the caller
(`Source.Model.NatAbsKept.read_eq`, and the literal evaluation of the result changes only the
heap), and `run` runs it on Clight.
-/
theorem callsRefineAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {projectionIds : ProjectionHeaderClight.Identifiers}
    (run : ∀ {resultTyped : CertiLean.Runtime.Value → Prop}
      {va result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State},
      Source.Model.Prim ``Int.natAbs [va] state finalState result → resultTyped result →
        ClightCallRunAt good program runtime projectionIds function resultTyped [va] state
          finalState result)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``Int.natAbs) :
    CallsRefineAt good program runtime projectionIds P (functions function)
      Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  unfold functions at mapped
  split at mapped
  case isFalse => cases mapped
  case isTrue named =>
    cases mapped
    have step : Source.Model.Prim ``Int.natAbs arguments state finalState result := by
      change Source.canonical name = ``Int.natAbs at named
      rw [← named]
      exact Source.Model.Prim.toCanonical call
    obtain ⟨va, _, _, rfl, -, keptStep, evaluation⟩ := prim_inv step
    refine ⟨fun x => by cases evaluation <;> exact keptStep.read_eq x, run step ?_⟩
    rintro ⟨d, member, declared⟩
    exact (undeclared d member (by rw [declared]; exact named)).elim

/-- The `reads` premise of `natAbs_callReturn` at `MpzTied`: for a ghost with the frame law, a C
value related to a source value that represents `i` reads `i` at every memory that preserves the
existing blocks (`MpzTied.of_preservesExistingBlocks` at the same world, then
`MpzGhost.intOf_of_intRep`). -/
theorem reads_of_mpzTied {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (tied : MpzTied ghost entry allocation state memory) {va : CertiLean.Runtime.Value}
    {x : Value} {i : Int} (rep : Source.Model.IntRep state i va)
    (related : allocation.ValueRelation va x) :
    ∀ later : Memory.State, memory.PreservesExistingBlocks later → ghost.intOf later x = some i :=
  fun _ preserved => MpzGhost.intOf_of_intRep
    (MpzTied.of_preservesExistingBlocks framed relation tied (BlockAllocation.Extends.refl _)
      preserved).2 rep related

/-- At a world that `AllocationStateRelation` relates to `memory` where `MpzTied ghost entry` holds
for a ghost of the route `ghost` at `entry` (`MpzGhost.Route`), `ghost` admits the contracts of
every family in every memory whose frontier is not below that of `memory`
(`Contract.Family.admits_of_satisfiable` at `MpzGhost.Route.satisfiable`): the blocks of the entry
world are blocks of `memory`. -/
theorem admits_of_mpzTiedRoute {S K : Type} (family : Contract.Family S K) {ghost : MpzGhost}
    {entry : BlockAllocation} [route : ghost.Route entry]
    {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (tied : MpzTied ghost entry allocation state memory)
    (grown : memory.nextBlock.toNat ≤ later.nextBlock.toNat) :
    family.Admits ghost later := by
  refine family.admits_of_satisfiable (route.satisfiable fun address below => ?_)
  rw [← tied.1.toBlock_eq below]
  unfold Memory.State.validBlock
  refine Nat.lt_of_lt_of_le ?_ grown
  rw [relation.targetNext_eq]
  exact allocation.embedding.maps_below (Nat.lt_of_lt_of_le below tied.1.sourceBound)

/-- At a world that `AllocationStateRelation` relates to `memory` where `MpzTied
(MpzGhost.withWord entry entryHeap) entry` holds, the ghost `MpzGhost.withWord entry entryHeap`
admits the contracts of every family in every memory whose frontier is not below that of `memory`:
`admits_of_mpzTiedRoute` at the ghost of the route `MpzGhost.withWord`
(`MpzGhost.withWord_route`). -/
theorem admits_of_mpzTied {S K : Type} (family : Contract.Family S K) {entry : BlockAllocation}
    {entryHeap : CertiLean.Runtime.Heap} {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (tied : MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory)
    (grown : memory.nextBlock.toNat ≤ later.nextBlock.toNat) :
    family.Admits (MpzGhost.withWord entry entryHeap) later :=
  admits_of_mpzTiedRoute family relation tied grown

/-- Every count that a word encodes is live (`RefCount.Live`): an encoded single-threaded or
thread-shared count is positive, and `uncounted` and `stuck` are live. -/
theorem _root_.CertiLean.Runtime.RefCount.Encodes.live
    {references : CertiLean.Runtime.RefCount} {rc : Int32} (encodes : references.Encodes rc) :
    references.Live := by
  cases references with
  | uncounted | stuck => trivial
  | singleThreaded _ | multiThreaded _ => exact encodes.1

/--
**The memory of the reference of `lean_nat_abs` under the counts.** Let the C value `x` be related
to a source value `va` that represents `i`, at a world related to `memory` with the counts
`CountsReady 0` and the tie `MpzTied ghost entry` of a ghost with the frame law. For the source
state `kept` after `Source.Model.NatAbsKept`, at every count (a count without room included, which
becomes `stuck`), there is a memory `dropped` related to `kept` with the counts and the tie that
keeps the reserved blocks of `memory`. On a nonnegative heap argument of a counted object it is
`memory` with the word `rc'` stored in the writable count of the block of the argument, where one
increment and one drop take the count word `rc` there to `rc'` (`AllocationStateRelation.increment`
at the store of the increment, then `AllocationStateRelation.decrement`,
`CountsReady.increment_zero` and `CountsReady.decrement`, `MpzGhost.Framed.keepsIncrementZero` and
`MpzGhost.Framed.keepsDecrement`, and `Memory.State.store_store`); on an uncounted object the count
word is 0, the source steps keep the state (`State.replaceObject_withReferences_self`) and it is
`memory`; otherwise it is `memory`. So it meets the premises `counted` and `otherwise` of
`natAbs_callReturn`.
-/
theorem natAbsKept_dropped {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state kept : CertiLean.Runtime.State}
    {memory : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (counts : CountsReady 0 allocation state memory)
    (tied : MpzTied ghost entry allocation state memory) {va : CertiLean.Runtime.Value}
    {x : Value} {i : Int} (rep : Source.Model.IntRep state i va)
    (related : allocation.ValueRelation va x)
    (step : Source.Model.NatAbsKept i va state kept) :
    ∃ dropped : Memory.State,
      AllocationStateRelation projectionIds reserved allocation kept dropped ∧
        CountsReady 0 allocation kept dropped ∧ MpzTied ghost entry allocation kept dropped ∧
        memory.PreservesReservedBlocks reserved dropped ∧
        (0 ≤ i → ∀ block : Block, x = .pointer block Offset.zero →
          memory.validBlock block ∧ ∃ rc rc' : Int32, DecRef.CountAt memory block Offset.zero rc ∧
            CertiLean.Runtime.RcModel.decRef (CertiLean.Runtime.RcModel.incRefN rc 1) =
              some rc' ∧
            ((memory.store .int32 block 0 (.int rc'.toUInt32) = some dropped ∧
                memory.validAccess .int32 block 0 .writable = true) ∨
              (rc = 0 ∧ dropped = memory))) ∧
        ((i < 0 ∨ ∀ block : Block, x ≠ .pointer block Offset.zero) → dropped = memory) := by
  rcases rep with ⟨-, rfl⟩ | ⟨-, address, object, rfl, found, -⟩
  · simp only [Source.Model.NatAbsKept] at step
    subst step
    refine ⟨memory, relation, counts, tied,
      Memory.State.PreservesReservedBlocks.refl reserved memory, ?_, fun _ => rfl⟩
    intro _ block pointer
    cases related.representation with
    | tagged _ _ => cases pointer
  · obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    by_cases nonnegative : 0 ≤ i
    · simp only [Source.Model.NatAbsKept, nonnegative, ↓reduceIte] at step
      obtain ⟨middle, increment, drop⟩ := step
      obtain ⟨⟨rc, count, encodes⟩, -, writableOf⟩ := counts address object found
      by_cases uncounted : object.header.references = .uncounted
      · have zero : rc = 0 := by
          have same := encodes
          rw [uncounted] at same
          exact same
        have keeps : object.withReferences (object.header.references.increment 1) =
            object.withReferences object.header.references := by
          rw [uncounted]
          rfl
        have same : kept = state := by
          cases increment with
          | heap lookup =>
              rw [found] at lookup
              cases lookup
              rw [keeps, CertiLean.Runtime.State.replaceObject_withReferences_self found]
                at drop
              cases drop with
              | heap lookup decrement =>
                  rw [found] at lookup
                  cases lookup
                  rw [uncounted] at decrement
                  simp only [CertiLean.Runtime.RefCount.decrementNonfinal, Option.some.injEq]
                    at decrement
                  subst decrement
                  rw [← uncounted]
                  exact CertiLean.Runtime.State.replaceObject_withReferences_self found
        subst same
        refine ⟨memory, relation, counts, tied,
          Memory.State.PreservesReservedBlocks.refl reserved memory, fun _ block pointer => ?_,
          fun _ => rfl⟩
        cases pointer
        refine ⟨relation.heapBlockValid found, rc, 0, count, ?_, .inr ⟨zero, rfl⟩⟩
        rw [zero, CertiLean.Runtime.RcModel.incRefN_zero, CertiLean.Runtime.RcModel.decRef_zero]
      have writable := writableOf uncounted
      have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
        rw [USize.le_iff_toNat_le, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
        simp
      have incrementStep : CertiLean.Runtime.Increment (.heap address) (1 : USize).toNat true
          false state middle := by
        rw [USize.toNat_one]
        exact increment
      obtain ⟨incremented, storedIncrement⟩ := Memory.State.store_exists_of_validAccess memory
        .int32 (allocation.embedding address) 0
        (.int (CertiLean.Runtime.RcModel.incRefN rc 1).toUInt32) writable
      have effect : IncrementTarget allocation (.heap address) 1 memory incremented :=
        ⟨rc, count, .inl storedIncrement⟩
      obtain ⟨-, rc', decremented, -, -⟩ :=
        CertiLean.Runtime.RefCount.Encodes.decRef_incRefN_one_of_live encodes encodes.live
      have writableIncremented :
          incremented.validAccess .int32 (allocation.embedding address) 0 .writable = true := by
        rw [Memory.State.validAccess_store storedIncrement]
        exact writable
      obtain ⟨dropped, storedDrop⟩ := Memory.State.store_exists_of_validAccess incremented
        .int32 (allocation.embedding address) 0 (.int rc'.toUInt32) writableIncremented
      have dropEffect : DecrementMemory incremented (allocation.embedding address) dropped :=
        ⟨_, rc', DecRef.CountAt.of_store (offset := Offset.zero) storedIncrement, decremented,
          storedDrop⟩
      have middleRelation := relation.increment small incrementStep effect
      have stored := Memory.State.store_store storedIncrement storedDrop
      refine ⟨dropped, middleRelation.decrement drop dropEffect,
        (counts.increment_zero relation small incrementStep effect).decrement middleRelation drop
          dropEffect,
        framed.keepsDecrement entry middleRelation drop dropEffect
          (framed.keepsIncrementZero entry relation small incrementStep effect tied),
        Memory.State.PreservesReservedBlocks.store
          (relation.avoidsReserved address (relation.heapAddressBelow found)) stored,
        fun _ block pointer => ?_, fun other => ?_⟩
      · cases pointer
        exact ⟨relation.heapBlockValid found, rc, rc', count, decremented, .inl ⟨stored, writable⟩⟩
      · rcases other with negative | notPointer
        · omega
        · exact absurd rfl (notPointer _)
    · simp only [Source.Model.NatAbsKept, nonnegative, ↓reduceIte] at step
      subst step
      exact ⟨memory, relation, counts, tied,
        Memory.State.PreservesReservedBlocks.refl reserved memory,
        fun positive => absurd positive nonnegative, fun _ => rfl⟩

/--
**The `returns` premise of `clightCallRunAt` for the Clight1 `lean_nat_abs` under the counts.** In
every program and at every runtime with the call targets, layers and contracts of
`natAbs_callReturn`, for a ghost with the frame law and a function `negFunction` of `lean_int_neg`
with the return `IntArithRun.ReturnsEval`: at the invariant `WithCounts 0 (MpzTied ghost entry)`,
when the tie gives the contracts of `Contract.NatAbs.family` (`admits`) and of
`Contract.IntArith.family` (`intAdmits`) in every memory whose frontier is not below that of the
call memory, the call of `lean_nat_abs` on every C value related to an argument `va` that
represents `i` returns `i.natAbs` past the memory `dropped` of `natAbsKept_dropped`, which is
related to the source state after `Source.Model.NatAbsKept` with the counts and the tie, at every
count of the argument: `natAbs_callReturn` with `reads_of_mpzTied` and
`negReturns_of_returnsEval`.
-/
theorem returns_of_withCounts {ids : NatAbsClight.Identifiers}
    (slice : Contract.NatAbs.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (refCounts : RefCountRuntimeLayer.Includes runtime)
    (bigTarget : ExternalTarget program
      (NatAbsClight.toNatFunction Contract.NatComparison.objectPointer ids)
      ids.big (Contract.NatAbs.family.entry .bigIntToNat).external
      [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
      Clight.defaultCallingConvention)
    {boxIds : InitializationHeaderClight.Identifiers}
    (boxTarget : CallTarget program (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    {compareIds : NatCompareClight.Identifiers}
    (compareSlice : Contract.NatComparison.intLt.Slice program compareIds)
    (lessTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intLt
      (NatCompareClight.clight1CompareFunction Contract.NatComparison.intLt.fastPath
        Contract.NatComparison.intLt.operation Contract.NatComparison.objectPointer compareIds))
    (incTarget : ExternalTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.inc
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
      [Contract.NatComparison.objectPointer] .void Clight.defaultCallingConvention)
    {negFunction : Clight.Function}
    (negTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intNeg negFunction)
    (negSignature : ClightSemantics.fundefType (.internal negFunction) =
      .function [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
        Clight.defaultCallingConvention)
    (toNatTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.toNat
      (NatAbsClight.toNatFunction Contract.NatComparison.objectPointer ids))
    {ghost : MpzGhost} (compareContracts : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime ghost)
    (framed : ghost.Framed)
    (negReturns :
      IntArithRun.ReturnsEval program runtime ghost (IntArithRun.intOp .neg) negFunction)
    {entry : BlockAllocation} {projectionIds : ProjectionHeaderClight.Identifiers}
    {state : CertiLean.Runtime.State} {va : CertiLean.Runtime.Value}
    (admits : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        MpzTied ghost entry allocation state memory → ∀ later : Memory.State,
          memory.nextBlock.toNat ≤ later.nextBlock.toNat →
            Contract.NatAbs.family.Admits ghost later)
    (intAdmits : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃memory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        MpzTied ghost entry allocation state memory → ∀ later : Memory.State,
          memory.nextBlock.toNat ≤ later.nextBlock.toNat →
            Contract.IntArith.family.Admits ghost later) :
    ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄
      ⦃x : Value⦄ ⦃i : Int⦄ ⦃kept : CertiLean.Runtime.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        WithCounts 0 (MpzTied ghost entry) allocation state memory →
          allocation.ValueRelation va x → Source.Model.IntRep state i va →
            Source.Model.NatAbsKept i va state kept →
              ∃ dropped : Memory.State,
                AllocationStateRelation projectionIds reserved allocation kept dropped ∧
                  WithCounts 0 (MpzTied ghost entry) allocation kept dropped ∧
                  memory.PreservesReservedBlocks reserved dropped ∧
                  NatArithRun.CallReturnsNatAfter program runtime ghost
                    (NatAbsClight.function Contract.NatComparison.objectPointer ids) [x] memory
                    dropped i.natAbs := by
  intro _ _ _ _ _ _ relation holds related rep step
  obtain ⟨dropped, droppedRelation, droppedCounts, droppedTied, frame, counted, otherwise⟩ :=
    natAbsKept_dropped framed relation holds.1 holds.2 rep related step
  exact ⟨dropped, droppedRelation, ⟨droppedCounts, droppedTied⟩, frame,
    natAbs_callReturn slice isScalar refCounts bigTarget boxTarget compareSlice lessTarget
      incTarget negTarget negSignature toNatTarget compareContracts contracts framed
      (reads_of_mpzTied framed relation holds.2 rep related) counted otherwise
      (fun _ => negReturns_of_returnsEval negReturns (intAdmits relation holds.2))
      (admits relation holds.2)⟩

/--
**A source step of `Int.natAbs` runs on the Clight1 `lean_nat_abs` under the counts, at every ghost
of the route.** In every program and at every runtime with the call targets, layers and contracts
of `natAbs_callReturn` at a ghost of the route `ghost` at the entry world `entry`
(`MpzGhost.Route`), when `negFunction` returns `-i` on every C value that the ghost reads as `i`
from every memory where it admits the contracts of `Contract.IntArith.family` (`negReturns`,
`IntArithRun.ReturnsEval`), every source step of `Int.natAbs` has a `ClightCallRunAt` of
`lean_nat_abs` at the invariant `WithCounts 0 (MpzTied ghost entry)` of the counted route, at
every count of the argument (a count without room included): `clightCallRunAt` with
`returns_of_withCounts` (the frame law `MpzGhost.Route.framed`, the contracts of both families by
`admits_of_mpzTiedRoute`), `NatArithRun.withCounts_keeps` and `NatArithRun.withCounts_grows`.
-/
theorem clightCallRunAt_countedRoute {ids : NatAbsClight.Identifiers}
    (slice : Contract.NatAbs.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (refCounts : RefCountRuntimeLayer.Includes runtime)
    (bigTarget : ExternalTarget program
      (NatAbsClight.toNatFunction Contract.NatComparison.objectPointer ids)
      ids.big (Contract.NatAbs.family.entry .bigIntToNat).external
      [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
      Clight.defaultCallingConvention)
    {boxIds : InitializationHeaderClight.Identifiers}
    (boxTarget : CallTarget program (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    {compareIds : NatCompareClight.Identifiers}
    (compareSlice : Contract.NatComparison.intLt.Slice program compareIds)
    (lessTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intLt
      (NatCompareClight.clight1CompareFunction Contract.NatComparison.intLt.fastPath
        Contract.NatComparison.intLt.operation Contract.NatComparison.objectPointer compareIds))
    (incTarget : ExternalTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.inc
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
      [Contract.NatComparison.objectPointer] .void Clight.defaultCallingConvention)
    {negFunction : Clight.Function}
    (negTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intNeg negFunction)
    (negSignature : ClightSemantics.fundefType (.internal negFunction) =
      .function [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
        Clight.defaultCallingConvention)
    (toNatTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.toNat
      (NatAbsClight.toNatFunction Contract.NatComparison.objectPointer ids))
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    (compareContracts : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime ghost)
    (negReturns : IntArithRun.ReturnsEval program runtime ghost (IntArithRun.intOp .neg)
      negFunction)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim ``Int.natAbs [va] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (WithCounts 0 (MpzTied ghost entry)) program runtime projectionIds
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) resultTyped [va] state
      finalState result :=
  clightCallRunAt
    (returns_of_withCounts slice isScalar refCounts bigTarget boxTarget compareSlice lessTarget
      incTarget negTarget negSignature toNatTarget compareContracts contracts route.framed
      negReturns
      (fun _ _ _ relation tied _ grown =>
        admits_of_mpzTiedRoute Contract.NatAbs.family relation tied grown)
      (fun _ _ _ relation tied _ grown =>
        admits_of_mpzTiedRoute Contract.IntArith.family relation tied grown))
    (fun _ _ _ _ _ _ _ _ relation holds extension preserved =>
      NatArithRun.withCounts_keeps relation holds extension preserved)
    (fun _ _ _ _ _ allocates _ _ _ _ _ relation holds extension laterNext preserved reading count
        writable =>
      NatArithRun.withCounts_grows (by decide) allocates relation holds extension laterNext
        preserved reading count writable)
    step typed

/--
**A source step of `Int.natAbs` runs on the Clight1 `lean_nat_abs` under the counts.** In every
program and at every runtime with the call targets, layers and contracts of `natAbs_callReturn`
at the ghost `MpzGhost.withWord entry entryHeap`, when `negFunction` returns `-i` on every C value
that the ghost reads as `i` from every memory where it admits the contracts of
`Contract.IntArith.family` (`negReturns`, `IntArithRun.ReturnsEval`), every source step of
`Int.natAbs` has a `ClightCallRunAt` of `lean_nat_abs` at the invariant
`WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of the counted route, at every
count of the argument (a count without room included): `clightCallRunAt_countedRoute` at the ghost
of the route `MpzGhost.withWord entry entryHeap` (`MpzGhost.withWord_route`).
-/
theorem clightCallRunAt_counted {ids : NatAbsClight.Identifiers}
    (slice : Contract.NatAbs.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (refCounts : RefCountRuntimeLayer.Includes runtime)
    (bigTarget : ExternalTarget program
      (NatAbsClight.toNatFunction Contract.NatComparison.objectPointer ids)
      ids.big (Contract.NatAbs.family.entry .bigIntToNat).external
      [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
      Clight.defaultCallingConvention)
    {boxIds : InitializationHeaderClight.Identifiers}
    (boxTarget : CallTarget program (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    {compareIds : NatCompareClight.Identifiers}
    (compareSlice : Contract.NatComparison.intLt.Slice program compareIds)
    (lessTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intLt
      (NatCompareClight.clight1CompareFunction Contract.NatComparison.intLt.fastPath
        Contract.NatComparison.intLt.operation Contract.NatComparison.objectPointer compareIds))
    (incTarget : ExternalTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.inc
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
      [Contract.NatComparison.objectPointer] .void Clight.defaultCallingConvention)
    {negFunction : Clight.Function}
    (negTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intNeg negFunction)
    (negSignature : ClightSemantics.fundefType (.internal negFunction) =
      .function [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
        Clight.defaultCallingConvention)
    (toNatTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.toNat
      (NatAbsClight.toNatFunction Contract.NatComparison.objectPointer ids))
    {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    (compareContracts : ContractLayer.Includes runtime (MpzGhost.withWord entry entryHeap))
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime
      (MpzGhost.withWord entry entryHeap))
    (negReturns : IntArithRun.ReturnsEval program runtime (MpzGhost.withWord entry entryHeap)
      (IntArithRun.intOp .neg) negFunction)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim ``Int.natAbs [va] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      runtime projectionIds (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      resultTyped [va] state finalState result :=
  clightCallRunAt_countedRoute slice isScalar refCounts bigTarget boxTarget compareSlice lessTarget
    incTarget negTarget negSignature toNatTarget compareContracts contracts negReturns step typed

/--
**`Int.natAbs` refines on the counted call route at every ghost of the route.** With the premises
of `clightCallRunAt_countedRoute`, in every module `P` that declares no name whose canonical name
is `Int.natAbs` (`undeclared`), the typed calls of the modeled externs refine over `functions` of
the Clight1 `lean_nat_abs` at `WithCounts 0 (MpzTied ghost entry)`, at every count of the argument
(`callsRefineAt` of `clightCallRunAt_countedRoute`).
-/
theorem callsRefineAt_countedRoute {ids : NatAbsClight.Identifiers}
    (slice : Contract.NatAbs.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (refCounts : RefCountRuntimeLayer.Includes runtime)
    (bigTarget : ExternalTarget program
      (NatAbsClight.toNatFunction Contract.NatComparison.objectPointer ids)
      ids.big (Contract.NatAbs.family.entry .bigIntToNat).external
      [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
      Clight.defaultCallingConvention)
    {boxIds : InitializationHeaderClight.Identifiers}
    (boxTarget : CallTarget program (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    {compareIds : NatCompareClight.Identifiers}
    (compareSlice : Contract.NatComparison.intLt.Slice program compareIds)
    (lessTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intLt
      (NatCompareClight.clight1CompareFunction Contract.NatComparison.intLt.fastPath
        Contract.NatComparison.intLt.operation Contract.NatComparison.objectPointer compareIds))
    (incTarget : ExternalTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.inc
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
      [Contract.NatComparison.objectPointer] .void Clight.defaultCallingConvention)
    {negFunction : Clight.Function}
    (negTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intNeg negFunction)
    (negSignature : ClightSemantics.fundefType (.internal negFunction) =
      .function [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
        Clight.defaultCallingConvention)
    (toNatTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.toNat
      (NatAbsClight.toNatFunction Contract.NatComparison.objectPointer ids))
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    (compareContracts : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime ghost)
    (negReturns : IntArithRun.ReturnsEval program runtime ghost (IntArithRun.intOp .neg)
      negFunction)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``Int.natAbs) :
    CallsRefineAt (WithCounts 0 (MpzTied ghost entry)) program runtime projectionIds P
      (functions (NatAbsClight.function Contract.NatComparison.objectPointer ids))
      Source.Model.prim :=
  callsRefineAt (fun step typed => clightCallRunAt_countedRoute slice isScalar refCounts bigTarget
    boxTarget compareSlice lessTarget incTarget negTarget negSignature toNatTarget compareContracts
    contracts negReturns step typed) undeclared

/--
**`Int.natAbs` refines on the counted call route.** With the premises of
`clightCallRunAt_counted`, in every module `P` that declares no name whose canonical name is
`Int.natAbs` (`undeclared`), the typed calls of the modeled externs refine over `functions` of the
Clight1 `lean_nat_abs` at `WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)`, at
every count of the argument: `callsRefineAt_countedRoute` at the ghost of the route
`MpzGhost.withWord entry entryHeap` (`MpzGhost.withWord_route`).
-/
theorem callsRefineAt_counted {ids : NatAbsClight.Identifiers}
    (slice : Contract.NatAbs.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (refCounts : RefCountRuntimeLayer.Includes runtime)
    (bigTarget : ExternalTarget program
      (NatAbsClight.toNatFunction Contract.NatComparison.objectPointer ids)
      ids.big (Contract.NatAbs.family.entry .bigIntToNat).external
      [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
      Clight.defaultCallingConvention)
    {boxIds : InitializationHeaderClight.Identifiers}
    (boxTarget : CallTarget program (NatAbsClight.function Contract.NatComparison.objectPointer ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    {compareIds : NatCompareClight.Identifiers}
    (compareSlice : Contract.NatComparison.intLt.Slice program compareIds)
    (lessTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intLt
      (NatCompareClight.clight1CompareFunction Contract.NatComparison.intLt.fastPath
        Contract.NatComparison.intLt.operation Contract.NatComparison.objectPointer compareIds))
    (incTarget : ExternalTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.inc
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
      [Contract.NatComparison.objectPointer] .void Clight.defaultCallingConvention)
    {negFunction : Clight.Function}
    (negTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.intNeg negFunction)
    (negSignature : ClightSemantics.fundefType (.internal negFunction) =
      .function [Contract.NatComparison.objectPointer] Contract.NatComparison.objectPointer
        Clight.defaultCallingConvention)
    (toNatTarget : CallTarget program
      (NatAbsClight.function Contract.NatComparison.objectPointer ids) ids.toNat
      (NatAbsClight.toNatFunction Contract.NatComparison.objectPointer ids))
    {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    (compareContracts : ContractLayer.Includes runtime (MpzGhost.withWord entry entryHeap))
    (contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime
      (MpzGhost.withWord entry entryHeap))
    (negReturns : IntArithRun.ReturnsEval program runtime (MpzGhost.withWord entry entryHeap)
      (IntArithRun.intOp .neg) negFunction)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``Int.natAbs) :
    CallsRefineAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      runtime projectionIds P
      (functions (NatAbsClight.function Contract.NatComparison.objectPointer ids))
      Source.Model.prim :=
  callsRefineAt_countedRoute slice isScalar refCounts bigTarget boxTarget compareSlice lessTarget
    incTarget negTarget negSignature toNatTarget compareContracts contracts negReturns undeclared

end CertiLean.Tactic.Header.NatAbs
