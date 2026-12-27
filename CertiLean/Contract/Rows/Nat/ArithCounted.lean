/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Closing
public import CertiLean.Contract.Rows.Nat.ArithClosing
public import CertiLean.Contract.Rows.Nat.Remainder

/-!
# The call runs of the Nat arithmetic of `lean.h` under the counts of the heap

`NatArithRun.clightCallRunAt` relates a call of an operation of `Contract.NatArith` to its source
step under every invariant that the call keeps and that grows with the fresh MPZ object of a large
result. This module gives the instance at the invariant of the counted route,
`WithCounts headroom (MpzTied ghost entry)` at every ghost of the route (`MpzGhost.Route`): the
counts of every heap object (`CountsReady headroom`) beside the memory-reading tie of the contract
route.

* `withCounts_keeps`, `withCounts_growsObject`, `withCounts_grows` and
  `clightCallRunAt_withCounts`: the step keeps the counts of the earlier objects
  (`CountsReady.preserveTarget`), and the fresh MPZ object of a result from `2 ^ 63` on (of every
  object with the references of a fresh MPZ object, `withCounts_growsObject`) has, at its block,
  the count 1 in a writable `m_rc` field (`Contract.Allocates`), which encodes its single-threaded
  count (`CountsReady.allocateAt`). The tie is that of `clightCallRunAt_mpzTied`.
* `clightCallRunAt_withCountsAnd`: the same beside every further tie that a step keeping the
  source state and every existing block keeps and that survives the allocation of an MPZ object.
* `countsReady_retained` and `natMod_withCountsCallRunAt`: at `headroom = 0`, the retained result
  of `Nat.mod` (its first argument itself, after one more reference) keeps the counts
  (`CountsReady.increment_zero` at the `lean_inc` of `Contract.Retains`), and a source step of
  `Nat.mod` has a `ClightCallRunAt` of every function that returns the remainder on the built
  pairs and retains its first argument on the others (`NatRemainder.natMod_clightCallRunAt`).
* `NatArithKeeps tie`: the laws of a further tie at the calls of the Nat arithmetic: it survives
  a step that keeps the source state and every existing block, the allocation of an MPZ object,
  and the retained result of `Nat.mod` (the source increment by 1 of its first argument with the
  count write of the call); `NatArithKeeps.trivial` at the trivial tie.
  `natMod_withCountsCallRunAtAnd`: the run of `Nat.mod` beside every tie with these laws.
* `callsRefineAt_selected_withCountsAnd`: the calls of a selection of kinds refine under that
  invariant at `headroom = 0` beside every tie with the laws `NatArithKeepsNext`
  (`callsRefineAt_prim_of` at `clightCallRunAt_withCountsAnd`, and
  `NatRemainder.callsRefineAt_natMod` at `natMod_withCountsCallRunAtAnd` for `.mod`);
  `callsRefineAt_selected_withCounts` at the trivial tie.
* `CountedNatArithCallRefines`: a body with count steps and calls of the Nat arithmetic of
  `lean.h` refines under the counts and the tie (the claim; the theorem that states it from
  `CalleeEntryReady.countedCallRunAt_withInt` at the Clight1 functions of the selected kinds is
  `Closing.Input.CalleeEntryReady.countedNatArithCallRefines_withInt`, in the module of the counted
  contract routes with `Int.ofNat`).

It holds for every program, every operation with a source step and every function that returns
the number of the operation, and for every function of `Nat.mod` with the two runs.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatArithRun

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.NatArithBig

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The premise `keeps` of `clightCallRunAt` at
`WithCounts headroom (MpzTied ghost entry)`: a step that keeps the
source state and every existing block keeps the counts (`CountsReady.preserveTarget`) and the tie
(`MpzTied.of_preservesExistingBlocks`). -/
theorem withCounts_keeps {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    {headroom : Nat} {projectionIds : ProjectionHeaderClight.Identifiers}
    {state : CertiLean.Runtime.State} ⦃reserved : Block → Prop⦄
    ⦃allocation laterAllocation : BlockAllocation⦄ ⦃memory laterMemory : Memory.State⦄
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (both : WithCounts headroom (MpzTied ghost entry) allocation
      state memory)
    (extension : allocation.Extends laterAllocation)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    WithCounts headroom (MpzTied ghost entry) laterAllocation state
      laterMemory :=
  ⟨both.1.preserveTarget relation extension preserved,
    MpzTied.of_preservesExistingBlocks (route.framed) relation both.2
      extension preserved⟩

/-- The step that allocates an MPZ object keeps
`WithCounts headroom (MpzTied ghost entry)`, for every `headroom`
with room above the count 1 (`room`) and every object that holds an integer `value` (`holding`)
with the references of a fresh MPZ object (`references`): at a world that extends the world by
one source address mapped to a block that the ghost reads as `value`, whose `m_rc` field is a
writable 32-bit location holding the count 1, the fresh object has its count
(`CountsReady.allocateAt`), and the ghost reads it (`mpzTied_grows`). -/
theorem withCounts_growsObject
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {object : CertiLean.Runtime.HeapObject} {value : Int}
    (holding : object.payload = .mpz value)
    (references : object.header.references =
      (CertiLean.Runtime.HeapObject.initialMPZ 0).header.references)
    {state finalState : CertiLean.Runtime.State}
    (allocates : finalState = (state.allocate object).1)
    ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
    ⦃memory laterMemory : Memory.State⦄
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (both : WithCounts headroom (MpzTied ghost entry) allocation
      state memory)
    (extension : allocation.Extends laterAllocation)
    (laterNext : laterAllocation.sourceNext = allocation.sourceNext + 1)
    (preserved : memory.PreservesExistingBlocks laterMemory)
    (reading : ghost.mpzOf laterMemory
      (laterAllocation.embedding allocation.sourceNext) = some value)
    (count : DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
      Offset.zero 1)
    (writable : laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
      .writable = true) :
    WithCounts headroom (MpzTied ghost entry) laterAllocation
      finalState laterMemory := by
  subst allocates
  exact ⟨both.1.allocateAt relation extension preserved
      ⟨1, count, by rw [references]; exact ⟨Nat.one_pos, by decide⟩⟩
      (by rw [references]; exact room) writable,
    mpzTied_grows holding relation both.2 extension laterNext preserved reading⟩

/-- The premise `grows` of `clightCallRunAt` at
`WithCounts headroom (MpzTied ghost entry)`, for every `headroom`
with room above the count 1 (`room`): `withCounts_growsObject` at the fresh MPZ object of a
number. -/
theorem withCounts_grows {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {state finalState : CertiLean.Runtime.State} {n : Nat}
    (allocates : finalState = (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1)
    ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
    ⦃memory laterMemory : Memory.State⦄
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (both : WithCounts headroom (MpzTied ghost entry) allocation
      state memory)
    (extension : allocation.Extends laterAllocation)
    (laterNext : laterAllocation.sourceNext = allocation.sourceNext + 1)
    (preserved : memory.PreservesExistingBlocks laterMemory)
    (reading : ghost.mpzOf laterMemory
      (laterAllocation.embedding allocation.sourceNext) = some (n : Int))
    (count : DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
      Offset.zero 1)
    (writable : laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
      .writable = true) :
    WithCounts headroom (MpzTied ghost entry) laterAllocation
      finalState laterMemory :=
  withCounts_growsObject (object := CertiLean.Runtime.HeapObject.initialMPZ n) (value := n) room
    rfl rfl allocates relation both extension laterNext preserved reading count writable

/--
**A call of the Nat arithmetic keeps every tie that its run keeps.** For every operation `op` with
a source step and every function that returns `op.apply a b` on every pair of numbers that the
ghost of the route reads (`returns`), a source step of `op` has a `ClightCallRunAt` of the
function at the invariant `WithCounts headroom (MpzTied ghost entry ∧ tie)`, for every `headroom`
with room above the count 1 of a fresh object (`room`) and every tie `tie` of the world, the
source state and the memory that a step keeping the source state and every existing block keeps
(`KeepsPreserveTarget`) and that survives the allocation of the MPZ object of every number at a
world that extends the world, in every memory that keeps the existing blocks (`grows`): the
counts by `withCounts_keeps` and `withCounts_grows`.
-/
theorem clightCallRunAt_withCountsAnd {op : Contract.NatArith} (stepped : op.Stepped)
    {function : Clight.Function}
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    (returns : ReturnsApply program runtime ghost op function)
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    {tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsPreserveTarget tie)
    (grows : ∀ (n : Nat) ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
      ⦃allocation laterAllocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
      ⦃memory later : Memory.State⦄,
      tie allocation state memory → AllocationStateRelation ids reserved allocation state memory →
        memory.PreservesExistingBlocks later → allocation.Extends laterAllocation →
          tie laterAllocation (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1
            later)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim op.source [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt
      (WithCounts headroom fun allocation state memory =>
        MpzTied ghost entry allocation state memory ∧ tie allocation state memory)
      program runtime projectionIds function resultTyped [va, vb] state finalState result :=
  clightCallRunAt stepped returns
    (fun _ _ _ _ relation both preserved =>
      mpzTied_reads Contract.NatArith.family relation both.2.1 preserved)
    (fun _ _ _ _ _ relation both extension preserved =>
      have kept := withCounts_keeps relation ⟨both.1, both.2.1⟩ extension preserved
      ⟨kept.1, kept.2, keeps relation extension preserved both.2.2⟩)
    (fun n _ allocates _ _ _ _ _ relation both extension laterNext preserved reading count
        writable =>
      have grown := withCounts_grows room allocates relation ⟨both.1, both.2.1⟩ extension
        laterNext preserved reading count writable
      ⟨grown.1, grown.2, by
        subst allocates
        exact grows n both.2.2 relation preserved extension⟩)
    step typed

/--
**A call of the Nat arithmetic refines its source step under the counts of the heap.** For every
operation `op` with a source step and every function that returns `op.apply a b` on every pair of
numbers that the ghost of the route reads (`returns`), a source step of `op` has a
`ClightCallRunAt` of the function at the invariant
`WithCounts headroom (MpzTied ghost entry)`, for every `headroom`
with room above the count 1 of a fresh object (`room`, which holds at `headroom = 0`):
`clightCallRunAt_withCountsAnd` at the tie that always holds.
-/
theorem clightCallRunAt_withCounts {op : Contract.NatArith} (stepped : op.Stepped)
    {function : Clight.Function}
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    (returns : ReturnsApply program runtime ghost op function)
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim op.source [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (WithCounts headroom (MpzTied ghost entry))
      program runtime projectionIds function resultTyped [va, vb] state finalState result := by
  simpa only [and_true] using clightCallRunAt_withCountsAnd (tie := fun _ _ _ => True) stepped
    returns room (fun _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => True.intro) step typed

/-- The counts after the retained result of `Nat.mod`: from `CountsReady 0` at a world related
to `memory`, the source increment of `.heap address` by one and the memories of a retained call
(a memory that preserves the blocks of `memory`, the `lean_inc` of the block of `address` there
in `Contract.Retains`, and a memory that agrees with the call memory on every block valid in
`memory`), `CountsReady 0` holds at every later world with the same image of every address:
`CountsReady.increment_zero` at the world of the preserved memory
(`AllocationStateRelation.preserveTarget`), and the count words and fields read there. -/
theorem countsReady_retained {projectionIds : ProjectionHeaderClight.Identifiers}
    {state finalState : CertiLean.Runtime.State} {address : SourceAddress}
    (increment : CertiLean.Runtime.Increment (.heap address) 1 true false state finalState)
    ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
    ⦃memory bodyMemory callMemory laterMemory : Memory.State⦄
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (counts : CountsReady 0 allocation state memory)
    (same : ∀ a', a' < allocation.sourceNext →
      laterAllocation.embedding a' = allocation.embedding a')
    (body : memory.PreservesExistingBlocks bodyMemory) {ghost : MpzGhost}
    (retained : Contract.Retains ghost bodyMemory
      (.pointer (allocation.embedding address) Offset.zero)
      (.pointer (allocation.embedding address) Offset.zero) callMemory)
    (agrees : ∀ block, memory.validBlock block → callMemory.AgreesAt laterMemory block) :
    CountsReady 0 laterAllocation finalState laterMemory := by
  obtain ⟨-, ⟨_, samePointer, incremented⟩, -⟩ := retained
  cases samePointer
  obtain ⟨bodyAllocation, extension, -, bodyRelation⟩ := relation.preserveTarget body
  have below : address < allocation.sourceNext := by
    cases increment with
    | heap lookup => exact relation.heapAddressBelow lookup
  have callCounts : CountsReady 0 bodyAllocation finalState callMemory :=
    (counts.preserveTarget relation extension body).increment_zero (sourceValue := .heap address)
      (n := 1) bodyRelation
      (by
        rw [USize.le_iff_toNat_le, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
        simp)
      (by rw [USize.toNat_one]; exact increment)
      (by
        simp only [IncrementTarget]
        rw [extension.toBlock_eq below]
        exact incremented)
  intro other object found
  obtain ⟨_, old, -⟩ := NatRemainder.increment_heap increment found
  have otherBelow := relation.heapAddressBelow old
  have agreement := agrees _ (relation.heapBlockValid old)
  obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := callCounts other object found
  rw [extension.toBlock_eq otherBelow] at count writable
  refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
  · rw [same _ otherBelow]
    unfold DecRef.CountAt at count ⊢
    rw [← agreement.load]
    exact count
  · rw [same _ otherBelow, ← agreement.validAccess .int32 0 .writable]
    exact writable

/-- **The laws of a tie beside the counted Nat arithmetic.** A tie `tie` of the world, the source
state and the memory survives the three steps of a call of the Nat arithmetic of `lean.h`: a step
that keeps the source state and every existing block (`keeps`), the allocation of the MPZ object
of every number at a world that extends the world, in every memory that keeps the existing blocks
(`grows`), and the retained result of `Nat.mod` (`retained`): the source increment of `.heap
address` by one beside a memory that keeps the existing blocks, the `lean_inc` of the block of
`address` there (`RefCountRuntimeLayer.IncrementMemory`), and a later memory that agrees with the
call memory at every block valid before the call, at every world that extends the world. -/
structure NatArithKeeps
    (tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  keeps : KeepsPreserveTarget tie
  grows : ∀ (n : Nat) ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
    ⦃allocation laterAllocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
    ⦃memory later : Memory.State⦄,
    tie allocation state memory → AllocationStateRelation ids reserved allocation state memory →
      memory.PreservesExistingBlocks later → allocation.Extends laterAllocation →
        tie laterAllocation (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 later
  retained : ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃address : SourceAddress⦄
    ⦃state finalState : CertiLean.Runtime.State⦄ ⦃reserved : Block → Prop⦄
    ⦃allocation laterAllocation : BlockAllocation⦄
    ⦃memory bodyMemory callMemory laterMemory : Memory.State⦄,
    CertiLean.Runtime.Increment (.heap address) 1 true false state finalState →
      AllocationStateRelation ids reserved allocation state memory →
      tie allocation state memory → allocation.Extends laterAllocation →
      memory.PreservesExistingBlocks bodyMemory →
      RefCountRuntimeLayer.IncrementMemory bodyMemory (allocation.embedding address) 1
        callMemory →
      (∀ block, memory.validBlock block → callMemory.AgreesAt laterMemory block) →
        tie laterAllocation finalState laterMemory

/-- The tie that always holds has the laws of the counted Nat arithmetic. -/
theorem NatArithKeeps.trivial : NatArithKeeps fun _ _ _ => True :=
  ⟨fun _ _ _ _ => True.intro, fun _ _ _ _ _ _ _ _ _ _ _ _ => True.intro,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro⟩

/-- The laws `NatArithKeeps` with one more premise of `retained`: the later memory has the
frontier of the call memory. They are weaker (`NatArithKeeps.next`) and enough for the calls of the
Nat arithmetic; a tie that reads the frontier, as that of the closures, has these. -/
structure NatArithKeepsNext
    (tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  keeps : KeepsPreserveTarget tie
  grows : ∀ (n : Nat) ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
    ⦃allocation laterAllocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
    ⦃memory later : Memory.State⦄,
    tie allocation state memory → AllocationStateRelation ids reserved allocation state memory →
      memory.PreservesExistingBlocks later → allocation.Extends laterAllocation →
        tie laterAllocation (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 later
  retained : ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃address : SourceAddress⦄
    ⦃state finalState : CertiLean.Runtime.State⦄ ⦃reserved : Block → Prop⦄
    ⦃allocation laterAllocation : BlockAllocation⦄
    ⦃memory bodyMemory callMemory laterMemory : Memory.State⦄,
    CertiLean.Runtime.Increment (.heap address) 1 true false state finalState →
      AllocationStateRelation ids reserved allocation state memory →
      tie allocation state memory → allocation.Extends laterAllocation →
      memory.PreservesExistingBlocks bodyMemory →
      RefCountRuntimeLayer.IncrementMemory bodyMemory (allocation.embedding address) 1
        callMemory →
      (∀ block, memory.validBlock block → callMemory.AgreesAt laterMemory block) →
      laterMemory.nextBlock = callMemory.nextBlock →
        tie laterAllocation finalState laterMemory

/-- A tie with the laws `NatArithKeeps` has the laws `NatArithKeepsNext`. -/
theorem NatArithKeeps.next {tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : NatArithKeeps tie) : NatArithKeepsNext tie :=
  ⟨laws.keeps, laws.grows,
    fun _ _ _ _ _ _ _ _ _ _ _ step relation tied extension preserved effect agrees _ =>
      laws.retained step relation tied extension preserved effect agrees⟩

/--
**A call of `Nat.mod` keeps every tie with the laws of the counted Nat arithmetic.** For every
function that returns the remainder on every built pair that the ghost of the route reads
(`returns`) and its first argument itself by the tagged zero (`retains`), and every tie `tie` with
the laws `NatArithKeepsNext`, a source step of `Nat.mod` has a `ClightCallRunAt` of the function at
the invariant `WithCounts 0 (MpzTied ghost entry ∧ tie)`: the built result as in
`clightCallRunAt_withCountsAnd`, the retained one by `NatRemainder.MpzCounted.retainedReads`,
`NatRemainder.MpzCounted.retainedKeeps` (the tie of the ghost), `countsReady_retained` (the
counts) and `NatArithKeeps.retained` (the tie `tie`).
-/
theorem natMod_withCountsCallRunAtAnd {function : Clight.Function}
    {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry]
    (returns : ∀ ⦃x y : Value⦄ ⦃a b : Nat⦄ (memory : Memory.State),
      Contract.NatArith.mod.effect x y = .built →
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.NatArith.family.Admits ghost later ∧
          ghost.natOf later x = some a ∧
          ghost.natOf later y = some b) →
        CallReturnsNat program runtime ghost function [x, y] memory
          (Contract.NatArith.mod.apply a b))
    (retains : NatRemainder.RetainsApply program runtime ghost
      function)
    {tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : NatArithKeepsNext tie)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim ``Nat.mod [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt
      (WithCounts 0 fun allocation state memory =>
        MpzTied ghost entry allocation state memory ∧ tie allocation state memory)
      program runtime projectionIds function resultTyped [va, vb] state finalState result :=
  have framed := route.framed
  NatRemainder.natMod_clightCallRunAt returns retains
    (fun _ _ _ _ relation both preserved =>
      mpzTied_reads Contract.NatArith.family relation both.2.1 preserved)
    (fun _ _ _ _ _ relation both extension preserved =>
      have kept := withCounts_keeps relation ⟨both.1, both.2.1⟩ extension preserved
      ⟨kept.1, kept.2, laws.keeps relation extension preserved both.2.2⟩)
    (fun n _ allocates _ _ _ _ _ relation both extension laterNext preserved reading count
        writable =>
      have grown := withCounts_grows (by decide) allocates relation ⟨both.1, both.2.1⟩ extension
        laterNext preserved reading count writable
      ⟨grown.1, grown.2, by
        subst allocates
        exact laws.grows n both.2.2 relation preserved extension⟩)
    (fun _ _ isHeap rep _ _ _ _ relation both preserved => by
      cases isHeap
      exact NatRemainder.MpzCounted.retainedReads framed rep relation
        (NatRemainder.MpzCounted.of_countsReady both.2.1 both.1) preserved
        (mpzTied_reads Contract.NatArith.family relation both.2.1 preserved).1)
    (fun _ isHeap increment _ _ _ _ _ _ _ relation both extension same body kept agrees frontier
        _ => by
      cases isHeap
      obtain ⟨_, samePointer, incremented⟩ := kept.2.1
      cases samePointer
      exact ⟨countsReady_retained increment relation both.1 same body kept agrees,
        (NatRemainder.MpzCounted.retainedKeeps framed increment relation
          (NatRemainder.MpzCounted.of_countsReady both.2.1 both.1) extension body kept agrees).1,
        laws.retained increment relation both.2.2 extension body incremented agrees frontier⟩)
    step typed

/--
**A call of `Nat.mod` refines its source step under the counts of the heap.** For every function
that returns the remainder on every built pair that the ghost of the route reads (`returns`) and
its first argument itself by the tagged zero (`retains`), a source step of `Nat.mod` has a
`ClightCallRunAt` of the function at the invariant
`WithCounts 0 (MpzTied ghost entry)`: `natMod_withCountsCallRunAtAnd` at the tie that always
holds (`NatArithKeeps.trivial.next`).
-/
theorem natMod_withCountsCallRunAt {function : Clight.Function}
    {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry]
    (returns : ∀ ⦃x y : Value⦄ ⦃a b : Nat⦄ (memory : Memory.State),
      Contract.NatArith.mod.effect x y = .built →
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.NatArith.family.Admits ghost later ∧
          ghost.natOf later x = some a ∧
          ghost.natOf later y = some b) →
        CallReturnsNat program runtime ghost function [x, y] memory
          (Contract.NatArith.mod.apply a b))
    (retains : NatRemainder.RetainsApply program runtime ghost
      function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim ``Nat.mod [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (WithCounts 0 (MpzTied ghost entry)) program
      runtime projectionIds function resultTyped [va, vb] state finalState result := by
  simpa only [and_true] using
    natMod_withCountsCallRunAtAnd (entry := entry) returns retains NatArithKeeps.trivial.next step
      typed

/--
**The calls of a selection keep every tie with the laws of the counted Nat arithmetic.** For every
list `selected` of kinds, `.mod` included, and every tie `tie` with the laws `NatArithKeepsNext`,
`callsRefineAt_selected` at the invariant `WithCounts 0 (MpzTied ghost entry ∧ tie)`: each kind
other than `.mod` is `callsRefineAt_prim_of` at `clightCallRunAt_withCountsAnd`, and `.mod` is
`NatRemainder.callsRefineAt_natMod` at `natMod_withCountsCallRunAtAnd` with `Slice.modReturns`
and `Slice.retainsApply`.
-/
theorem callsRefineAt_selected_withCountsAnd {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry] {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost)
    (contracts :
      ContractLayer.IncludesOf Contract.NatArith.family.entries runtime
        ghost)
    {tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : NatArithKeepsNext tie) :
    ∀ {selected : List NatArithClight.Kind},
      (∀ kind ∈ selected, Slice program kind) →
      (∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (kindOp kind).source) →
      CallsRefineAt
        (WithCounts 0 fun allocation state memory =>
          MpzTied ghost entry allocation state memory ∧ tie allocation state memory)
        program runtime projectionIds P (selectedFunctions selected) Source.Model.prim :=
  fun sliced undeclared => callsRefineAt_selectedMap fun kind selected => by
    have framed := route.framed
    cases kind
    case mod =>
      exact NatRemainder.callsRefineAt_natMod
        (natMod_withCountsCallRunAtAnd
          ((sliced _ selected).modReturns isScalar layer contracts framed)
          ((sliced _ selected).retainsApply isScalar contracts) laws)
        fun d member => undeclared d member _ selected
    all_goals
      exact callsRefineAt_prim_of (kindOp_stepped (by decide))
        (clightCallRunAt_withCountsAnd (kindOp_stepped (by decide))
          ((sliced _ selected).returnsApply isScalar layer contracts framed (by decide))
          (by decide) laws.keeps laws.grows)
        fun d member => undeclared d member _ selected

/--
**The calls of a selection refine under the counts of the heap.** For every list `selected` of
kinds, `.mod` included, `callsRefineAt_selected` at the invariant
`WithCounts 0 (MpzTied ghost entry)`: `callsRefineAt_selected_withCountsAnd` at the tie that
always holds (`NatArithKeeps.trivial.next`).
-/
theorem callsRefineAt_selected_withCounts {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry] {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost)
    (contracts :
      ContractLayer.IncludesOf Contract.NatArith.family.entries runtime
        ghost) :
    ∀ {selected : List NatArithClight.Kind},
      (∀ kind ∈ selected, Slice program kind) →
      (∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (kindOp kind).source) →
      CallsRefineAt (WithCounts 0 (MpzTied ghost entry))
        program runtime projectionIds P (selectedFunctions selected) Source.Model.prim :=
  fun sliced undeclared => by
    simpa only [and_true] using
      callsRefineAt_selected_withCountsAnd (entry := entry) (projectionIds := projectionIds)
        (P := P) isScalar layer contracts NatArithKeeps.trivial.next sliced undeclared

end CertiLean.Tactic.Header.NatArithRun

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
`NatArithCallRefines` under the counts: the Clight function `function` of the checked program
`program` refines the impure LCNF body `code` of the declaration `declaration` with its calls
closed under the contracts and the Nat arithmetic of `lean.h` at the runtime
`natArithRuntime program entry entryHeap` of every entry world `entry` and entry heap `entryHeap`:
every terminating run of `code` entered with arguments of the parameter types, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState` is a
`ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))` of `function`
from `state` to `Source.Model.leave state bodyState` with `result` of the generated type of the
result type of `declaration`. At the caller's own world and heap the premise is the counts
(`MpzGhost.withCounts_withWord`).
-/
def CountedNatArithCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration])) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      (natArithRuntime program entry entryHeap) dispatcherIds function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

end CertiLean.EndToEnd
