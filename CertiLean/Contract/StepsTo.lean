/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Run
public import CertiLean.Contract.RunsBeside
public import CertiLean.Simulation.Concrete.Call.External
public import CertiLean.Simulation.Concrete.Heap.NewObject
public import CertiLean.Simulation.Concrete.HeapImage
public import CertiLean.Simulation.Concrete.Layers.CountedIncrement

/-!
# The parts of a call of the runtime

A call of Lean's runtime may do several things to the heap: `lean_array_push` on a shared array
allocates a copy, increments the count of every element, decrements the count of the old array and
stores the new element. This file gives the parts, each for every tie of the world, the source state
and the memory with the law that it needs, and lets them be composed.

* `StepsTo`: what a part leaves. It is what `ExternalCallRunAt` asks of a whole call, without the
  call and its result: the world extends, the blocks of the callers are kept, and the later world,
  state and memory are related and have the tie. The parts compose (`StepsTo.trans`).
* `StepsTo.exists_incrementTarget`: `lean_inc_n` on the word of a value. `StepsTo.exists_increment`:
  `lean_inc`, which also runs beside further blocks (`RunsBeside`).
* `StepsTo.exists_drop`: `lean_dec_ref` on an object that has another reference, which also runs
  beside further blocks.
* `StepsTo.of_erase`: the free of the block of an object that is erased, which also runs beside
  further blocks.
* `StepsTo.allocate`: the allocation of an object that is no constructor, in a memory that has one
  block more.
* `StepsTo.exists_increments`: `lean_inc` on every value of a list in turn.
* `FromRelated good ids arguments state run`: `run` holds from every world and memory related to `state`, on
  related arguments. The next three definitions are of this form.
* `RuleRefines good ids rule arguments state later result`: **a rule of the runtime refines a source
  step**: from every related world and memory, on related arguments, the rule has a call that leaves
  what `StepsTo` says and returns the word of the result. `RuleRefines.externalCallRunAt`: then the
  external call of the contract with that rule refines the step.
* `EachRefines`, `EntryRefines`: the same for every call of a rule, and for every call of some part of a
  contract. Then the runtime chooses the call (`EntryRefines.externalCallRunAt`).
* `ReleasesObjects`: the runtime can release every heap object at the tie. It can at the tie of the
  releases (`ReleasesObjects.of_released`, `ReleasedTie.lean`).

All results hold for every program, runtime, world, source state, memory and tie.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- **What a part of a call of the runtime leaves**, from the world `allocation` and `memory`: the
later world extends it, the reserved blocks (those of the callers) are kept, and the later world,
source state and memory are related and have the tie `good`. -/
structure StepsTo (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (ids : ProjectionHeaderClight.Identifiers) (reserved : Block → Prop)
    (allocation : BlockAllocation) (memory : Memory.State) (laterAllocation : BlockAllocation)
    (later : CertiLean.Runtime.State) (laterMemory : Memory.State) : Prop where
  extension : allocation.Extends laterAllocation
  frame : memory.PreservesReservedBlocks reserved laterMemory
  relation : AllocationStateRelation ids reserved laterAllocation later laterMemory
  tied : good laterAllocation later laterMemory

variable {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {allocation middleAllocation laterAllocation : BlockAllocation}
  {state middle later : CertiLean.Runtime.State} {memory middleMemory laterMemory : Memory.State}

namespace StepsTo

/-- A part that changes nothing. -/
theorem refl (relation : AllocationStateRelation ids reserved allocation state memory)
    (tied : good allocation state memory) :
    StepsTo good ids reserved allocation memory allocation state memory :=
  ⟨BlockAllocation.Extends.refl allocation, Memory.State.PreservesReservedBlocks.refl _ _,
    relation, tied⟩

/-- One part after the other. -/
theorem trans
    (first : StepsTo good ids reserved allocation memory middleAllocation middle middleMemory)
    (second :
      StepsTo good ids reserved middleAllocation middleMemory laterAllocation later laterMemory) :
    StepsTo good ids reserved allocation memory laterAllocation later laterMemory :=
  ⟨first.extension.trans second.extension, first.frame.trans second.frame, second.relation,
    second.tied⟩

/-- The heap objects of a related state have valid blocks. -/
theorem validBlock (step : StepsTo good ids reserved allocation memory laterAllocation later
      laterMemory) {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (lookup : later.heap address = some object) :
    laterMemory.validBlock (laterAllocation.embedding address) :=
  step.relation.heapBlockValid lookup

/-- **`lean_inc_n` on the word of a value**, against the source increment by `amount`, under the
counts and a tie that survives an increment: a tagged word changes nothing, an object gets its new
count (`IncrementTarget`). -/
theorem exists_incrementTarget (increment : KeepsIncrementZero good)
    {value : CertiLean.Runtime.Value} {amount : USize}
    (small : amount ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : WithCounts 0 good allocation state memory)
    (step : CertiLean.Runtime.Increment value amount.toNat true false state later) :
    ∃ laterMemory,
      StepsTo (WithCounts 0 good) ids reserved allocation memory allocation later laterMemory ∧
        IncrementTarget allocation value amount memory laterMemory := by
  cases id step with
  | taggedChecked payload => exact ⟨memory, .refl relation held, rfl⟩
  | @heap object address _ _ _ lookup =>
    obtain ⟨⟨rc, count, encodes⟩, _, writable⟩ := held.1 _ _ lookup
    obtain ⟨laterMemory, effect⟩ :=
      RefCountRuntimeLayer.exists_incrementMemory_of_encodes (n := amount) count encodes writable
    have target : IncrementTarget allocation (.heap address) amount memory laterMemory := effect
    exact ⟨laterMemory, ⟨BlockAllocation.Extends.refl allocation,
      IncrementTarget.preservesReservedBlocks relation.avoidsReserved
        (fun _ same => by cases same; exact relation.heapAddressBelow lookup) target,
      AllocationStateRelation.increment relation small step target,
      held.1.increment_zero relation small step target,
      increment relation small step target held.2⟩, target⟩

/-- **`lean_inc` on the word of a value**, against the source increment by 1, under the counts and a
tie that survives an increment. The change also runs beside further blocks. -/
theorem exists_increment (increment : KeepsIncrementZero good) {value : CertiLean.Runtime.Value}
    {word : Value} (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : WithCounts 0 good allocation state memory)
    (related : allocation.ValueRelation value word)
    (step : CertiLean.Runtime.Increment value 1 true false state later) :
    ∃ laterMemory,
      StepsTo (WithCounts 0 good) ids reserved allocation memory allocation later laterMemory ∧
        RunsBeside (Contract.IncrementWord · word ·) memory laterMemory := by
  obtain ⟨laterMemory, steps, target⟩ := exists_incrementTarget increment (amount := 1)
    (by rw [USize.le_iff_toNat_le, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]; simp)
    relation held (by rw [USize.toNat_one]; exact step)
  refine ⟨laterMemory, steps, ?_⟩
  cases step with
  | taggedChecked payload =>
    obtain ⟨tagged, _⟩ := related
    cases tagged
    obtain rfl : laterMemory = memory := target
    exact .refl fun _ _ => .inl ⟨_, rfl, taggedWord_mod_two payload, rfl⟩
  | @heap object address _ _ _ lookup =>
    obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    exact (RunsBeside.increment (relation.heapBlockValid lookup) target).mono
      fun _ ran => .inr ⟨_, rfl, ran⟩

/-- **`lean_inc` on every value of a list in turn**, against the source increments, under the counts
and a tie that survives an increment. -/
theorem exists_increments (increment : KeepsIncrementZero good)
    {values : List CertiLean.Runtime.Value} (steps : CertiLean.Runtime.Increments values state later)
    {words : List Value} (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : WithCounts 0 good allocation state memory)
    (related : allocation.ArgumentsRelation values words) :
    ∃ laterMemory,
      StepsTo (WithCounts 0 good) ids reserved allocation memory allocation later laterMemory ∧
        IncrementsBeside true words memory laterMemory := by
  induction steps generalizing memory words with
  | nil =>
    cases related
    exact ⟨memory, .refl relation held, .nil _⟩
  | cons first _ ih =>
    cases related with
    | cons head rest =>
      obtain ⟨_, step, beside⟩ := exists_increment increment relation held head first
      obtain ⟨laterMemory, steps, besides⟩ := ih step.relation step.tied rest
      exact ⟨laterMemory, step.trans steps, .cons beside besides⟩

/-- **`lean_dec_ref` on an object that has another reference**, against the source decrement that is
not final, under the counts and a tie that survives a decrement: an uncounted object and one whose
count is stuck change nothing, and every other object gets its new count. -/
theorem exists_drop {headroom : Nat} (decrement : KeepsDecrement good)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : WithCounts headroom good allocation state memory) {address : SourceAddress}
    {check : Bool} {known : Option Nat}
    (step : CertiLean.Runtime.DecrementNonfinal (.heap address) check false known state later) :
    ∃ laterMemory,
      StepsTo (WithCounts headroom good) ids reserved allocation memory allocation later
          laterMemory ∧
        RunsBeside (KeptDrop · (allocation.embedding address) ·) memory laterMemory := by
  cases id step with
  | heap lookup nonfinal =>
    rename_i object references
    obtain ⟨⟨rc, count, encodes⟩, _, writable⟩ := held.1 _ _ lookup
    have valid := relation.heapBlockValid lookup
    rcases encodes.decRef with ⟨_, final⟩ | ⟨next, rc', dropped, decremented, nextEncodes⟩
    · cases h : object.header.references <;> rw [h] at final nonfinal <;> cases final <;>
        cases nonfinal
    · obtain rfl := Option.some.inj (nonfinal.symm.trans decremented)
      by_cases same : rc' = rc
      · have kept : references = object.header.references := by
          subst same
          exact encodes.eq_of_decrementNonfinal decremented nextEncodes
        subst kept
        rw [CertiLean.Runtime.State.replaceObject_withReferences_self lookup]
        exact ⟨memory, .refl relation held, .refl fun _ preserved =>
          ⟨rc, rc', count.of_preservesExistingBlocks valid preserved, dropped, .inl ⟨same, rfl⟩⟩⟩
      · obtain ⟨stored, store⟩ := DecRef.store_some (.int rc'.toUInt32) (writable (by
          intro uncounted
          rw [uncounted] at encodes
          subst encodes
          exact same (Option.some.inj
            (dropped.symm.trans CertiLean.Runtime.RcModel.decRef_zero))))
        have effect : DecrementMemory memory (allocation.embedding address) stored :=
          ⟨rc, rc', count, dropped, store⟩
        exact ⟨stored, ⟨BlockAllocation.Extends.refl allocation,
            Memory.State.PreservesReservedBlocks.store
              (fun isReserved => relation.heapBlock_not_reserved lookup isReserved) store,
            relation.decrement step effect, held.1.decrement relation step effect,
            decrement relation step effect held.2⟩,
          .keptDrop valid ⟨rc, rc', count, dropped, .inr ⟨same, store⟩⟩⟩

/-- **The free of the block of an object**, against its erasure, under the counts and a tie that
survives a release. -/
theorem of_erase {headroom : Nat} (release : KeepsRelease good)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : WithCounts headroom good allocation state memory) {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} (lookup : state.heap address = some object)
    {freed : Memory.State}
    (free : memory.mallocFree (allocation.embedding address) = some freed) :
    StepsTo (WithCounts headroom good) ids reserved allocation memory allocation
        (state.eraseObject address) freed ∧
      RunsBeside (fun start stop => start.mallocFree (allocation.embedding address) = some stop)
        memory freed := by
  obtain ⟨size, word, freeEquation⟩ := Memory.State.mallocFree_eq_some free
  have avoids : allocation.AvoidsLive (state.eraseObject address)
      (· = allocation.embedding address) := by
    intro candidate candidateObject candidateLookup equal
    obtain ⟨different, old⟩ := CertiLean.Runtime.State.eraseObject_heap_some candidateLookup
    exact different (allocation.embedding.injective_below (relation.heapAddressBelow old)
      (relation.heapAddressBelow lookup) equal)
  exact ⟨⟨BlockAllocation.Extends.refl allocation,
      ⟨by rw [Memory.State.nextBlock_free freeEquation]; exact Nat.le_refl _,
        fun block isReserved => Memory.State.free_agreesAt_of_ne
          (fun same => relation.heapBlock_not_reserved lookup (by rw [← same]; exact isReserved))
          freeEquation⟩,
      (relation.eraseObject address).free_of_avoidsLive avoids freeEquation,
      (held.1.eraseObject address).free_of_avoidsLive avoids freeEquation,
      release relation lookup freeEquation held.2⟩,
    .mallocFree (relation.heapBlockValid lookup) free⟩

/-- **The allocation of an object** that is no constructor, against the source allocation, at every
tie that survives the allocation at the condition `fresh`. The later memory preserves the blocks of
`memory` and has one block more, at which the object meets the condition. -/
theorem allocate
    {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    (keeps : KeepsAllocation fresh good)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : good allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    {object : CertiLean.Runtime.HeapObject} (valid : object.Valid RuntimeLimits.lean64)
    (kind : ∀ objectFields usizeFields scalarBytes,
      object.payload ≠ .constructor objectFields usizeFields scalarBytes)
    (transition : ObjectAllocationMemory memory laterMemory)
    (isFresh : fresh allocation.extend object laterMemory memory.nextBlock) :
    StepsTo good ids reserved allocation memory allocation.extend (state.allocate object).1
        laterMemory ∧
      allocation.extend.ValueRelation (.heap state.next)
        (.pointer memory.nextBlock Offset.zero) := by
  have preserved := transition.preservesExistingBlocks
  have extension := BlockAllocation.extend_extends allocation
  have block : allocation.extend.embedding state.next = memory.nextBlock := by
    rw [relation.sourceNext_eq, BlockAllocation.extend_new, ← relation.targetNext_eq]
  obtain ⟨laterRelation, related⟩ :=
    relation.allocateNonConstructorObject (fun reservedBlock =>
      memory.validBlock_ne_nextBlock allocation.targetNext (reservedValid _ reservedBlock)
        relation.targetNext_eq.symm) object valid kind transition
  exact ⟨⟨extension, preserved.preservesReservedBlocks reservedValid, laterRelation,
      keeps relation rfl extension preserved.frontierMonotone
        (fun _ _ found => preserved.agrees _ (relation.heapBlockValid found))
        (by rw [block]; exact isFresh) held⟩, related⟩

end StepsTo

/-! ## A rule of the runtime -/

/-- **From every related memory**: `run` holds at every world and memory that are related to `state` and have the tie
`good`, for all reserved blocks that are valid there, and at all values that are related to `arguments`. -/
def FromRelated (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (ids : ProjectionHeaderClight.Identifiers) (arguments : List CertiLean.Runtime.Value)
    (state : CertiLean.Runtime.State)
    (run : (Block → Prop) → BlockAllocation → Memory.State → List Value → Prop) : Prop :=
  ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄
    ⦃words : List Value⦄,
    AllocationStateRelation ids reserved allocation state memory →
    good allocation state memory →
    (∀ block, reserved block → memory.validBlock block) →
    allocation.ArgumentsRelation arguments words →
    run reserved allocation memory words

/-- **The rule `rule` of the runtime refines the source step** from `state` to `later` on
`arguments` with the result `result`, at the tie `good`: from every world and memory that are related
to `state` and have the tie, and on all related argument values, the rule has a call. It leaves a
world and a memory that are related to `later` and have the tie, keeps the reserved blocks
(`StepsTo`), and returns a value related to the result. -/
def RuleRefines (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (ids : ProjectionHeaderClight.Identifiers)
    (rule : List Value → Memory.State → Value → Memory.State → Prop)
    (arguments : List CertiLean.Runtime.Value) (state later : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  FromRelated good ids arguments state fun reserved allocation memory words =>
    ∃ word laterAllocation laterMemory, rule words memory word laterMemory ∧
      StepsTo good ids reserved allocation memory laterAllocation later laterMemory ∧
        laterAllocation.ValueRelation result word

namespace RuleRefines

variable {rule wider : List Value → Memory.State → Value → Memory.State → Prop}
  {arguments : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value}

/-- A rule with more calls refines the step too. -/
theorem mono (refines : RuleRefines good ids rule arguments state later result)
    (included : ∀ {words memory word laterMemory},
      rule words memory word laterMemory → wider words memory word laterMemory) :
    RuleRefines good ids wider arguments state later result :=
  fun _ _ _ _ relation held valid related =>
    let ⟨word, laterAllocation, laterMemory, call, rest⟩ := refines relation held valid related
    ⟨word, laterAllocation, laterMemory, included call, rest⟩

/-- **The external call of a contract refines the steps that its rule refines**, at every runtime
that includes the contract, when the contract fixes the outcome of a call (`Contract.Entry.Exact`). -/
theorem externalCallRunAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {ghost : MpzGhost} {entries : List Contract.Entry} {entry : Contract.Entry} [entry.Exact]
    (includes : ContractLayer.IncludesOf entries runtime ghost) (member : entry ∈ entries)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    (refines : RuleRefines good ids (entry.rule ghost) arguments state later result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime ids entry.external parameterTypes resultTyped arguments
      state later result :=
  fun _ _ _ _ relation held valid related _ =>
    let ⟨word, laterAllocation, laterMemory, call, steps, returned⟩ :=
      refines relation held valid related
    ⟨_, word, laterMemory, laterAllocation, includes.exact member call,
      steps.extension, steps.frame, steps.relation, steps.tied, returned, typed⟩

end RuleRefines

/-! ## A contract that leaves the outcome open -/

/-- The outcomes of a contract in one of its parts. -/
def Contract.Entry.within (e : Contract.Entry) (part : Contract.Outcomes) : Contract.Outcomes :=
  fun ghost words memory word laterMemory =>
    e.rule ghost words memory word laterMemory ∧ part ghost words memory word laterMemory

/-- **There is a call of `calls`, and each of them leaves what `StepsTo` says** and returns the word of
`result`, from the world `allocation` and `memory` on. -/
def EachSteps (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (ids : ProjectionHeaderClight.Identifiers) (reserved : Block → Prop) (allocation : BlockAllocation)
    (memory : Memory.State) (later : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
    (calls : Value → Memory.State → Prop) : Prop :=
  (∃ word laterMemory, calls word laterMemory) ∧ ∀ word laterMemory, calls word laterMemory →
    ∃ laterAllocation, StepsTo good ids reserved allocation memory laterAllocation later laterMemory ∧
      laterAllocation.ValueRelation result word

/-- **Every call of `rule` refines the source step** from `state` to `later` on `arguments` with the
result `result`, at the tie `good`, and from each related memory there is one. `RuleRefines` says it of
some call. -/
def EachRefines (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (ids : ProjectionHeaderClight.Identifiers)
    (rule : List Value → Memory.State → Value → Memory.State → Prop)
    (arguments : List CertiLean.Runtime.Value) (state later : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  FromRelated good ids arguments state fun reserved allocation memory words =>
    EachSteps good ids reserved allocation memory later result (rule words memory)

/-- **A contract refines the source step**: from each related memory some part of it has a call there, and
every call of this part refines the step. -/
def EntryRefines (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (ids : ProjectionHeaderClight.Identifiers) (e : Contract.Entry) (ghost : MpzGhost)
    (arguments : List CertiLean.Runtime.Value) (state later : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  FromRelated good ids arguments state fun reserved allocation memory words =>
    ∃ part, e.parts part ∧
      EachSteps good ids reserved allocation memory later result (e.within part ghost words memory)

section Open

variable {arguments : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value}
  {e : Contract.Entry} {ghost : MpzGhost}

/-- A contract with a part that refines the step from every memory refines it. -/
theorem EntryRefines.of_part {part : Contract.Outcomes} (is : e.parts part)
    (refines : EachRefines good ids (e.within part ghost) arguments state later result) :
    EntryRefines good ids e ghost arguments state later result :=
  fun _ _ _ _ relation held valid related => ⟨part, is, refines relation held valid related⟩

/-- When a contract with one part fixes the outcome of a call (`Contract.Entry.Exact`), every call refines
the steps that its rule refines. -/
theorem RuleRefines.each [exact : e.Exact]
    (refines : RuleRefines good ids (e.rule ghost) arguments state later result)
    (whole : e.parts = (· = .all) := by rfl) :
    EachRefines good ids (e.within .all ghost) arguments state later result := by
  intro _ _ _ _ relation held valid related
  obtain ⟨word, laterAllocation, laterMemory, call, steps, returned⟩ := refines relation held valid related
  refine ⟨⟨word, laterMemory, call, trivial⟩, fun other otherMemory ran => ?_⟩
  obtain ⟨part, is, _, only⟩ := exact.only call
  rw [whole] at is
  subst is
  obtain ⟨rfl, rfl⟩ := only ran.1 trivial
  exact ⟨laterAllocation, steps, returned⟩

/-- **The external call of a contract refines the steps that the contract refines**, at every runtime that
meets it. The runtime chooses the call. -/
theorem EntryRefines.externalCallRunAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {entries : List Contract.Entry} (includes : ContractLayer.IncludesOf entries runtime ghost)
    (member : e ∈ entries) {parameterTypes : List Clight.CType}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    (refines : EntryRefines good ids e ghost arguments state later result) (typed : resultTyped result) :
    ExternalCallRunAt good program runtime ids e.external parameterTypes resultTyped arguments
      state later result :=
  fun _ _ _ _ relation held valid related _ =>
    let ⟨_, is, ⟨_, _, rule, inside⟩, each⟩ := refines relation held valid related
    let ⟨word, laterMemory, rule, inside, call⟩ := includes.call member is rule inside
    let ⟨laterAllocation, steps, returned⟩ := each word laterMemory ⟨rule, inside⟩
    ⟨_, word, laterMemory, laterAllocation, call,
      steps.extension, steps.frame, steps.relation, steps.tied, returned, typed⟩

end Open

/-! ## The release of an object -/

/-- **The runtime releases every heap object at the tie `good`.** At every related world, state and
memory with the tie, the effect of `lean_dec_ref` on the block of an object whose source release
ends exists and leads to the final state of that release. -/
def ReleasesObjects (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :
    Prop :=
  ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
    ⦃allocation : BlockAllocation⦄ ⦃state later : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄
    ⦃address : SourceAddress⦄,
    AllocationStateRelation ids reserved allocation state memory →
    good allocation state memory →
    CertiLean.Runtime.SynchronousRelease [.heap address] state [] later →
    ∃ laterMemory,
      DecRefRuntimeLayer.Release memory (allocation.embedding address) laterMemory ∧
        StepsTo good ids reserved allocation memory allocation later laterMemory

end CertiLean.CompCert.V318.Concrete.Runtime
