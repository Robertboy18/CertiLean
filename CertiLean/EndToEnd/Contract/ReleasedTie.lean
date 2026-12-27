/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.ObjectsTie
public import CertiLean.Contract.StepsTo
public import CertiLean.EndToEnd.Contract.PayloadHeaderDrops
public import CertiLean.Simulation.Concrete.Closure.Counts
public import CertiLean.Simulation.Concrete.Closure.Return
public import CertiLean.Simulation.Concrete.Jump.Frontier

/-!
# The tie of the release of an owned object of any kind

The last reference of a non-persistent `dec x` frees the object of `x` with every object of its
release whose count reaches zero. The C loop of `lean_dec_ref_cold` does so when every object that
the release frees is of a kind of the loop (`ReleaseKinds`), and it reads the header of each freed
object and the words of its children. This file gives a tie of the world, the source state and the
memory that says so for the whole heap:

* `ReleasedObjects`: the loop frees every counted object that a release of the source model can free
  (`State.ReleasedHeap`), and every counted array, thunk and reference has at its block the header
  and the words of its children (`ContainersHeld`). `ReleasedObjects.of_releasedHeap` gives it at
  every memory for a heap without the last three kinds.
* `ReleasedTie`: `ReleasedObjects` with the headers of the strings, scalar arrays, files and locks
  (`PayloadHeaders`) and the blocks of the closures at some code map
  (`EmbeddedClosureHeapRelation`). The headers of the big numbers are left to the tie of a headed
  ghost (`MpzGhost.Ties.mpzHeaders`).
* `State.ReleasedHeap.insert`, `State.ReleasedHeap.eraseObject`: the heap part under the steps of a
  body.
* `State.ReleasedHeap.dropsKeeps`, `AtBlocks.dropsKeeps`: the kinds of the heap, and the facts of
  the heap objects at their blocks (`BlockFact`), have the laws of the drops (`DropsKeeps`), and so
  has `ReleasedTie` (`ReleasedTie.dropsKeeps`). So it joins every tie of the counted route with
  checked drops (`DropsKeeps.and`). `ReleasedTie.keepsJumpUp` is the law of a self tail call.
* `ReleasedObjects.recount`: the objects of the heap stay released ones when one of them gets a new
  count: 0, or any count when the old one was a number.
* `CountedDropFrees.of_released`: under a tie that gives `ReleasedTie` and the headers of the big
  numbers every local is ready for its drop, at every invariant that the decrements keep: there is
  no premise on what the local holds.
* `ReleasesObjects.of_released`: under such a tie the runtime can release every object of the heap,
  as a part of a call (`ReleasesObjects`, `StepsTo.lean`).

The heap may hold objects of every kind and every count, tasks, promises, event-loop handles and
thread-shared objects among them. Two facts bound what a claim under `ReleasedTie` says of these:

* The last release of a task, of a promise or of an external object of a class that is not plain
  (`PlainClass`) runs code of the task manager or of the event loop, which may release other Lean
  objects. The source model has no step for it (`Payload.synchronousChildren?` is `none`), so a claim
  says nothing of a run that makes such a release.
* A claim describes the steps of one thread. The C changes a thread-shared count in one atomic step,
  here in one store. Other threads change such counts at the calls where threads meet
  (`Source.Model.CallFamily.concurrent`). docs/TRUST.md says why this covers a change at another moment.

All results hold for every program, world, state and memory.
-/

@[expose] public section

namespace CertiLean.Runtime

variable {closures bigs scalars arrays thunks : Bool} {state : State}

/-- A heap of released kinds stays one when a released object is put at an address. -/
theorem State.ReleasedHeap.insert (heap : state.ReleasedHeap closures bigs scalars arrays thunks)
    {later : State} {address : Address} {object : HeapObject}
    (same : later.heap = state.heap.insert address object)
    (released : object.Released closures bigs scalars arrays thunks) :
    later.ReleasedHeap closures bigs scalars arrays thunks := by
  intro other candidate lookup
  rw [same] at lookup
  by_cases here : other = address
  · subst here
    rw [Heap.insert_self] at lookup
    exact Option.some.inj lookup ▸ released
  · rw [Heap.insert_other _ _ _ _ here] at lookup
    exact heap other candidate lookup

/-- A heap of released kinds stays one when an object is erased. -/
theorem State.ReleasedHeap.eraseObject
    (heap : state.ReleasedHeap closures bigs scalars arrays thunks) (address : Address) :
    (state.eraseObject address).ReleasedHeap closures bigs scalars arrays thunks := by
  intro other candidate lookup
  by_cases here : other = address
  · subst here
    simp [State.eraseObject, Heap.erase] at lookup
  · exact heap other candidate (by simpa [State.eraseObject, Heap.erase, here] using lookup)

/-- An object that is released stays so at an increment of its count. -/
theorem HeapObject.Released.increment {object : HeapObject}
    (released : object.Released closures bigs scalars arrays thunks) (count : Nat) :
    (object.withReferences (object.header.references.increment count)).Released closures bigs
      scalars arrays thunks :=
  released.withReferences fun _ counted =>
    (RefCount.count?_of_increment counted).imp fun _ found => found.1

/-- An object that is released at any values of `arrays` and `thunks` is released with the arrays,
thunks and references. -/
theorem HeapObject.Released.containers_true {object : HeapObject}
    (released : object.Released closures bigs scalars arrays thunks) :
    object.Released closures bigs scalars true true :=
  fun count children counted held => (released count children counted held).containers_true

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- **The C loop frees every object of the heap that a release of the source model can free.** The
loop of `lean_dec_ref_cold` frees constructors, closures, big numbers, strings, scalar arrays, files,
locks, arrays, thunks and references, so this only bounds two sizes (`State.ReleasedHeap`,
`Payload.Cascades`): a counted closure has fewer than `2 ^ 16` fixed arguments and a counted array
fewer than `2 ^ 64` elements. And every counted array, thunk and reference has at its block what
`lean_del_core` reads there: its header and the words of its children (`ContainersHeld`). An object is
counted here when its count is a number (`RefCount.count?`), so nothing is asked of a stuck one. It is
the first part of `ReleasedTie`. -/
def ReleasedObjects (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  state.ReleasedHeap true true true true true ∧ ContainersHeld allocation state memory

/-- A heap of released kinds without arrays, thunks and references that a release may free is one at
every world and memory: it has no block to describe. -/
theorem ReleasedObjects.of_releasedHeap {state : CertiLean.Runtime.State}
    (heap : state.ReleasedHeap true true true) (allocation : BlockAllocation)
    (memory : Memory.State) : ReleasedObjects allocation state memory :=
  ⟨fun address object lookup => (heap address object lookup).containers_true,
    fun address object lookup => (heap address object lookup).heldContainer⟩

/-- Under `ReleasedObjects` the release of every worklist frees only objects of the kinds of the C
loop, with the blocks that it reads. -/
theorem ReleasedObjects.kinds {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (objects : ReleasedObjects allocation state memory)
    (worklist : List CertiLean.Runtime.Value) :
    ReleaseKindsAt allocation state memory worklist true true true true :=
  ⟨objects.1.kinds worklist, objects.2⟩

/-- The closures of the source heap are related to their blocks at some code map. -/
abbrev ClosuresHeld (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ∃ code, EmbeddedClosureHeapRelation allocation.embedding code state.heap memory

/-- **The tie of the release of an owned object of any kind.** The C loop frees every object of the
source heap that a release of the source model can free, and the arrays, thunks and references whose
count is a number have their words at their blocks (`ReleasedObjects`); every string, scalar array,
file and lock below the frontier `allocation.sourceNext` that is not persistent, a stuck one too, has
the header of its kind at its block (`PayloadHeaders`), and at byte 8 of a file or a lock is the word of some plain class, which need not
be the class of the source object (`RefCountRuntimeLayer.SizedBlock`); and the closures are related to
their blocks (`ClosuresHeld`). -/
def ReleasedTie (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ReleasedObjects allocation state memory ∧
    PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation state memory ∧
      ClosuresHeld allocation state memory

/-- The kinds of the heap have the laws of the drops, at every value of the flags: no step of a body
creates an object of another kind, and the steps that keep the source heap keep them. -/
theorem _root_.CertiLean.Runtime.State.ReleasedHeap.dropsKeeps
    {closures bigs scalars arrays thunks : Bool}
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    DropsKeeps projectionIds fun _ state _ =>
      state.ReleasedHeap closures bigs scalars arrays thunks where
  keeps :=
    { preserve := fun _ _ _ _ _ _ held _ _ _ => held
      write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held _ _ _ => held
      freeList := fun _ _ _ _ _ _ held _ _ _ => held
      heap := fun _ _ _ _ held same => by
        intro address object lookup
        exact held address object (same ▸ lookup)
      allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ held _ _ _ =>
        held.insert rfl (.of_cascades (.inl ⟨_, _, _, rfl⟩)) }
  increment := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ step _ held
    cases step with
    | taggedChecked => exact held
    | heap lookup => exact held.insert rfl ((held _ _ lookup).increment _)
  replaceStore := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ constructor _ _ held
    obtain ⟨_, _, _, payload⟩ := constructor
    exact held.insert rfl (.of_cascades (.inl ⟨_, _, _, payload⟩))
  decrement := by
    intro _ _ _ _ _ _ _ _ _ _ _ step _ held
    cases step with
    | heap lookup decremented =>
        exact held.insert rfl ((held _ _ lookup).withReferences fun _ counted =>
          ⟨_, CertiLean.Runtime.RefCount.count?_of_decrementNonfinal _ _ _ decremented counted⟩)
  release := fun _ _ _ held => held.eraseObject _
  preserveTarget := fun _ _ _ held => held

/-- The facts of the heap objects at their blocks have the laws of the drops, when they survive the
count writes (`BlockFact`) and every constructor object has the fact at every block. -/
theorem AtBlocks.dropsKeeps
    {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    (projectionIds : ProjectionHeaderClight.Identifiers) (fact : BlockFact held)
    (constructors : ∀ {allocation : BlockAllocation} {object : CertiLean.Runtime.HeapObject}
      {memory : Memory.State} {block : Block} {objectFields : List SourceValue}
      {usizeFields : List UInt64} {scalarBytes : List UInt8},
        object.payload = .constructor objectFields usizeFields scalarBytes →
          held allocation object memory block) :
    DropsKeeps projectionIds (AtBlocks held) where
  keeps := AtBlocks.tieKeeps projectionIds fact.transport fun _ _ _ _ _ => constructors rfl
  increment := AtBlocks.keepsIncrementZero fact
  replaceStore := AtBlocks.keepsReplaceStore fact.transport constructors
  decrement := AtBlocks.keepsDecrement fact
  release := AtBlocks.keepsRelease fact.transport
  preserveTarget := AtBlocks.keepsPreserveTarget fact.transport

/-- **`ReleasedObjects` has the laws of the drops**: the kinds of the heap
(`State.ReleasedHeap.dropsKeeps`) and the blocks of the arrays, thunks and references
(`AtBlocks.dropsKeeps`). -/
theorem ReleasedObjects.dropsKeeps (projectionIds : ProjectionHeaderClight.Identifiers) :
    DropsKeeps projectionIds ReleasedObjects :=
  (CertiLean.Runtime.State.ReleasedHeap.dropsKeeps projectionIds).and
    (AtBlocks.dropsKeeps projectionIds HeldContainer.blockFact fun payload =>
      .of_elements_none (by rw [payload]; rfl))

/-- **`ReleasedObjects` survives a new count of an object**, with the store of a word at its count
word, when the object was counted before if it is counted after (`RefCount.count?`): it becomes
persistent or stuck, or its old count was a number, of one thread or shared. A persistent array,
thunk or reference needs nothing at its block, and a count write keeps the header and the words of
the children. -/
theorem ReleasedObjects.recount {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory stored : Memory.State} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} {references : CertiLean.Runtime.RefCount}
    {word : Value} (objects : ReleasedObjects allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (lookup : state.heap address = some object)
    (recounts : ∀ count, references.count? = some count →
      ∃ before, object.header.references.count? = some before)
    (store : memory.store .int32 (allocation.embedding address) 0 word = some stored) :
    ReleasedObjects allocation
      (state.replaceObject address (object.withReferences references)) stored := by
  refine ⟨objects.1.insert rfl ((objects.1 _ _ lookup).withReferences recounts),
    objects.2.replace HeldContainer.blockFact.transport relation lookup
      (fun _ different => Memory.State.store_agreesAt_of_ne different store)
      (HeldContainer.blockFact.storeCount store ?_)⟩
  rintro ⟨count, counted⟩
  have held := objects.2 _ _ lookup (recounts count counted)
  exact held

/-- The closures of the heap have the laws of the drops, at every code map
(`EmbeddedClosureHeapRelation.tieKeeps`, `.keepsIncrementZero`, `.keepsReplaceStore`,
`.keepsDecrement`, `.keepsRelease`, `.keepsPreserveTarget`). -/
theorem ClosuresHeld.dropsKeeps (projectionIds : ProjectionHeaderClight.Identifiers) :
    DropsKeeps projectionIds ClosuresHeld where
  keeps :=
    { preserve := fun _ _ _ _ _ _ ⟨code, held⟩ relation extension preserved =>
        ⟨code, (EmbeddedClosureHeapRelation.tieKeeps projectionIds code).preserve held relation
          extension preserved⟩
      write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨code, held⟩ relation lookup assignment =>
        ⟨code, (EmbeddedClosureHeapRelation.tieKeeps projectionIds code).write held relation lookup
          assignment⟩
      freeList := fun _ _ _ _ _ _ ⟨code, held⟩ relation reserved freed =>
        ⟨code, (EmbeddedClosureHeapRelation.tieKeeps projectionIds code).freeList held relation
          reserved freed⟩
      heap := fun _ _ _ _ ⟨code, held⟩ same =>
        ⟨code, (EmbeddedClosureHeapRelation.tieKeeps projectionIds code).heap held same⟩
      allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ ⟨code, held⟩ relation extension frames =>
        ⟨code, (EmbeddedClosureHeapRelation.tieKeeps projectionIds code).allocateConstructor held
          relation extension frames⟩ }
  increment := fun relation small step effect ⟨code, held⟩ =>
    ⟨code, EmbeddedClosureHeapRelation.keepsIncrementZero code relation small step effect held⟩
  replaceStore := fun relation lookup references constructor above stored ⟨code, held⟩ =>
    ⟨code, EmbeddedClosureHeapRelation.keepsReplaceStore code relation lookup references constructor
      above stored held⟩
  decrement := fun relation step effect ⟨code, held⟩ =>
    ⟨code, EmbeddedClosureHeapRelation.keepsDecrement code relation step effect held⟩
  release := fun relation lookup freed ⟨code, held⟩ =>
    ⟨code, EmbeddedClosureHeapRelation.keepsRelease code relation lookup freed held⟩
  preserveTarget := fun relation extension preserved ⟨code, held⟩ =>
    ⟨code, EmbeddedClosureHeapRelation.keepsPreserveTarget code relation extension preserved held⟩

/-- **`ReleasedTie` has the laws of the drops**: `ReleasedObjects.dropsKeeps`,
`PayloadHeaders.dropsKeeps` at the strings, scalar arrays, files and locks (`Payload.ScalarOf`), and
`ClosuresHeld.dropsKeeps`. -/
theorem ReleasedTie.dropsKeeps (projectionIds : ProjectionHeaderClight.Identifiers) :
    DropsKeeps projectionIds ReleasedTie :=
  (ReleasedObjects.dropsKeeps projectionIds).and
    ((PayloadHeaders.dropsKeeps projectionIds fun _ _ _ _ =>
      CertiLean.Runtime.Payload.ScalarOf.not_constructor).and
      (ClosuresHeld.dropsKeeps projectionIds))

/-- The headers of the objects that `select` picks survive a step that keeps the heap and the
blocks of its objects. -/
theorem PayloadHeaders.keepsJump
    {select : CertiLean.Runtime.Payload → CertiLean.Runtime.SpecialTag → Prop} {counted : Bool} :
    KeepsJump (PayloadHeaders select counted) := by
  intro _ _ _ _ _ _ _ _ relation same extension agrees headers address object kind lookup selected
    isCounted _
  rw [same] at lookup
  have below := relation.heapAddressBelow lookup
  rw [extension.toBlock_eq below]
  exact (SpecialHeader.iff_of_agreesAt (agrees _ _ lookup)).mpr
    (headers address object kind lookup selected isCounted below)

/-- The facts of the heap objects at their blocks survive a step that keeps the heap and the blocks
of its objects. -/
theorem AtBlocks.keepsJump
    {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    (transport : BlockLocal held) : KeepsJump (AtBlocks held) :=
  fun relation same extension agrees holds => holds.jump transport relation same extension agrees

/-- `ReleasedObjects` survives a jump: the kinds read the source heap only. -/
theorem ReleasedObjects.keepsJump : KeepsJump ReleasedObjects :=
  fun relation same extension agrees ⟨kinds, held⟩ =>
    ⟨fun address object lookup => kinds address object (same ▸ lookup),
      AtBlocks.keepsJump HeldContainer.blockFact.transport relation same extension agrees held⟩

/-- `ReleasedTie` survives a self tail call: the heap and the blocks of its objects are kept and
the frontier does not shrink. -/
theorem ReleasedTie.keepsJumpUp : KeepsJumpUp ReleasedTie :=
  fun relation same extension frontier agrees ⟨objects, headers, code, held⟩ =>
    ⟨ReleasedObjects.keepsJump relation same extension agrees objects,
      PayloadHeaders.keepsJump relation same extension agrees headers,
      code, EmbeddedClosureHeapRelation.keepsJumpUp code relation same extension frontier agrees
        held⟩

/-- **Every local is ready for its drop under `ReleasedTie`.** Under a tie `good` that survives a
decrement that is not final (`decrement`) and the release of an object (`release`) and gives
`ReleasedTie` (`released`) and the headers of the big numbers (`bigHeaders`),
every local is `CountedDropFrees` from every invariant to every one that the decrements lead to
(`decKeeps`, the same one by default), with closures, big numbers, strings, scalar arrays, files and
locks in the release, and arrays, thunks and references with their blocks: the release of an object
frees only objects of the kinds of the C loop (`ReleasedObjects.kinds`), whether its final count is
the one of one thread or the one of a shared object. There is no premise on what the local holds. -/
theorem CountedDropFrees.of_released {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (decrement : KeepsDecrement good) (release : KeepsRelease good)
    (released : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, good allocation state memory → ReleasedTie allocation state memory)
    (bigHeaders : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, good allocation state memory → MpzHeaders allocation state memory)
    {invariant after : Option (CertiLean.Runtime.State → Prop)}
    (decKeeps : ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
      {check : Bool}, InvariantHolds invariant source →
        CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
          InvariantHolds after later) (objectId : Lean.FVarId) :
    CountedDropFrees projectionIds good invariant objectId true after (closures := true)
      (scalars := true) (containers := true) := by
  refine ⟨decrement, release, ?_, fun holds _ step => decKeeps holds step,
    fun _ => fun holds => (released holds).2.2⟩
  intro _ _ _ _ held _ _ _ _ _
  exact .inr (.inl ⟨(released held).1.kinds _, fun _ => bigHeaders held⟩)

/-! ## The release of an object -/

section ReleasesObjects

variable {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}

/-- The world-indexed relation holds at every set of reserved blocks that the world avoids. -/
theorem AllocationStateRelation.withReserved
    (relation : AllocationStateRelation ids reserved allocation state memory)
    {other : Block → Prop} (avoids : allocation.embedding.Avoids other) :
    AllocationStateRelation ids other allocation state memory :=
  { relation with avoidsReserved := avoids }

/-- **Every object can be released at a tie that says of which kinds the objects are.** The tie
survives a decrement and a release, and gives `ReleasedTie` and the headers of the big numbers. -/
theorem ReleasesObjects.of_released {headroom : Nat} (decrement : KeepsDecrement good)
    (release : KeepsRelease good)
    (released : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, good allocation state memory → ReleasedTie allocation state memory)
    (bigHeaders : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, good allocation state memory → MpzHeaders allocation state memory) :
    ReleasesObjects (WithCounts headroom good) := by
  intro ids reserved allocation state later memory address relation held step
  obtain ⟨objects, scalars, closures⟩ := released held.2
  have generated : GeneratedFunctionStateRelation ids (fun _ => none) HeapImage.noLocals allocation
      state memory :=
    ⟨relation.withReserved fun _ _ ⟨_, _, isLocal⟩ => by simp [HeapImage.noLocals] at isLocal,
      by constructor <;> intros <;> simp_all [HeapImage.noLocals]⟩
  obtain ⟨laterMemory, run, laterRelation, laterCounts, keeps, _, frame⟩ :=
    GeneratedFunctionStateRelation.exists_heapRelease generated held.1
      (objects.kinds [.heap address]).kinds.1 step (fun _ => closures) (fun _ => bigHeaders held.2)
      (fun _ => scalars) (objects.kinds [.heap address]).kinds.2
  exact ⟨laterMemory, run, BlockAllocation.Extends.refl allocation,
    frame reserved (relation.avoidsLive relation.avoidsReserved),
    laterRelation.runtime.withReserved relation.avoidsReserved, laterCounts,
    keeps good decrement release held.2⟩

end ReleasesObjects

end CertiLean.CompCert.V318.Concrete.Runtime
