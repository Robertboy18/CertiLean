/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.PayloadHeaderDrops
import CertiLean.Simulation.Concrete.Closure.Counts
import CertiLean.Simulation.Concrete.Closure.Return
import CertiLean.Simulation.Concrete.Jump.Frontier

/-!
# The tie of the release of an owned object of any kind

The last reference of a non-persistent `dec x` frees the object of `x` with every object of its
release whose count reaches zero. The C loop of `lean_dec_ref_cold` does so when every object that
the release reaches is of a kind that it frees (`ReleaseKinds`), and it reads the header of each
freed object and the fixed arguments of each freed closure. This file gives a tie of the world, the
source state and the memory that says so for the whole heap:

* `ReleasedTie`: every allocated object is one that a release never frees, or a single-threaded
  constructor, closure, big number, string or scalar array (`State.ReleasedHeap`); the strings and
  scalar arrays have their headers (`PayloadHeaders`), and the closures their blocks at some code
  map (`EmbeddedClosureHeapRelation`). The headers of the big numbers are left to the tie of a
  headed ghost (`MpzGhost.Ties.mpzHeaders`).
* `State.ReleasedHeap.insert`, `State.ReleasedHeap.eraseObject`: the heap part under the steps of a
  body.
* `ReleasedTie.dropsKeeps`: the tie has the laws of the drops (`DropsKeeps`), so it joins every tie
  of the counted route with checked drops (`DropsKeeps.and`), and `ReleasedTie.keepsJumpUp` the law
  of a self tail call.
* `CountedDropFrees.of_released`: under a tie that gives `ReleasedTie` and the headers of the big
  numbers every local is ready for its drop, at every invariant that the decrements keep: there is
  no premise on what the local holds.

A thread-shared object, a task, a promise, a thunk, a reference, an array that is counted, and an
external object are outside `ReleasedTie`: a heap that holds one is not covered. All results hold
for every program, world, state and memory.
-/

namespace CertiLean.Runtime

variable {closures bigs scalars arrays : Bool} {state : State}

/-- A heap of released kinds stays one when a released object is put at an address. -/
theorem State.ReleasedHeap.insert (heap : state.ReleasedHeap closures bigs scalars arrays)
    {later : State} {address : Address} {object : HeapObject}
    (same : later.heap = state.heap.insert address object)
    (released : object.Released closures bigs scalars arrays) :
    later.ReleasedHeap closures bigs scalars arrays := by
  intro other candidate lookup
  rw [same] at lookup
  by_cases here : other = address
  · subst here
    rw [Heap.insert_self] at lookup
    exact Option.some.inj lookup ▸ released
  · rw [Heap.insert_other _ _ _ _ here] at lookup
    exact heap other candidate lookup

/-- A heap of released kinds stays one when an object is erased. -/
theorem State.ReleasedHeap.eraseObject (heap : state.ReleasedHeap closures bigs scalars arrays)
    (address : Address) : (state.eraseObject address).ReleasedHeap closures bigs scalars arrays := by
  intro other candidate lookup
  by_cases here : other = address
  · subst here
    simp [State.eraseObject, Heap.erase] at lookup
  · exact heap other candidate (by simpa [State.eraseObject, Heap.erase, here] using lookup)

/-- An object that is released stays so at an increment of its count. -/
theorem HeapObject.Released.increment {object : HeapObject}
    (released : object.Released closures bigs scalars arrays) (count : Nat) :
    (object.withReferences (object.header.references.increment count)).Released closures bigs
      scalars arrays := by
  rcases released with uncounted | stuck | ⟨references, single, cascades⟩
  · exact .inl (by simp [HeapObject.withReferences, uncounted, RefCount.increment])
  · exact .inr (.inl (by simp [HeapObject.withReferences, stuck, RefCount.increment]))
  · by_cases small : references + count < 2147483648
    · exact .inr (.inr ⟨references + count,
        by simp [HeapObject.withReferences, single, RefCount.increment, small], cascades⟩)
    · exact .inr (.inl (by simp [HeapObject.withReferences, single, RefCount.increment, small]))

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- Every allocated object is of a kind that a release never frees or that the C cascade frees:
the first part of `ReleasedTie`, which reads only the source heap. -/
abbrev ReleasedObjects (_ : BlockAllocation) (state : CertiLean.Runtime.State)
    (_ : Memory.State) : Prop :=
  state.ReleasedHeap true true true

/-- The closures of the source heap are related to their blocks at some code map. -/
abbrev ClosuresHeld (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ∃ code, EmbeddedClosureHeapRelation allocation.embedding code state.heap memory

/-- **The tie of the release of an owned object of any kind.** Every allocated object of the source
heap is uncounted, stuck, or a single-threaded constructor, closure, big number, string or scalar
array (`ReleasedObjects`); every counted string and scalar array has the header of its kind at its
block (`PayloadHeaders`); and the closures are related to their blocks (`ClosuresHeld`). -/
def ReleasedTie (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ReleasedObjects allocation state memory ∧
    PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation state memory ∧
      ClosuresHeld allocation state memory

/-- The kinds of the heap have the laws of the drops: no step of a body creates an object of
another kind, and the steps that keep the source heap keep them. -/
theorem ReleasedObjects.dropsKeeps (projectionIds : ProjectionHeaderClight.Identifiers) :
    DropsKeeps projectionIds ReleasedObjects where
  keeps :=
    { preserve := fun _ _ _ _ _ _ held _ _ _ => held
      write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held _ _ _ => held
      freeList := fun _ _ _ _ _ _ held _ _ _ => held
      heap := fun _ _ _ _ held same => by
        intro address object lookup
        exact held address object (same ▸ lookup)
      allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ held _ _ _ =>
        held.insert rfl (.inr (.inr ⟨1, rfl, .inl ⟨_, _, _, rfl⟩⟩)) }
  increment := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ step _ held
    cases step with
    | taggedChecked => exact held
    | heap lookup => exact held.insert rfl ((held _ _ lookup).increment _)
  replaceStore := by
    intro _ _ _ _ _ _ _ object replacement _ _ _ _ lookup references constructor _ _ held
    obtain ⟨_, _, _, payload⟩ := constructor
    refine held.insert rfl ?_
    rcases held _ _ lookup with uncounted | stuck | ⟨count, single, _⟩
    · exact .inl (references.trans uncounted)
    · exact .inr (.inl (references.trans stuck))
    · exact .inr (.inr ⟨count, references.trans single, .inl ⟨_, _, _, payload⟩⟩)
  decrement := by
    intro _ _ _ _ _ _ _ _ _ _ _ step _ held
    cases step with
    | heap lookup decremented =>
        refine held.insert rfl ?_
        rcases (held _ _ lookup).decrementNonfinal decremented with ⟨released, _⟩ | ⟨_, rfl⟩
        · exact released
        · exact .inl rfl
  release := fun _ _ _ held => held.eraseObject _
  preserveTarget := fun _ _ _ held => held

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
`PayloadHeaders.dropsKeeps` at the strings and scalar arrays, and `ClosuresHeld.dropsKeeps`. -/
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

/-- `ReleasedTie` survives a self tail call: the heap and the blocks of its objects are kept and
the frontier does not shrink. -/
theorem ReleasedTie.keepsJumpUp : KeepsJumpUp ReleasedTie :=
  fun relation same extension frontier agrees ⟨objects, headers, code, held⟩ =>
    ⟨fun address object lookup => objects address object (same ▸ lookup),
      PayloadHeaders.keepsJump relation same extension agrees headers,
      code, EmbeddedClosureHeapRelation.keepsJumpUp code relation same extension frontier agrees
        held⟩

/-- **Every local is ready for its drop under `ReleasedTie`.** Under a tie `good` with the laws of
the drops that gives `ReleasedTie` (`released`) and the headers of the big numbers (`bigHeaders`),
every local is `CountedDropFrees` from every invariant to every one that the decrements lead to
(`decKeeps`, the same one by default), with closures, big numbers, strings and scalar arrays in the
release: an object of a final count is uncounted or has
count 1, and its release reaches only objects of kinds that the C loop frees
(`State.ReleasedHeap.kinds`). There is no premise on what the local holds. -/
theorem CountedDropFrees.of_released {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good)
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
      (scalars := true) := by
  refine ⟨keeps.decrement, keeps.release, ?_, fun holds _ decrement => decKeeps holds decrement,
    fun _ => fun holds => (released holds).2.2⟩
  intro allocation source memory _ held address object _ lookup final
  have heap := (released held).1
  refine .inr (.inl ⟨?_, heap.kinds _, fun _ => bigHeaders held⟩)
  rcases heap _ _ lookup with uncounted | stuck | ⟨count, single, _⟩
  · rw [uncounted] at final
    exact nomatch final
  · rw [stuck] at final
    exact nomatch final
  · rw [single] at final ⊢
    cases final
    rfl

end CertiLean.CompCert.V318.Concrete.Runtime
