/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.Release
public import CertiLean.Simulation.Concrete.Heap.Tracked
public import CertiLean.Simulation.Contract.Call
public import CertiLean.Simulation.Contract.Extent

/-!
# The memory-reading invariant across the count steps

The contract route (`ContractLine.check`, Simulation/Contract/Route.lean) runs its bodies under the
tie `MpzTied ghost entry` of a ghost with the frame law (`MpzGhost.Framed`). The counted steps
of a body change the memory only at the `int32` count at offset 0 of one block (the stores of
`lean_inc_ref_n` and of a non-final `lean_dec_ref`) or keep every existing block, and their source
steps change the count of one heap object, not its payload. This module proves, for every framed
ghost, every block and every count (all programs, not one example):

* `MpzGhost.Framed.storeCount`, `MpzGhost.Framed.incrementMemory`: the ghost reads every block
  after a store of a count word at offset 0 (`Framed.count` at that block, `Framed.agrees` at the
  others), and after the count write of an increment, as before;
* `MpzTied.of_readings`: the tie holds at a later source state each of whose heap objects has
  the payload of the object at its address before, at a later memory at which the ghost reads
  the block of each of them as before; `CertiLean.Runtime.State.payloads_replaceObject` gives the second premise
  for the replacement of an object by itself with another count;
* `CertiLean.Runtime.SynchronousRelease.payloads`,
  `CertiLean.Runtime.ReferenceDecrement.payloads`: a source release, and a source decrement of
  no known layout (`lean_dec` and `lean_dec_ref`), keep the payload of every heap object they
  leave;
* `CertiLean.Runtime.Increment.payloads`: a source increment keeps the payload of every heap
  object;
* `CertiLean.Runtime.MpzKept`, `CertiLean.Runtime.MpzKept.replaceObject`,
  `CertiLean.Runtime.ScalarSet.mpzKept`, `CertiLean.Runtime.USizeSet.mpzKept`: a source step
  keeps the big numbers when every object it leaves was there before and a big number there stays
  the same big number; the replacement of an object by one that keeps its big number, and so a
  scalar field write (`sset`) and a machine-word field write (`uset`), which replace a constructor
  object, keep them;
* `CertiLean.Runtime.MpzKept.of_payloads`, `CertiLean.Runtime.MpzKept.bigAt`: a step that keeps
  every payload (a release or a decrement above) keeps the big numbers, and a step that keeps the
  big numbers keeps an address at which every object is a big number;
* `CertiLean.Runtime.MpzKept.refl`, `CertiLean.Runtime.MpzKept.trans`: no step and two steps
  one after the other keep the big numbers;
* `CertiLean.Runtime.State.write_mpzKept`, `CertiLean.Runtime.State.allocate_lookup_of_below`:
  a local write keeps the big numbers, and an allocation keeps every object below `state.next`;
* `MpzGhost.Framed.keepsIncrementZero`, `MpzGhost.Framed.keepsDecrement`,
  `MpzGhost.Framed.keepsPreserveTarget`, `MpzGhost.Framed.keepsRelease`,
  `MpzGhost.Framed.keepsReplaceStore`: the tie is an entry premise kept by the pair of a source
  increment and its count write (`KeepsIncrementZero`), by the pair of a non-final source
  decrement of a heap object and its count write (`KeepsDecrement`), by target-only activity
  that keeps every existing block (`KeepsPreserveTarget`), by the erasure of a heap object with
  the free of a range of its block (`KeepsRelease`) and by the replacement of a heap object by a
  constructor object with a store into its block (`KeepsReplaceStore`): the laws that the counted steps
  (`countedIncRecursiveWith_zero` and the steps of the counted simulation that carry a further
  entry premise) ask of that premise.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- The replacement of the heap object at `address` by itself with another count keeps the
payload of every heap object: each object of the later heap has the payload of the object at its
address in the earlier heap. -/
theorem State.payloads_replaceObject {state : State} {address : Address} {object : HeapObject}
    (lookup : state.heap address = some object) (references : RefCount) :
    ∀ ⦃candidate : Address⦄ ⦃found : HeapObject⦄,
      (state.replaceObject address (object.withReferences references)).heap candidate =
          some found →
        ∃ before, state.heap candidate = some before ∧ before.payload = found.payload := by
  intro candidate found later
  by_cases same : candidate = address
  · subst same
    simp only [State.replaceObject, Heap.insert, ↓reduceIte, Option.some.injEq] at later
    exact ⟨object, lookup, by rw [← later]; rfl⟩
  · refine ⟨found, ?_, rfl⟩
    simpa only [State.replaceObject, Heap.insert, same, ↓reduceIte] using later

/-- A synchronous release keeps the payload of every heap object it leaves: each object of the
later heap has the payload of the object at its address in the earlier heap, since a release step
replaces the count of an object or erases it. -/
theorem SynchronousRelease.payloads {worklist laterWorklist : List Value} {state later : State}
    (release : SynchronousRelease worklist state laterWorklist later) :
    ∀ ⦃candidate : Address⦄ ⦃found : HeapObject⦄, later.heap candidate = some found →
      ∃ before, state.heap candidate = some before ∧ before.payload = found.payload := by
  induction release with
  | refl => exact fun _ found lookup => ⟨found, lookup, rfl⟩
  | tail step _ ih =>
      intro candidate found lookup
      obtain ⟨middle, middleLookup, middlePayload⟩ := ih lookup
      cases step with
      | tagged | uncounted => exact ⟨middle, middleLookup, middlePayload⟩
      | nonfinal hlookup _ =>
          obtain ⟨before, beforeLookup, beforePayload⟩ :=
            State.payloads_replaceObject hlookup _ middleLookup
          exact ⟨before, beforeLookup, beforePayload.trans middlePayload⟩
      | @final _ _ address =>
          by_cases same : candidate = address
          · subst same
            simp [State.eraseObject] at middleLookup
          · refine ⟨middle, ?_, middlePayload⟩
            simpa only [State.eraseObject, Heap.erase_other _ _ _ same] using middleLookup

/-- A nonpersistent decrement of no known layout (`lean_dec`, `lean_dec_ref`) keeps the payload
of every heap object it leaves: on a tagged value it changes nothing, on a heap value it is a
synchronous release (`SynchronousRelease.payloads`). -/
theorem ReferenceDecrement.payloads {value : Value} {count : Nat} {check : Bool}
    {state later : State}
    (decrement : ReferenceDecrement value count check false none state later) :
    ∀ ⦃candidate : Address⦄ ⦃found : HeapObject⦄, later.heap candidate = some found →
      ∃ before, state.heap candidate = some before ∧ before.payload = found.payload := by
  cases decrement with
  | taggedChecked => exact fun _ found lookup => ⟨found, lookup, rfl⟩
  | genericHeap _ release => exact release.payloads

/-- A source increment (`lean_inc`, `lean_inc_ref`, `lean_inc_n`, and their persistent forms)
keeps the payload of every heap object: on a persistent or tagged value it changes nothing, on a
heap value it replaces the count of one object (`State.payloads_replaceObject`). -/
theorem Increment.payloads {value : Value} {count : Nat} {check persistent : Bool}
    {state later : State} (increment : Increment value count check persistent state later) :
    ∀ ⦃candidate : Address⦄ ⦃found : HeapObject⦄, later.heap candidate = some found →
      ∃ before, state.heap candidate = some before ∧ before.payload = found.payload := by
  cases increment with
  | persistent | taggedChecked => exact fun _ found lookup => ⟨found, lookup, rfl⟩
  | heap lookup => exact State.payloads_replaceObject lookup _

/-- The source step from `state` to `later` keeps the big numbers: every heap object of `later`
is at an address whose object in `state` exists, and when that object is the big number
`.mpz number`, so is the object of `later`. -/
def MpzKept (state later : State) : Prop :=
  ∀ ⦃candidate : Address⦄ ⦃found : HeapObject⦄, later.heap candidate = some found →
    ∃ before, state.heap candidate = some before ∧
      ∀ ⦃number : Int⦄, before.payload = .mpz number → found.payload = .mpz number

/-- Every state keeps its own big numbers. -/
theorem MpzKept.refl (state : State) : MpzKept state state := fun _ found lookup =>
  ⟨found, lookup, fun _ mpz => mpz⟩

/-- Two source steps that keep the big numbers, one after the other, keep them. -/
theorem MpzKept.trans {state middle later : State} (first : MpzKept state middle)
    (second : MpzKept middle later) : MpzKept state later := fun _ _ lookup =>
  let ⟨_, middleLookup, secondKeeps⟩ := second lookup
  let ⟨before, beforeLookup, firstKeeps⟩ := first middleLookup
  ⟨before, beforeLookup, fun _ mpz => secondKeeps (firstKeeps mpz)⟩

/-- A source step that keeps the payload of every heap object it leaves (each object of `later`
has the payload of the object at its address in `state`) keeps the big numbers. -/
theorem MpzKept.of_payloads {state later : State}
    (payloads :
      ∀ ⦃candidate : Address⦄ ⦃found : HeapObject⦄, later.heap candidate = some found →
        ∃ before, state.heap candidate = some before ∧ before.payload = found.payload) :
    MpzKept state later := fun _ _ lookup =>
  let ⟨before, beforeLookup, samePayload⟩ := payloads lookup
  ⟨before, beforeLookup, fun _ mpz => samePayload ▸ mpz⟩

/-- A source step that keeps the big numbers keeps an address at which every heap object is a
big number: every object of `later` at `address` is a big number when every object of `state`
at `address` is. -/
theorem MpzKept.bigAt {state later : State} (kept : MpzKept state later) {address : Address}
    (big :
      ∀ ⦃object : HeapObject⦄, state.heap address = some object →
        ∃ number, object.payload = .mpz number) :
    ∀ ⦃object : HeapObject⦄, later.heap address = some object →
      ∃ number, object.payload = .mpz number := fun _ lookup =>
  let ⟨_, beforeLookup, keeps⟩ := kept lookup
  let ⟨number, payload⟩ := big beforeLookup
  ⟨number, keeps payload⟩

/-- The replacement of the heap object at `address` by an object that is the big number
`.mpz number` whenever the replaced object is keeps the big numbers. -/
theorem MpzKept.replaceObject {state : State} {address : Address}
    {object replacement : HeapObject} (lookup : state.heap address = some object)
    (keeps :
      ∀ ⦃number : Int⦄, object.payload = .mpz number → replacement.payload = .mpz number) :
    MpzKept state (state.replaceObject address replacement) := by
  intro candidate found later
  by_cases same : candidate = address
  · subst same
    simp only [State.replaceObject, Heap.insert, ↓reduceIte, Option.some.injEq] at later
    exact ⟨object, lookup, fun _ mpz => later ▸ keeps mpz⟩
  · refine ⟨found, ?_, fun _ mpz => mpz⟩
    simpa only [State.replaceObject, Heap.insert, same, ↓reduceIte] using later

/-- A scalar field write (`sset`) keeps the big numbers: it replaces a constructor object
(`MpzKept.replaceObject`). -/
theorem ScalarSet.mpzKept {byteOrder : ByteOrder} {target value : Value} {wordIndex offset : Nat}
    {type : Lean.Expr} {state later : State}
    (set : ScalarSet byteOrder target wordIndex offset value type state later) :
    MpzKept state later := by
  cases set with
  | constructor lookup payload =>
      exact MpzKept.replaceObject lookup fun _ mpz => by cases payload ▸ mpz

/-- A machine-word field write (`uset`) keeps the big numbers: it replaces a constructor object
(`MpzKept.replaceObject`). -/
theorem USizeSet.mpzKept {target value : Value} {index : Nat} {state later : State}
    (set : USizeSet target index value state later) : MpzKept state later := by
  cases set with
  | constructor lookup payload =>
      exact MpzKept.replaceObject lookup fun _ mpz => by cases payload ▸ mpz

/-- A local write (`let` of a value already in hand) keeps the big numbers: it leaves the heap as
it is (`State.write_heap`). -/
theorem State.write_mpzKept (state : State) (fvarId : Lean.FVarId) (value : Value) :
    MpzKept state (state.write fvarId value) :=
  MpzKept.of_payloads fun _ found lookup =>
    ⟨found, State.write_heap state fvarId value ▸ lookup, rfl⟩

/-- An allocation keeps every heap object of a state whose objects all lie below `state.next`
(`State.HeapBelowNext`): the fresh object goes to `state.next`. -/
theorem State.allocate_lookup_of_below {state : State} (below : state.HeapBelowNext)
    (object : HeapObject) {address : Address} {found : HeapObject}
    (lookup : state.heap address = some found) :
    (state.allocate object).1.heap address = some found :=
  (state.allocate_preserves_lookup object address
    (Nat.ne_of_lt (below address found lookup))).trans lookup

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- At a framed ghost, a store of a count word at offset 0 of `block` keeps the reading of every
block. -/
theorem MpzGhost.Framed.storeCount {ghost : MpzGhost} (framed : ghost.Framed)
    {memory finalMemory : Memory.State} {block : Block} {word : Value}
    (stored : memory.store .int32 block 0 word = some finalMemory) (other : Block) :
    ghost.mpzOf finalMemory other = ghost.mpzOf memory other := by
  by_cases same : other = block
  · subst same
    exact framed.count stored
  · exact framed.agrees (Memory.State.store_agreesAt_of_ne same stored)

/-- At a framed ghost, the increment of the count of `block` (`lean_inc_ref_n`) keeps the reading
of every block. -/
theorem MpzGhost.Framed.incrementMemory {ghost : MpzGhost} (framed : ghost.Framed)
    {memory finalMemory : Memory.State} {block : Block} {n : USize}
    (increment : RefCountRuntimeLayer.IncrementMemory memory block n finalMemory)
    (other : Block) : ghost.mpzOf finalMemory other = ghost.mpzOf memory other := by
  obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := increment
  · exact framed.storeCount stored other
  · rfl

/-- The tie holds at a later source state each of whose heap objects has the payload of the object
at its address in the earlier heap, at a later memory at which the ghost reads the block of each
of those objects as before. -/
theorem MpzTied.of_readings {ghost : MpzGhost} {entry allocation : BlockAllocation}
    {state later : CertiLean.Runtime.State} {memory finalMemory : Memory.State}
    (tied : MpzTied ghost entry allocation state memory)
    (readings :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        later.heap address = some object →
          ghost.mpzOf finalMemory (allocation.embedding address) =
            ghost.mpzOf memory (allocation.embedding address))
    (payloads :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        later.heap address = some object →
          ∃ before, state.heap address = some before ∧ before.payload = object.payload) :
    MpzTied ghost entry allocation later finalMemory := by
  refine ⟨tied.1, fun address object value bound lookup payload => ?_⟩
  obtain ⟨before, beforeLookup, samePayload⟩ := payloads lookup
  rw [readings lookup]
  exact tied.2 bound beforeLookup (samePayload.trans payload)

/-- The tie of a framed ghost is an entry premise kept by the pair of a source increment by
`n ≤ LEAN_RC_INC_MAX` and its target count write (`KeepsIncrementZero`): a checked increment of a
tagged value changes nothing, and the increment of a heap object changes its count only, in the
source heap and at offset 0 of its block. -/
theorem MpzGhost.Framed.keepsIncrementZero {ghost : MpzGhost} (framed : ghost.Framed)
    (entry : BlockAllocation) : KeepsIncrementZero (MpzTied ghost entry) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ step effect tied
  cases step with
  | taggedChecked payload =>
      have memory_eq : _ = _ := effect
      subst memory_eq
      exact tied
  | heap lookup =>
      exact tied.of_readings (fun _ _ _ => framed.incrementMemory effect _)
        (CertiLean.Runtime.State.payloads_replaceObject lookup _)

/-- The tie of a framed ghost is an entry premise kept by the pair of a non-final source
decrement of a heap object and its target count write `DecrementMemory` (`KeepsDecrement`). -/
theorem MpzGhost.Framed.keepsDecrement {ghost : MpzGhost} (framed : ghost.Framed)
    (entry : BlockAllocation) : KeepsDecrement (MpzTied ghost entry) := by
  intro _ _ _ _ _ _ _ _ _ _ _ step effect tied
  cases step with
  | heap lookup _ =>
      obtain ⟨_, _, _, _, stored⟩ := effect
      exact tied.of_readings (fun _ _ _ => framed.storeCount stored _)
        (CertiLean.Runtime.State.payloads_replaceObject lookup _)

/-- The tie of a framed ghost is an entry premise kept by target-only activity that keeps every
existing block, for a world that extends the earlier one (`KeepsPreserveTarget`,
`MpzTied.of_preservesExistingBlocks`). -/
theorem MpzGhost.Framed.keepsPreserveTarget {ghost : MpzGhost} (framed : ghost.Framed)
    (entry : BlockAllocation) : KeepsPreserveTarget (MpzTied ghost entry) :=
  fun relation extension preserved tied =>
    MpzTied.of_preservesExistingBlocks framed relation tied extension preserved

/-- The tie of a framed ghost is an entry premise kept by the pair of the source erasure of a heap
object and a free of a range of its block (`KeepsRelease`): every object of the later heap is an
object of the earlier one at another address, whose block differs from the freed one. -/
theorem MpzGhost.Framed.keepsRelease {ghost : MpzGhost} (framed : ghost.Framed)
    (entry : BlockAllocation) : KeepsRelease (MpzTied ghost entry) := by
  intro _ _ allocation source _ _ address _ _ _ relation lookup freedEquation tied
  have earlier : ∀ ⦃candidate : SourceAddress⦄ ⦃found : CertiLean.Runtime.HeapObject⦄,
      (source.eraseObject address).heap candidate = some found →
        candidate ≠ address ∧ source.heap candidate = some found := by
    intro candidate found later
    by_cases same : candidate = address
    · subst same
      simp [CertiLean.Runtime.State.eraseObject] at later
    · exact ⟨same, by
        simpa [CertiLean.Runtime.State.eraseObject,
          CertiLean.Runtime.Heap.erase_other _ _ _ same] using later⟩
  refine tied.of_readings (fun candidate found later => ?_)
    (fun candidate found later => ⟨found, (earlier later).2, rfl⟩)
  obtain ⟨other, beforeLookup⟩ := earlier later
  exact framed.agrees (Memory.State.free_agreesAt_of_ne
    (fun equal => other (allocation.embedding.injective_below
      (relation.heapAddressBelow beforeLookup) (relation.heapAddressBelow lookup) equal))
    freedEquation)

/-- The tie of a framed ghost is an entry premise kept by the replacement of a heap object by a
constructor object paired with a store into that object's block (`KeepsReplaceStore`): the
replacement holds no MPZ value, and the block of every other object differs from the stored
one. -/
theorem MpzGhost.Framed.keepsReplaceStore {ghost : MpzGhost} (framed : ghost.Framed)
    (entry : BlockAllocation) : KeepsReplaceStore (MpzTied ghost entry) := by
  intro _ _ allocation source _ _ address _ _ _ _ _ relation lookup _ constructor _ storedEquation
    tied
  obtain ⟨_, _, _, replacementPayload⟩ := constructor
  refine ⟨tied.1, fun candidate found _ bound later payload => ?_⟩
  by_cases same : candidate = address
  · subst same
    simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
      ↓reduceIte, Option.some.injEq] at later
    subst later
    rw [replacementPayload] at payload
    cases payload
  · have beforeLookup : source.heap candidate = some found := by
      simpa only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same,
        ↓reduceIte] using later
    rw [framed.agrees (Memory.State.store_agreesAt_of_ne
      (fun equal => same (allocation.embedding.injective_below
        (relation.heapAddressBelow beforeLookup) (relation.heapAddressBelow lookup) equal))
      storedEquation)]
    exact tied.2 bound beforeLookup payload

end CertiLean.CompCert.V318.Concrete.Runtime
