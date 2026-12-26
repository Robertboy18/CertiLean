/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Covered.Run
import CertiLean.Simulation.Concrete.Heap.Decrement.Kind
import CertiLean.Simulation.Concrete.Heap.Decrement.Mpz
import CertiLean.Source.Ownership.Final

/-!
# The modeled externs on the covered fact with big-number leaves

A `Nat` or `Int` extern of the source model (`Source.Model.Prim`) can allocate a big number: a
fresh `.mpz` object of single-threaded count one (`HeapObject.initialMPZ`, `intObject`). Such an
object is neither uncounted nor a constructor, so the heap after the step is not
`State.CascadeHeap`, the heap condition of the covered fact `CoveredFact`. This module states the
covered fact with big numbers as leaves and proves that every step of `Prim` keeps it, for every
program and every state:

* `HeapObject.LeafKind`: an object is uncounted, or single-threaded with a constructor or a big
  number payload; `State.LeafCascade`: every object of the heap is `LeafKind`. It follows from
  `State.CascadeHeap` (`State.CascadeHeap.leafCascade`), and it is kept by a replacement and an
  allocation of a `LeafKind` object, by an `inc` by one below the saturation bound
  (`State.LeafCascade.increment`), by a freed object (`State.LeafCascade.eraseObject`) and by
  every synchronous release (`State.LeafCascade.release`), so by a non-final `dec`
  (`State.LeafCascade.decrementNonfinal`).
* `Source.Ownership.Invariant.Entry.allocateLeaf`: allocating an object of count one with no
  synchronous children puts its address in front of the tokens of an `Entry`;
  `Source.Ownership.Invariant.Entry.decrementNonfinal`: a non-final `dec` of the first token
  keeps `Entry` for the others.
* `LeafCovered tokens state`: `Entry` at the state itself for `tokens`, `ChildrenPresent` and
  `State.LeafCascade`. `CoveredFact frame owned state` gives it for the values of the owned locals
  and the frame (`CoveredFact.leafCovered`).
* `Source.Model.Prim.leafCovered`: every step of `Prim` from a `LeafCovered` state, in which every
  single-threaded count of a heap argument has room for one more reference, gives a `LeafCovered`
  state with the result in front of the tokens, or it is `Int.ofNat` returning its one argument
  itself with the state kept (the extern consumes its argument, so the token of the argument is
  the token of the result). A literal result is a tagged value or a fresh big number, a retained
  remainder argument is an `inc` of it, `Int.natAbs` of a heap argument is an `inc` and a
  non-final `dec` of it before its literal result, and the other steps keep the state and return
  an unboxed value.
* `Source.Model.Prim.leafCovered_write`: the same on the owned locals: binding the result to a
  local that no owned local names puts that local in front of the owned locals, with the same
  frame (the step keeps every local, `Source.Model.Prim.frame`).
* `Source.Model.NatCallOp.Step.leafCovered_write`: the same for every step of the table of the
  exported `Nat` runtime functions (`lean_nat_gcd`, `lean_nat_pow`, ...): it reads its arguments
  and returns a tagged value or a fresh big number.
* `LeafCovered.move`: the value of the first owned local moves to a new local, the case of
  `Int.ofNat` returning its consumed argument.
* `LeafCovered.decrement`: a `dec` with no known object count of the first owned local keeps
  `LeafCovered` for the others (the covered `dec` step at big-number leaves is in
  `Heap/Covered/Leaf.lean`).
* `ReleaseReady.of_leafCascade` and `DecrementReadyAt.of_leafCascade`: in a heap of
  `State.LeafCascade` with present children, the worklist of an owned local of
  `OwnedLocalsCovered` is `ReleaseReady` with big numbers (`Payload.Leaf.cascades`), and at a
  world and memory that a headed ghost ties to the heap the local is `DecrementReadyAt` with big
  numbers: the instances at `Payload.Leaf` of `DecrementReadyAt.of_kindHeap`, the last reference
  of an owned local in a heap of any payload kind that the cascade frees at the flags `closures`,
  `bigs` and `scalars` (strings, scalar arrays, files and locks at `scalars = true`).

Not proved here: the target side of the steps of `Prim`.
-/

namespace CertiLean.Runtime

open Lean

/-- An object is uncounted, or single-threaded with a constructor or a big-number payload. -/
def HeapObject.LeafKind (object : HeapObject) : Prop :=
  object.header.references = .uncounted ∨
    ∃ references, object.header.references = .singleThreaded references ∧
      ((∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes) ∨
        ∃ value, object.payload = .mpz value)

/-- A constructor or big-number payload: the payloads of a single-threaded `HeapObject.LeafKind`
object. -/
def Payload.Leaf (payload : Payload) : Prop :=
  payload.Constructor ∨ ∃ value, payload = .mpz value

/-- The release cascade frees a constructor or big-number payload when it frees big numbers
(`bigs = true`), at every value of the other flags. -/
theorem Payload.Leaf.cascades {payload : Payload} {closures scalars arrays : Bool}
    (leaf : payload.Leaf) : payload.Cascades closures true scalars arrays :=
  leaf.elim .inl fun big => .inr (.inr (.inl ⟨rfl, big⟩))

/-- Every object of the heap is `HeapObject.LeafKind`: `State.KindHeap` at `Payload.Leaf`, by
definition. -/
def State.LeafCascade (state : State) : Prop :=
  ∀ address object, state.heap address = some object → object.LeafKind

/-- A heap of uncounted objects and single-threaded constructors is a `State.LeafCascade`. -/
theorem State.CascadeHeap.leafCascade {state : State} (cascade : state.CascadeHeap) :
    state.LeafCascade :=
  cascade.kindHeap.mono (kind' := Payload.Leaf) fun _ constructor => .inl constructor

/-- Replacing an object by a `HeapObject.LeafKind` object keeps `State.LeafCascade`. -/
theorem State.LeafCascade.replaceObject {state : State} {address : Address}
    {replacement : HeapObject} (cascade : state.LeafCascade) (kind : replacement.LeafKind) :
    (state.replaceObject address replacement).LeafCascade :=
  State.forall_replaceObject cascade kind

/-- Allocating a `HeapObject.LeafKind` object keeps `State.LeafCascade`. -/
theorem State.LeafCascade.allocate {state : State} {object : HeapObject}
    (cascade : state.LeafCascade) (kind : object.LeafKind) : (state.allocate object).1.LeafCascade :=
  State.forall_allocate cascade kind

/-- A fresh big number is `HeapObject.LeafKind`. -/
theorem HeapObject.leafKind_initialMPZ (value : Nat) : (HeapObject.initialMPZ value).LeafKind :=
  .inr ⟨1, rfl, .inr ⟨_, rfl⟩⟩

/-- An `inc` by one keeps `State.LeafCascade` when the single-threaded count of its object has room
for one more reference. -/
theorem State.LeafCascade.increment {value : Value} {state later : State}
    (cascade : state.LeafCascade) (step : Increment value 1 true false state later)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + 1 < 2 ^ 31) :
    later.LeafCascade :=
  State.KindHeap.increment (kind := Payload.Leaf) cascade step room

/-- Freeing an object keeps `State.LeafCascade`. -/
theorem State.LeafCascade.eraseObject {state : State} (cascade : state.LeafCascade)
    (address : Address) : (state.eraseObject address).LeafCascade :=
  State.KindHeap.eraseObject (kind := Payload.Leaf) cascade address

/-- Every synchronous release keeps `State.LeafCascade`: it lowers single-threaded counts above
`1` and frees objects. -/
theorem State.LeafCascade.release {worklist worklist' : List Value} {state state' : State}
    (hrelease : SynchronousRelease worklist state worklist' state')
    (cascade : state.LeafCascade) : state'.LeafCascade :=
  State.KindHeap.release (kind := Payload.Leaf) hrelease cascade

/-- A non-final `dec` keeps `State.LeafCascade`: it is a synchronous release of one step. -/
theorem State.LeafCascade.decrementNonfinal {value : Value} {state later : State}
    (cascade : state.LeafCascade) (step : DecrementNonfinal value true false none state later) :
    later.LeafCascade := by
  cases step with
  | taggedChecked payload =>
      exact cascade.release (.tail (.tagged payload [] state) (.refl [] state))
  | heap hlookup hdecrement =>
      exact cascade.release (.tail (.nonfinal hlookup hdecrement) (.refl [] _))

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

open Lean CertiLean.Runtime

/-- A non-final `dec` keeps `ChildrenPresent`: it changes a count only. -/
theorem ChildrenPresent.decrementNonfinal {state state' : Runtime.State} {value : Runtime.Value}
    (hchildren : ChildrenPresent state)
    (step : DecrementNonfinal value true false none state state') : ChildrenPresent state' := by
  cases step with
  | taggedChecked => exact hchildren
  | heap hlookup _ => exact hchildren.replaceObject hlookup rfl

/-- An `Entry` of a counted state relates that state to itself. -/
theorem Entry.self {tokens : List Runtime.Value} {logical counted : Runtime.State}
    (hentry : Entry tokens logical counted) : Entry tokens counted counted :=
  ⟨Rel.refl counted, hentry.below, hentry.covers, hentry.live⟩

/-- A non-final `dec` of the first token keeps `Entry` for the remaining tokens: it is a
synchronous release of one step. -/
theorem Entry.decrementNonfinal {value : Runtime.Value} {tokens : List Runtime.Value}
    {logical counted counted' : Runtime.State} (hentry : Entry (value :: tokens) logical counted)
    (step : DecrementNonfinal value true false none counted counted') :
    Entry tokens logical counted' := by
  cases step with
  | taggedChecked payload =>
      exact hentry.release (.tail (.tagged payload [] counted) (.refl [] counted))
  | heap hlookup hdecrement =>
      exact hentry.release (.tail (.nonfinal hlookup hdecrement) (.refl _ _))

/-- Allocating an object of count 1 with no synchronous children, from an `Entry` at the state
itself in a heap whose objects have present synchronous children, gives `Entry` with the new
address in front of the tokens: no token and no heap edge names the new address. -/
theorem Entry.allocateLeaf {tokens : List Runtime.Value} {state : Runtime.State}
    (hentry : Entry tokens state state) (hchildren : ChildrenPresent state) {object : HeapObject}
    (leaf : object.payload.synchronousChildren? = some [])
    (one : object.header.references.count? = some 1) :
    Entry (.heap state.next :: tokens) (state.allocate object).1 (state.allocate object).1 := by
  have hnot : ownedAddressCount state.next tokens = 0 := by
    apply ownedAddressCount_eq_zero
    intro hmem
    obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.mp (hentry.live _ hmem)
    exact Nat.lt_irrefl _ (hentry.below _ found hfound)
  have hedges := hchildren.heapOwnedCountExcept_next hentry.below []
  refine ⟨Rel.refl _, state.allocate_heapBelowNext _ hentry.below, ?_, ?_⟩
  · intro address found references hlookup hreferences
    have hcount := state.allocate_heapOwnedCountExcept leaf (cells := []) (by simp) address
    simp only [State.heapOwnedCountExcept, Heap.ownedCountUpToExcept_nil] at hcount hedges
    change ownedAddressCount address (.heap state.next :: tokens) +
      (state.allocate object).1.heapOwnedCount address + ownedAddressCount address [] ≤ references
    simp only [State.heapOwnedCount] at hcount ⊢
    rw [hcount, ownedAddressCount_cons]
    by_cases haddress : address = state.next
    · subst haddress
      rw [State.allocate_lookup] at hlookup
      cases hlookup
      rw [one] at hreferences
      cases hreferences
      rw [Value.ownedAddressCount_heap_self, hnot, hedges]
      simp
    · have hold : state.heap address = some found := by
        simpa [State.allocate, Heap.insert_other _ _ _ _ haddress] using hlookup
      have h := hentry.covers address found references hold hreferences
      simp only [State.heapOwnedCount] at h
      rw [Value.ownedAddressCount_heap_other _ _ (fun h' => haddress h'.symm)]
      simp only [ownedAddressCount_nil] at h ⊢
      omega
  · intro address hmem
    rcases List.mem_cons.mp hmem with hsame | hrest
    · cases hsame
      rw [State.allocate_lookup]
      rfl
    · obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.mp (hentry.live _ hrest)
      have hne : address ≠ state.next := fun h => by
        subst h; exact Nat.lt_irrefl _ (hentry.below _ found hfound)
      simp [State.allocate, Heap.insert_other _ _ _ _ hne, hfound]

end CertiLean.Source.Ownership.Invariant

namespace CertiLean.Runtime

open Lean CertiLean.Source.Ownership.Invariant

/-- `LeafCovered tokens state`: `Entry` at the state itself for `tokens`, every object of the heap
has present synchronous children (`ChildrenPresent`), and the heap is a `State.LeafCascade`. -/
def LeafCovered (tokens : List Value) (state : State) : Prop :=
  Entry tokens state state ∧ ChildrenPresent state ∧ state.LeafCascade

/-- A persistent value (one that names no counted object) can be added to the tokens. -/
theorem LeafCovered.cons_persistent {tokens : List Value} {state : State} {value : Value}
    (holds : LeafCovered tokens state) (persistent : state.Persistent value) :
    LeafCovered (value :: tokens) state :=
  ⟨holds.1.cons_persistent persistent, holds.2.1, holds.2.2⟩

/-- Allocating a `HeapObject.LeafKind` object of count 1 with no synchronous children adds its
address to the tokens. -/
theorem LeafCovered.allocateLeaf {tokens : List Value} {state : State} {object : HeapObject}
    (holds : LeafCovered tokens state) (kind : object.LeafKind)
    (leaf : object.payload.synchronousChildren? = some [])
    (one : object.header.references.count? = some 1) :
    LeafCovered (.heap state.next :: tokens) (state.allocate object).1 :=
  ⟨holds.1.allocateLeaf holds.2.1 leaf one,
    holds.2.1.allocate leaf (fun _ hmem => absurd hmem List.not_mem_nil), holds.2.2.allocate kind⟩

/-- An `inc` by one of a value adds it to the tokens, when the single-threaded count of its object
has room for one more reference. -/
theorem LeafCovered.increment {tokens : List Value} {state later : State} {value : Value}
    (holds : LeafCovered tokens state) (step : Increment value 1 true false state later)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + 1 < 2 ^ 31) :
    LeafCovered (value :: tokens) later :=
  ⟨(holds.1.increment step).self, holds.2.1.increment step, holds.2.2.increment step room⟩

/-- A non-final `dec` of the first token keeps `LeafCovered` for the others. -/
theorem LeafCovered.decrementNonfinal {tokens : List Value} {state later : State} {value : Value}
    (holds : LeafCovered (value :: tokens) state)
    (step : DecrementNonfinal value true false none state later) : LeafCovered tokens later :=
  ⟨(holds.1.decrementNonfinal step).self, holds.2.1.decrementNonfinal step,
    holds.2.2.decrementNonfinal step⟩

/-- A nonpersistent `dec` with no known object count of the value of the first owned local keeps
`LeafCovered` for the other owned locals and the frame, for every count and check: the owned
locals by `OwnedLocalsCovered.decrement`, the children by `Entry.releasable_of_decrement` and the
heap by `State.KindHeap.decrement`. -/
theorem LeafCovered.decrement {frame : List Value} {objectId : FVarId} {kept : List FVarId}
    {state later : State} {value : Value} {count : Nat} {check : Bool}
    (holds : LeafCovered ((objectId :: kept).filterMap state.read ++ frame) state)
    (read : state.read objectId = some value)
    (step : ReferenceDecrement value count check false none state later) :
    LeafCovered (kept.filterMap later.read ++ frame) later := by
  have entry : Entry (value :: (kept.filterMap state.read ++ frame)) state state := by
    have h := holds.1
    rw [List.filterMap_cons_some read, List.cons_append] at h
    exact h
  exact ⟨OwnedLocalsCovered.decrement (frame := frame) holds.1 read step,
    (entry.releasable_of_decrement holds.2.1 step).childrenPresent,
    State.KindHeap.decrement (kind := Payload.Leaf) holds.2.2 step⟩

/-- The value of the first owned local moves to a new local `resultId` that no other owned local
names: `LeafCovered` for the owned locals and the frame holds with `resultId` in place of the
first owned local. This closes the `Int.ofNat` case of `Source.Model.Prim.leafCovered_write`,
whose result is its consumed argument. -/
theorem LeafCovered.move {frame : List Value} {argument resultId : FVarId} {kept : List FVarId}
    {state : State} {value : Value}
    (holds : LeafCovered ((argument :: kept).filterMap state.read ++ frame) state)
    (read : state.read argument = some value)
    (fresh : ∀ other ∈ kept, other.name ≠ resultId.name) :
    LeafCovered ((resultId :: kept).filterMap (state.write resultId value).read ++ frame)
      (state.write resultId value) := by
  rw [List.filterMap_cons, read] at holds
  rw [List.filterMap_cons, State.read_write, ite_eq_left rfl,
    Source.Ownership.Invariant.filterMap_read_write fresh]
  exact ⟨holds.1.write resultId value, holds.2.1.write _ _, holds.2.2⟩

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean

/-- The covered fact gives `LeafCovered` for the values of the owned locals and the frame. -/
theorem CoveredFact.leafCovered {frame : List CertiLean.Runtime.Value}
    {owned : List Lean.FVarId} {state : CertiLean.Runtime.State}
    (holds : CoveredFact frame owned state) :
    CertiLean.Runtime.LeafCovered (owned.filterMap state.read ++ frame) state :=
  ⟨holds.1, holds.2.1, holds.2.2.leafCascade⟩

/-- The worklist of the object of an owned local of `OwnedLocalsCovered` is `ReleaseReady` with big
numbers (`bigs = true`) in a heap whose objects have present synchronous children
(`Source.Ownership.Invariant.ChildrenPresent`) and are `HeapObject.LeafKind`
(`State.LeafCascade`): `ReleaseReady.of_kindHeap` at `Payload.Leaf`, since a single-threaded
constructor or big number is a payload of `Payload.Cascades false true`. -/
theorem _root_.CertiLean.Runtime.ReleaseReady.of_leafCascade
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {objectId : FVarId}
    {source : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame owned source)
    (member : objectId ∈ owned) (read : source.read objectId = some (.heap address))
    (children : CertiLean.Source.Ownership.Invariant.ChildrenPresent source)
    (cascade : source.LeafCascade) :
    CertiLean.Runtime.ReleaseReady source [.heap address] false true :=
  CertiLean.Runtime.ReleaseReady.of_kindHeap (kind := CertiLean.Runtime.Payload.Leaf) ready
    member read children cascade fun _ => CertiLean.Runtime.Payload.Leaf.cascades

/-- **The last reference at a kind heap.** An owned local of `OwnedLocalsCovered` is
`DecrementReadyAt` at the flags `closures`, `bigs` and `scalars`, at a world `allocation` and a
target memory `memory`, in a heap whose objects have present synchronous children and satisfy
`State.KindHeap kind`, at every payload kind `kind` whose payloads the release cascade frees at
these flags (`cascades`), when the big numbers have their headers at `bigs = true` (`headers`):
`DecrementReady.of_kindHeap` at these flags, at the world and memory (`DecrementReady.readyAt`).
At `scalars = true` the kind may hold strings, scalar arrays, files and locks (`Payload.ScalarOf`),
so the last reference of such an object is ready. It holds for every frame, list of owned locals,
state, world and memory. -/
theorem DecrementReadyAt.of_kindHeap {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {objectId : FVarId} {source : CertiLean.Runtime.State}
    {kind : CertiLean.Runtime.Payload → Prop} {closures bigs scalars : Bool}
    {allocation : BlockAllocation} {memory : Memory.State}
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame owned source)
    (member : objectId ∈ owned)
    (children : CertiLean.Source.Ownership.Invariant.ChildrenPresent source)
    (heap : source.KindHeap kind)
    (cascades : ∀ payload, kind payload → payload.Cascades closures bigs scalars)
    (headers : bigs = true → MpzHeaders allocation source memory) :
    DecrementReadyAt objectId allocation source memory closures [] bigs scalars :=
  DecrementReady.readyAt (DecrementReady.of_kindHeap ready member children heap cascades) allocation
    memory headers

/-- An owned local of `OwnedLocalsCovered` is `DecrementReadyAt` with big numbers (`bigs = true`)
at a world `allocation` and a target memory `memory` that a headed ghost ties to the heap
(`MpzGhost.Ties`), in a heap whose objects have present synchronous children and are
`HeapObject.LeafKind` (`State.LeafCascade`): `DecrementReadyAt.of_kindHeap` at `Payload.Leaf`,
where the tie gives the headers of the big numbers (`MpzGhost.Ties.mpzHeaders`). It holds for
every frame, list of owned locals, state, world and memory. -/
theorem DecrementReadyAt.of_leafCascade {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {objectId : FVarId} {source : CertiLean.Runtime.State}
    {ghost : MpzGhost} {allocation : BlockAllocation} {memory : Memory.State}
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame owned source)
    (member : objectId ∈ owned)
    (children : CertiLean.Source.Ownership.Invariant.ChildrenPresent source)
    (cascade : source.LeafCascade) (ties : ghost.headed.Ties allocation source.heap memory) :
    DecrementReadyAt objectId allocation source memory false [] true :=
  DecrementReadyAt.of_kindHeap (kind := CertiLean.Runtime.Payload.Leaf) ready member children
    cascade (fun _ => CertiLean.Runtime.Payload.Leaf.cascades) fun _ => ties.mpzHeaders

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

/-- A `Nat` literal adds its value to the tokens: a tagged value, or a fresh big number. -/
theorem natLiteral_leafCovered {n : Nat} {tokens : List Value} {s s' : State} {r : Value}
    (holds : LeafCovered tokens s) (h : LiteralEvaluation RuntimeLimits.lean64 (.nat n) s s' r) :
    LeafCovered (r :: tokens) s' := by
  cases h with
  | natImmediate => exact holds.cons_persistent fun _ => nofun
  | natMPZ => exact holds.allocateLeaf (HeapObject.leafKind_initialMPZ _) rfl rfl

/-- A built `Int` result adds its value to the tokens: a tagged value, or a fresh big number. -/
theorem IntResult.leafCovered {i : Int} {tokens : List Value} {s s' : State} {r : Value}
    (holds : LeafCovered tokens s) (h : IntResult s i s' r) : LeafCovered (r :: tokens) s' := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact holds.cons_persistent fun _ => nofun
  · exact holds.allocateLeaf (.inr ⟨1, rfl, .inr ⟨_, rfl⟩⟩) rfl rfl

/-- **The modeled externs keep the covered fact with big-number leaves.** Every step of `Prim`
from a `LeafCovered` state, in which every single-threaded count of a heap argument has room for
one more reference (`room`), gives a `LeafCovered` state with the result in front of the tokens,
or it is `Int.ofNat` returning its one argument itself with the state kept. -/
theorem Prim.leafCovered {f : Name} {vs tokens : List Value} {s s' : State} {r : Value}
    (holds : LeafCovered tokens s) (h : Prim f vs s s' r)
    (room : ∀ address object references, .heap address ∈ vs → s.heap address = some object →
      object.header.references = .singleThreaded references → references + 1 < 2 ^ 31) :
    LeafCovered (r :: tokens) s' ∨ (s' = s ∧ vs = [r]) := by
  induction h with
  | natAdd _ _ hr | natSub _ _ hr | natMul _ _ hr | natDiv _ _ hr | natLand _ _ hr
  | natLor _ _ hr | natXor _ _ hr | natShiftRight _ _ _ hr =>
      exact .inl (natLiteral_leafCovered holds hr)
  | intOfNat _ hr =>
      rcases hr with ⟨-, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl (holds.allocateLeaf (HeapObject.leafKind_initialMPZ _) rfl rfl)
  | @intArith _ _ op _ vs _ _ _ _ hr =>
      unfold IntOp.Result at hr
      split at hr
      · rename_i a retained
        obtain ⟨rfl, step⟩ := hr
        obtain ⟨-, rfl⟩ := IntOp.retained?_some retained
        exact .inl (holds.increment step fun address object references same lookup single =>
          room address object references (by cases same; simp) lookup single)
      · exact .inl (hr.leafCovered holds)
  | cAlias _ _ _ ih => exact ih holds room
  | @natMod _ _ _ _ va vb _ _ _ hr =>
      unfold NatModResult at hr
      split at hr
      · rename_i a retained
        obtain ⟨rfl, step⟩ := hr
        have : va = .heap a := by
          unfold natModRetained? at retained
          split at retained <;> first | (cases retained; rfl) | cases retained
        subst this
        exact .inl (holds.increment step fun address object references same lookup single =>
          room address object references (by cases same; simp) lookup single)
      · exact .inl (natLiteral_leafCovered holds hr)
  | @intNatAbs _ kept _ i va _ _ hk hr =>
      unfold NatAbsKept at hk
      split at hk
      · rename_i a
        split at hk
        · obtain ⟨s₁, increment, drop⟩ := hk
          exact .inl (natLiteral_leafCovered ((holds.increment increment
            fun address object references same lookup single =>
              room address object references (by cases same; simp) lookup single).decrementNonfinal
            drop) hr)
        · subst hk; exact .inl (natLiteral_leafCovered holds hr)
      · subst hk; exact .inl (natLiteral_leafCovered holds hr)
  | natDecEq | natDecLt | natDecLe | intDecEq | intDecLt | intDecLe | usizeToNat | uint64ToNat
  | uintToNat | uintOfNat | intOfInt | uintOfBitVec | objTagNat =>
      exact .inl (holds.cons_persistent fun _ => nofun)
  | row found =>
      obtain ⟨_, _, _, -, -, -, rfl⟩ := rowCall?_eq_some found
      exact .inl (holds.cons_persistent fun _ => nofun)

/-- `Prim.leafCovered` on the owned locals: binding the result of a `Prim` step to a local
`resultId` that no owned local names adds `resultId` in front of the owned locals, with the same
frame, or the step is `Int.ofNat` returning its one argument itself with the state kept. -/
theorem Prim.leafCovered_write {f : Name} {vs frame : List Value} {owned : List FVarId}
    {s s' : State} {r : Value} {resultId : FVarId}
    (holds : LeafCovered (owned.filterMap s.read ++ frame) s) (h : Prim f vs s s' r)
    (room : ∀ address object references, .heap address ∈ vs → s.heap address = some object →
      object.header.references = .singleThreaded references → references + 1 < 2 ^ 31)
    (fresh : ∀ other ∈ owned, other.name ≠ resultId.name) :
    LeafCovered ((resultId :: owned).filterMap (s'.write resultId r).read ++ frame)
        (s'.write resultId r) ∨ (s' = s ∧ vs = [r]) := by
  have reads : s'.read = s.read := funext (Prim.frame holds.1.below h).2.2
  refine (h.leafCovered holds room).imp_left fun later => ?_
  rw [List.filterMap_cons, State.read_write, ite_eq_left rfl,
    Source.Ownership.Invariant.filterMap_read_write fresh,
    reads]
  exact ⟨later.1.write resultId r, later.2.1.write _ _, later.2.2⟩

/-- **The calls of the `Nat` table keep the covered fact with big-number leaves.** Binding the
result of a step of an operation of the table of the exported `Nat` runtime functions
(`NatCallOp.Step`) from a `LeafCovered` state to a local `resultId` that no owned local names
gives a `LeafCovered` state with `resultId` in front of the owned locals and the same frame, for
every operation, arguments and state: the arguments are read and not consumed, every local is
kept (`natLiteral_frame`), and the result is the evaluation of a `Nat` literal, a tagged value or
a fresh big number (`natLiteral_leafCovered`). -/
theorem NatCallOp.Step.leafCovered_write {op : NatCallOp} {vs frame : List Value}
    {owned : List FVarId} {s s' : State} {r : Value} {resultId : FVarId}
    (holds : LeafCovered (owned.filterMap s.read ++ frame) s) (h : op.Step vs s s' r)
    (fresh : ∀ other ∈ owned, other.name ≠ resultId.name) :
    LeafCovered ((resultId :: owned).filterMap (s'.write resultId r).read ++ frame)
      (s'.write resultId r) := by
  obtain ⟨_, _, _, evaluation⟩ := h
  have reads : s'.read = s.read := funext (natLiteral_frame holds.1.below evaluation).2.2.2
  have later := natLiteral_leafCovered holds evaluation
  rw [List.filterMap_cons, State.read_write, ite_eq_left rfl,
    Source.Ownership.Invariant.filterMap_read_write fresh, reads]
  exact ⟨later.1.write resultId r, later.2.1.write _ _, later.2.2⟩

end CertiLean.Source.Model
