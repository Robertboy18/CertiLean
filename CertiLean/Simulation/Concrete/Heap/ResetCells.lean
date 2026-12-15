/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CountedJoin
import CertiLean.Simulation.Concrete.Heap.CoveredRun
import CertiLean.Simulation.Concrete.Heap.DeleteReset

/-!
# The fast-arm fact at several reuse cells

`ResetCellFact frame owned cell pending` (the reset block module) is the state along the fast arm
of one `isShared` switch, at the reuse cell `cell`. A reset block inside the body of another one
resets a second object while the reuse cell of the outer block is still open: the counts then
cover the owned values without the edges of both cells. `ResetCellsFact frame owned cells pending`
is the same fact at a list of reuse cells; `ResetCellFact` is its abbreviation at `[cell]` and its
lemmas are the cases `[cell]` of the lemmas here.

* Releases from a cover outside a list of cells: `SynchronousRelease.heap_isSome_of_coversExcept`
  frees no object of a root and `SynchronousRelease.childrenPresent_outside` no child of an object
  outside the cells; `State.eraseObject_heapOwnedCountExcept`: erasing the object at a cell
  outside the cells leaves exactly the edges of the objects outside both
  (`State.eraseObject_heapOwnedCount_except` at no other cell).
* `ResetCellsFact.nil_iff`: with no reuse cell and no pending field it is `CoveredFact`.
* `ResetCellsFact.write`: writing a local whose name no owned local has keeps it;
  `ResetCellsFact.writeOwned` with the local owned when its value is no heap reference;
  `ResetCellsFact.roots`: it depends on the owned locals and the frame only through their values
  up to order, so a value moves between the owned locals and the frame; `ResetCellsFact.perm` at
  the same frame.
* `ResetCellsFact.deleteLive`: a local that reads an open cell names a counted constructor;
  `ResetCellsFact.deleteObject`: with no pending field, `del token` of the token of the newest cell
  closes it (`State.eraseObject_heapOwnedCountExcept`).
* `ResetCellsFact.moveCell`: the fast arm of an `isShared` switch on the first owned local opens
  one more reuse cell (`ResetCellFact.ofCoveredFact` is the case of no open cell).
* `ResetCellsFact.decrementReady`: the first pending field, read by a local, is ready for its
  final `dec` outside the cells (`DecrementReady.of_coversExcept`).
  `ResetCellsFact.referenceDecrement`: its release keeps the fact for the other pending fields,
  and `ResetCellsFact.heap_cell_of_referenceDecrement` keeps the object at each cell.
* `ResetCellsFact.unown`: the value of an owned local that names no cell becomes pending, as before
  its `dec`; `ResetCellsFact.pend`: a field value handed to the newest cell.
* `ResetCellsFact.increment`: an `inc` of a value that names no cell adds its copies in front of
  the owned locals.
* `ResetCellsFact.releaseCell`: the end of the fast arm at the newest cell closes it.
* `ResetCellsFact.replaceCell`, `storeField`, `setTag`, `pendTagged`: the steps of the reuse switch
  at an open cell.

Each holds for every frame, list of owned locals, list of cells, list of pending fields and state.
-/

namespace CertiLean.Runtime

/-- The edges into `target` of the object at `source`, below `bound` and outside `cells`, are among
the edges into `target` from the addresses below `bound` outside `cells`. -/
theorem Heap.ownedContribution_le_ownedCountUpToExcept (heap : Heap) {cells : List Address}
    {source bound : Address} (target : Address) (below : source < bound)
    (outside : source ∉ cells) :
    heap.ownedContribution source target ≤ heap.ownedCountUpToExcept cells bound target := by
  rw [Heap.ownedCountUpToExcept_cons heap cells source bound target below outside]
  omega

/-- Erasing the object at `cell`, below `next` and outside the cells `cells`, leaves exactly the
edges of the objects outside `cell :: cells`: the edges into `target` outside `cells` after
`eraseObject cell` are `heapOwnedCountExcept (cell :: cells)` before, for every state, list of
cells and target. -/
theorem State.eraseObject_heapOwnedCountExcept (state : State) {cells : List Address}
    {cell : Address} (target : Address) (below : cell < state.next) (fresh : cell ∉ cells) :
    (state.eraseObject cell).heapOwnedCountExcept cells target =
      state.heapOwnedCountExcept (cell :: cells) target := by
  show (state.heap.erase cell).ownedCountUpToExcept cells state.next target =
    state.heap.ownedCountUpToExcept (cell :: cells) state.next target
  rw [Heap.ownedCountUpToExcept_cons _ cells cell state.next target below fresh]
  have gone : (state.heap.erase cell).ownedContribution cell target = 0 := by
    simp [Heap.ownedContribution, Heap.erase_self]
  rw [gone, Nat.zero_add]
  exact Heap.ownedCountUpToExcept_congr_outside (fun source outside => by
    have other : source ≠ cell := fun same => outside (List.mem_cons.mpr (Or.inl same))
    simp only [Heap.ownedContribution, Heap.erase_other _ _ _ other]) state.next

/-- Erasing the object at `cell`, below `next`, leaves exactly the edges of the objects outside
`[cell]`: the edges into `target` after `eraseObject cell` are `heapOwnedCountExcept [cell]`
before, for every state and target (`State.eraseObject_heapOwnedCountExcept` at no cell). -/
theorem State.eraseObject_heapOwnedCount_except (state : State) {cell : Address}
    (target : Address) (below : cell < state.next) :
    (state.eraseObject cell).heapOwnedCount target =
      state.heapOwnedCountExcept [cell] target := by
  show (state.heap.erase cell).ownedCountUpTo state.next target = _
  rw [← Heap.ownedCountUpToExcept_nil]
  exact state.eraseObject_heapOwnedCountExcept target below List.not_mem_nil

/-- One step of a synchronous release, from a state that covers `roots` and the worklist outside
the reuse cells `cells`, frees no object that a root points to: the object it frees has the count
1, which the reference in front of the worklist uses up. -/
theorem SynchronousReleaseStep.heap_isSome_of_coversExcept {cells : List Address}
    {roots worklist worklist' : List Value} {state state' : State} {address : Address}
    (hstep : SynchronousReleaseStep worklist state worklist' state')
    (hcovers : state.CoversExcept cells roots worklist)
    (hmem : Value.heap address ∈ roots) (hlive : (state.heap address).isSome) :
    (state'.heap address).isSome := by
  cases hstep with
  | tagged => exact hlive
  | uncounted => exact hlive
  | nonfinal => exact state.replaceObject_isSome _ _ hlive
  | @final object children freed rest _ hlookup hfinal _ =>
      have hcount := hcovers freed object 1 hlookup (RefCount.Final_count? _ hfinal)
      rw [ownedAddressCount_cons, Value.ownedAddressCount_heap_self] at hcount
      have hpos := ownedAddressCount_pos_of_mem hmem
      have hne : address ≠ freed := by
        intro same
        rw [same] at hpos
        omega
      simpa only [State.eraseObject, Heap.erase_other _ _ _ hne] using hlive

/-- A synchronous release, from a state whose objects lie below `next`, that covers `roots` and the
worklist outside the reuse cells `cells` and whose reuse cells are owned by the roots, frees no
object that a root points to. -/
theorem SynchronousRelease.heap_isSome_of_coversExcept {cells : List Address}
    {roots worklist worklist' : List Value} {state state' : State} {address : Address}
    (hrelease : SynchronousRelease worklist state worklist' state')
    (hbelow : state.HeapBelowNext) (hcovers : state.CoversExcept cells roots worklist)
    (hcells : state.CellsOwnedBy cells roots)
    (hmem : Value.heap address ∈ roots) (hlive : (state.heap address).isSome) :
    (state'.heap address).isSome := by
  induction hrelease with
  | refl => exact hlive
  | tail hstep _ ih =>
      obtain ⟨hcovers', hsame⟩ := hstep.coversExcept hbelow hcovers hcells
      exact ih (hstep.preserves_heapBelowNext hbelow) hcovers' (hcells.congr hsame)
        (hstep.heap_isSome_of_coversExcept hcovers hmem hlive)

/-- One step of a synchronous release, from a state whose objects lie below `next` and that covers
`roots` and the worklist outside the reuse cells `cells`, keeps the synchronous children of every
object outside `cells` present: the object it frees has the count 1, which the reference in front
of the worklist uses up, so no object outside `cells` has it as a child. The children of the cells
may be freed. -/
theorem SynchronousReleaseStep.childrenPresent_outside {cells : List Address}
    {roots worklist worklist' : List Value} {state state' : State}
    (hstep : SynchronousReleaseStep worklist state worklist' state')
    (hbelow : state.HeapBelowNext) (hcovers : state.CoversExcept cells roots worklist)
    (hpresent : ∀ holder object, holder ∉ cells → state.heap holder = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, Source.Ownership.Invariant.PresentValue state value) :
    ∀ holder object, holder ∉ cells → state'.heap holder = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, Source.Ownership.Invariant.PresentValue state' value := by
  cases hstep with
  | tagged => exact hpresent
  | uncounted => exact hpresent
  | @nonfinal object references address rest _ hlookup hdecrement =>
      have hmono := fun target => state.replaceObject_isSome address
        (object.withReferences references) (target := target)
      intro holder found outside hfound
      by_cases hsame : holder = address
      · subst hsame
        simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at hfound
        subst hfound
        obtain ⟨children, hchildren, hvalues⟩ := hpresent _ _ outside hlookup
        exact ⟨children, hchildren, fun value hmem => (hvalues value hmem).mono hmono⟩
      · have hold : state.heap holder = some found := by
          simpa [State.replaceObject, Heap.insert_other _ _ _ _ hsame] using hfound
        obtain ⟨children, hchildren, hvalues⟩ := hpresent _ _ outside hold
        exact ⟨children, hchildren, fun value hmem => (hvalues value hmem).mono hmono⟩
  | @final object children freed rest _ hlookup hfinal _ =>
      have hcount := hcovers freed object 1 hlookup (RefCount.Final_count? _ hfinal)
      rw [ownedAddressCount_cons, Value.ownedAddressCount_heap_self] at hcount
      unfold State.heapOwnedCountExcept at hcount
      intro holder found outside hfound
      have hholder : holder ≠ freed := by
        intro same
        rw [same] at hfound
        simp [State.eraseObject, Heap.erase_self] at hfound
      have hold : state.heap holder = some found := by
        simpa [State.eraseObject, Heap.erase_other _ _ _ hholder] using hfound
      obtain ⟨children', hchildren', hvalues⟩ := hpresent holder found outside hold
      have hedge := state.heap.ownedContribution_le_ownedCountUpToExcept freed
        (hbelow holder found hold) outside
      refine ⟨children', hchildren', fun value hmem => (hvalues value hmem).eraseObject ?_⟩
      intro target hvalue hsame
      rw [hvalue, hsame] at hmem
      have hpos : 0 < state.heap.ownedContribution holder freed := by
        simp only [Heap.ownedContribution, hold, HeapObject.synchronousOwnedCount, hchildren']
        exact ownedAddressCount_pos_of_mem hmem
      omega

/-- A synchronous release, from a state whose objects lie below `next`, that covers `roots` and the
worklist outside the reuse cells `cells` and whose reuse cells are owned by the roots, keeps the
synchronous children of every object outside `cells` present. -/
theorem SynchronousRelease.childrenPresent_outside {cells : List Address}
    {roots worklist worklist' : List Value} {state state' : State}
    (hrelease : SynchronousRelease worklist state worklist' state')
    (hbelow : state.HeapBelowNext) (hcovers : state.CoversExcept cells roots worklist)
    (hcells : state.CellsOwnedBy cells roots)
    (hpresent : ∀ holder object, holder ∉ cells → state.heap holder = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, Source.Ownership.Invariant.PresentValue state value) :
    ∀ holder object, holder ∉ cells → state'.heap holder = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, Source.Ownership.Invariant.PresentValue state' value := by
  induction hrelease with
  | refl => exact hpresent
  | tail hstep _ ih =>
      obtain ⟨hcovers', hsame⟩ := hstep.coversExcept hbelow hcovers hcells
      exact ih (hstep.preserves_heapBelowNext hbelow) hcovers' (hcells.congr hsame)
        (hstep.childrenPresent_outside hbelow hcovers hpresent)

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean

/-- `ResetCellsFact frame owned cells pending state`: the state along the fast arms of nested
`isShared` switches whose tokens name the reuse cells `cells`. The objects at `cells` are present
with the exclusive count `.singleThreaded 1` (`exclusive`). The counts cover the values `pending`
of the fields not yet released, the values of the owned locals `owned` and the values `frame`,
without the edges of `cells` (`covers`, `State.CoversExcept cells`). The values of `owned` and
`frame` own the counts of `cells` (`owners`, `State.CellsOwnedBy`) and point to present objects
(`live`). The heap lies below `next` (`below`), every object is uncounted or a single-threaded
constructor (`cascade`), and every object outside `cells` has synchronous children that are
tagged values or present objects (`present`). -/
structure ResetCellsFact (frame : List CertiLean.Runtime.Value) (owned : List FVarId)
    (cells : List CertiLean.Runtime.Address) (pending : List CertiLean.Runtime.Value)
    (state : CertiLean.Runtime.State) : Prop where
  covers : state.CoversExcept cells (pending ++ (owned.filterMap state.read ++ frame)) []
  owners : state.CellsOwnedBy cells (owned.filterMap state.read ++ frame)
  exclusive : ∀ cell ∈ cells, ∃ object, state.heap cell = some object ∧
    object.header.references = .singleThreaded 1
  live : ∀ address, CertiLean.Runtime.Value.heap address ∈ owned.filterMap state.read ++ frame →
    (state.heap address).isSome
  below : state.HeapBelowNext
  cascade : state.CascadeHeap
  present : ∀ holder object, holder ∉ cells → state.heap holder = some object →
    ∃ children, object.payload.synchronousChildren? = some children ∧
      ∀ value ∈ children, CertiLean.Source.Ownership.Invariant.PresentValue state value

/-- With no reuse cell and no pending field, `ResetCellsFact` is the covered fact, for every frame,
list of owned locals and state: `State.CoversExcept []` is `State.Covers`
(`State.CoversExcept.covers_of_nil`, `State.Covers.coversExcept`), and an object outside no cell
is any object. -/
theorem ResetCellsFact.nil_iff {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {state : CertiLean.Runtime.State} :
    ResetCellsFact frame owned [] [] state ↔ CoveredFact frame owned state := by
  constructor
  · intro holds
    have covers := holds.covers
    rw [List.nil_append] at covers
    exact ⟨CertiLean.Source.Ownership.Invariant.Entry.refl holds.below covers.covers_of_nil
        holds.live,
      fun address object lookup => holds.present address object List.not_mem_nil lookup,
      holds.cascade⟩
  · rintro ⟨entry, present, cascade⟩
    have covers := entry.covers.coversExcept []
    rw [← List.nil_append (_ ++ _)] at covers
    exact ⟨covers, fun _ member => absurd member List.not_mem_nil,
      fun _ member => absurd member List.not_mem_nil, entry.live, entry.below, cascade,
      fun holder object _ lookup => present holder object lookup⟩

/-- Writing a local whose name no owned local has keeps `ResetCellsFact`, for every frame, list of
owned locals, list of cells, list of pending fields, state and value: the heap stays and so do the
values of the owned locals (`Source.Ownership.Invariant.filterMap_read_write`). -/
theorem ResetCellsFact.write {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value}
    (holds : ResetCellsFact frame owned cells pending state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name) :
    ResetCellsFact frame owned cells pending (state.write localId value) := by
  have values : owned.filterMap (state.write localId value).read = owned.filterMap state.read :=
    CertiLean.Source.Ownership.Invariant.filterMap_read_write fresh
  refine ⟨?_, ?_, holds.exclusive, ?_, holds.below, holds.cascade.write localId value,
    holds.present⟩
  · rw [values]
    exact holds.covers
  · rw [values]
    exact holds.owners
  · rw [values]
    exact holds.live

/-- `ResetCellsFact` depends on the owned locals and the frame only through the values of the owned
locals followed by the frame, up to order, for every pair of frames, pair of lists of owned locals,
list of cells, list of pending fields and state: the counts of the addresses that the values own
stay (`ownedAddressCount_perm`). So the value of an owned local can move into the frame and back. -/
theorem ResetCellsFact.roots {frame frame' : List CertiLean.Runtime.Value}
    {owned owned' : List FVarId} {cells : List CertiLean.Runtime.Address}
    {pending : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame owned cells pending state)
    (roots : (owned.filterMap state.read ++ frame).Perm (owned'.filterMap state.read ++ frame')) :
    ResetCellsFact frame' owned' cells pending state :=
  ⟨holds.covers.perm (roots.append_left pending),
    holds.owners.of_count fun _ => Nat.le_of_eq (CertiLean.Runtime.ownedAddressCount_perm roots),
    holds.exclusive, fun address member => holds.live address (roots.mem_iff.mpr member),
    holds.below, holds.cascade, holds.present⟩

/-- `ResetCellsFact` depends on the owned locals only through their values up to order, for every
frame, pair of lists of owned locals, list of cells, list of pending fields and state:
`ResetCellsFact.roots` at the same frame. -/
theorem ResetCellsFact.perm {frame : List CertiLean.Runtime.Value} {owned owned' : List FVarId}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame owned cells pending state)
    (perm : (owned.filterMap state.read).Perm (owned'.filterMap state.read)) :
    ResetCellsFact frame owned' cells pending state :=
  holds.roots (perm.append_right frame)

/-- Writing a local whose name no owned local has, with a value that is not a heap reference, keeps
`ResetCellsFact` with the local owned in front, for every frame, list of owned locals, list of
cells, pending fields, state and value: `ResetCellsFact.write`, and the value owns no count
(`Value.ownedAddressCount`) and names no object. -/
theorem ResetCellsFact.writeOwned {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value}
    (holds : ResetCellsFact frame owned cells pending state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name)
    (unheaped : ∀ address, value ≠ .heap address) :
    ResetCellsFact frame (localId :: owned) cells pending (state.write localId value) := by
  have written := holds.write (value := value) fresh
  have head : (state.write localId value).read localId = some value := by
    rw [CertiLean.Runtime.State.read_write]
    simp
  have values : (localId :: owned).filterMap (state.write localId value).read =
      value :: owned.filterMap (state.write localId value).read := by
    rw [List.filterMap_cons, head]
  have zero : ∀ address, value.ownedAddressCount address = 0 := by
    intro address
    cases value with
    | heap candidate => exact absurd rfl (unheaped candidate)
    | tagged _ => rfl
    | scalar _ => rfl
  refine ⟨?_, ?_, written.exclusive, ?_, written.below, written.cascade, written.present⟩
  · intro address object references lookup count
    have cover := written.covers address object references lookup count
    rw [values, List.cons_append]
    simp only [CertiLean.Runtime.ownedAddressCount_append,
      CertiLean.Runtime.ownedAddressCount_cons, zero] at cover ⊢
    omega
  · rw [values, List.cons_append]
    exact written.owners.of_count fun address => by
      simp only [CertiLean.Runtime.ownedAddressCount_cons, zero, Nat.zero_add, Nat.le_refl]
  · intro address member
    rw [values, List.cons_append] at member
    rcases List.mem_cons.mp member with same | rest
    · exact absurd same.symm (unheaped address)
    · exact written.live address rest

/-- With the reuse cells `cells` open, a local that reads `.heap cell` for a cell among them names
a counted constructor (`DeleteLive`), for every frame, list of owned locals, list of cells, cell,
list of pending fields and state: the object at `cell` has the count `.singleThreaded 1`, and every
object is uncounted or a single-threaded constructor. -/
theorem ResetCellsFact.deleteLive {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {cell : CertiLean.Runtime.Address}
    {pending : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State} {token : FVarId}
    (holds : ResetCellsFact frame owned cells pending state) (member : cell ∈ cells)
    (read : state.read token = some (.heap cell)) :
    CertiLean.Runtime.DeleteLive token state := by
  intro address object found lookup
  have same : address = cell :=
    CertiLean.Runtime.Value.heap.inj (Option.some.inj (found.symm.trans read))
  obtain ⟨cellObject, cellLookup, exclusive⟩ := holds.exclusive cell member
  rw [same, cellLookup] at lookup
  obtain rfl := Option.some.inj lookup
  rcases holds.cascade cell cellObject cellLookup with uncounted |
      ⟨references, objectFields, usizeFields, scalarBytes, -, payload⟩
  · rw [exclusive] at uncounted
    cases uncounted
  · refine ⟨fun uncounted => ?_, objectFields, usizeFields, scalarBytes, payload⟩
    rw [exclusive] at uncounted
    cases uncounted

/-- **`del` of the token at the newest reuse cell.** With the reuse cells `cell :: cells` open and
no pending field, when the first owned local `token` reads `.heap cell`, the deletion of `.heap
cell` (`DeleteObject`, the effect of `lean_del_object`) closes the cell: `ResetCellsFact` holds at
`cells` for the other owned locals, for every frame, list of owned locals, cell, list of cells and
state. The count 1 of `cell` covers the token, so no other owned value, frame value or edge of an
object outside the cells names `cell`: the owned values stay present and covered, with the edges
after the erasure being those outside `cell :: cells`
(`State.eraseObject_heapOwnedCountExcept`), the other cells keep their objects and owners, and the
children of the objects outside the cells stay present (`PresentValue.eraseObject`). -/
theorem ResetCellsFact.deleteObject {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {token : FVarId} {cell : CertiLean.Runtime.Address}
    {cells : List CertiLean.Runtime.Address} {state later : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame (token :: owned) (cell :: cells) [] state)
    (read : state.read token = some (.heap cell))
    (delete : CertiLean.Runtime.DeleteObject (.heap cell) state later)
    (fresh : cell ∉ cells) :
    ResetCellsFact frame owned cells [] later := by
  have erasure : later = state.eraseObject cell := by
    cases delete
    rfl
  subst erasure
  obtain ⟨object, cellLookup, exclusive⟩ := holds.exclusive cell List.mem_cons_self
  have roots : (token :: owned).filterMap state.read ++ frame =
      .heap cell :: (owned.filterMap state.read ++ frame) := by
    rw [List.filterMap_cons_some read, List.cons_append]
  have covers := holds.covers
  rw [List.nil_append, roots] at covers
  have live := holds.live
  rw [roots] at live
  have owners := holds.owners
  rw [roots] at owners
  have cellBound := covers cell object 1 cellLookup (by rw [exclusive] <;> rfl)
  rw [CertiLean.Runtime.ownedAddressCount_cons,
    CertiLean.Runtime.Value.ownedAddressCount_heap_self,
    CertiLean.Runtime.ownedAddressCount_nil] at cellBound
  have cellBelow : cell < state.next := holds.below cell object cellLookup
  have notRoot : ∀ address, CertiLean.Runtime.Value.heap address ∈
      owned.filterMap state.read ++ frame → address ≠ cell := by
    intro address member same
    subst same
    have counted := CertiLean.Runtime.count_heap_le_ownedAddressCount address
      (owned.filterMap state.read ++ frame)
    have named := List.count_pos_iff.mpr member
    omega
  have notChild : ∀ holder holderObject children, holder ∉ cell :: cells →
      state.heap holder = some holderObject →
      holderObject.payload.synchronousChildren? = some children →
      CertiLean.Runtime.Value.heap cell ∉ children := by
    intro holder holderObject children outside lookup synchronous member
    have contribution := CertiLean.Runtime.Heap.ownedContribution_le_ownedCountUpToExcept
      state.heap cell (holds.below holder holderObject lookup) outside
    have named := Nat.lt_of_lt_of_le (List.count_pos_iff.mpr member)
      (CertiLean.Runtime.count_heap_le_ownedAddressCount cell children)
    simp only [CertiLean.Runtime.Heap.ownedContribution, lookup,
      CertiLean.Runtime.HeapObject.synchronousOwnedCount, synchronous] at contribution
    unfold CertiLean.Runtime.State.heapOwnedCountExcept at cellBound
    omega
  have erased : ∀ {address found}, (state.eraseObject cell).heap address = some found →
      address ≠ cell ∧ state.heap address = some found := by
    intro address found lookup
    by_cases same : address = cell
    · subst same
      simp [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase_self] at lookup
    · refine ⟨same, ?_⟩
      simpa only [CertiLean.Runtime.State.eraseObject,
        CertiLean.Runtime.Heap.erase_other _ _ _ same] using lookup
  have kept : ∀ {address}, address ≠ cell →
      (state.eraseObject cell).heap address = state.heap address := by
    intro address other
    simp only [CertiLean.Runtime.State.eraseObject,
      CertiLean.Runtime.Heap.erase_other _ _ _ other]
  refine ⟨?_, ?_, ?_, ?_, fun address found lookup => holds.below address found (erased lookup).2,
    holds.cascade.eraseObject cell, ?_⟩
  · intro address found references lookup count
    obtain ⟨_, lookup'⟩ := erased lookup
    have bound := covers address found references lookup' count
    show CertiLean.Runtime.ownedAddressCount address
          ([] ++ (owned.filterMap state.read ++ frame)) +
        (state.eraseObject cell).heapOwnedCountExcept cells address +
        CertiLean.Runtime.ownedAddressCount address [] ≤ references
    rw [List.nil_append,
      CertiLean.Runtime.State.eraseObject_heapOwnedCountExcept state address cellBelow fresh]
    rw [CertiLean.Runtime.ownedAddressCount_cons] at bound
    omega
  · intro other member
    have ne : other ≠ cell := fun same => fresh (same ▸ member)
    obtain ⟨found, foundLookup, bound⟩ := owners other (List.mem_cons_of_mem cell member)
    refine ⟨found, (kept ne).trans foundLookup, fun references count => ?_⟩
    have le := bound references count
    rw [CertiLean.Runtime.ownedAddressCount_cons,
      CertiLean.Runtime.Value.ownedAddressCount_heap_other cell other (fun same => ne same.symm),
      Nat.zero_add] at le
    exact le
  · intro other member
    have ne : other ≠ cell := fun same => fresh (same ▸ member)
    obtain ⟨found, foundLookup, single⟩ := holds.exclusive other (List.mem_cons_of_mem cell member)
    exact ⟨found, (kept ne).trans foundLookup, single⟩
  · intro address member
    show ((state.heap.erase cell) address).isSome
    rw [CertiLean.Runtime.Heap.erase_other _ _ _ (notRoot address member)]
    exact live address (List.mem_cons_of_mem _ member)
  · intro address found outside lookup
    obtain ⟨other, lookup'⟩ := erased lookup
    have outsideAll : address ∉ cell :: cells := fun inside =>
      (List.mem_cons.mp inside).elim other outside
    obtain ⟨children, synchronous, childrenPresent⟩ :=
      holds.present address found outsideAll lookup'
    refine ⟨children, synchronous, fun value member => ?_⟩
    refine (childrenPresent value member).eraseObject fun target named same => ?_
    subst named
    subst same
    exact notChild address found children outsideAll lookup' synchronous member

/-- No object outside the open reuse cells has an edge to one of them at `ResetCellsFact` with no
pending field, for every frame, list of owned locals, list of cells, cell among them and state:
the cell has count 1, which its owners use up. -/
theorem ResetCellsFact.cellEdges {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {cell : CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State} (holds : ResetCellsFact frame owned cells [] state)
    (member : cell ∈ cells) :
    state.heapOwnedCountExcept cells cell = 0 := by
  have covers : state.CoversExcept cells (owned.filterMap state.read ++ frame) [] := by
    simpa using holds.covers
  obtain ⟨object, lookup, exclusive⟩ := holds.exclusive cell member
  have count : object.header.references.count? = some 1 := by
    rw [exclusive]
    rfl
  have atCell := covers cell object 1 lookup count
  obtain ⟨object₀, lookup₀, owned₀⟩ := holds.owners cell member
  rw [lookup] at lookup₀
  cases lookup₀
  have ownedOne := owned₀ 1 count
  simp only [CertiLean.Runtime.ownedAddressCount_nil] at atCell
  omega

/-- With the reuse cells `cell :: cells` open and no pending field, no owned local but the token
of the newest cell and no frame value is `.heap cell`, for every frame, list of owned locals,
token, cell, list of cells and state: the cell has the count 1, which covers the owning
occurrences of `.heap cell` among them, and the token is one. -/
theorem ResetCellsFact.away {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {token : FVarId} {cell : CertiLean.Runtime.Address}
    {cells : List CertiLean.Runtime.Address} {state : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame (token :: owned) (cell :: cells) [] state)
    (tokenRead : state.read token = some (.heap cell)) :
    ∀ value ∈ owned.filterMap state.read ++ frame, value ≠ .heap cell := by
  intro value member same
  subst same
  obtain ⟨object, lookup, exclusive⟩ := holds.exclusive cell List.mem_cons_self
  have covered := holds.covers cell object 1 lookup (by rw [exclusive]; rfl)
  have roots : [] ++ ((token :: owned).filterMap state.read ++ frame) =
      .heap cell :: (owned.filterMap state.read ++ frame) := by
    rw [List.filterMap_cons_some tokenRead]
    rfl
  rw [roots, CertiLean.Runtime.ownedAddressCount_cons,
    CertiLean.Runtime.Value.ownedAddressCount_heap_self] at covered
  have twice := CertiLean.Runtime.ownedAddressCount_pos_of_mem member
  omega

/-- With the reuse cells `cells` open, no pending field and no value of an owned local is
`.heap cell` for an open cell `cell` that a frame value names, for every frame, list of owned
locals, list of cells, list of pending fields, cell and state: the cell has the count 1, which
covers the owning occurrences of `.heap cell` among the pending fields, the owned values and the
frame. -/
theorem ResetCellsFact.away_frame {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {cell : CertiLean.Runtime.Address} {state : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame owned cells pending state) (member : cell ∈ cells)
    (named : CertiLean.Runtime.Value.heap cell ∈ frame) :
    ∀ value ∈ pending ++ owned.filterMap state.read, value ≠ .heap cell := by
  intro value found same
  subst same
  obtain ⟨object, lookup, exclusive⟩ := holds.exclusive cell member
  have covered := holds.covers cell object 1 lookup (by rw [exclusive]; rfl)
  have inside := CertiLean.Runtime.ownedAddressCount_pos_of_mem found
  have outside := CertiLean.Runtime.ownedAddressCount_pos_of_mem named
  simp only [CertiLean.Runtime.ownedAddressCount_append] at covered inside
  omega

/-- **One more reuse cell.** When the first owned local `token` reads `.heap cell`, outside the
open reuse cells `cells`, an object of count 1 whose synchronous children `fields` are `dropped`
and the values of the locals `kept` up to order, `ResetCellsFact` at `cells` with no pending field
gives it at `cell :: cells`, with `dropped` pending and `kept` owned in front of the token, for
every frame, list of owned locals, list of cells, cell, split of the fields and state:
`State.CoversExcept.toReuseCell` makes `cell` a reuse cell whose edges the cover does not count
(the open cells are owned by the other values, as `cell` is not among them), and the kept fields
are present as children of `cell`. -/
theorem ResetCellsFact.moveCell {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {token : FVarId} {cells : List CertiLean.Runtime.Address}
    {cell : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    {fields dropped : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame (token :: owned) cells [] state)
    (read : state.read token = some (.heap cell))
    (lookup : state.heap cell = some object)
    (exclusive : object.header.references = .singleThreaded 1)
    (children : object.payload.synchronousChildren? = some fields)
    (split : fields.Perm (dropped ++ kept.filterMap state.read))
    (fresh : cell ∉ cells) :
    ResetCellsFact frame (kept ++ token :: owned) (cell :: cells) dropped state := by
  have roots : (token :: owned).filterMap state.read ++ frame =
      .heap cell :: (owned.filterMap state.read ++ frame) := by
    rw [List.filterMap_cons_some read, List.cons_append]
  have values : (kept ++ token :: owned).filterMap state.read ++ frame =
      kept.filterMap state.read ++ .heap cell :: (owned.filterMap state.read ++ frame) := by
    rw [List.filterMap_append, List.filterMap_cons_some read, List.append_assoc,
      List.cons_append]
  have covers := holds.covers
  rw [List.nil_append, roots] at covers
  have openOwners : state.CellsOwnedBy cells (owned.filterMap state.read ++ frame) := by
    intro other member
    obtain ⟨found, foundLookup, bound⟩ := holds.owners other member
    refine ⟨found, foundLookup, fun references count => ?_⟩
    have le := bound references count
    rw [roots, CertiLean.Runtime.ownedAddressCount_cons,
      CertiLean.Runtime.Value.ownedAddressCount_heap_other cell other
        (fun same => fresh (same ▸ member)), Nat.zero_add] at le
    exact le
  obtain ⟨moved, owners⟩ :=
    covers.toReuseCell holds.below openOwners lookup exclusive children split fresh
  refine ⟨?_, ?_, ?_, ?_, holds.below, holds.cascade,
    fun holder found other foundLookup =>
      holds.present holder found (fun member => other (List.mem_cons_of_mem cell member))
        foundLookup⟩
  · rw [values]
    exact moved
  · rw [values]
    exact owners
  · intro other member
    rcases List.mem_cons.mp member with same | rest
    · exact same ▸ ⟨object, lookup, exclusive⟩
    · exact holds.exclusive other rest
  · rw [values]
    intro address member
    rcases List.mem_append.mp member with field | root
    · obtain ⟨children', childrenEq, presence⟩ := holds.present cell object fresh lookup
      rw [children] at childrenEq
      cases childrenEq
      exact presence _ (split.mem_iff.mpr (List.mem_append_right dropped field))
    · exact holds.live address (roots ▸ root)

/-- **The first pending field is ready.** With the reuse cells `cells` open, a local `objectId`
that reads the first pending field `value` is ready for its final `dec` outside the cells
(`DecrementReady objectId state cells`), for every frame, list of owned locals, list of cells,
list of pending fields and state: when `value` names an object, `DecrementReady.of_coversExcept`
with the other pending fields and the owned values as roots, each cell having the count 1;
otherwise no object is decremented. -/
theorem ResetCellsFact.decrementReady {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {cells : List CertiLean.Runtime.Address}
    {value : CertiLean.Runtime.Value} {pending : List CertiLean.Runtime.Value}
    {objectId : FVarId} {state : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame owned cells (value :: pending) state)
    (read : state.read objectId = some value) :
    DecrementReady objectId state (cells := cells) := by
  cases value with
  | heap address =>
      refine DecrementReady.of_coversExcept (roots := pending ++ (owned.filterMap state.read ++
          frame)) read holds.covers
        (holds.owners.of_count fun _ => by
          simp only [CertiLean.Runtime.ownedAddressCount_append]
          omega)
        (fun candidate member object lookup => ?_) holds.below holds.cascade
        (fun holder object outside lookup => holds.present holder object outside lookup)
      obtain ⟨cellObject, cellLookup, exclusive⟩ := holds.exclusive candidate member
      rw [cellLookup] at lookup
      cases lookup
      rw [exclusive]
      intro uncounted
      cases uncounted
  | tagged payload =>
      intro found object foundRead
      rw [read] at foundRead
      cases foundRead
  | scalar scalar =>
      intro found object foundRead
      rw [read] at foundRead
      cases foundRead

/-- **The release of the first pending field.** A counted `dec` (count 1, not persistent, no known
object count) of the first pending field keeps `ResetCellsFact` for the other pending fields, for
every frame, list of owned locals, list of reuse cells, list of pending fields and pair of states:
the release keeps the cover outside the cells and the cells themselves
(`State.CoversExcept.referenceDecrement`), every owned value present
(`SynchronousRelease.heap_isSome_of_coversExcept`) and the children of every object outside the
cells present (`SynchronousRelease.childrenPresent_outside`). -/
theorem ResetCellsFact.referenceDecrement {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {cells : List CertiLean.Runtime.Address}
    {value : CertiLean.Runtime.Value} {pending : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {check : Bool}
    (holds : ResetCellsFact frame owned cells (value :: pending) state)
    (decrement : CertiLean.Runtime.ReferenceDecrement value 1 check false none state later) :
    ResetCellsFact frame owned cells pending later := by
  have values : owned.filterMap later.read = owned.filterMap state.read :=
    congrArg (fun read => owned.filterMap read)
      (funext fun fvarId => decrement.preserves_read fvarId)
  have owners : state.CellsOwnedBy cells (pending ++ (owned.filterMap state.read ++ frame)) :=
    holds.owners.of_count fun _ => by
      simp only [CertiLean.Runtime.ownedAddressCount_append]
      omega
  have covers : state.CoversExcept cells
      (value :: (pending ++ (owned.filterMap state.read ++ frame))) [] := holds.covers
  obtain ⟨covers', same, below, -⟩ :=
    CertiLean.Runtime.State.CoversExcept.referenceDecrement decrement holds.below covers owners
  have release : ∃ worklist, CertiLean.Runtime.SynchronousRelease worklist state [] later ∧
      state.CoversExcept cells (pending ++ (owned.filterMap state.read ++ frame)) worklist := by
    cases decrement with
    | taggedChecked => exact ⟨[], .refl _ _, covers.dropFront (front := [_])⟩
    | genericHeap _ hrelease => exact ⟨_, hrelease, covers.queue⟩
  obtain ⟨worklist, hrelease, queued⟩ := release
  refine ⟨?_, ?_, fun cell member => ?_, ?_, below, holds.cascade.decrement decrement, ?_⟩
  · rw [values]
    exact covers'
  · rw [values]
    exact holds.owners.congr same
  · obtain ⟨cellObject, cellLookup, exclusive⟩ := holds.exclusive cell member
    exact ⟨cellObject, (same cell member).trans cellLookup, exclusive⟩
  · rw [values]
    exact fun address member => hrelease.heap_isSome_of_coversExcept holds.below queued owners
      (List.mem_append_right pending member) (holds.live address member)
  · intro holder object other lookup
    exact hrelease.childrenPresent_outside holds.below queued owners
      (fun holder object outside lookup => holds.present holder object outside lookup)
      holder object other lookup

/-- The release of the first pending field leaves the object at each open reuse cell as it was,
for every frame, list of owned locals, list of cells, cell among them, list of pending fields and
pair of states (`State.CoversExcept.referenceDecrement`). -/
theorem ResetCellsFact.heap_cell_of_referenceDecrement {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {cells : List CertiLean.Runtime.Address}
    {cell : CertiLean.Runtime.Address}
    {value : CertiLean.Runtime.Value} {pending : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {check : Bool}
    (holds : ResetCellsFact frame owned cells (value :: pending) state)
    (decrement : CertiLean.Runtime.ReferenceDecrement value 1 check false none state later)
    (member : cell ∈ cells) :
    later.heap cell = state.heap cell := by
  have owners : state.CellsOwnedBy cells (pending ++ (owned.filterMap state.read ++ frame)) :=
    holds.owners.of_count fun _ => by
      simp only [CertiLean.Runtime.ownedAddressCount_append]
      omega
  obtain ⟨-, same, -, -⟩ :=
    CertiLean.Runtime.State.CoversExcept.referenceDecrement decrement holds.below holds.covers
      owners
  exact same cell member

/-- **The end of the fast arm at the newest cell.** When the synchronous children `children` of
the object at the newest reuse cell `cell` are, up to order, the pending values and the values of
the locals `moved`, and each child is a tagged value or a present object, `ResetCellsFact` at
`cell :: cells` with `moved` owned in front of `owned` gives it at the other cells `cells` with no
pending value, for every frame, lists of owned locals, cell, list of other cells, pending values
and state, when `cell` is not among `cells` and the values of `owned` and `frame` own the other
cells: `State.CoversExcept.releaseCell` counts the edges of `cell` again in place of the roots
`children`. -/
theorem ResetCellsFact.releaseCell {frame : List CertiLean.Runtime.Value}
    {owned moved : List FVarId} {cell : CertiLean.Runtime.Address}
    {cells : List CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    {children pending : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame (moved ++ owned) (cell :: cells) pending state)
    (lookup : state.heap cell = some object)
    (cellChildren : object.payload.synchronousChildren? = some children)
    (split : children.Perm (pending ++ moved.filterMap state.read))
    (present : ∀ value ∈ children,
      CertiLean.Source.Ownership.Invariant.PresentValue state value)
    (fresh : cell ∉ cells)
    (owners : state.CellsOwnedBy cells (owned.filterMap state.read ++ frame)) :
    ResetCellsFact frame owned cells [] state := by
  obtain ⟨covers, -, exclusive, live, below, cascade, presentOther⟩ := holds
  have roots : (pending ++ ((moved ++ owned).filterMap state.read ++ frame)).Perm
      (children ++ (owned.filterMap state.read ++ frame)) := by
    have spread := split.symm.append_right (owned.filterMap state.read ++ frame)
    simpa only [List.filterMap_append, List.append_assoc] using spread
  have released := (covers.perm roots).releaseCell lookup cellChildren
    (below cell object lookup) fresh
  refine ⟨?_, owners, fun other member => exclusive other (List.mem_cons_of_mem cell member), ?_,
    below, cascade, ?_⟩
  · rw [List.nil_append]
    exact released
  · intro address member
    apply live address
    rw [List.filterMap_append, List.append_assoc]
    exact List.mem_append_right _ member
  · intro address found other foundLookup
    by_cases same : address = cell
    · rw [same, lookup] at foundLookup
      obtain rfl := Option.some.inj foundLookup
      exact ⟨children, cellChildren, present⟩
    · exact presentOther address found
        (fun member => (List.mem_cons.mp member).elim same other) foundLookup

/-- **A replacement of an open reuse cell.** Replacing the object at one of the open reuse cells
by an object with the same count and a constructor payload keeps `ResetCellsFact`, for every
frame, list of owned locals, list of cells, cell among them, pending values, state and
replacement: the cover does not count the edges of the cell (`State.CoversExcept.replaceCell`),
the locals read the same values, the other objects stay, and the cell stays a single-threaded
constructor (`State.CascadeHeap.replaceObject`). -/
theorem ResetCellsFact.replaceCell {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {cell : CertiLean.Runtime.Address}
    {pending : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    {stored replacement : CertiLean.Runtime.HeapObject}
    {fields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (holds : ResetCellsFact frame owned cells pending state)
    (member : cell ∈ cells)
    (storedLookup : state.heap cell = some stored)
    (header : replacement.header.references = stored.header.references)
    (payload : replacement.payload = .constructor fields usizeFields scalarBytes) :
    ResetCellsFact frame owned cells pending (state.replaceObject cell replacement) := by
  obtain ⟨covers, owners, exclusive, live, below, cascade, present⟩ := holds
  have replacedReferences : replacement.header.references = .singleThreaded 1 := by
    obtain ⟨object, lookup, exclusive⟩ := exclusive cell member
    rw [lookup] at storedLookup
    cases storedLookup
    rw [header]
    exact exclusive
  have reads : (state.replaceObject cell replacement).read = state.read :=
    funext fun fvarId => CertiLean.Runtime.State.replaceObject_read _ _ _ fvarId
  have heapOther : ∀ address, address ≠ cell →
      (state.replaceObject cell replacement).heap address = state.heap address :=
    fun address other => CertiLean.Runtime.Heap.insert_other _ _ _ _ other
  have heapCell : (state.replaceObject cell replacement).heap cell = some replacement :=
    CertiLean.Runtime.Heap.insert_self _ _ _
  have isSome : ∀ address,
      ((state.replaceObject cell replacement).heap address).isSome =
        (state.heap address).isSome := by
    intro address
    by_cases same : address = cell
    · simp only [same, heapCell, storedLookup, Option.isSome_some]
    · rw [heapOther address same]
  have keepsPresent : ∀ child, CertiLean.Source.Ownership.Invariant.PresentValue state child →
      CertiLean.Source.Ownership.Invariant.PresentValue (state.replaceObject cell replacement)
        child
    | .tagged _, _ => trivial
    | .heap address, presence => by
        show ((state.replaceObject cell replacement).heap address).isSome
        rw [isSome]
        exact presence
    | .scalar _, presence => presence
  refine ⟨?_, ?_, ?_, ?_, ?_,
    cascade.replaceObject
      (.inr ⟨1, fields, usizeFields, scalarBytes, replacedReferences, payload⟩), ?_⟩
  · rw [reads]
    exact covers.replaceCell member storedLookup header
  · rw [reads]
    intro other inCells
    by_cases same : other = cell
    · rw [same]
      obtain ⟨found, foundLookup, bound⟩ := owners cell member
      rw [storedLookup] at foundLookup
      cases foundLookup
      refine ⟨replacement, heapCell, fun references count => ?_⟩
      rw [header] at count
      exact bound references count
    · rw [heapOther other same]
      exact owners other inCells
  · intro other inCells
    by_cases same : other = cell
    · rw [same]
      exact ⟨replacement, heapCell, replacedReferences⟩
    · rw [heapOther other same]
      exact exclusive other inCells
  · rw [reads]
    intro address member
    rw [isSome]
    exact live address member
  · intro address found foundAt
    by_cases same : address = cell
    · rw [same]
      exact below cell stored storedLookup
    · rw [heapOther address same] at foundAt
      exact below address found foundAt
  · intro holder found other foundAt
    rw [heapOther holder (fun same => other (same ▸ member))] at foundAt
    obtain ⟨children, childrenEq, presence⟩ := present holder found other foundAt
    exact ⟨children, childrenEq, fun child member => keepsPresent child (presence child member)⟩

/-- **An owned value made pending.** With the reuse cells `cells` open, the value of the first
owned local `v` moves from the owned locals to the pending values, for every frame, list of owned
locals, list of cells, pending values and state, when that value names none of the cells: the roots
of the cover are the same up to order and the cells keep their owners. -/
theorem ResetCellsFact.unown {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {v : FVarId} {cells : List CertiLean.Runtime.Address}
    {pending : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (holds : ResetCellsFact frame (v :: owned) cells pending state)
    (read : state.read v = some value) (away : ∀ cell ∈ cells, value ≠ .heap cell) :
    ResetCellsFact frame owned cells (value :: pending) state := by
  have valueZero : ∀ cell ∈ cells, value.ownedAddressCount cell = 0 := by
    intro cell member
    cases value with
    | heap address =>
        exact CertiLean.Runtime.Value.ownedAddressCount_heap_other address cell
          (fun same => away cell member (by rw [same]))
    | tagged _ => rfl
    | scalar _ => rfl
  obtain ⟨covers, owners, exclusive, live, below, cascade, present⟩ := holds
  have before : (v :: owned).filterMap state.read ++ frame =
      value :: (owned.filterMap state.read ++ frame) := by
    rw [List.filterMap_cons_some read, List.cons_append]
  refine ⟨?_, fun cell member => ?_, exclusive, fun address member => live address ?_, below,
    cascade, present⟩
  · rw [before] at covers
    exact covers.perm List.perm_middle
  · obtain ⟨found, foundLookup, bound⟩ := owners cell member
    refine ⟨found, foundLookup, fun references count => ?_⟩
    have le := bound references count
    rw [before, CertiLean.Runtime.ownedAddressCount_cons, valueZero cell member,
      Nat.zero_add] at le
    exact le
  · rw [before]
    exact List.mem_cons_of_mem _ member

/-- **A field value handed to the newest reuse cell.** With the reuse cells `cell :: cells` open,
the first owned local `t` naming `cell`, the value of the next owned local `v` moves from the owned
locals to the pending values, for every frame, list of owned locals, cells, pending values and
state, when that value names none of the other cells: it does not name `cell` either, whose count 1
the token already covers, so `ResetCellsFact.unown` after swapping `t` and `v`. -/
theorem ResetCellsFact.pend {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {t v : FVarId} {cell : CertiLean.Runtime.Address}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ResetCellsFact frame (t :: v :: owned) (cell :: cells) pending state)
    (token : state.read t = some (.heap cell)) (read : state.read v = some value)
    (away : ∀ other ∈ cells, value ≠ .heap other) :
    ResetCellsFact frame (t :: owned) (cell :: cells) (value :: pending) state := by
  have notCell : value ≠ .heap cell := by
    intro same
    subst same
    obtain ⟨object, lookup, single⟩ := holds.exclusive cell List.mem_cons_self
    have bound := holds.covers cell object 1 lookup (by rw [single] <;> rfl)
    rw [List.filterMap_cons_some token, List.filterMap_cons_some read] at bound
    simp only [CertiLean.Runtime.ownedAddressCount_append,
      CertiLean.Runtime.ownedAddressCount_cons,
      CertiLean.Runtime.Value.ownedAddressCount_heap_self] at bound
    omega
  have swapped : ResetCellsFact frame (v :: t :: owned) (cell :: cells) pending state :=
    holds.perm (by
      rw [List.filterMap_cons_some token, List.filterMap_cons_some read,
        List.filterMap_cons_some read, List.filterMap_cons_some token]
      exact List.Perm.swap _ _ _)
  exact swapped.unown read fun other member => by
    rcases List.mem_cons.mp member with same | rest
    · rw [same]
      exact notCell
    · exact away other rest

/-- **A store into an open reuse cell.** With the reuse cells `cells` open, a store
`oset t[index] := y` into the object at one of them keeps `ResetCellsFact`, for every frame, list
of owned locals, list of cells, cell among them, pending values, index, value and state: the store
replaces the object by one with the same header (`HeapObject.withObjectField_header`), whose edges
the cover does not count (`ResetCellsFact.replaceCell`). -/
theorem ResetCellsFact.storeField {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {cell : CertiLean.Runtime.Address}
    {pending : List CertiLean.Runtime.Value} {index : Nat}
    {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ResetCellsFact frame owned cells pending source)
    (member : cell ∈ cells)
    (store : CertiLean.Runtime.ObjectSet (.heap cell) index value source later) :
    ResetCellsFact frame owned cells pending later := by
  obtain ⟨stored, fields, usizeFields, scalarBytes, storedLookup, payload, rfl⟩ :
      ∃ stored fields usizeFields scalarBytes, source.heap cell = some stored ∧
        stored.payload = .constructor fields usizeFields scalarBytes ∧
        later = source.replaceObject cell (stored.withObjectField index value) := by
    cases store with
    | constructor foundLookup foundPayload _ _ =>
      exact ⟨_, _, _, _, foundLookup, foundPayload, rfl⟩
  exact holds.replaceCell (replacement := stored.withObjectField index value)
    (fields := fields.set index value) (usizeFields := usizeFields) (scalarBytes := scalarBytes)
    member storedLookup
    (by rw [CertiLean.Runtime.HeapObject.withObjectField_header])
    (by simp only [CertiLean.Runtime.HeapObject.withObjectField, payload])

/-- **A pending tagged value.** A tagged value may be added to the pending values of
`ResetCellsFact`, for every frame, list of owned locals, list of cells, pending values, tag and
state: a tagged root counts no address. -/
theorem ResetCellsFact.pendTagged {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {cells : List CertiLean.Runtime.Address}
    {pending : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame owned cells pending state) (tag : Nat) :
    ResetCellsFact frame owned cells (.tagged tag :: pending) state := by
  obtain ⟨covers, owners, exclusive, live, below, cascade, present⟩ := holds
  refine ⟨fun address object references found count => ?_, owners, exclusive, live, below,
    cascade, present⟩
  have tagged : ∀ roots, CertiLean.Runtime.ownedAddressCount address (.tagged tag :: roots) =
      CertiLean.Runtime.ownedAddressCount address roots := fun _ => Nat.zero_add _
  rw [List.cons_append, tagged]
  exact covers address object references found count

/-- **A tag set on an open reuse cell.** With the reuse cells `cells` open, the step
`setTag t tag` on one of them keeps `ResetCellsFact`, for every frame, list of owned locals, list
of cells, cell among them, pending values, tag and state: the new header has the same count and the
payload stays (`ResetCellsFact.replaceCell`). -/
theorem ResetCellsFact.setTag {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {cell : CertiLean.Runtime.Address}
    {pending : List CertiLean.Runtime.Value} {tag : Nat}
    {source later : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame owned cells pending source)
    (member : cell ∈ cells)
    (set : CertiLean.Runtime.SetTag (.heap cell) tag source later) :
    ResetCellsFact frame owned cells pending later := by
  obtain ⟨stored, fields, usizeFields, scalarBytes, storedLookup, payload, rfl⟩ :
      ∃ stored fields usizeFields scalarBytes, source.heap cell = some stored ∧
        stored.payload = .constructor fields usizeFields scalarBytes ∧
        later = source.replaceObject cell (stored.withTag tag) := by
    cases set with
    | constructor foundLookup foundPayload =>
      exact ⟨_, _, _, _, foundLookup, foundPayload, rfl⟩
  exact holds.replaceCell (replacement := stored.withTag tag) member storedLookup rfl payload

/-- **A store of the next owned local into the newest reuse cell.** With the reuse cells
`cell :: cells` open and the first owned local `t` naming `cell`, the store `oset t[index] := v` of
the next owned local `v` moves the value of `v` from the owned locals to the pending values, for
every frame, list of owned locals, cells, pending values, index and state, when that value names
none of the other cells (`ResetCellsFact.pend`, `ResetCellsFact.storeField`). -/
theorem ResetCellsFact.objectSet {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {t v : FVarId} {cell : CertiLean.Runtime.Address}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {index : Nat} {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ResetCellsFact frame (t :: v :: owned) (cell :: cells) pending source)
    (token : source.read t = some (.heap cell)) (read : source.read v = some value)
    (away : ∀ other ∈ cells, value ≠ .heap other)
    (store : CertiLean.Runtime.ObjectSet (.heap cell) index value source later) :
    ResetCellsFact frame (t :: owned) (cell :: cells) (value :: pending) later :=
  (holds.pend token read away).storeField List.mem_cons_self store

/-- A nonpersistent `inc` by `count` of the value of the local `objectId` keeps `ResetCellsFact`
with `count` copies of `objectId` in front of the owned locals, for every frame, list of owned
locals, list of cells, pending fields, state and value, when the value is no reference to an open
reuse cell (`notCell`) and the single-threaded count stays below `2 ^ 31` (`room`): the counts and
the owners take the copies (`State.CoversExcept.increment`, `State.CellsOwnedBy.increment`), the
objects at `cells` keep their counts, and every other object keeps its children. -/
theorem ResetCellsFact.increment {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {objectId : FVarId}
    {value : CertiLean.Runtime.Value} {count : Nat} {check : Bool}
    (holds : ResetCellsFact frame owned cells pending state)
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.Increment value count check false state later)
    (notCell : ∀ cell ∈ cells, value ≠ .heap cell)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31) :
    ResetCellsFact frame (List.replicate count objectId ++ owned) cells pending later := by
  have same : later.read = state.read :=
    funext (CertiLean.Runtime.Increment.preserves_read value count check false state later step)
  have values : (List.replicate count objectId ++ owned).filterMap later.read =
      List.replicate count value ++ owned.filterMap state.read := by
    rw [same, List.filterMap_append, List.filterMap_replicate_of_some read]
  have covers := holds.covers.increment step
  have owners := holds.owners.increment step
  have cascade := holds.cascade.increment step room
  have below := (step.heapBelowNext holds.below).2
  refine ⟨?_, ?_, ?_, ?_, below, cascade, ?_⟩
  · rw [values, List.append_assoc]
    exact covers.perm (List.perm_append_comm_assoc _ _ _)
  · rw [values, List.append_assoc]
    exact owners
  · intro cell member
    cases step with
    | taggedChecked => exact holds.exclusive cell member
    | heap hlookup =>
        rename_i object address
        have ne : cell ≠ address := fun h => notCell cell member (h ▸ rfl)
        obtain ⟨found, lookup, references⟩ := holds.exclusive cell member
        exact ⟨found, by simpa [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert_other _ _ _ _ ne] using lookup, references⟩
  · rw [values, List.append_assoc]
    intro address member
    cases step with
    | taggedChecked =>
        rcases List.mem_append.mp member with member | member
        · exact absurd (List.eq_of_mem_replicate member) (by simp)
        · exact holds.live address member
    | heap hlookup =>
        rename_i object target
        apply CertiLean.Runtime.State.replaceObject_isSome
        rcases List.mem_append.mp member with member | member
        · cases List.eq_of_mem_replicate member
          simp [hlookup]
        · exact holds.live address member
  · cases step with
    | taggedChecked => exact holds.present
    | heap hlookup =>
        rename_i object target
        intro holder found outside lookup
        have mono := fun t => state.replaceObject_isSome target
          (object.withReferences (object.header.references.increment count)) (target := t)
        by_cases sameHolder : holder = target
        · subst sameHolder
          simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert_self,
            Option.some.injEq] at lookup
          subst lookup
          obtain ⟨children, hchildren, hvalues⟩ := holds.present _ _ outside hlookup
          exact ⟨children, hchildren, fun v m => (hvalues v m).mono mono⟩
        · have hold : state.heap holder = some found := by
            simpa [CertiLean.Runtime.State.replaceObject,
              CertiLean.Runtime.Heap.insert_other _ _ _ _ sameHolder] using lookup
          obtain ⟨children, hchildren, hvalues⟩ := holds.present _ _ outside hold
          exact ⟨children, hchildren, fun v m => (hvalues v m).mono mono⟩

end CertiLean.CompCert.V318.Concrete.Runtime
