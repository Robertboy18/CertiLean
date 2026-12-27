/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Ownership

/-!
# Ownership coverage with exclusive reuse cells

`State.Covers roots worklist` counts every synchronous heap edge. In the fast arm of the
`isShared` switch of `ExpandResetReuse` (`Source.Ownership.Check`), the projections of the
fields of the exclusive cell become owned while the cell still holds the fields: for an edge
`A → B` with count 1 at `B`, counting both the owned projection of `B` and the edge needs
`1 + 1 ≤ 1`. `State.CoversExcept cells roots worklist` is `State.Covers` in which the objects at
`cells`, the exclusive reuse cells, contribute no edges.

* `State.CoversExcept.covers_of_nil`: with no reuse cells it gives `State.Covers`.
* `State.Covers.coversExcept` (after `State.OwnershipBalanced.covers` for a balanced state): it
  is the `≤` generalization of `State.OwnershipBalanced` for every list of reuse cells.
* `State.CoversExcept.moveCell`: when an object below `next` becomes a reuse cell, any sublist of
  its synchronous children can be counted as roots instead.
* `State.Covers.coversExcept_ownedField`: an owned projection of a field of a new reuse cell.
* `SynchronousReleaseStep.coversExcept`: when the roots own every reuse cell
  (`State.CellsOwnedBy`), one release step keeps `State.CoversExcept` and the object at every reuse
  cell, since no reuse cell with a counted count is ever queued
  (`State.CellsOwnedBy.not_mem_of_queued`).

`Source/Ownership/Holds.lean` relates the checker's states to `State.CoversExcept`.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- Incoming synchronous heap edges to `target` from the addresses below `bound` that are not in
`cells`. -/
def Heap.ownedCountUpToExcept (heap : Heap) (cells : List Address) : Nat → Address → Nat
  | 0, _ => 0
  | bound + 1, target =>
      heap.ownedCountUpToExcept cells bound target +
        if bound ∈ cells then 0 else heap.ownedContribution bound target

/-- With no excepted addresses every edge counts. -/
theorem Heap.ownedCountUpToExcept_nil (heap : Heap) (bound target : Address) :
    heap.ownedCountUpToExcept [] bound target = heap.ownedCountUpTo bound target := by
  induction bound with
  | zero => rfl
  | succ bound ih => simp [Heap.ownedCountUpToExcept, ih]

/-- Excepting addresses only removes edges. -/
theorem Heap.ownedCountUpToExcept_le (heap : Heap) (cells : List Address)
    (bound target : Address) :
    heap.ownedCountUpToExcept cells bound target ≤ heap.ownedCountUpTo bound target := by
  induction bound with
  | zero => exact Nat.le_refl 0
  | succ bound ih =>
      simp only [Heap.ownedCountUpToExcept, Heap.ownedCountUpTo_succ]
      split <;> omega

/-- An excepted address at or above `bound` changes nothing below `bound`. -/
theorem Heap.ownedCountUpToExcept_cons_of_le (heap : Heap) (cells : List Address)
    (cell bound target : Address) (hbound : bound ≤ cell) :
    heap.ownedCountUpToExcept (cell :: cells) bound target =
      heap.ownedCountUpToExcept cells bound target := by
  induction bound with
  | zero => rfl
  | succ bound ih =>
      have hlt : bound < cell := Nat.lt_of_lt_of_le (Nat.lt_succ_self bound) hbound
      have hne : bound ≠ cell := Nat.ne_of_lt hlt
      simp only [Heap.ownedCountUpToExcept, List.mem_cons, hne, false_or,
        ih (Nat.le_of_lt hlt)]

/-- Excepting one more address below `bound` removes exactly its edges. -/
theorem Heap.ownedCountUpToExcept_cons (heap : Heap) (cells : List Address)
    (cell bound target : Address) (hcell : cell < bound) (hfresh : cell ∉ cells) :
    heap.ownedCountUpToExcept cells bound target =
      heap.ownedContribution cell target +
        heap.ownedCountUpToExcept (cell :: cells) bound target := by
  induction bound with
  | zero => exact absurd hcell (Nat.not_lt_zero cell)
  | succ bound ih =>
      simp only [Heap.ownedCountUpToExcept]
      by_cases hlast : cell = bound
      · subst hlast
        rw [Heap.ownedCountUpToExcept_cons_of_le heap cells cell cell target (Nat.le_refl cell),
          ite_eq_left (List.mem_cons_self), ite_eq_right hfresh]
        omega
      · have hlt : cell < bound := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hcell) hlast
        have hne : bound ≠ cell := fun h => hlast h.symm
        rw [ih hlt]
        simp only [List.mem_cons, hne, false_or]
        omega

/-- Incoming synchronous heap edges to `target` from the objects of `state` whose addresses are
not in `cells`. -/
def State.heapOwnedCountExcept (state : State) (cells : List Address) (target : Address) : Nat :=
  state.heap.ownedCountUpToExcept cells state.next target

/-- Every counted object has at least as many references as owners among the remaining external
roots, the synchronous heap edges of the objects outside the reuse cells `cells`, and queued
decrements: `State.Covers` in which the reuse cells contribute no edges. An object without a
counted count (`count?` is `none`: uncounted or `stuck`) is not bounded. -/
def State.CoversExcept (state : State) (cells : List Address) (roots worklist : List Value) :
    Prop :=
  ∀ address object references,
    state.heap address = some object →
    object.header.references.count? = some references →
    ownedAddressCount address roots + state.heapOwnedCountExcept cells address +
        ownedAddressCount address worklist ≤
      references

/-- With no reuse cells, `State.CoversExcept` gives `State.Covers` (the converse is
`State.Covers.coversExcept` at `cells := []`). -/
theorem State.CoversExcept.covers_of_nil {state : State} {roots worklist : List Value}
    (h : state.CoversExcept [] roots worklist) : state.Covers roots worklist := by
  simpa only [State.CoversExcept, State.Covers, State.heapOwnedCountExcept,
    Heap.ownedCountUpToExcept_nil, State.heapOwnedCount] using h

/-- A covering state covers its owners for every list of reuse cells. -/
theorem State.Covers.coversExcept {state : State} {roots worklist : List Value}
    (hcovers : state.Covers roots worklist) (cells : List Address) :
    state.CoversExcept cells roots worklist := by
  intro address object references hlookup hreferences
  have hle := Heap.ownedCountUpToExcept_le state.heap cells state.next address
  have hcount := hcovers address object references hlookup hreferences
  unfold State.heapOwnedCount at hcount
  unfold State.heapOwnedCountExcept
  omega

/-- A sublist owns each address at most as often as the list. -/
theorem ownedAddressCount_le_of_sublist {moved values : List Value}
    (hsublist : moved.Sublist values) (address : Address) :
    ownedAddressCount address moved ≤ ownedAddressCount address values := by
  induction hsublist with
  | slnil => exact Nat.le_refl 0
  | cons _ _ ih | cons_cons _ _ ih =>
      simp only [ownedAddressCount_cons]
      omega

/-- When the object at `cell`, below `next` and not yet a reuse cell, becomes a reuse cell, a
sublist `moved` of its synchronous children can be counted as roots: the projections that the
fast arm of an `isShared` switch makes owned. -/
theorem State.CoversExcept.moveCell {state : State} {cells : List Address}
    {roots worklist moved children : List Value} {cell : Address} {object : HeapObject}
    (hcovers : state.CoversExcept cells roots worklist)
    (hlookup : state.heap cell = some object)
    (hchildren : object.payload.synchronousChildren? = some children)
    (hcell : cell < state.next) (hfresh : cell ∉ cells) (hmoved : moved.Sublist children) :
    state.CoversExcept (cell :: cells) (moved ++ roots) worklist := by
  intro address other references hother hreferences
  have hcount := hcovers address other references hother hreferences
  have hsplit :=
    Heap.ownedCountUpToExcept_cons state.heap cells cell state.next address hcell hfresh
  have hcontribution :
      state.heap.ownedContribution cell address = ownedAddressCount address children := by
    simp [Heap.ownedContribution, HeapObject.synchronousOwnedCount, hlookup, hchildren]
  have hle := ownedAddressCount_le_of_sublist hmoved address
  unfold State.heapOwnedCountExcept at hcount ⊢
  rw [ownedAddressCount_append]
  omega

/-- An owned projection of a field of a reuse cell: in a covering state, let the object at `cell`
(below `next`) have
`.heap field` among its synchronous children. Once `cell` is a reuse cell, the owned projection
`.heap field` is covered as a root, even when the count at `field` is 1. -/
theorem State.Covers.coversExcept_ownedField {state : State} {roots worklist children : List Value}
    {cell field : Address} {object : HeapObject}
    (hcovers : state.Covers roots worklist)
    (hlookup : state.heap cell = some object)
    (hchildren : object.payload.synchronousChildren? = some children)
    (hfield : Value.heap field ∈ children) (hcell : cell < state.next) :
    state.CoversExcept [cell] (.heap field :: roots) worklist :=
  (hcovers.coversExcept []).moveCell hlookup hchildren hcell List.not_mem_nil
    (List.singleton_sublist.mpr hfield)

/-! ### Edges outside the reuse cells -/

/-- Replacing an object by one with the same payload keeps every heap edge. -/
theorem Heap.ownedContribution_insert_samePayload {heap : Heap} {address : Address}
    {previous replacement : HeapObject} (hlookup : heap address = some previous)
    (hpayload : replacement.payload = previous.payload) (source target : Address) :
    (heap.insert address replacement).ownedContribution source target =
      heap.ownedContribution source target := by
  by_cases hsource : source = address
  · subst hsource
    simp [Heap.ownedContribution, hlookup, HeapObject.synchronousOwnedCount, hpayload]
  · simp [Heap.ownedContribution, Heap.insert_other _ _ _ _ hsource]

/-- Heaps whose objects outside `cells` have the same edges into `target` have the same counts of
edges into `target` from the addresses outside `cells`. -/
theorem Heap.ownedCountUpToExcept_congr_outside {heap heap' : Heap} {cells : List Address}
    {target : Address}
    (hsame : ∀ source, source ∉ cells →
      heap'.ownedContribution source target = heap.ownedContribution source target) :
    ∀ bound, heap'.ownedCountUpToExcept cells bound target =
      heap.ownedCountUpToExcept cells bound target
  | 0 => rfl
  | bound + 1 => by
      simp only [Heap.ownedCountUpToExcept, Heap.ownedCountUpToExcept_congr_outside hsame bound]
      split
      · rfl
      · next h => rw [hsame bound h]

/-- Heaps with the same edges into `target` have the same counts of edges into `target` from
the addresses outside `cells`. -/
theorem Heap.ownedCountUpToExcept_congr {heap heap' : Heap} {target : Address}
    (hsame : ∀ source,
      heap'.ownedContribution source target = heap.ownedContribution source target)
    (cells : List Address) : ∀ bound,
      heap'.ownedCountUpToExcept cells bound target =
        heap.ownedCountUpToExcept cells bound target :=
  Heap.ownedCountUpToExcept_congr_outside fun source _ => hsame source

/-! ### Releases outside the reuse cells -/

/-- Every object at `cells` is present, and a counted count there is at most its owners among
`roots`: the roots hold all the counted references to the reuse cells. A cell without `count?`,
uncounted or `stuck`, is accepted with no bound; such an object is never freed. -/
def State.CellsOwnedBy (state : State) (cells : List Address) (roots : List Value) : Prop :=
  ∀ cell ∈ cells, ∃ object, state.heap cell = some object ∧
    ∀ references, object.header.references.count? = some references →
      references ≤ ownedAddressCount cell roots

/-- `State.CellsOwnedBy` holds for roots that own each address at least as often. -/
theorem State.CellsOwnedBy.of_count {state : State} {cells : List Address}
    {roots roots' : List Value} (hcells : state.CellsOwnedBy cells roots)
    (hcount : ∀ address, ownedAddressCount address roots ≤ ownedAddressCount address roots') :
    state.CellsOwnedBy cells roots' := fun cell hcell => by
  obtain ⟨object, hlookup, hle⟩ := hcells cell hcell
  exact ⟨object, hlookup, fun references hreferences =>
    Nat.le_trans (hle references hreferences) (hcount cell)⟩

/-- `State.CellsOwnedBy` depends only on the objects at `cells`. -/
theorem State.CellsOwnedBy.congr {state state' : State} {cells : List Address}
    {roots : List Value} (hcells : state.CellsOwnedBy cells roots)
    (hsame : ∀ cell ∈ cells, state'.heap cell = state.heap cell) :
    state'.CellsOwnedBy cells roots := fun cell hcell => by
  rw [hsame cell hcell]
  exact hcells cell hcell

/-- A queued value `.heap address` whose object has a counted count, in a covering state whose
reuse cells are owned by the roots, is not a reuse cell. A queued reuse cell without `count?`
(uncounted or `stuck`) is not excluded; a release step leaves it as it is. -/
theorem State.CellsOwnedBy.not_mem_of_queued {state : State} {cells : List Address}
    {roots rest : List Value} {address : Address} {object : HeapObject} {references : Nat}
    (hcells : state.CellsOwnedBy cells roots)
    (hcovers : state.CoversExcept cells roots (.heap address :: rest))
    (hlookup : state.heap address = some object)
    (hreferences : object.header.references.count? = some references) : address ∉ cells := by
  intro hmem
  obtain ⟨found, hfound, hle⟩ := hcells address hmem
  rw [hlookup] at hfound
  cases hfound
  have hbound := hle references hreferences
  have h := hcovers address object references hlookup hreferences
  rw [ownedAddressCount_cons, Value.ownedAddressCount_heap_self] at h
  omega

/-- One step of a synchronous release, from a covering state whose objects lie below `next` and
whose reuse cells are owned by the roots, keeps `State.CoversExcept` and every reuse cell. -/
theorem SynchronousReleaseStep.coversExcept {worklist worklist' : List Value}
    {state state' : State} {cells : List Address} {roots : List Value}
    (hstep : SynchronousReleaseStep worklist state worklist' state')
    (hbelow : state.HeapBelowNext) (hcovers : state.CoversExcept cells roots worklist)
    (hcells : state.CellsOwnedBy cells roots) :
    state'.CoversExcept cells roots worklist' ∧
      ∀ cell ∈ cells, state'.heap cell = state.heap cell := by
  cases hstep with
  | tagged =>
      refine ⟨fun address object references hlookup hreferences => ?_, fun _ _ => rfl⟩
      have h := hcovers address object references hlookup hreferences
      rw [ownedAddressCount_cons, Value.ownedAddressCount_tagged] at h
      omega
  | @uncounted object address rest _ hlookup hunaccounted =>
      refine ⟨fun candidate found references hfound hreferences => ?_, fun _ _ => rfl⟩
      have h := hcovers candidate found references hfound hreferences
      rw [ownedAddressCount_cons] at h
      omega
  | @nonfinal object references address rest _ hlookup hdecrement =>
      refine ⟨fun candidate found count hfound hcount => ?_, fun cell hcell => ?_⟩
      · have hsame : (state.replaceObject address
            (object.withReferences references)).heapOwnedCountExcept cells candidate =
              state.heapOwnedCountExcept cells candidate :=
          Heap.ownedCountUpToExcept_congr
            (fun source => Heap.ownedContribution_insert_samePayload
              (replacement := object.withReferences references) hlookup rfl source candidate)
            cells state.next
        rw [hsame]
        by_cases hcandidate : candidate = address
        · subst hcandidate
          simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at hfound
          subst hfound
          have hold := RefCount.count?_of_decrementNonfinal _ _ _ hdecrement hcount
          have h := hcovers candidate object (count + 1) hlookup hold
          rw [ownedAddressCount_cons, Value.ownedAddressCount_heap_self] at h
          omega
        · have hold : state.heap candidate = some found := by
            simpa [State.replaceObject, Heap.insert_other _ _ _ _ hcandidate] using hfound
          have h := hcovers candidate found count hold hcount
          rw [ownedAddressCount_cons] at h
          omega
      · by_cases hne : cell = address
        · subst hne
          cases hold : object.header.references.count? with
          | some old => exact absurd hcell (hcells.not_mem_of_queued hcovers hlookup hold)
          | none =>
              obtain rfl :=
                RefCount.decrementNonfinal_eq_self_of_count?_eq_none hold hdecrement
              have hself : object.withReferences object.header.references = object := by
                cases object
                rfl
              simp [State.replaceObject, Heap.insert_self, hlookup, hself]
        · exact Heap.insert_other _ _ _ _ hne
  | @final object children address rest _ hlookup hfinal hchildren =>
      have hfresh :=
        hcells.not_mem_of_queued hcovers hlookup (RefCount.Final_count? _ hfinal)
      have hbound : address < state.next := hbelow address object hlookup
      refine ⟨fun candidate found references hfound hreferences => ?_, fun cell hcell => ?_⟩
      · have hcandidate : candidate ≠ address := by
          rintro rfl
          simp [State.eraseObject, Heap.erase] at hfound
        have hold : state.heap candidate = some found := by
          simpa [State.eraseObject, Heap.erase_other _ _ _ hcandidate] using hfound
        have h := hcovers candidate found references hold hreferences
        have hsplit := Heap.ownedCountUpToExcept_cons state.heap cells address state.next
          candidate hbound hfresh
        have hsplit' := Heap.ownedCountUpToExcept_cons (state.eraseObject address).heap cells
          address state.next candidate hbound hfresh
        have herased :
            (state.eraseObject address).heap.ownedContribution address candidate = 0 := by
          simp [State.eraseObject, Heap.erase, Heap.ownedContribution]
        have hrest : (state.eraseObject address).heap.ownedCountUpToExcept (address :: cells)
            state.next candidate = state.heap.ownedCountUpToExcept (address :: cells) state.next
              candidate :=
          Heap.ownedCountUpToExcept_congr_outside (fun source hsource => by
            have hne : source ≠ address := fun h => hsource (h ▸ List.mem_cons_self)
            simp [State.eraseObject, Heap.ownedContribution, Heap.erase_other _ _ _ hne])
            state.next
        have hcontribution :
            state.heap.ownedContribution address candidate =
              ownedAddressCount candidate children := by
          simp [Heap.ownedContribution, HeapObject.synchronousOwnedCount, hlookup, hchildren]
        unfold State.heapOwnedCountExcept at h ⊢
        change ownedAddressCount candidate roots +
            (state.eraseObject address).heap.ownedCountUpToExcept cells state.next candidate +
            ownedAddressCount candidate (children ++ rest) ≤ references
        rw [ownedAddressCount_append]
        rw [ownedAddressCount_cons, Value.ownedAddressCount_heap_other _ _ hcandidate.symm] at h
        omega
      · have hne : cell ≠ address := fun h => hfresh (h ▸ hcell)
        exact Heap.erase_other _ _ _ hne

/-- Every heap address in `value` is below `next`. -/
def Value.Below (next : Address) (value : Value) : Prop :=
  ∀ address, value = .heap address → address < next

end CertiLean.Runtime
