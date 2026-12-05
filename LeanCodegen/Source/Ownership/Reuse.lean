/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Ownership.Holds

/-!
# The two arms of the `isShared` switch and the reuse switch

The counted states of the two arms of the `isShared` switch of `ExpandResetReuse` and of the
reuse switch that follows it (`Source.Ownership.Check`, `resetSwitch` and `reuseSwitch`), for
object fields. The token `.heap cell` is a root; the object at
`cell` has the synchronous children `dropped ++ kept` up to order.

* `State.CoversExcept.exclusiveArm`: with count 1 (`c = 0`), `cell` becomes a reuse cell, `kept`
  become roots, and the decrements of `dropped` keep `State.CoversExcept`.
* `State.CoversExcept.sharedArm`: the increments of `kept` and the decrement of `.heap cell`
  (`c = 1`) keep `State.CoversExcept` with `kept` in front of the other roots.
* `State.CoversExcept.reuseOutcome_fast`, `State.CoversExcept.reuseOutcome_slow`: the stores into
  the reuse cell, and the allocation, end in `State.ReuseOutcome`: the result has count 1 and the
  reuse arguments as children, and is covered as a root in front of the same remaining roots.
* `State.CoversExcept.isShared_reuse`: both paths, from the same state.

The decrements may free objects while a reuse cell still has edges to them:
`SynchronousRelease.coversExcept` keeps `State.CoversExcept` when the roots own every reuse cell
(`State.CellsOwnedBy`), since then no reuse cell is ever queued.

The statements are about counted runtime states only. Not covered here: the relation to the
checker states (`Holds`), runs in which the logical and the counted `isShared` take different
arms, scalar and `usize` stores, and the freshness hypotheses of the allocation.
-/

namespace LeanCodegen.Runtime

/-! ### Edges outside the reuse cells -/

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

/-- `State.CoversExcept` depends on the roots only through their owned addresses. -/
theorem State.CoversExcept.of_count {state : State} {cells : List Address}
    {roots roots' worklist : List Value} (hcovers : state.CoversExcept cells roots worklist)
    (hcount : ∀ address, ownedAddressCount address roots' ≤ ownedAddressCount address roots) :
    state.CoversExcept cells roots' worklist := by
  intro address object references hlookup hreferences
  have h := hcovers address object references hlookup hreferences
  have := hcount address
  omega

/-- `State.CoversExcept` is invariant under permuting the roots. -/
theorem State.CoversExcept.perm {state : State} {cells : List Address}
    {roots roots' worklist : List Value} (hcovers : state.CoversExcept cells roots worklist)
    (hperm : roots.Perm roots') : state.CoversExcept cells roots' worklist :=
  hcovers.of_count fun _ => Nat.le_of_eq (ownedAddressCount_perm hperm).symm

/-- A covering state covers fewer roots: dropping the front `front` of the roots. -/
theorem State.CoversExcept.dropFront {state : State} {cells : List Address}
    {front roots worklist : List Value}
    (hcovers : state.CoversExcept cells (front ++ roots) worklist) :
    state.CoversExcept cells roots worklist :=
  hcovers.of_count fun address => by rw [ownedAddressCount_append]; omega

/-- The first root can be queued instead: `State.CoversExcept` sums both. -/
theorem State.CoversExcept.queue {state : State} {cells : List Address}
    {value : Value} {roots : List Value} (hcovers : state.CoversExcept cells (value :: roots) []) :
    state.CoversExcept cells roots [value] := by
  intro address object references hlookup hreferences
  have h := hcovers address object references hlookup hreferences
  simp only [ownedAddressCount_cons, ownedAddressCount_nil] at h ⊢
  omega

/-! ### Stores into a reuse cell -/

/-- Replacing the object at a reuse cell by one with the same count keeps `State.CoversExcept`:
the edges of a reuse cell are not counted. -/
theorem State.CoversExcept.replaceCell {state : State} {cells : List Address}
    {roots worklist : List Value} {cell : Address} {object replacement : HeapObject}
    (hcovers : state.CoversExcept cells roots worklist) (hcell : cell ∈ cells)
    (hlookup : state.heap cell = some object)
    (hreferences : replacement.header.references = object.header.references) :
    (state.replaceObject cell replacement).CoversExcept cells roots worklist := by
  intro address found references hfound hfoundReferences
  have hsame : (state.replaceObject cell replacement).heapOwnedCountExcept cells address =
      state.heapOwnedCountExcept cells address :=
    Heap.ownedCountUpToExcept_congr_outside (fun source hsource => by
      have hne : source ≠ cell := fun h => hsource (h ▸ hcell)
      simp [State.replaceObject, Heap.ownedContribution, Heap.insert_other _ _ _ _ hne])
      state.next
  rw [hsame]
  by_cases haddress : address = cell
  · subst haddress
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at hfound
    subst hfound
    rw [hreferences] at hfoundReferences
    exact hcovers _ object references hlookup hfoundReferences
  · have hold : state.heap address = some found := by
      simpa [State.replaceObject, Heap.insert_other _ _ _ _ haddress] using hfound
    exact hcovers address found references hold hfoundReferences

/-- Setting an object field keeps the header. -/
theorem HeapObject.withObjectField_header (object : HeapObject) (index : Nat) (value : Value) :
    (object.withObjectField index value).header = object.header := by
  unfold HeapObject.withObjectField
  split <;> rfl

/-- The stores of the fast arm of a reuse switch into the reuse cell at `cell`: `setTag` and
`oset`, in order. -/
inductive CellStores (cell : Address) : State → State → Prop where
  | nil (state : State) : CellStores cell state state
  | setTag {tag : Nat} {state middle final : State}
      (hfirst : SetTag (.heap cell) tag state middle) (hrest : CellStores cell middle final) :
      CellStores cell state final
  | objectSet {index : Nat} {value : Value} {state middle final : State}
      (hfirst : ObjectSet (.heap cell) index value state middle)
      (hrest : CellStores cell middle final) :
      CellStores cell state final

/-- The stores into a reuse cell keep `State.CoversExcept`, `next`, every other object, and the
count of the cell. -/
theorem CellStores.coversExcept {cell : Address} {state final : State} {cells : List Address}
    {roots worklist : List Value} (hstores : CellStores cell state final) (hcell : cell ∈ cells)
    (hcovers : state.CoversExcept cells roots worklist) {object : HeapObject}
    (hlookup : state.heap cell = some object) :
    final.CoversExcept cells roots worklist ∧ final.next = state.next ∧
      (∀ address, address ≠ cell → final.heap address = state.heap address) ∧
      ∃ object', final.heap cell = some object' ∧
        object'.header.references = object.header.references := by
  induction hstores generalizing object with
  | nil => exact ⟨hcovers, rfl, fun _ _ => rfl, object, hlookup, rfl⟩
  | setTag hfirst _ ih =>
      cases hfirst with
      | constructor hfound _ =>
          rw [hlookup] at hfound
          cases hfound
          obtain ⟨hcovers', hnext, hother, object', hlookup', hreferences⟩ :=
            ih (hcovers.replaceCell hcell hlookup rfl) (Heap.insert_self _ _ _)
          refine ⟨hcovers', hnext, fun address haddress => ?_, object', hlookup', hreferences⟩
          rw [hother address haddress]
          exact Heap.insert_other _ _ _ _ haddress
  | @objectSet index value _ _ _ hfirst _ ih =>
      cases hfirst with
      | constructor hfound _ _ _ =>
          rw [hlookup] at hfound
          cases hfound
          have hheader := HeapObject.withObjectField_header object index value
          obtain ⟨hcovers', hnext, hother, object', hlookup', hreferences⟩ :=
            ih (hcovers.replaceCell hcell hlookup (by rw [hheader]))
              (Heap.insert_self _ _ _)
          refine ⟨hcovers', hnext, fun address haddress => ?_, object', hlookup',
            by rw [hreferences, hheader]⟩
          rw [hother address haddress]
          exact Heap.insert_other _ _ _ _ haddress

/-- When the reuse cell at `cell`, below `next` and outside `cells`, stops being a reuse cell,
its synchronous children `children` leave the roots: the converse of
`State.CoversExcept.moveCell` for all the children. -/
theorem State.CoversExcept.releaseCell {state : State} {cells : List Address}
    {roots worklist children : List Value} {cell : Address} {object : HeapObject}
    (hcovers : state.CoversExcept (cell :: cells) (children ++ roots) worklist)
    (hlookup : state.heap cell = some object)
    (hchildren : object.payload.synchronousChildren? = some children)
    (hcell : cell < state.next) (hfresh : cell ∉ cells) :
    state.CoversExcept cells roots worklist := by
  intro address other references hother hreferences
  have hcount := hcovers address other references hother hreferences
  have hsplit :=
    Heap.ownedCountUpToExcept_cons state.heap cells cell state.next address hcell hfresh
  have hcontribution :
      state.heap.ownedContribution cell address = ownedAddressCount address children := by
    simp [Heap.ownedContribution, HeapObject.synchronousOwnedCount, hlookup, hchildren]
  unfold State.heapOwnedCountExcept at hcount ⊢
  rw [ownedAddressCount_append] at hcount
  omega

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
              simp [State.replaceObject, Heap.insert_self, hlookup]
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

/-- A synchronous release, from a covering state whose objects lie below `next` and whose reuse
cells are owned by the roots, keeps `State.CoversExcept` and every reuse cell. -/
theorem SynchronousRelease.coversExcept {worklist worklist' : List Value}
    {state state' : State} {cells : List Address} {roots : List Value}
    (hrelease : SynchronousRelease worklist state worklist' state')
    (hbelow : state.HeapBelowNext) (hcovers : state.CoversExcept cells roots worklist)
    (hcells : state.CellsOwnedBy cells roots) :
    state'.CoversExcept cells roots worklist' ∧
      ∀ cell ∈ cells, state'.heap cell = state.heap cell := by
  induction hrelease with
  | refl => exact ⟨hcovers, fun _ _ => rfl⟩
  | tail hstep _ ih =>
      obtain ⟨hcovers', hsame⟩ := hstep.coversExcept hbelow hcovers hcells
      obtain ⟨hcovers'', hsame'⟩ :=
        ih (hstep.preserves_heapBelowNext hbelow) hcovers' (hcells.congr hsame)
      exact ⟨hcovers'', fun cell hcell => (hsame' cell hcell).trans (hsame cell hcell)⟩

/-- A counted `dec` of the first root (count 1, not persistent, no known object count), from a
covering state whose objects lie below `next` and whose reuse cells are owned by the other
roots, keeps `State.CoversExcept` for the other roots, every reuse cell, `next` and
`State.HeapBelowNext`. -/
theorem State.CoversExcept.referenceDecrement {state state' : State} {cells : List Address}
    {value : Value} {roots : List Value} {check : Bool}
    (hdecrement : ReferenceDecrement value 1 check false none state state')
    (hbelow : state.HeapBelowNext) (hcovers : state.CoversExcept cells (value :: roots) [])
    (hcells : state.CellsOwnedBy cells roots) :
    state'.CoversExcept cells roots [] ∧ (∀ cell ∈ cells, state'.heap cell = state.heap cell) ∧
      state'.HeapBelowNext ∧ state'.next = state.next := by
  cases hdecrement with
  | taggedChecked =>
      exact ⟨hcovers.dropFront (front := [_]), fun _ _ => rfl, hbelow, rfl⟩
  | genericHeap _ hrelease =>
      obtain ⟨hcovers', hsame⟩ := hrelease.coversExcept hbelow hcovers.queue hcells
      exact ⟨hcovers', hsame, hrelease.preserves_heapBelowNext hbelow,
        hrelease.preserves_next⟩

/-- The counted decrements `dec v` (count 1, checked, not persistent, no known object count) of
`values`, in order. -/
inductive Decrements : List Value → State → State → Prop where
  | nil (state : State) : Decrements [] state state
  | cons {value : Value} {values : List Value} {state middle final : State}
      (hfirst : ReferenceDecrement value 1 true false none state middle)
      (hrest : Decrements values middle final) :
      Decrements (value :: values) state final

/-- The decrements of the front `values` of the roots, from a covering state whose objects lie
below `next` and whose reuse cells are owned by the other roots, keep `State.CoversExcept` for
the other roots, every reuse cell, `next` and `State.HeapBelowNext`. -/
theorem Decrements.coversExcept {values : List Value} {state final : State}
    {cells : List Address} {roots : List Value} (hdecrements : Decrements values state final)
    (hbelow : state.HeapBelowNext) (hcovers : state.CoversExcept cells (values ++ roots) [])
    (hcells : state.CellsOwnedBy cells roots) :
    final.CoversExcept cells roots [] ∧ (∀ cell ∈ cells, final.heap cell = state.heap cell) ∧
      final.HeapBelowNext ∧ final.next = state.next := by
  induction hdecrements with
  | nil => exact ⟨hcovers, fun _ _ => rfl, hbelow, rfl⟩
  | @cons value values state middle final hfirst _ ih =>
      have hcells' : state.CellsOwnedBy cells (values ++ roots) :=
        hcells.of_count fun address => by rw [ownedAddressCount_append]; omega
      obtain ⟨hcovers', hsame, hbelow', hnext⟩ :=
        State.CoversExcept.referenceDecrement hfirst hbelow hcovers hcells'
      obtain ⟨hcovers'', hsame', hbelow'', hnext'⟩ :=
        ih hbelow' hcovers' (hcells.congr hsame)
      exact ⟨hcovers'', fun cell hcell => (hsame' cell hcell).trans (hsame cell hcell),
        hbelow'', hnext'.trans hnext⟩

/-! ### Increments -/

/-- A non-persistent counted `inc` of `count` keeps the reuse cells owned by the roots with
`count` more copies of the value in front. -/
theorem State.CellsOwnedBy.increment {state state' : State} {cells : List Address}
    {roots : List Value} {value : Value} {count : Nat} {check : Bool}
    (hcells : state.CellsOwnedBy cells roots)
    (hincrement : Increment value count check false state state') :
    state'.CellsOwnedBy cells (List.replicate count value ++ roots) := by
  cases hincrement with
  | taggedChecked => exact hcells.of_count fun address => by rw [ownedAddressCount_append]; omega
  | heap hlookup =>
      rename_i object address
      intro cell hcell
      obtain ⟨found, hfound, hle⟩ := hcells cell hcell
      by_cases hsame : cell = address
      · subst hsame
        rw [hlookup] at hfound
        cases hfound
        refine ⟨_, Heap.insert_self _ _ _, fun after hafter => ?_⟩
        simp only [HeapObject.withReferences] at hafter
        obtain ⟨before, hbefore, rfl⟩ := RefCount.count?_of_increment hafter
        have hbound := hle before hbefore
        rw [ownedAddressCount_append, ownedAddressCount_replicate_heap]
        simp only [↓reduceIte]
        omega
      · refine ⟨found, ?_, fun references hreferences => ?_⟩
        · simpa [State.replaceObject, Heap.insert_other _ _ _ _ hsame] using hfound
        · have hbound := hle references hreferences
          rw [ownedAddressCount_append, ownedAddressCount_replicate_heap]
          omega

/-- The counted increments `inc v` (count 1, checked, not persistent) of `values`, in order. -/
inductive Increments : List Value → State → State → Prop where
  | nil (state : State) : Increments [] state state
  | cons {value : Value} {values : List Value} {state middle final : State}
      (hfirst : Increment value 1 true false state middle)
      (hrest : Increments values middle final) :
      Increments (value :: values) state final

/-- The increments of `values` cover `values` as roots in front, and keep `next` and
`State.HeapBelowNext`. -/
theorem Increments.coversExcept {values : List Value} {state final : State}
    {cells : List Address} {roots worklist : List Value}
    (hincrements : Increments values state final) (hbelow : state.HeapBelowNext)
    (hcovers : state.CoversExcept cells roots worklist) :
    final.CoversExcept cells (values ++ roots) worklist ∧ final.HeapBelowNext ∧
      final.next = state.next := by
  induction hincrements generalizing roots with
  | nil => exact ⟨hcovers, hbelow, rfl⟩
  | @cons value values state middle final hfirst _ ih =>
      obtain ⟨hnext, hbelow'⟩ := hfirst.heapBelowNext hbelow
      obtain ⟨hcovers', hbelow'', hnext'⟩ := ih hbelow' (hcovers.increment hfirst)
      have hperm : (values ++ List.replicate 1 value ++ roots).Perm
          (value :: values ++ roots) := by
        simp only [List.replicate_one, List.append_assoc, List.singleton_append]
        exact List.perm_middle
      rw [← List.append_assoc] at hcovers'
      exact ⟨hcovers'.perm hperm, hbelow'', hnext'.trans hnext⟩

/-- The increments of `values` keep the reuse cells owned by the roots with `values` in
front. -/
theorem Increments.cellsOwnedBy {values : List Value} {state final : State}
    {cells : List Address} {roots : List Value} (hincrements : Increments values state final)
    (hcells : state.CellsOwnedBy cells roots) :
    final.CellsOwnedBy cells (values ++ roots) := by
  induction hincrements generalizing roots with
  | nil => exact hcells
  | @cons value values state middle final hfirst _ ih =>
      have hcells' := ih (hcells.increment hfirst)
      exact hcells'.of_count fun address => by
        simp only [ownedAddressCount_append, ownedAddressCount_replicate,
          ownedAddressCount_cons]
        omega

/-! ### The two arms -/

/-- The token `.heap cell` of a cell with count 1, below `next` and outside the reuse cells
`cells`, whose synchronous children `fields` are `dropped ++ kept` up to order: `cell` becomes a
reuse cell, `dropped` and `kept` are roots in front of the token, and the reuse cells are owned by
the roots without `dropped`. -/
theorem State.CoversExcept.toReuseCell {state : State} {cells : List Address}
    {roots fields kept dropped : List Value} {cell : Address} {object : HeapObject}
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots)
    (hlookup : state.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hchildren : object.payload.synchronousChildren? = some fields)
    (hfields : fields.Perm (dropped ++ kept)) (hfresh : cell ∉ cells) :
    state.CoversExcept (cell :: cells) (dropped ++ (kept ++ .heap cell :: roots)) [] ∧
      state.CellsOwnedBy (cell :: cells) (kept ++ .heap cell :: roots) := by
  have hmoved := hcovers.moveCell hlookup hchildren (hbelow cell object hlookup) hfresh
    (List.Sublist.refl fields)
  have hperm : (fields ++ .heap cell :: roots).Perm
      (dropped ++ (kept ++ .heap cell :: roots)) := by
    rw [← List.append_assoc]
    exact hfields.append_right _
  refine ⟨hmoved.perm hperm, fun c hc => ?_⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨object, hlookup, fun references hreferences => ?_⟩
    rw [hexclusive] at hreferences
    cases hreferences
    rw [ownedAddressCount_append, ownedAddressCount_cons, Value.ownedAddressCount_heap_self]
    omega
  · exact (hcells.of_count fun address => by
      rw [ownedAddressCount_append, ownedAddressCount_cons]
      omega) c hc

/-- The fast arm of the `isShared` switch on `.heap cell` (`c = 0`, count 1), for a cell below
`next` outside the reuse cells `cells` whose synchronous children `fields` are `dropped ++ kept`
up to order. After the decrements of `dropped`, `cell` is a reuse cell, `kept` are roots in
front of the token `.heap cell`, the object at `cell` is unchanged, the reuse cells are owned by
the roots, and `next` and `State.HeapBelowNext` are kept. -/
theorem State.CoversExcept.exclusiveArm {state final : State} {cells : List Address}
    {roots fields kept dropped : List Value} {cell : Address} {object : HeapObject}
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots)
    (hlookup : state.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hchildren : object.payload.synchronousChildren? = some fields)
    (hfields : fields.Perm (dropped ++ kept)) (hfresh : cell ∉ cells)
    (hdecrements : Decrements dropped state final) :
    final.CoversExcept (cell :: cells) (kept ++ .heap cell :: roots) [] ∧
      final.CellsOwnedBy (cell :: cells) (kept ++ .heap cell :: roots) ∧
      final.heap cell = some object ∧ final.HeapBelowNext ∧ final.next = state.next := by
  obtain ⟨hmoved, hcells'⟩ :=
    hcovers.toReuseCell hbelow hcells hlookup hexclusive hchildren hfields hfresh
  obtain ⟨hcovers', hsame, hbelow', hnext⟩ := hdecrements.coversExcept hbelow hmoved hcells'
  exact ⟨hcovers', hcells'.congr hsame, (hsame cell List.mem_cons_self).trans hlookup,
    hbelow', hnext⟩

/-- The slow arm of the `isShared` switch on `.heap cell` (`c = 1`): after the increments of
`kept` and the decrement of `.heap cell`, the state covers `kept` in front of the other roots,
the reuse cells are owned by these roots, and `next` and `State.HeapBelowNext` are kept. The
count of `cell` is not constrained: when the decrement frees the object at `cell`, its fields
are released. -/
theorem State.CoversExcept.sharedArm {state middle final : State} {cells : List Address}
    {roots kept : List Value} {cell : Address}
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots)
    (hincrements : Increments kept state middle)
    (hdecrement : ReferenceDecrement (.heap cell) 1 true false none middle final) :
    final.CoversExcept cells (kept ++ roots) [] ∧ final.CellsOwnedBy cells (kept ++ roots) ∧
      final.HeapBelowNext ∧ final.next = state.next := by
  obtain ⟨hcovers', hbelow', hnext⟩ := hincrements.coversExcept hbelow hcovers
  have hcells' := hincrements.cellsOwnedBy hcells
  obtain ⟨hcovers'', hsame, hbelow'', hnext'⟩ :=
    State.CoversExcept.referenceDecrement hdecrement hbelow' (hcovers'.perm List.perm_middle)
      hcells'
  exact ⟨hcovers'', hcells'.congr hsame, hbelow'', hnext'.trans hnext⟩

/-- The state after an arm of the reuse switch that jumps with `.heap result`: the object at
`result` has count 1 and the synchronous children `args`, and the state covers `.heap result` in
front of `rest`, with the reuse cells `cells`. -/
def State.ReuseOutcome (state : State) (cells : List Address) (args rest : List Value)
    (result : Address) : Prop :=
  (∃ object, state.heap result = some object ∧
    object.header.references = .singleThreaded 1 ∧
    object.payload.synchronousChildren? = some args) ∧
  state.CoversExcept cells (.heap result :: rest) []

/-- The fast arm of the reuse switch (`f = 0`) after the fast arm of the `isShared` switch: when
the stores into the reuse cell `cell` (count 1, below `next`, outside `cells`) leave the
synchronous children `args`, which are `kept ++ stored` up to order, with `stored ++ rest` the
other roots up to order, the state is a `State.ReuseOutcome` for `.heap cell`. -/
theorem State.CoversExcept.reuseOutcome_fast {state final : State} {cells : List Address}
    {roots kept stored rest args : List Value} {cell : Address} {object object' : HeapObject}
    (hcovers : state.CoversExcept (cell :: cells) (kept ++ .heap cell :: roots) [])
    (hlookup : state.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hbelow : state.HeapBelowNext) (hfresh : cell ∉ cells)
    (hstores : CellStores cell state final)
    (hlookup' : final.heap cell = some object')
    (hchildren : object'.payload.synchronousChildren? = some args)
    (hroots : roots.Perm (stored ++ rest)) (hargs : args.Perm (kept ++ stored)) :
    final.ReuseOutcome cells args rest cell := by
  obtain ⟨hcovers', hnext, -, object'', hlookup'', hreferences⟩ :=
    hstores.coversExcept List.mem_cons_self hcovers hlookup
  rw [hlookup'] at hlookup''
  obtain rfl := Option.some.inj hlookup''
  refine ⟨⟨object', hlookup', hreferences.trans hexclusive, hchildren⟩, ?_⟩
  have hperm : (kept ++ .heap cell :: roots).Perm (args ++ .heap cell :: rest) :=
    calc (kept ++ .heap cell :: roots).Perm (.heap cell :: (kept ++ roots)) := List.perm_middle
      _ = .heap cell :: (kept ++ roots) := rfl
      (.heap cell :: (kept ++ roots)).Perm (.heap cell :: (kept ++ stored ++ rest)) := by
        rw [List.append_assoc]
        exact (hroots.append_left kept).cons _
      (.heap cell :: (kept ++ stored ++ rest)).Perm (.heap cell :: (args ++ rest)) :=
        (hargs.symm.append_right rest).cons _
      (.heap cell :: (args ++ rest)).Perm (args ++ .heap cell :: rest) := List.perm_middle.symm
  have hcell : cell < final.next := hnext ▸ hbelow cell object hlookup
  exact (hcovers'.perm hperm).releaseCell hlookup' hchildren hcell hfresh

/-- The slow arm of the reuse switch (`f = 1`) after the slow arm of the `isShared` switch: the
allocation of `info` with the object fields `args`, which are `kept ++ stored` up to order, with
`stored ++ rest` the other roots up to order, gives a `State.ReuseOutcome` for the new cell.
Requires that the new cell is not a reuse cell, that no root is `.heap state.next`, and that no
object outside `cells` has an edge into `state.next`. -/
theorem State.CoversExcept.reuseOutcome_slow {state : State} {cells : List Address}
    {roots kept stored rest args : List Value} {info : Lean.Compiler.LCNF.CtorInfo}
    (hcovers : state.CoversExcept cells (kept ++ roots) [])
    (hroots : roots.Perm (stored ++ rest)) (hargs : args.Perm (kept ++ stored))
    (hcell : state.next ∉ cells)
    (hfresh : ownedAddressCount state.next (args ++ rest) = 0)
    (hedges : state.heapOwnedCountExcept cells state.next = 0) :
    (state.allocateConstructor info args).1.ReuseOutcome cells args rest state.next := by
  have hperm : (kept ++ roots).Perm ([] ++ args ++ rest) := by
    rw [List.nil_append]
    calc (kept ++ roots).Perm (kept ++ (stored ++ rest)) := hroots.append_left kept
      _ = kept ++ stored ++ rest := (List.append_assoc _ _ _).symm
      (kept ++ stored ++ rest).Perm (args ++ rest) := hargs.symm.append_right rest
  refine ⟨⟨_, State.allocateConstructor_lookup state info args, rfl, rfl⟩, ?_⟩
  have h := State.CoversExcept.allocateConstructor (info := info) (hcovers.perm hperm) hcell
    (by simpa using hfresh) hedges
  simpa using h

/-- The two arms of the `isShared` switch on the token `.heap cell` and of the following reuse
switch, for object fields: the object at `cell` (below `next`, outside the reuse cells `cells`,
which the other roots `roots` own) has the synchronous children `dropped ++ kept` up to order,
the arguments `args` of the reuse are `kept ++ stored` up to order, and `roots` are
`stored ++ rest` up to order.

* Fast arms, with count 1 at `cell`: after the decrements of `dropped` and stores into `cell`
  that leave the children `args`, the state is a `State.ReuseOutcome` for `.heap cell`.
* Slow arms: after the increments of `kept`, the decrement of `.heap cell` and the allocation of
  `info` with `args`, the state is a `State.ReuseOutcome` for the new cell, when that cell is not
  a reuse cell, is not among `args ++ rest`, and has no edge from outside `cells`.

Both outcomes are for the same `args` and `rest`. -/
theorem State.CoversExcept.isShared_reuse {state : State} {cells : List Address}
    {roots fields kept dropped stored rest args : List Value} {cell : Address}
    {object : HeapObject} {info : Lean.Compiler.LCNF.CtorInfo}
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots)
    (hlookup : state.heap cell = some object)
    (hchildren : object.payload.synchronousChildren? = some fields)
    (hfields : fields.Perm (dropped ++ kept)) (hfresh : cell ∉ cells)
    (hroots : roots.Perm (stored ++ rest)) (hargs : args.Perm (kept ++ stored)) :
    (∀ {middle final : State} {object' : HeapObject},
      object.header.references = .singleThreaded 1 → Decrements dropped state middle →
      CellStores cell middle final → final.heap cell = some object' →
      object'.payload.synchronousChildren? = some args →
      final.ReuseOutcome cells args rest cell) ∧
    (∀ {middle final : State}, Increments kept state middle →
      ReferenceDecrement (.heap cell) 1 true false none middle final →
      final.next ∉ cells → ownedAddressCount final.next (args ++ rest) = 0 →
      final.heapOwnedCountExcept cells final.next = 0 →
      (final.allocateConstructor info args).1.ReuseOutcome cells args rest final.next) := by
  refine ⟨fun hexclusive hdecrements hstores hlookup' hchildren' => ?_,
    fun hincrements hdecrement hcell hnew hedges => ?_⟩
  · obtain ⟨hcovers', -, hlookup'', hbelow', -⟩ :=
      hcovers.exclusiveArm hbelow hcells hlookup hexclusive hchildren hfields hfresh hdecrements
    exact hcovers'.reuseOutcome_fast hlookup'' hexclusive hbelow' hfresh hstores hlookup'
      hchildren' hroots hargs
  · obtain ⟨hcovers', -, -, -⟩ := hcovers.sharedArm hbelow hcells hincrements hdecrement
    exact hcovers'.reuseOutcome_slow hroots hargs hcell hnew hedges

end LeanCodegen.Runtime
