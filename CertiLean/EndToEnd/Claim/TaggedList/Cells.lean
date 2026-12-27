/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ImageRetain
public import CertiLean.Simulation.Claim.ImageList
public import CertiLean.Runtime.Release
public import CertiLean.Source.Ownership.ReuseRun
public import CertiLean.EndToEnd.Claim.Retained.Layout

/-!
# Lists with immediate elements and explicit cell ownership

`Cells` records a spine of distinct, allocated cons cells. Each head is tagged,
each edge to a tail owns one reference, and the number of references to the root
is explicit. This is a statement about the logical heap. It does not derive a
reference count from the contents of a list or require contiguous addresses.
-/

@[expose] public section

namespace CertiLean.Source.Claim.TaggedList

open CertiLean.Runtime

/-- The empty list is an immediate zero. A nonempty list points at its first cell. -/
def root : List Address → Value
  | [] => .tagged 0
  | a :: _ => .heap a

/-- The end marker and the address of a cons cell are both object values. -/
theorem root_object (locs : List Address) : (root locs).IsObject := by
  cases locs <;> trivial

/-- A cons cell holds a tagged head and the root of the remaining spine. -/
def cell (refs head : Nat) (tail : List Address) : HeapObject :=
  { header := { references := .singleThreaded refs, tag := 1, other := 2 }
    payload := .constructor [.tagged head, root tail] [] [] }

/-- Read a list with a specified root count and exclusive interior cells.
The address list records the footprint, including the root. -/
inductive Cells {α : Type} (index : α → Nat) (s : State) : Nat → List α → List Address → Prop
  | nil {n : Nat} : Cells index s n [] []
  | cons {n : Nat} {x : α} {locs : List Address} {a : Address} {xs : List α}
      (found : s.heap a = some (cell n (index x) locs))
      (allocated : a < s.next) (apart : a ∉ locs) (tail : Cells index s 1 xs locs) :
      Cells index s n (x :: xs) (a :: locs)

variable {α : Type} {index : α → Nat} {s t : State} {n a : Nat}
  {x : α} {xs : List α} {locs : List Address}

/-- Every cell lies below the next fresh address. -/
theorem Cells.validAddress (h : Cells index s n xs locs) : ∀ a ∈ locs, a < s.next := by
  induction h with
  | nil => simp
  | cons _ allocated _ _ ih =>
    intro a m
    rcases List.mem_cons.mp m with rfl | m
    · exact allocated
    · exact ih a m

/-- Other allocations and changes outside the footprint preserve the spine. -/
theorem Cells.move (h : Cells index s n xs locs) (grows : s.next ≤ t.next)
    (same : ∀ a ∈ locs, t.heap a = s.heap a) : Cells index t n xs locs := by
  induction h with
  | nil => exact .nil
  | cons found allocated apart _ ih =>
    exact .cons ((same _ List.mem_cons_self).trans found) (Nat.lt_of_lt_of_le allocated grows)
      apart (ih (fun a m => same a (List.mem_cons_of_mem _ m)))

/-- Replacing any cell outside the footprint is safe, even in the same heap. -/
theorem Cells.replace (h : Cells index s n xs locs) (apart : a ∉ locs) (o : HeapObject) :
    Cells index (s.replaceObject a o) n xs locs :=
  h.move (Nat.le_refl _) (fun _ mem =>
    Heap.insert_other _ _ _ _ (fun eq => apart (eq ▸ mem)))

/-- Recover the usual representation of a Lean list, forgetting its addresses and counts. -/
theorem Cells.read {inj : ∀ a b, index a = index b → a = b}
    (h : Cells index s n xs locs) :
    Image.read? (xs.length + 1) s (root locs) =
      some ((Encoding.tagged index inj).list.image xs) := by
  induction h with
  | nil => rfl
  | @cons n x locs a xs found _ _ _ ih =>
    change Image.read? ((xs.length + 1) + 1) s (.heap a) = _
    rw [Image.read?.eq_3, found]
    simp only [cell, Image.readAll, ih, Image.read?.eq_2]
    rfl

/-- Preserve each old address outside a set of input cells. The result also
records that the runtime's allocation frontier never moves backwards. -/
structure Frame (s t : State) (locs : List Address) : Prop where
  grows : s.next ≤ t.next
  same : ∀ a, a < s.next → a ∉ locs → t.heap a = s.heap a

/-- Addresses in a result come from the input cells or from new allocations. -/
def Within (s : State) (input output : List Address) : Prop :=
  ∀ a ∈ output, a ∈ input ∨ s.next ≤ a

/-- Allocate a fresh list cell at the current frontier. -/
def push (s : State) (head : Nat) (locs : List Address) : State :=
  (s.allocate (cell 1 head locs)).1

/-- Adding a new cell does not disturb the represented tail. -/
theorem Cells.push (h : Cells index s 1 xs locs) (x : α) :
    Cells index (TaggedList.push s (index x) locs) 1 (x :: xs) (s.next :: locs) := by
  refine .cons (Heap.insert_self ..) (Nat.lt_succ_self _)
    (fun m => Nat.lt_irrefl _ (h.validAddress _ m)) ?_
  exact h.move (Nat.le_succ _) (fun a m => Heap.insert_other _ _ _ _ (Nat.ne_of_lt (h.validAddress _ m)))

/-- Reusing a detached cell updates both object fields without allocating. -/
theorem Cells.reuse (h : Cells index s 1 xs locs) (x : α) (below : a < s.next)
    (apart : a ∉ locs) :
    Cells index (s.replaceObject a (cell 1 (index x) locs)) 1 (x :: xs) (a :: locs) :=
  .cons (Heap.insert_self ..) below apart (h.replace apart _)

/-- Change the reference count of a list root, leaving the empty list alone. -/
def setRoot (s : State) (n : Nat) (locs : List Address) : State :=
  match locs with
  | [] => s
  | a :: _ =>
    match s.heap a with
    | some obj => s.replaceObject a (obj.withReferences (.singleThreaded n))
    | none => s

/-- Changing the count never allocates. -/
@[simp] theorem setRoot_next (s : State) (n : Nat) (locs : List Address) :
    (setRoot s n locs).next = s.next := by
  unfold setRoot
  split <;> first | rfl | split <;> rfl

/-- No other old address is affected by the root count. -/
theorem setRoot_other (s : State) (n : Nat) (apart : a ∉ locs) :
    (setRoot s n locs).heap a = s.heap a := by
  cases locs with
  | nil => rfl
  | cons b rest =>
    rw [setRoot]
    split
    · exact Heap.insert_other _ _ _ _ (fun eq => apart (eq.symm ▸ List.mem_cons_self))
    · rfl

/-- The new count characterizes the represented list in the updated heap. -/
theorem Cells.setRoot (h : Cells index s n xs locs) (k : Nat) :
    Cells index (TaggedList.setRoot s k locs) k xs locs := by
  cases h with
  | nil => exact .nil
  | cons found below apart tail =>
    rw [TaggedList.setRoot, found]
    exact .cons (Heap.insert_self ..) below apart (tail.replace apart _)

/-- Taking a second reference increments the root, with a checked no-op at nil. -/
theorem Cells.inc (h : Cells index s 1 xs locs) :
    Increment (root locs) 1 true false s (TaggedList.setRoot s 2 locs) := by
  cases h with
  | nil => exact .taggedChecked ..
  | cons found _ _ _ =>
    rw [TaggedList.setRoot, found]
    exact .heap found

/-- Dropping the second reference never frees a cell. -/
theorem Cells.sharedRelease (h : Cells index s 2 xs locs) :
    SynchronousRelease [root locs] s [] (TaggedList.setRoot s 1 locs) := by
  cases h with
  | nil => exact .tail (.tagged ..) (.refl ..)
  | cons found _ _ _ =>
    rw [TaggedList.setRoot, found]
    exact .tail (.nonfinal found rfl) (.refl ..)

variable {u : State} {addr head : Nat} {out : List Address}

/-- A frame may be followed by an operation on the result cells when
those are original cells or fresh allocations. -/
theorem Frame.trans (first : Frame s t locs) (contained : Within s locs out)
    (second : Frame t u out) : Frame s u locs := by
  refine ⟨Nat.le_trans first.grows second.grows, ?_⟩
  intro a below outside
  have apart : a ∉ out := by
    intro mem
    exact (contained a mem).elim outside (Nat.not_le_of_lt below)
  exact (second.same a (Nat.lt_of_lt_of_le below first.grows) apart).trans
    (first.same a below outside)

/-- A shared cons whose tail was retained loses one reference. The original
cons and the recursive call now both own the tail. -/
theorem Cells.shared (tail : Cells index s 1 xs locs) (found : s.heap addr = some (cell 2 head locs))
    (apart : addr ∉ locs) :
    ∃ t, SynchronousRelease [.heap addr] (TaggedList.setRoot s 2 locs) [] t ∧
      t.heap addr = some (cell 1 head locs) ∧ Cells index t 2 xs locs ∧
      t.next = s.next ∧ Frame s t (addr :: locs) := by
  let raised := TaggedList.setRoot s 2 locs
  have still : raised.heap addr = some (cell 2 head locs) := (setRoot_other _ _ apart).trans found
  have next : raised.next = s.next := setRoot_next ..
  refine ⟨raised.replaceObject addr (cell 1 head locs),
    .tail (.nonfinal still rfl) (.refl ..), Heap.insert_self ..,
    (tail.setRoot 2).replace apart _, next, Nat.le_of_eq next.symm, ?_⟩
  intro b _ disjoint
  simp only [List.mem_cons, not_or] at disjoint
  exact (Heap.insert_other _ _ _ _ disjoint.1).trans (setRoot_other _ _ disjoint.2)

/-- Drop an exclusive cons after retaining its tail. The runtime releases
and clears each of the two fields before erasing the cons itself. -/
theorem Cells.exclusive (tail : Cells index s 1 xs locs)
    (found : s.heap addr = some (cell 1 head locs)) (apart : addr ∉ locs) :
    ∃ t, ReferenceDecrement (.heap addr) 1 false false (some 2)
        (TaggedList.setRoot s 2 locs) t ∧
      Cells index t 1 xs locs ∧ t.next = s.next ∧ Frame s t (addr :: locs) := by
  let raised := TaggedList.setRoot s 2 locs
  let cleared := raised.replaceObject addr (cell 1 0 locs)
  let dropped := TaggedList.setRoot cleared 1 locs
  let wiped := dropped.replaceObject addr (cell 1 0 [])
  have still : raised.heap addr = some (cell 1 head locs) := (setRoot_other _ _ apart).trans found
  have ready : cleared.heap addr = some (cell 1 0 locs) := Heap.insert_self ..
  have survived : dropped.heap addr = some (cell 1 0 locs) := (setRoot_other _ _ apart).trans ready
  have shared : Cells index cleared 2 xs locs := (tail.setRoot 2).replace apart _
  have next : (wiped.eraseObject addr).next = s.next := by
    change dropped.next = s.next
    simp [dropped, cleared, State.replaceObject, raised]
  refine ⟨wiped.eraseObject addr, ?_, ?_, next, Nat.le_of_eq next.symm, ?_⟩
  · refine .knownExclusive rfl still rfl rfl (Nat.le_refl 2) ?_
    refine .succ (middle := cleared) (.intro still rfl rfl
      (.tail (.tagged ..) (.refl ..)) still rfl rfl) ?_
    exact .succ (.intro ready rfl rfl shared.sharedRelease survived rfl rfl) (.zero ..)
  · have before : Cells index wiped 1 xs locs :=
      (shared.setRoot 1).replace apart _
    exact before.move (Nat.le_refl _) (fun _ mem =>
      Heap.erase_other _ _ _ (fun eq => apart (eq ▸ mem)))
  · intro b _ disjoint
    simp only [List.mem_cons, not_or] at disjoint
    exact (Heap.erase_other _ _ _ disjoint.1).trans
      ((Heap.insert_other _ _ _ _ disjoint.1).trans ((setRoot_other _ _ disjoint.2).trans
        ((Heap.insert_other _ _ _ _ disjoint.1).trans (setRoot_other _ _ disjoint.2))))

/-- Releasing a whole exclusive list terminates and preserves every address
outside the list, including any separate result list. -/
theorem Cells.release (h : Cells index s 1 xs locs) :
    ∃ t, SynchronousRelease [root locs] s [] t ∧ Frame s t locs := by
  induction xs generalizing locs s with
  | nil =>
    cases h
    exact ⟨_, .tail (.tagged ..) (.refl ..), Nat.le_refl _, fun _ _ _ => rfl⟩
  | cons x xs ih =>
    cases h with
    | @cons _ _ rest a _ found _ apart tail =>
      have restCells : Cells index (s.eraseObject a) 1 xs rest :=
        tail.move (Nat.le_refl _) (fun _ mem =>
          Heap.erase_other _ _ _ (fun eq => apart (eq ▸ mem)))
      obtain ⟨t, run, frame⟩ := ih restCells
      refine ⟨t, .tail (.final found .singleThreaded rfl)
        (.tail (.tagged ..) run), frame.grows, ?_⟩
      intro b le disjoint
      simp only [List.mem_cons, not_or] at disjoint
      exact (frame.same b le disjoint.2).trans (Heap.erase_other _ _ _ disjoint.1)

/-- Building the constructor tree allocates an owned list in any starting state. -/
theorem cells_layout {inj : ∀ a b, index a = index b → a = b} (s : State) (xs : List α) :
    let image := (Encoding.tagged index inj).list.image xs
    ∃ locs, Cells index (image.tree.layout s).1 1 xs locs ∧ (image.tree.layout s).2 = root locs := by
  change ∃ locs, Cells index ((Encoding.listImage (fun x => .tagged (index x)) xs).tree.layout s).1
      1 xs locs ∧ ((Encoding.listImage (fun x => .tagged (index x)) xs).tree.layout s).2 = root locs
  induction xs with
  | nil =>
    simp only [Encoding.listImage, Image.tree, ArgumentTree.layout]
    exact ⟨[], .nil, rfl⟩
  | cons x xs ih =>
    obtain ⟨rest, cells, value⟩ := ih
    rw [Encoding.listImage, Image.tree]
    simp only [List.map_cons, List.map_nil, ArgumentTree.layout, ArgumentTree.layoutAll,
      Image.tree, value]
    exact ⟨_, cells.push x, rfl⟩

end CertiLean.Source.Claim.TaggedList
