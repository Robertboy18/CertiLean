/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Claim.ArrayToList
import CertiLean.Contract.Array.Replicate
import CertiLean.Source.Claim.ArrayToListStep

section

/-!
# Boxed arrays for `lean_array_to_list`

An instance of the array premise `BoxedArray` of `ArrayToListRuntimeLayer.holds_of_externalCall`:
the array that the model of `lean_mk_array` (`arrayReplicate_model`) makes from a size and a boxed
element below the small-`Nat` bound holds the boxed entries `List.replicate size k`, for every
memory, size and element.
-/

namespace CertiLeanTest.Source.ArrayToList

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.Source.Claim

/-- **Boxed arrays from the array representation.** An array that represents the boxes
`lean_box(k)` of the entries of `ks` by `arrayRep valueRep` holds the boxed entries `ks`, for every
list of entries below the small-`Nat` bound and every memory. -/
theorem boxedArray_of_arrayRep {memory : Memory.State} {block : Block} {ks : List Nat}
    (rep : (arrayRep valueRep).holds memory (ks.map fun k => .long (taggedWord k))
      (.pointer block Offset.zero))
    (small : ∀ k ∈ ks, k < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64) :
    BoxedArray memory block ks := by
  obtain ⟨_, capacity, elements, same, fields, length, slots, all⟩ := rep
  cases same
  have equal : elements = ks.map fun k => .long (taggedWord k) :=
    List.ext_getElem length fun i h h' => all i h' h
  rw [List.length_map] at fields
  exact ⟨⟨capacity, fields⟩, equal ▸ slots, small⟩

/-- The array of `lean_mk_array(lean_box(size), lean_box(k))` in its model holds the boxed
entries `List.replicate size k`. -/
theorem replicate_boxedArray (memory : Memory.State) {size k : Nat}
    (small : size < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (smallK : k < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (fits : arrayDataOffset + 8 * size < UInt64.size) :
    ∃ finalMemory, BoxedArray finalMemory memory.nextBlock (List.replicate size k) := by
  obtain ⟨finalMemory, -, -, rep, -⟩ := arrayReplicate_model memory small smallK fits
  exact ⟨finalMemory, boxedArray_of_arrayRep (by rwa [List.map_replicate])
    fun _ member => (List.eq_of_mem_replicate member) ▸ smallK⟩

end CertiLeanTest.Source.ArrayToList

end

section

/-!
# A run of the source step of `Array.toList`

One example (not every program): the array `#[b, lean_box(5)]` at address 1, with the count 1, of
a constructor `b` at address 0 with the count 1. The call `Array.toList` at `Source.Model.prims`
with the table of `Array.toList` (`call_prims`) increments `b` to the count 2, allocates the cells
at the addresses 2 (of `lean_box(5)` and `lean_box(0)`) and 3 (of `b` and the cell 2), frees the
array and lowers the count of `b` back to 1; the result is the list of the elements after the
cells (`ConsCells.cells`) and after the release (`Step.list`, the start state has present
children), and the step is the only one (`Step.unique`). The cells exist (`ConsCells.exists`,
the elements are present).
-/

namespace CertiLeanTest.Source.ArrayToListStep

open CertiLean.Runtime CertiLean.Source.Model CertiLean.Source.Model.ArrayToList
open CertiLean.Source.Ownership.Invariant (ChildrenPresent)

/-- The constructor `b`: tag 0, no fields, the count 1. -/
def box : HeapObject :=
  { header := { references := .singleThreaded 1, tag := 0, other := 0 },
    payload := .constructor [] [] [] }

/-- The array `#[b, lean_box(5)]` with the count 1. -/
def array : HeapObject :=
  { header := { references := .singleThreaded 1, tag := 0, other := 0 },
    payload := .array 2 2 [.heap 0, .tagged 5] }

/-- `b` at 0 and the array at 1. -/
def start : State := ((State.empty.allocate box).1.allocate array).1

theorem inv : Inv start :=
  State.allocate_heapBelowNext _ _ (State.allocate_heapBelowNext _ _ fun _ _ found => nomatch found)

/-- The state after the cells: `b` at the count 2, the cells at 2 and 3. -/
def afterCells : State :=
  (((start.allocateConstructor consInfo [.tagged 5, .tagged 0]).1.replaceObject 0
    (box.withReferences (.singleThreaded 2))).allocateConstructor consInfo [.heap 0, .heap 2]).1

/-- The state after the release: the array freed, `b` back at the count 1. -/
def final : State :=
  (afterCells.eraseObject 1).replaceObject 0
    ((box.withReferences (.singleThreaded 2)).withReferences (.singleThreaded 1))

/-- The cells of the run. -/
theorem cells : ConsCells [.heap 0, .tagged 5] start afterCells (.heap 3) :=
  .cons (.cons (.nil _) (.taggedChecked 5 1 _)) (.heap rfl)

/-- The step of the run, ending with `b` at the count 1 and the two cells. -/
theorem step : Step [.tagged 0, .heap 1] start final (.heap 3) :=
  ⟨_, 1, array, 2, 2, _, _, rfl, rfl, rfl, cells,
    .tail (.final rfl .singleThreaded rfl) (.tail (.nonfinal rfl rfl)
      (.tail (.tagged 5 [] _) (.refl _ _)))⟩

/-- The call of `Array.toList` at the source model with the table. -/
theorem call : (prims.withTable table).call ``Array.toList [.tagged 0, .heap 1] start final
    (.heap 3) :=
  call_prims.mpr step

/-- Every step of this call is the one above. -/
theorem only {s' : State} {r : Value} (other : Step [.tagged 0, .heap 1] start s' r) :
    r = .heap 3 :=
  (other.unique step).2

/-- The result is the list of the elements in the state after the cells. -/
theorem list : ListCells afterCells [.heap 0, .tagged 5] (.heap 3) := cells.cells inv

/-- The objects of the start state have present children. -/
theorem children : ChildrenPresent start := by
  intro b o found
  by_cases one : b = 1
  · subst one
    have here : start.heap 1 = some array := rfl
    rw [here] at found
    cases found
    refine ⟨_, rfl, fun v member => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact rfl
    · trivial
  · by_cases zero : b = 0
    · subst zero
      have here : start.heap 0 = some box := rfl
      rw [here] at found
      cases found
      exact ⟨_, rfl, fun _ member => nomatch member⟩
    · simp [start, State.allocate, Heap.insert, State.empty, Heap.empty, one, zero] at found

/-- The result after the release is the list of the elements. -/
theorem result : ListCells final [.heap 0, .tagged 5] (.heap 3) :=
  Step.list inv children step rfl rfl

/-- The cells exist from the start state. -/
theorem exist : ∃ s' r, ConsCells [.heap 0, .tagged 5] start s' r :=
  ConsCells.exists fun v member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact rfl
    · trivial

end CertiLeanTest.Source.ArrayToListStep

end
