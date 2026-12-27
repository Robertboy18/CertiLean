/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Claim.Fresh
public import CertiLean.Source.Claim.Image

/-!
# The list layout as an object image

`List B` by an encoding of `B` (`Encoding.list`): `[]` is the tagged value `lean_box(0)` and
`a :: l` is a constructor object with tag `1` whose object field `0` holds the image of `a` and
whose object field `1` holds the image of `l`. This is the layout of `List.nil` and `List.cons`,
so of the result of `String.toList` (`lean_string_data`, with `Encoding.char`) and of the list
arguments of `List.head?`, `List.getLast?` and `List.all`. Unlike the instances of
`CertiLean/Source/Claim/Image.lean` an image of a list has no bound on its depth, which
`MemRep.image` takes by its existential depth: a cell holds its element and its tail one depth
below its own (`Image.Holds`, `Image.read?`), so a list of length `k` whose element images are
held at the depth `d` (at least `1`) is held from the depth `k + d` on. For tagged elements
(`d = 1`, the boxed elements of `HeapImage.ofList`) that is `k + 1` (`Image.read_ofList`); deeper
elements need more: `[some 'a']` by `Encoding.list (Encoding.option Encoding.char)` is held from
the depth `3` on.

* `Encoding.listImage`: the image of a list by the images of its elements;
* `Encoding.list`: the encoding, with the proof (by induction on the list) that a Clight value in
  a memory holds the images of at most one list;
* `HeapImage.sourceFrom_heap_below`, `HeapImage.sourceFrom_heap_add` (every heap image):
  allocating a heap image from a source state keeps every address below its frontier and puts
  object `j` at the frontier plus `j`;
* `HeapImage.ofList index l`: the cons cells of a list `l` of boxed elements (`lean_box (index a)`)
  as a heap image, the cell of the last element first, so that the tail of each cell is the cell
  allocated before it (`HeapImage.listTail`); `HeapImage.ofList_wellFormed`;
* `Image.read_ofList`: in the source state of `HeapImage.ofList index l` the value of the list
  reads back as the image of `l`, at the depth `l.length + 1`;
* `Encoding.list_holds_ofList` (**every list in memory**): for every list of elements below the
  small-`Nat` bound and every initial memory, the memory of `HeapImage.ofList index l` holds the
  image of `l` by `Encoding.list (Encoding.tagged index _)` at the value of the list (the pointer
  to its last allocated cell, or `lean_box(0)` for `[]`), by `HeapImage.exists_stateRelation` and
  the transport `image_transports`;
* `HeapImage.preservesExistingBlocks_target` (every heap image): its memory preserves every block of
  the initial memory; `HeapImage.fresh_target`: every object pointer of the image names a block
  that is not valid in the initial memory, is valid in the memory of the image and has the
  reference count 1 there (from `HeapImage.load_count_storeObjectFields` and
  `HeapImage.fresh_targetFrom`); `HeapImage.listTail_target_mem`: the value of every nonempty list
  is one of these pointers;
* `Image.Holds.preservesExistingBlocks` (every image, every encoding): a memory that preserves every
  block of a memory holds every image that it holds; `MemRep.image_holds_of_preserves`;
* `Encoding.list_fresh_ofList` (**every nonempty list**): the value of the list in the memory of
  its heap image is a fresh list (`MemRep.Fresh`, `CertiLean/Simulation/Claim/Fresh.lean`), the
  result relation of a call that returns a new list.

Proof scope: none by itself; an output representation and a result relation of total correctness.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The image of a list by the images `image` of its elements: `[]` as `lean_box(0)`, `a :: l` as
a constructor object with tag `1` and the object fields `image a` and the image of `l`. -/
def Encoding.listImage {B : Type} (image : B → Image) : List B → Image
  | [] => .tagged 0
  | a :: l => .ctor 1 [image a, listImage image l]

/-- `List B` by an encoding of `B`: `[]` as `lean_box(0)`, `a :: l` as a constructor object with
tag `1` whose object fields hold the images of `a` and of `l` (`Encoding.listImage`). A Clight
value holds the images of at most one list: by induction on the list, a tagged value is never a
constructor object (`Image.Holds.tagged_ctor`), and two constructor images held by one value have
their fields held by one value (`Image.Holds.ctor_ctor`), at the depths one below. -/
def Encoding.list {B : Type} (E : Encoding B) : Encoding (List B) where
  image := listImage E.image
  functional projectionIds n n' memory l l' v h h' := by
    induction l generalizing l' n n' v with
    | nil =>
      cases l' with
      | nil => rfl
      | cons _ _ =>
        obtain ⟨m, rfl⟩ := h.pos
        obtain ⟨m', rfl⟩ := h'.pos
        exact (Image.Holds.tagged_ctor h h').elim
    | cons a l ih =>
      cases l' with
      | nil =>
        obtain ⟨m, rfl⟩ := h.pos
        obtain ⟨m', rfl⟩ := h'.pos
        exact (Image.Holds.tagged_ctor h' h).elim
      | cons a' l' =>
        obtain ⟨m, rfl⟩ := h.pos
        obtain ⟨m', rfl⟩ := h'.pos
        obtain ⟨-, fields⟩ := Image.Holds.ctor_ctor h h'
        obtain ⟨_, head, head'⟩ := fields 0 _ _ rfl rfl
        obtain ⟨_, tail, tail'⟩ := fields 1 _ _ rfl rfl
        rw [E.functional projectionIds m m' memory a a' _ head head', ih m m' l' _ tail tail']

end CertiLean.Source.Claim

/-! ## Lists in a heap image -/

namespace CertiLean.CompCert.V318.Concrete.Runtime.HeapImage

/-- Allocating a heap image from `state` keeps the heap at every address below the frontier of
`state`. -/
theorem sourceFrom_heap_below (state : CertiLean.Runtime.State) (image : HeapImage)
    (address : CertiLean.Runtime.Address) (below : address < state.next) :
    (sourceFrom state image).heap address = state.heap address := by
  induction image generalizing state with
  | nil => rfl
  | cons object rest ih =>
    rw [sourceFrom, ih _ (Nat.lt_succ_of_lt below)]
    exact CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ (Nat.ne_of_lt below)

/-- Allocating a heap image from `state` puts its object `j` at the address `state.next + j`, as
its source object (`ConstructorImage.sourceObject`) with the source values of its object fields. -/
theorem sourceFrom_heap_add (state : CertiLean.Runtime.State) (image : HeapImage) (j : Nat)
    (lt : j < image.length) :
    (sourceFrom state image).heap (state.next + j) =
      some (image[j].sourceObject (image[j].objectFields.map ImageValue.source)) := by
  induction image generalizing state j with
  | nil => cases lt
  | cons object rest ih =>
    rw [sourceFrom]
    cases j with
    | zero =>
      rw [Nat.add_zero, sourceFrom_heap_below _ _ _ (Nat.lt_succ_self state.next)]
      exact CertiLean.Runtime.State.allocate_lookup state
        (object.sourceObject (object.objectFields.map ImageValue.source))
    | succ j =>
      have next : (state.allocate (object.sourceObject
          (object.objectFields.map ImageValue.source))).1.next = state.next + 1 := rfl
      have := ih (state.allocate (object.sourceObject
        (object.objectFields.map ImageValue.source))).1 j
        (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using lt)
      rw [next, Nat.add_assoc, Nat.add_comm 1 j] at this
      exact this

/-- The tail field of the cons cell of image index `i` of a list whose cells are allocated from
its last element: `[]` (`lean_box(0)`) for the cell `0`, the cell `i - 1` otherwise. At
`i = l.length` it is the value of the whole list. -/
def listTail : Nat → ImageValue
  | 0 => .tagged 0
  | i + 1 => .ref i

/-- The cons cells (tag `1`, the fields `lean_box (index a)` and the tail) of the elements `r` at
the image indices from `i` on, the tail of each cell being `listTail` of its index. -/
def listCells {B : Type} (index : B → Nat) : Nat → List B → HeapImage
  | _, [] => []
  | i, a :: r => ⟨1, [.tagged (index a), listTail i], [], []⟩ :: listCells index (i + 1) r

/-- The heap image of the list `l` with the boxed elements `lean_box (index a)`: its cons cells
from the last element to the first (`listCells index 0 l.reverse`), so the tail of each cell is
the cell allocated before it, and the value of the list is `listTail l.length`. -/
def ofList {B : Type} (index : B → Nat) (l : List B) : HeapImage :=
  listCells index 0 l.reverse

/-- There is one cell per element. -/
theorem length_listCells {B : Type} (index : B → Nat) (i : Nat) (r : List B) :
    (listCells index i r).length = r.length := by
  induction r generalizing i with
  | nil => rfl
  | cons a r ih => simp only [listCells, List.length_cons, ih]

/-- The cell `j` of `listCells index i r` is the cons cell of `r[j]` with the tail
`listTail (i + j)`. -/
theorem getElem_listCells {B : Type} (index : B → Nat) (i : Nat) (r : List B) (j : Nat)
    (lt : j < (listCells index i r).length) :
    (listCells index i r)[j] =
      ⟨1, [.tagged (index (r[j]'(by rwa [length_listCells] at lt))), listTail (i + j)], [],
        []⟩ := by
  induction r generalizing i j with
  | nil => cases lt
  | cons a r ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [listCells, List.getElem_cons_succ]
      rw [ih (i + 1) j]
      simp only [Nat.add_assoc, Nat.add_comm 1 j]

/-- The cells of elements below the small-`Nat` bound from the image index `i` on are well-formed
after `i` other objects: tag `1`, two fields, and the tail of cell `i` names `[]` or the cell
`i - 1`. -/
theorem wellFormedFrom_listCells {B : Type} (index : B → Nat) (r : List B)
    (bound : ∀ a ∈ r,
      index a < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (i : Nat) : WellFormedFrom i (listCells index i r) := by
  induction r generalizing i with
  | nil => trivial
  | cons a r ih =>
    refine ⟨⟨(by decide : 1 ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag),
      (by decide : 2 < CertiLean.RuntimeLimits.lean64.maxCtorFields), ?_,
      (by decide : 0 < CertiLean.RuntimeLimits.lean64.maxCtorScalarBytes)⟩,
      ih (fun a member => bound a (.tail _ member)) (i + 1)⟩
    intro value member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact bound a (.head _)
    · cases i with
      | zero => exact Nat.two_pow_pos _
      | succ i => exact Nat.lt_succ_self i

/-- The heap image of a list of elements below the small-`Nat` bound is well-formed, and the value
of the list is well-formed among its cells. -/
theorem ofList_wellFormed {B : Type} (index : B → Nat) (l : List B)
    (bound : ∀ a ∈ l,
      index a < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64) :
    (ofList index l).WellFormed ∧ (listTail l.length).WellFormed (ofList index l).length := by
  refine ⟨wellFormedFrom_listCells index l.reverse
    (fun a member => bound a (List.mem_reverse.mp member)) 0, ?_⟩
  rw [ofList, length_listCells, List.length_reverse]
  cases l.length with
  | zero => exact Nat.two_pow_pos _
  | succ k => exact Nat.lt_succ_self k

/-- The field stores of `storeObjectFields block` (at the offsets `8 + 8 * j`) keep the 32-bit
reference count at offset 0 of `block`. -/
theorem load_count_storeObjectFields {block : Block} :
    ∀ (start : Nat) (values : List Value) (memory : Memory.State),
      (storeObjectFields block start values memory).load .int32 block 0 =
        memory.load .int32 block 0
  | _, [], _ => rfl
  | start, value :: values, memory => by
      show (storeObjectFields block (start + 1) values
        ((memory.store .int64 block (Int.ofNat (8 + 8 * start)) value).getD memory)).load
          .int32 block 0 = _
      rw [load_count_storeObjectFields (start + 1) values]
      cases stored : memory.store .int64 block (Int.ofNat (8 + 8 * start)) value with
      | none => rfl
      | some later =>
          exact Memory.State.load_store_other_same_block stored
            (by right; simp [Memory.chunkSize]; omega)

/-- The stores of `place` (at offsets from 8 on) keep the 32-bit reference count at offset 0 of
the block of the object that `allocate` writes. -/
theorem load_count_place (object : ConstructorImage) (objects : List Value)
    (memory : Memory.State) :
    (object.place objects memory).load .int32 memory.nextBlock 0 =
      (object.allocate memory).load .int32 memory.nextBlock 0 := by
  show (object.place objects memory).load .int32 memory.nextBlock (Int.ofNat 0) = _
  rw [ConstructorImage.place,
    load_storeSlots_below _ _ _ (fun index inside => by simp [Memory.chunkSize]; omega)]
  show (storeObjectFields _ _ _ _).load .int32 memory.nextBlock 0 = _
  rw [load_count_storeObjectFields, load_count_storeObjectFields]

/-- Building `image` from `memory` preserves every block of `memory`. -/
theorem preservesExistingBlocks_targetFrom :
    ∀ (image : HeapImage) (memory : Memory.State) (objects : List Value),
      memory.PreservesExistingBlocks (targetFrom memory objects image).1
  | [], memory, _ => Memory.State.PreservesExistingBlocks.refl memory
  | object :: rest, memory, objects =>
      (object.preservesExistingBlocks_place objects memory).trans
        (preservesExistingBlocks_targetFrom rest _ _)

/-- **The memory of every heap image preserves every block of the initial memory.** -/
theorem preservesExistingBlocks_target (image : HeapImage) (initialMemory : Memory.State) :
    initialMemory.PreservesExistingBlocks (image.target initialMemory).1 :=
  preservesExistingBlocks_targetFrom image initialMemory []

/-- Every pointer that `targetFrom memory objects image` returns names a block that is not valid
in `earlier`, is valid in the memory it returns and has the reference count 1 there, when every
pointer of `objects` does in `memory` and the frontier of `memory` is not below that of
`earlier`. -/
theorem fresh_targetFrom (earlier : Memory.State) :
    ∀ (image : HeapImage) (memory : Memory.State) (objects : List Value),
      earlier.nextBlock.toNat ≤ memory.nextBlock.toNat →
      (∀ value ∈ objects, ∃ block, value = .pointer block Offset.zero ∧
        ¬ earlier.validBlock block ∧ memory.validBlock block ∧
        memory.load .int32 block 0 = some (.int Word32.one)) →
      ∀ value ∈ (targetFrom memory objects image).2, ∃ block,
        value = .pointer block Offset.zero ∧ ¬ earlier.validBlock block ∧
          (targetFrom memory objects image).1.validBlock block ∧
          (targetFrom memory objects image).1.load .int32 block 0 = some (.int Word32.one)
  | [], _, _, _, objectsFresh => objectsFresh
  | object :: rest, memory, objects, frontier, objectsFresh => by
      have transition := ConstructorImage.allocate_transition object memory
      have preservation := object.preservesExistingBlocks_place objects memory
      refine fresh_targetFrom earlier rest _ _
        (Nat.le_trans frontier preservation.frontierMonotone) ?_
      intro value member
      rcases List.mem_append.mp member with old | new
      · obtain ⟨block, rfl, notEarlier, valid, counted⟩ := objectsFresh value old
        exact ⟨block, rfl, notEarlier, preservation.validBlock valid,
          (preservation.load valid .int32 0).symm.trans counted⟩
      · obtain rfl := List.mem_singleton.mp new
        refine ⟨memory.nextBlock, rfl, ?_, ?_, ?_⟩
        · unfold Memory.State.validBlock
          exact Nat.not_lt.mpr frontier
        · unfold Memory.State.validBlock
          rw [ConstructorImage.nextBlock_place]
          exact transition.validBlock
        · rw [load_count_place]
          exact transition.referenceCountRead

/-- **Every object of a heap image is fresh**: every pointer of the image target names a block
that is not valid in the initial memory, is valid in the memory of the image and has the
reference count 1 there. -/
theorem fresh_target (image : HeapImage) (initialMemory : Memory.State) :
    ∀ value ∈ (image.target initialMemory).2, ∃ block,
      value = .pointer block Offset.zero ∧ ¬ initialMemory.validBlock block ∧
        (image.target initialMemory).1.validBlock block ∧
        (image.target initialMemory).1.load .int32 block 0 = some (.int Word32.one) :=
  fresh_targetFrom initialMemory image initialMemory [] (Nat.le_refl _) (by simp)

/-- For every nonempty list, the value of the list in its heap image is one of the object pointers
of the image (the last one, the head cell). -/
theorem listTail_target_mem {B : Type} (index : B → Nat) (l : List B) (nonempty : l ≠ [])
    (initialMemory : Memory.State) :
    (listTail l.length).target ((ofList index l).target initialMemory).2 ∈
      ((ofList index l).target initialMemory).2 := by
  obtain ⟨k, length⟩ : ∃ k, l.length = k + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (fun zero => nonempty (List.length_eq_zero_iff.mp zero))
  have lt : k < ((ofList index l).target initialMemory).2.length := by
    rw [length_target, ofList, length_listCells, List.length_reverse, length]
    exact Nat.lt_succ_self k
  rw [length]
  show ((ofList index l).target initialMemory).2[k]?.getD .undefined ∈ _
  rw [List.getElem?_eq_getElem lt, Option.getD_some]
  exact List.getElem_mem lt

end CertiLean.CompCert.V318.Concrete.Runtime.HeapImage

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **The value of a list reads back from its heap image.** In the source state of
`HeapImage.ofList index l`, the value of the list (`HeapImage.listTail l.length`) has the image of
`l` by the boxed elements `lean_box (index a)`, at the depth `l.length + 1`: by induction on the
cells, the cell `j` holds the last `j + 1` elements. -/
theorem Image.read_ofList {B : Type} (index : B → Nat) (l : List B) :
    Image.read? (l.length + 1) (HeapImage.ofList index l).source
        (HeapImage.listTail l.length).source =
      some (Encoding.listImage (fun a => .tagged (index a)) l) := by
  suffices cells : ∀ j, j ≤ l.reverse.length →
      Image.read? (j + 1) (HeapImage.ofList index l).source (HeapImage.listTail j).source =
        some (Encoding.listImage (fun a => .tagged (index a)) (l.reverse.take j).reverse) by
    have := cells l.length (by rw [List.length_reverse]; exact Nat.le_refl _)
    rwa [← List.length_reverse (as := l), List.take_length, List.reverse_reverse,
      List.length_reverse] at this
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro le
    have lt : j < (HeapImage.listCells index 0 l.reverse).length := by
      rw [HeapImage.length_listCells]; omega
    have heap : (HeapImage.ofList index l).source.heap j =
        some (ConstructorImage.sourceObject
          ⟨1, [.tagged (index l.reverse[j]), HeapImage.listTail j], [], []⟩
          [.tagged (index l.reverse[j]), (HeapImage.listTail j).source]) := by
      have := HeapImage.sourceFrom_heap_add CertiLean.Runtime.State.empty
        (HeapImage.listCells index 0 l.reverse) j lt
      rw [HeapImage.getElem_listCells,
        show CertiLean.Runtime.State.empty.next = 0 from rfl, Nat.zero_add] at this
      exact this
    have tagged : Image.read? (j + 1) (HeapImage.ofList index l).source
        (.tagged (index l.reverse[j])) = some (.tagged (index l.reverse[j])) := rfl
    have tail := ih (by omega)
    rw [show (HeapImage.listTail (j + 1)).source = .heap j from rfl, Image.read?.eq_3, heap]
    show Option.map (Image.ctor 1)
      (Image.readAll (Image.read? (j + 1) (HeapImage.ofList index l).source)
        [.tagged (index l.reverse[j]), (HeapImage.listTail j).source]) = _
    simp only [Image.readAll, tagged, tail, Option.map_some]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega : j < l.reverse.length)]
    simp only [Option.toList_some, List.reverse_append, List.reverse_singleton,
      List.singleton_append, Encoding.listImage]

/-- **Every list of boxed elements in memory.** For every injective `index` and every list `l`
whose elements are below the small-`Nat` bound, from every initial memory, the memory of the heap
image `HeapImage.ofList index l` holds the image of `l` by `Encoding.list (Encoding.tagged index
injective)` at the Clight value of the list: the source read-back `Image.read_ofList` transported
to the memory in the world of `HeapImage.exists_stateRelation` (`image_transports`). -/
theorem Encoding.list_holds_ofList {B : Type} (projectionIds : ProjectionHeaderClight.Identifiers)
    (index : B → Nat) (injective : ∀ b b', index b = index b' → b = b') (l : List B)
    (bound : ∀ a ∈ l,
      index a < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (initialMemory : Memory.State) :
    (MemRep.image projectionIds (Encoding.list (Encoding.tagged index injective))).holds
      ((HeapImage.ofList index l).target initialMemory).1 l
      ((HeapImage.listTail l.length).target
        ((HeapImage.ofList index l).target initialMemory).2) := by
  obtain ⟨wellFormed, valueWellFormed⟩ := HeapImage.ofList_wellFormed index l bound
  obtain ⟨allocation, related, values⟩ :=
    HeapImage.exists_stateRelation projectionIds (HeapImage.ofList index l) wellFormed
      initialMemory
  exact image_transports projectionIds _ _ allocation _ _ l _ _
    ⟨l.length + 1, Image.read_ofList index l⟩ related (values _ valueWellFormed)


/-- **The frame of an image.** A memory that preserves every block of `memory` holds every image
that `memory` holds, at the same depth: the blocks, packed header tags and object fields that the
image reads are blocks of `memory`. -/
theorem Image.Holds.preservesExistingBlocks {projectionIds : ProjectionHeaderClight.Identifiers}
    {memory later : Memory.State} (preservation : memory.PreservesExistingBlocks later) :
    ∀ (n : Nat) (i : Image) (v : Concrete.Value),
      Holds projectionIds n memory i v → Holds projectionIds n later i v
  | 0, _, _, holds => holds.elim
  | _ + 1, .tagged _, _, holds => holds
  | n + 1, .ctor _ _, _, ⟨block, rfl, valid, fits, tagRead, fieldsRead⟩ => by
    refine ⟨block, rfl, preservation.validBlock valid, fits, ?_, fun index image member => ?_⟩
    · unfold Memory.dereference at tagRead ⊢
      rwa [← preservation.dereferenceLocation valid]
    · obtain ⟨fieldValue, read, holds⟩ := fieldsRead index image member
      refine ⟨fieldValue, ?_, preservesExistingBlocks preservation n image fieldValue holds⟩
      unfold Memory.dereference at read ⊢
      rwa [← preservation.dereferenceLocation valid]

/-- A memory that preserves every block of `memory` holds every element that `memory` holds by an
encoding (`Image.Holds.preservesExistingBlocks`). -/
theorem MemRep.image_holds_of_preserves {B : Type}
    {projectionIds : ProjectionHeaderClight.Identifiers} {E : Encoding B}
    {memory later : Memory.State} {b : B} {v : Concrete.Value}
    (holds : (MemRep.image projectionIds E).holds memory b v)
    (preservation : memory.PreservesExistingBlocks later) :
    (MemRep.image projectionIds E).holds later b v :=
  let ⟨n, holds⟩ := holds
  ⟨n, Image.Holds.preservesExistingBlocks preservation n _ v holds⟩

/-- **Every nonempty list of boxed elements is a fresh result in its heap image.** For every
injective `index`, every nonempty list `l` whose elements are below the small-`Nat` bound and
every initial memory, the value of `l` in the memory of `HeapImage.ofList index l` is a fresh list
`l` (`MemRep.Fresh`): it holds `l` by `Encoding.list (Encoding.tagged index injective)`
(`Encoding.list_holds_ofList`) and points to the cell of the first element, in a block that is not
valid in the initial memory and has the reference count 1 (`HeapImage.fresh_target`). The empty
list is `lean_box(0)`, no pointer. -/
theorem Encoding.list_fresh_ofList {B : Type} (projectionIds : ProjectionHeaderClight.Identifiers)
    (index : B → Nat) (injective : ∀ b b', index b = index b' → b = b') (l : List B)
    (nonempty : l ≠ [])
    (bound : ∀ a ∈ l,
      index a < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (initialMemory : Memory.State) :
    (MemRep.image projectionIds (Encoding.list (Encoding.tagged index injective))).Fresh
      initialMemory ((HeapImage.ofList index l).target initialMemory).1 l
      ((HeapImage.listTail l.length).target
        ((HeapImage.ofList index l).target initialMemory).2) := by
  refine ⟨Encoding.list_holds_ofList projectionIds index injective l bound initialMemory, ?_⟩
  obtain ⟨block, pointer, notValid, valid, counted⟩ :=
    HeapImage.fresh_target _ initialMemory _
      (HeapImage.listTail_target_mem index l nonempty initialMemory)
  exact ⟨block, pointer, notValid, valid, Word32.one, by decide, counted⟩

end CertiLean.Source.Claim
