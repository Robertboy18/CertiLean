/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Claim.ImageCount
public import CertiLean.Source.Claim.ArrayRep

/-!
# The list of an array (`lean_array_to_list`)

`Array.toList` is `@[extern "lean_array_to_list"]` (`Init/Prelude.lean`), so generated code calls
the runtime function `lean_obj_res lean_array_to_list(lean_obj_arg a)` (`lean.h:1076`), which
calls `lean_array_to_list_impl`, the compiled `Array.toListImpl` (`as.foldr List.cons []`,
`Init/Data/Array/Basic.lean`). From the last slot down to the first it makes a cons cell
(`lean_alloc_ctor(1, 2, 0)`, `m_rc = 1`) of the element of the slot and the list so far
(`lean_box(0)` at the start), and when the fold is done it releases the array (`lean_dec`). This
module states the calls on an array of boxed elements (`lean_box(k)` with `k` below the small-`Nat`
bound), whose reads change no count.

* `BoxedArray memory block ks`: the array object at `block` has the size `ks.length`
  (`ArrayFields`) and its slots hold `lean_box(k)` for the entries `k` of `ks` (`ArraySlots`), each
  below the small-`Nat` bound; `BoxedArray.unique`: the array determines `ks`;
  `BoxedArray.small`: the boxes of an array of `xs.map index` are below the bound.
* `HeapImage.ofList_map`: the heap image of `xs.map index` with the boxes `lean_box(k)` is that of
  `xs` with the boxes `lean_box(index a)`, for every `index` and every list.
* the model layer (namespace `Runtime.ArrayToListRuntimeLayer`): `arrayToListMemory ks memory` and
  `arrayToListValue ks memory`, the memory and value of the heap image `HeapImage.ofList id ks`
  built from `memory`; `Call`: a call of `lean_array_to_list` on a boxed array `ks` releases it
  (`DecRefRuntimeLayer.Release`) and returns `arrayToListValue ks` with `arrayToListMemory ks`
  from the memory of the release; `Layer`, a base interface without such a call;
* `ArrayToListRuntimeLayer.eq_of_externalCall`, the call-site lemma: over such a base interface,
  every call of `lean_array_to_list` on a boxed array `ks`, in every memory, releases it and
  returns the list of `ks`;
* `ArrayToListRuntimeLayer.holds_toList` and `fresh_toList` (every element type with an injective
  `index`, every list `xs` below the bound, every memory): the list of the boxes of `xs` built from
  the memory holds `xs` by `Encoding.list (Encoding.tagged index injective)`, and is fresh
  (`MemRep.Fresh`) when `xs` is not empty;
* `ArrayToListRuntimeLayer.holds_of_externalCall` (every element type with an injective `index`,
  every array of the boxes of `xs`, every memory, every release): the result holds `xs` by
  `Encoding.list (Encoding.tagged index injective)` in the final memory.

The model is trusted (`ArrayToListRuntimeLayer.Call` in docs/TRUST.md): that the machine code of
`lean_array_to_list` refines it is not proved. The model releases the array before it builds the
list, the machine code after: the cells are fresh blocks that the release does not touch, and the
list holds the entries that the array holds at the call. A pointer element (whose count each read
of `Array.foldr` increments) has no call. The owned-call step over the layer is
`CallsReturnOwned.arrayToList` (`CertiLean/Simulation/Header/Inline/CallSiteRelease.lean`); no route
runs over the layer yet. Proof scope: none by
itself; a callee model for total correctness routes.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The array object at offset 0 of `block` holds the boxed natural numbers `ks`: it has the
fields of an array of size `ks.length` (`ArrayFields`), slot `i` holds `lean_box(ks[i])`
(`ArraySlots`), and every entry of `ks` is below the small-`Nat` bound. -/
def BoxedArray (memory : Memory.State) (block : Block) (ks : List Nat) : Prop :=
  (∃ capacity, ArrayFields memory block ks.length capacity) ∧
    ArraySlots memory block (ks.map fun k => .long (taggedWord k)) ∧
    ∀ k ∈ ks, k < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64

/-- The entries of an array of the boxes `lean_box(index a)` of `xs` are below the small-`Nat`
bound. -/
theorem BoxedArray.small {memory : Memory.State} {block : Block} {B : Type} {index : B → Nat}
    {xs : List B} (array : BoxedArray memory block (xs.map index)) :
    ∀ a ∈ xs, index a < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 :=
  fun a member => array.2.2 _ (List.mem_map.mpr ⟨a, member, rfl⟩)

/-- The array determines its boxed entries. -/
theorem BoxedArray.unique {memory : Memory.State} {block : Block} {ks ks' : List Nat}
    (array : BoxedArray memory block ks) (array' : BoxedArray memory block ks') : ks = ks' := by
  obtain ⟨⟨_, fields⟩, slots, small⟩ := array
  obtain ⟨⟨_, fields'⟩, slots', small'⟩ := array'
  have length := fields.size_eq fields'
  have mapped := slots.unique slots' (by simp only [List.length_map, length])
  refine List.ext_getElem length fun i h h' => taggedWord_injective
    (small _ (List.getElem_mem h)) (small' _ (List.getElem_mem h')) ?_
  have read := congrArg (fun l => l[i]?) mapped
  simp only [List.getElem?_map, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h',
    Option.map_some, Option.some.injEq, Value.long.injEq] at read
  exact read

end CertiLean.Source.Claim

namespace CertiLean.CompCert.V318.Concrete.Runtime.HeapImage

/-- The cells of `r.map index` with the boxes `lean_box(k)` are those of `r` with the boxes
`lean_box(index a)`. -/
theorem listCells_map {B : Type} (index : B → Nat) :
    ∀ (i : Nat) (r : List B), listCells id i (r.map index) = listCells index i r
  | _, [] => rfl
  | i, a :: r => by rw [List.map_cons, listCells, listCells, listCells_map index (i + 1) r]; rfl

/-- **The heap image of a mapped list.** For every `index` and every list `xs`, the heap image of
`xs.map index` with the boxes `lean_box(k)` is that of `xs` with the boxes `lean_box(index a)`. -/
theorem ofList_map {B : Type} (index : B → Nat) (xs : List B) :
    ofList id (xs.map index) = ofList index xs := by
  have reversed : (xs.map index).reverse = xs.reverse.map index := by simp
  rw [ofList, ofList, reversed, listCells_map]

end CertiLean.CompCert.V318.Concrete.Runtime.HeapImage

namespace CertiLean.CompCert.V318.Concrete.Runtime.ArrayToListRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim

/-- The C name of the runtime function of `Array.toList` (`@[extern "lean_array_to_list"]`). -/
def arrayToListName : String := "lean_array_to_list"

/-- The external payload of `lean_obj_res lean_array_to_list(lean_obj_arg a)` (`lean.h:1076`). -/
def arrayToListExternal (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context arrayToListName
    (ToClight.externalSignature [RuntimeHeaderClight.objectPointerType context]
      (RuntimeHeaderClight.objectPointerType context) Clight.defaultCallingConvention)

/-- The memory of the list of the boxed entries `ks` built from `memory`: the heap image of `ks`
with the boxes `lean_box(k)`, its cells from the last entry to the first. -/
def arrayToListMemory (ks : List Nat) (memory : Memory.State) : Memory.State :=
  ((HeapImage.ofList id ks).target memory).1

/-- The value of the list of the boxed entries `ks` built from `memory`: `lean_box(0)` when `ks`
is empty, the pointer to the cell of its first entry otherwise. -/
def arrayToListValue (ks : List Nat) (memory : Memory.State) : Value :=
  (HeapImage.listTail ks.length).target ((HeapImage.ofList id ks).target memory).2

/-- The model calls of `lean_array_to_list` on an array of the boxed entries `ks` at `block`: the
release of the array (`lean_dec_ref`), then the list of `ks` built from the memory of the
release. -/
inductive Call (base : Runtime.Interface) :
    Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value → Memory.State →
      Prop
  | toList {memory released : Memory.State} {block : Block} {ks : List Nat}
      (array : BoxedArray memory block ks)
      (release : DecRefRuntimeLayer.Release memory block released) :
      Call base (arrayToListExternal LP64ClightContext.context) [.pointer block Offset.zero]
        memory base.emptyTrace (arrayToListValue ks released) (arrayToListMemory ks released)

/-- A base interface without a call of `lean_array_to_list`. -/
structure Layer (base : Runtime.Interface) : Prop where
  baseExcluded :
    ∀ {external : Clight.ExternalFunction} {arguments : List Value}
      {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value},
      RuntimeRefinement.NamedExternal LP64ClightContext.context arrayToListName external →
        ¬ base.externalCall external arguments memory trace result finalMemory

/-- **The call-site lemma of `lean_array_to_list`.** Over a base interface without a
`lean_array_to_list` call, every call of `lean_array_to_list` in `externalUnion base (Call base)`
on an array of the boxed entries `ks` releases it and returns the list of `ks` built from the
memory of the release. -/
theorem eq_of_externalCall {base : Runtime.Interface} (layer : Layer base)
    {block : Block} {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    {ks : List Nat} (array : BoxedArray memory block ks)
    (call : (externalUnion base (Call base)).externalCall
      (arrayToListExternal LP64ClightContext.context)
      [.pointer block Offset.zero] memory trace result finalMemory) :
    ∃ released, DecRefRuntimeLayer.Release memory block released ∧
      result = arrayToListValue ks released ∧ finalMemory = arrayToListMemory ks released := by
  rcases call with baseCall | call
  · exact absurd baseCall (layer.baseExcluded ⟨_, rfl⟩)
  · cases call with
    | toList array' release =>
      obtain rfl := array.unique array'
      exact ⟨_, release, rfl, rfl⟩

/-- **The list of a boxed array holds its entries.** For every element type with an injective
`index`, every list `xs` whose boxes are below the small-`Nat` bound and every memory, the list of
the boxes of `xs` built from the memory holds `xs` by `Encoding.list (Encoding.tagged index
injective)`. -/
theorem holds_toList (projectionIds : ProjectionHeaderClight.Identifiers) {B : Type}
    (index : B → Nat) (injective : ∀ b b', index b = index b' → b = b') {xs : List B}
    (small : ∀ a ∈ xs,
      index a < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (memory : Memory.State) :
    (MemRep.image projectionIds (Encoding.list (Encoding.tagged index injective))).holds
      (arrayToListMemory (xs.map index) memory) xs (arrayToListValue (xs.map index) memory) := by
  simpa only [arrayToListValue, arrayToListMemory, HeapImage.ofList_map, List.length_map]
    using Encoding.list_holds_ofList projectionIds index injective xs small memory

/-- **The list of a nonempty boxed array is fresh.** For every element type with an injective
`index`, every nonempty list `xs` whose boxes are below the small-`Nat` bound and every memory,
the list of the boxes of `xs` built from the memory is a fresh list `xs` (`MemRep.Fresh`). -/
theorem fresh_toList (projectionIds : ProjectionHeaderClight.Identifiers) {B : Type}
    (index : B → Nat) (injective : ∀ b b', index b = index b' → b = b') {xs : List B}
    (nonempty : xs ≠ [])
    (small : ∀ a ∈ xs,
      index a < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (memory : Memory.State) :
    (MemRep.image projectionIds (Encoding.list (Encoding.tagged index injective))).Fresh memory
      (arrayToListMemory (xs.map index) memory) xs (arrayToListValue (xs.map index) memory) := by
  simpa only [arrayToListValue, arrayToListMemory, HeapImage.ofList_map, List.length_map]
    using Encoding.list_fresh_ofList projectionIds index injective xs nonempty small memory

/-- **The result of every `lean_array_to_list` call holds its list.** Over a base interface
without a `lean_array_to_list` call, for every element type with an injective `index`, every list
`xs` and every array of the boxes `lean_box(index a)` of its entries, in every memory, the result
of every call of `lean_array_to_list` on the array holds `xs` by
`Encoding.list (Encoding.tagged index injective)` in the final memory, whichever the release. -/
theorem holds_of_externalCall {base : Runtime.Interface} (layer : Layer base)
    (projectionIds : ProjectionHeaderClight.Identifiers) {B : Type} (index : B → Nat)
    (injective : ∀ b b', index b = index b' → b = b') {xs : List B} {block : Block}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (array : BoxedArray memory block (xs.map index))
    (call : (externalUnion base (Call base)).externalCall
      (arrayToListExternal LP64ClightContext.context)
      [.pointer block Offset.zero] memory trace result finalMemory) :
    (MemRep.image projectionIds (Encoding.list (Encoding.tagged index injective))).holds
      finalMemory xs result := by
  obtain ⟨released, -, rfl, rfl⟩ := eq_of_externalCall layer array call
  exact holds_toList projectionIds index injective array.small released

end CertiLean.CompCert.V318.Concrete.Runtime.ArrayToListRuntimeLayer
