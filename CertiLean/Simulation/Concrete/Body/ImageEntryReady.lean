/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.ReleaseRun
public import CertiLean.Simulation.Concrete.Body.RunCases

/-!
# The release invariant at the entry of a heap image

The counted claims of the run routes (`ArgumentsCountedRefines`) hold for every caller whose
arguments are `Runtime.ArgumentsReady`: every object they reach is allocated, single-threaded and
counted at least as often as it is named, so the release cascade of a final `dec` is defined
(`Runtime.ReleaseReady`). This module proves that premise for every call from a heap image whose
cells are unshared, the entry premise of the covered routes (`ImageUnshared`), so at those entry
states it is no longer a premise.

* `HeapImage.fieldRefs_eq_count`: the object fields of an image name an object as often as the
  list of all of its object fields does.
* `HeapImage.fieldRefs_eq_zero`: no object field of a well-formed image names an address at or
  past its last object.
* `HeapImage.source_countsFit`: every count of the source state of an image has room for
  increments by every `headroom` with `1 + headroom < 2 ^ 31`.
* `ImageArguments.argumentsReady`: for every heap image and every list of arguments of it that
  share no cell with each other or with the object fields of the image, the source arguments are
  `ArgumentsReady` on every state with the heap and frontier of the source heap of the image.
* `ImageArguments.releaseReady_of_mem`: the worklist of each argument object alone is
  `ReleaseReady` there.
* `ImageArguments.exists_referenceDecrement`: so a final `dec` (`lean_dec` of count 1) of every
  argument at such an entry has a source step that runs the whole release cascade and changes no
  object that the argument does not reach (`ReleaseReady.exists_referenceDecrement`).
* `ImageArguments.coveredFact`: binding the parameters of a callee to such arguments gives the
  covered fact (`CoveredFact`) for the owned parameters and that room for increments at the bound
  state, the entry facts of the routes that track the owned locals along the code.

The counted claims of the run routes (`ArgumentsCountedRefines`, `TaggedArgumentsCountedRefines`)
take `inputs.argumentsReady unshared rfl rfl` for their `ArgumentsReady` premise at such an entry.

All statements are about every image and every list of arguments (all programs); no example is
special-cased.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Source.Ownership.Invariant (ImageUnshared)

namespace HeapImage

/-- The object fields of an image name the object `index` as often as the list of all of their
source values does. -/
theorem fieldRefs_eq_count (image : HeapImage) (index : Nat) :
    image.fieldRefs index =
      ((image.flatMap (·.objectFields)).map ImageValue.source).count (.heap index) := by
  induction image with
  | nil => rfl
  | cons object rest restCount =>
      simp only [fieldRefs] at restCount ⊢
      rw [List.map_cons, List.sum_cons, restCount, List.flatMap_cons, List.map_append,
        List.count_append]

/-- No object field of an image that is well-formed after `objects` others names an address at
or past `objects + image.length`. -/
theorem fieldRefs_eq_zero_of_wellFormedFrom :
    ∀ {objects : Nat} {image : HeapImage}, image.WellFormedFrom objects →
      ∀ {address : Nat}, objects + image.length ≤ address → image.fieldRefs address = 0
  | _, [], _, _, _ => rfl
  | objects, object :: rest, wellFormed, address, beyond => by
      obtain ⟨⟨_, _, fields, _⟩, restWellFormed⟩ := wellFormed
      have restZero := fieldRefs_eq_zero_of_wellFormedFrom restWellFormed
        (address := address) (by rw [List.length_cons] at beyond; omega)
      simp only [fieldRefs] at restZero ⊢
      rw [List.map_cons, List.sum_cons, restZero, Nat.add_zero, List.count_eq_zero]
      intro member
      obtain ⟨value, valueMember, valueSource⟩ := List.mem_map.mp member
      have below := fields value valueMember
      cases value with
      | tagged => simp [ImageValue.source] at valueSource
      | ref index =>
          simp only [ImageValue.source, CertiLean.Runtime.Value.heap.injEq] at valueSource
          subst valueSource
          simp only [ImageValue.WellFormed] at below
          rw [List.length_cons] at beyond
          omega

/-- No object field of a well-formed image names an address at or past its last object. -/
theorem fieldRefs_eq_zero {image : HeapImage} (wellFormed : image.WellFormed) {address : Nat}
    (beyond : image.length ≤ address) : image.fieldRefs address = 0 :=
  fieldRefs_eq_zero_of_wellFormedFrom wellFormed (by omega)

/-- Every count of the source state of a heap image has room for increments by `headroom` in
total when `1 + headroom < 2 ^ 31`: every object there is a single-threaded constructor of count
1. -/
theorem source_countsFit (image : HeapImage) {headroom : Nat} (room : 1 + headroom < 2 ^ 31) :
    CountsFit headroom image.source :=
  HeapImage.sourceFrom_heap (P := fun object => object.header.references.IncrementFits headroom)
    (fun _ _ => room) image _ fun _ _ lookup => by cases lookup

end HeapImage

namespace ImageArguments

/--
**The release invariant at the entry of a heap image.** For every heap image and every list of
arguments of it (`ImageArguments`: the image is well-formed and every argument is a boxed scalar
or a reference to an image object) that share no cell with each other or with the object fields of
the image (`ImageUnshared`), the source arguments are `Runtime.ArgumentsReady` on every state with
the heap and the frontier of the source heap of the image: the release cascade of every final
`dec` from that state is defined.
-/
theorem argumentsReady (inputs : ImageArguments) {state : CertiLean.Runtime.State}
    (unshared : ImageUnshared inputs.image inputs.values)
    (heap_eq : state.heap = inputs.image.source.heap)
    (next_eq : state.next = inputs.image.source.next) :
    CertiLean.Runtime.ArgumentsReady inputs.sources state := by
  refine HeapImage.argumentsReady inputs.wellFormed heap_eq next_eq
    (fun address member => ?_) (fun address => ?_)
  · simp only [ImageArguments.sources] at member
    obtain ⟨value, valueMember, valueSource⟩ := List.mem_map.mp member
    have below := inputs.valuesWellFormed value valueMember
    cases value with
    | tagged => simp [ImageValue.source] at valueSource
    | ref index =>
        simp only [ImageValue.source, CertiLean.Runtime.Value.heap.injEq] at valueSource
        subst valueSource
        simp only [ImageValue.WellFormed] at below
        omega
  · simp only [ImageArguments.sources]
    rw [HeapImage.fieldRefs_eq_count]
    by_cases below : address < inputs.image.length
    · have shared := unshared address below
      rw [List.map_append, CertiLean.Runtime.ownedAddressCount_append] at shared
      have fields := CertiLean.Runtime.count_heap_le_ownedAddressCount address
        ((inputs.image.flatMap (·.objectFields)).map ImageValue.source)
      have values := CertiLean.Runtime.count_heap_le_ownedAddressCount address
        (inputs.values.map ImageValue.source)
      omega
    · rw [← HeapImage.fieldRefs_eq_count,
        HeapImage.fieldRefs_eq_zero inputs.wellFormed (Nat.le_of_not_lt below), Nat.add_zero]
      suffices zero : (inputs.values.map ImageValue.source).count (.heap address) = 0 by omega
      refine List.count_eq_zero.mpr fun member => below ?_
      obtain ⟨value, valueMember, valueSource⟩ := List.mem_map.mp member
      have wellFormed := inputs.valuesWellFormed value valueMember
      cases value with
      | tagged => simp [ImageValue.source] at valueSource
      | ref index =>
          simp only [ImageValue.source, CertiLean.Runtime.Value.heap.injEq] at valueSource
          subst valueSource
          simp only [ImageValue.WellFormed] at wellFormed
          omega

/--
**One argument object at the entry of a heap image is ready for release.** For every heap image
entry whose arguments share no cell (`ImageUnshared`), on every state with the heap and frontier of
the source heap of the image, the worklist of one argument object, `[.heap address]`, is
`ReleaseReady`: the premise of the release cascade of a `dec` of that argument
(`ReleaseReady.exists_referenceDecrement`, and the checked `lean_dec` cascade of the counted
claims). It is `argumentsReady` cut to that object (`ReleaseReady.sub`).
-/
theorem releaseReady_of_mem (inputs : ImageArguments)
    (unshared : ImageUnshared inputs.image inputs.values) {state : CertiLean.Runtime.State}
    (heap_eq : state.heap = inputs.image.source.heap)
    (next_eq : state.next = inputs.image.source.next)
    {address : CertiLean.Runtime.Address}
    (member : CertiLean.Runtime.Value.heap address ∈ inputs.sources) :
    CertiLean.Runtime.ReleaseReady state [.heap address] :=
  (inputs.argumentsReady unshared heap_eq next_eq).1.sub fun value => by
    rw [List.count_cons, List.count_nil, Nat.zero_add]
    split
    · rename_i same
      obtain rfl := beq_iff_eq.mp same
      exact List.count_pos_iff.mpr member
    · exact Nat.zero_le _

/--
**A final `dec` of an argument at the entry of a heap image, framed.** For every heap image entry
whose arguments share no cell (`ImageUnshared`), on every well-formed state with the heap and
frontier of the source heap of the image, the nonpersistent decrement of count 1 of every argument
object (`lean_dec` of an object of count 1) has a source step, which runs the recursive release
cascade to the end, and the heap after it agrees with the heap before it at every address the
argument does not reach: the freed cells are among the reached ones and the rest of the heap is
unchanged. Every `GeneratedFunctionStateRelation` gives the well-formedness
(`sourceWellFormed`).
-/
theorem exists_referenceDecrement (inputs : ImageArguments)
    (unshared : ImageUnshared inputs.image inputs.values) {state : CertiLean.Runtime.State}
    (heap_eq : state.heap = inputs.image.source.heap)
    (next_eq : state.next = inputs.image.source.next)
    (wellFormed : state.WellFormed CertiLean.RuntimeLimits.lean64)
    {address : CertiLean.Runtime.Address}
    (member : CertiLean.Runtime.Value.heap address ∈ inputs.sources) (check : Bool) :
    ∃ final, CertiLean.Runtime.ReferenceDecrement (.heap address) 1 check false none state
        final ∧
      ∀ target, ¬ CertiLean.Runtime.Reaches state [.heap address] target →
        final.heap target = state.heap target :=
  CertiLean.Runtime.ReleaseReady.exists_referenceDecrement wellFormed
    (inputs.releaseReady_of_mem unshared heap_eq next_eq member)

/--
**The covered fact at the entry of a heap image.** For every heap image and every list of
arguments of it whose owned arguments (at the borrow flags of `params`) share no cell with each
other or with the object fields of the image (`ImageUnshared`), binding parameters with distinct
names to the source arguments in the frame `Source.Model.enter` of the source state of the image
gives `CoveredFact` for the owned parameters and the empty frame, and every count of the bound
state has room for increments by `headroom` in total when `1 + headroom < 2 ^ 31`.
-/
theorem coveredFact (inputs : ImageArguments) {primitives : CertiLean.Runtime.Primitives}
    {params : List (Param .impure)} {entryState : CertiLean.Runtime.State} {headroom : Nat}
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) inputs.values))
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) params inputs.sources
        (Source.Model.enter inputs.image.source) = some entryState)
    (room : 1 + headroom < 2 ^ 31) :
    CoveredFact []
        (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) (params.map (·.fvarId)))
        entryState ∧
      CountsFit headroom entryState :=
  ⟨CoveredFact.bindParams distinct bound (by rw [List.append_nil]; exact inputs.entry unshared)
      ⟨inputs.image.source_childrenPresent inputs.wellFormed, inputs.image.source_cascadeHeap⟩,
    (inputs.image.source_countsFit room).of_heap_eq
      (CertiLean.Runtime.State.heap_next_of_bindParams bound).1⟩

end ImageArguments

end CertiLean.CompCert.V318.Concrete.Runtime
