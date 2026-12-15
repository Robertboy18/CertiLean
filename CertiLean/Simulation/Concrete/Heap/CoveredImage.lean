/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredRun
import CertiLean.Simulation.Concrete.Heap.ModuleClaim
import CertiLean.Source.Claim.ImageList
import CertiLean.Source.Ownership.Initial

/-!
# Covered calls on the arguments of a heap image

The covered route (`Simulation/Concrete/Heap/CoveredRun.lean`) runs a call from a source state at
`Source.Ownership.Invariant.Entry` for the owned arguments, in the heap scope (`ChildrenPresent`
and `State.CascadeHeap`), with every argument allocated. This module gives these facts for the
source state of a heap image (`HeapImage.source`) and the arguments placed by it
(`ImageArguments`), for every image:

* `HeapImage.source_cascadeHeap`: every object of the source state is a single-threaded
  constructor.
* `HeapImage.source_childrenPresent`: for a well-formed image, every child of an object of the
  source state is a tagged value or a present object.
* `HeapImage.source_entry`: the source state is at `Entry` for the references `roots` when no
  object is referenced twice among the object fields of the image and `roots`
  (`ImageUnshared`): each object has count 1.
* `ImageArguments.entry` and `ImageArguments.allocated`: the same `Entry` for the owned
  arguments placed by an image (`ImageArguments`), and every reference among them names an
  object of the source state.
* `HeapImage.ofList_unshared`: the list images of `HeapImage.ofList` (every list of boxed
  elements) are unshared at the owned arguments among the value of the list, for every borrow
  flags (`ImageUnshared.sublist`).

`CoveredModule.returning_of_imageArguments` composes them with the input placement
(`HeapBoundary.of_imageArguments`) and the covered call contract of a covered module
(`CoveredModule.coveredCalls`): for every covered module, every closed call of a name with a
signature on arguments placed by a heap image from any initial memory, whose owned arguments
share no object with each other or with the fields of the image, is matched by the call of the
generated C function at every call continuation, the returning state of
`Source.Claim.clightRun`. For all programs; the covered analogue of
`CountedModule.returning_of_imageArguments`. The sharing premise is not implied by `ImageArguments`:
the image of a value with a shared subterm gives the shared object count 1 for two references.

`CoveredModule.returnsCorrectly_of_imageArguments` states it as `Source.Claim.ReturnsCorrectly`
for a scalar result, the covered analogue of `CountedModule.returnsCorrectly_of_imageArguments`:
claim level `ReturnsCorrectly`, the existential form, neither level 2 nor level 3.
-/

namespace CertiLean.Runtime

/-- `ownedArguments` commutes with `List.map`. -/
theorem ownedArguments_map {α β : Type} (f : α → β) :
    ∀ (flags : List Bool) (arguments : List α),
      ownedArguments flags (arguments.map f) = (ownedArguments flags arguments).map f
  | [], _ => rfl
  | _ :: _, [] => rfl
  | borrow :: flags, argument :: arguments => by
      have rest := ownedArguments_map f flags arguments
      unfold ownedArguments at rest ⊢
      cases borrow <;> simp [List.zip_cons_cons, rest]

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

/-- `ImageUnshared` passes to a sublist of the roots. -/
theorem ImageUnshared.sublist {image : CertiLean.CompCert.V318.Concrete.Runtime.HeapImage}
    {roots roots' : List CertiLean.CompCert.V318.Concrete.Runtime.ImageValue}
    (unshared : ImageUnshared image roots) (sub : roots'.Sublist roots) :
    ImageUnshared image roots' := fun index lt =>
  Nat.le_trans
    (CertiLean.Runtime.ownedAddressCount_le_of_sublist
      ((sub.append_left _).map CertiLean.CompCert.V318.Concrete.Runtime.ImageValue.source) index)
    (unshared index lt)

end CertiLean.Source.Ownership.Invariant

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Source.Ownership.Invariant (Entry ChildrenPresent ImageUnshared)

/-- Every object of the source state of a heap image is a single-threaded constructor. -/
theorem HeapImage.source_cascadeHeap (image : HeapImage) : image.source.CascadeHeap :=
  HeapImage.sourceFrom_heap
    (P := fun object =>
      object.header.references = .uncounted ∨
        ∃ references objectFields usizeFields scalarBytes,
          object.header.references = .singleThreaded references ∧
            object.payload = .constructor objectFields usizeFields scalarBytes)
    (fun _ _ => .inr ⟨1, _, _, _, rfl, rfl⟩) image _ fun _ _ lookup => by cases lookup

/-- Allocating a well-formed image from `state`, whose objects have the source values of image
values well-formed below `state.next` as their synchronous children, gives a state with the same
property below its `next`. -/
theorem HeapImage.sourceFrom_children :
    ∀ (image : HeapImage) (state : CertiLean.Runtime.State),
      HeapImage.WellFormedFrom state.next image →
      (∀ address object, state.heap address = some object →
        ∃ fields : List ImageValue,
          object.payload.synchronousChildren? = some (fields.map ImageValue.source) ∧
            ∀ value ∈ fields, value.WellFormed state.next) →
      ∀ address object, (HeapImage.sourceFrom state image).heap address = some object →
        ∃ fields : List ImageValue,
          object.payload.synchronousChildren? = some (fields.map ImageValue.source) ∧
            ∀ value ∈ fields, value.WellFormed (HeapImage.sourceFrom state image).next
  | [], _, _, objects => objects
  | object :: rest, state, formed, objects =>
      HeapImage.sourceFrom_children rest _ formed.2 fun address candidate lookup => by
        have succ : ∀ value : ImageValue, value.WellFormed state.next →
            value.WellFormed (state.next + 1) := by
          intro value formed'
          cases value with
          | tagged _ => exact formed'
          | ref _ => exact Nat.lt_succ_of_lt formed'
        by_cases fresh : address = state.next
        · subst fresh
          rw [CertiLean.Runtime.State.allocateConstructor_lookup] at lookup
          cases lookup
          exact ⟨object.objectFields, rfl,
            fun value member => succ value (formed.1.2.2 value member)⟩
        · have old : (state.allocateConstructor object.info
              (object.objectFields.map ImageValue.source)).1.heap address = state.heap address :=
            CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh
          rw [old] at lookup
          obtain ⟨fields, children, formed'⟩ := objects address candidate lookup
          exact ⟨fields, children, fun value member => succ value (formed' value member)⟩

/-- An image value well-formed among the objects of `image` that is a reference points to an
object of the source state. -/
theorem HeapImage.source_isSome {image : HeapImage} {value : ImageValue}
    (formed : value.WellFormed image.length) {address : Nat}
    (source_eq : value.source = .heap address) : (image.source.heap address).isSome := by
  cases value with
  | tagged _ => cases source_eq
  | ref index =>
      cases source_eq
      refine HeapImage.sourceFrom_isSome image CertiLean.Runtime.State.empty
        (fun _ h => absurd h (Nat.not_lt_zero _)) address ?_
      rw [HeapImage.sourceFrom_next]
      exact (Nat.zero_add _).symm ▸ formed

/-- Every child of an object of the source state of a well-formed heap image is a tagged value
or a present object. -/
theorem HeapImage.source_childrenPresent {image : HeapImage} (wellFormed : image.WellFormed) :
    ChildrenPresent image.source := by
  intro address object lookup
  obtain ⟨fields, children, formed⟩ :=
    HeapImage.sourceFrom_children image CertiLean.Runtime.State.empty wellFormed
      (fun _ _ lookup => by cases lookup) address object lookup
  refine ⟨_, children, fun value member => ?_⟩
  obtain ⟨field, field_mem, rfl⟩ := List.mem_map.mp member
  have formed' : field.WellFormed image.length := by
    have := formed field field_mem
    rw [HeapImage.sourceFrom_next] at this
    exact (Nat.zero_add image.length) ▸ this
  cases field with
  | tagged _ => trivial
  | ref index => exact HeapImage.source_isSome formed' rfl

/-- The source state of a heap image is at `Entry` for the source values of `roots`, image values
well-formed among its objects, when no object is referenced twice among the object fields of the
image and `roots` (`ImageUnshared`): every object has count 1. -/
theorem HeapImage.source_entry {image : HeapImage} {roots : List ImageValue}
    (formed : ∀ value ∈ roots, value.WellFormed image.length)
    (unshared : ImageUnshared image roots) :
    Entry (roots.map ImageValue.source) image.source image.source := by
  have next_eq : image.source.next = image.length := by
    rw [HeapImage.source, HeapImage.sourceFrom_next]
    exact Nat.zero_add _
  have below : image.source.HeapBelowNext :=
    HeapImage.sourceFrom_heapBelowNext _ _ (fun _ _ lookup => by cases lookup)
  refine ⟨CertiLean.Source.Ownership.Invariant.Rel.refl _, below,
    fun address object references lookup count => ?_, fun address member => ?_⟩
  · have one : references = 1 := by
      have := HeapImage.source_references image address object lookup
      rw [this] at count
      exact (Option.some.inj count).symm
    have lt : address < image.length := next_eq ▸ below address object lookup
    have edges : image.source.heapOwnedCount address =
        CertiLean.Runtime.ownedAddressCount address
          ((image.flatMap (·.objectFields)).map ImageValue.source) := by
      have hcount :=
        HeapImage.sourceFrom_heapOwnedCountExcept image CertiLean.Runtime.State.empty address
      simp only [CertiLean.Runtime.State.heapOwnedCountExcept,
        CertiLean.Runtime.Heap.ownedCountUpToExcept_nil] at hcount
      simp only [CertiLean.Runtime.State.heapOwnedCount]
      rw [← HeapImage.source] at hcount
      rw [hcount]
      exact Nat.zero_add _
    have shared := unshared address lt
    rw [List.map_append, CertiLean.Runtime.ownedAddressCount_append] at shared
    rw [edges, CertiLean.Runtime.ownedAddressCount_nil, one]
    omega
  · obtain ⟨value, value_mem, source_eq⟩ := List.mem_map.mp member
    exact HeapImage.source_isSome (formed value value_mem) source_eq

/-- The source state of the image of `inputs` is at `Entry` for the owned arguments of the borrow
flags `flags` when they share no object with each other or with the object fields of the image
(`unshared`): `HeapImage.source_entry` at the owned argument values, for all arguments and
flags. -/
theorem ImageArguments.entry (inputs : ImageArguments) {flags : List Bool}
    (unshared :
      ImageUnshared inputs.image (CertiLean.Runtime.ownedArguments flags inputs.values)) :
    Entry (CertiLean.Runtime.ownedArguments flags inputs.sources) inputs.image.source
      inputs.image.source := by
  rw [ImageArguments.sources, CertiLean.Runtime.ownedArguments_map]
  exact HeapImage.source_entry
    (fun value member =>
      inputs.valuesWellFormed value
        ((CertiLean.Runtime.ownedArguments_sublist _ _).subset member))
    unshared

/-- Every reference among the source arguments of `inputs` names an object of the source state of
its image (`HeapImage.source_isSome`), for all arguments. -/
theorem ImageArguments.allocated (inputs : ImageArguments) :
    ∀ address, CertiLean.Runtime.Value.heap address ∈ inputs.sources →
      (inputs.image.source.heap address).isSome := by
  intro address member
  obtain ⟨value, valueMember, source_eq⟩ := List.mem_map.mp member
  exact HeapImage.source_isSome (inputs.valuesWellFormed value valueMember) source_eq

/-- The fields of the cells `HeapImage.listCells index i r` and the tail
`HeapImage.listTail (i + r.length)` after them reference every address `a` at most once, and not
at all when `a + 1 < i`: their references are to the cells `i - 1` to `i + r.length - 1`. -/
theorem HeapImage.ownedAddressCount_listCells {B : Type} (index : B → Nat) (a : Nat) :
    ∀ (i : Nat) (r : List B),
      CertiLean.Runtime.ownedAddressCount a
          (((HeapImage.listCells index i r).flatMap (·.objectFields) ++
            [HeapImage.listTail (i + r.length)]).map ImageValue.source) ≤ 1 ∧
        (a + 1 < i →
          CertiLean.Runtime.ownedAddressCount a
            (((HeapImage.listCells index i r).flatMap (·.objectFields) ++
              [HeapImage.listTail (i + r.length)]).map ImageValue.source) = 0)
  | i, [] => by
      cases i with
      | zero =>
        simp [HeapImage.listCells, HeapImage.listTail, ImageValue.source,
          CertiLean.Runtime.ownedAddressCount, CertiLean.Runtime.Value.ownedAddressCount]
      | succ k =>
        by_cases same : k = a
        · subst same
          simp [HeapImage.listCells, HeapImage.listTail, ImageValue.source,
            CertiLean.Runtime.ownedAddressCount, CertiLean.Runtime.Value.ownedAddressCount]
        · simp [HeapImage.listCells, HeapImage.listTail, ImageValue.source,
            CertiLean.Runtime.ownedAddressCount, CertiLean.Runtime.Value.ownedAddressCount,
            same]
  | i, b :: r => by
      obtain ⟨le, zero⟩ := HeapImage.ownedAddressCount_listCells index a (i + 1) r
      have length_eq : i + (b :: r).length = i + 1 + r.length := by
        rw [List.length_cons]
        omega
      rw [length_eq]
      simp only [HeapImage.listCells, List.flatMap_cons, List.append_assoc, List.map_append,
        CertiLean.Runtime.ownedAddressCount_append] at le zero ⊢
      have head :
          CertiLean.Runtime.ownedAddressCount a
              ((⟨1, [.tagged (index b), HeapImage.listTail i]⟩ : ConstructorImage).objectFields.map
                  ImageValue.source) =
            if a + 1 = i then 1 else 0 := by
        cases i with
        | zero => simp [HeapImage.listTail, ImageValue.source,
            CertiLean.Runtime.ownedAddressCount, CertiLean.Runtime.Value.ownedAddressCount]
        | succ k =>
          simp only [HeapImage.listTail, ImageValue.source, List.map_cons, List.map_nil,
            CertiLean.Runtime.ownedAddressCount, CertiLean.Runtime.Value.ownedAddressCount]
          by_cases h : k = a
          · subst h; simp
          · simp [h]; omega
      rw [head]
      constructor
      · split
        · have := zero (by omega)
          omega
        · omega
      · intro lt
        have := zero (by omega)
        split
        · omega
        · omega

/-- **List images are unshared (every list).** The heap image `HeapImage.ofList index l` of a list
of boxed elements is unshared at the owned arguments among the value of the list
(`HeapImage.listTail l.length`), for every borrow flags `flags`: each cell is referenced once, by
the next cell or by the value of the list. -/
theorem HeapImage.ofList_unshared {B : Type} (index : B → Nat) (l : List B) (flags : List Bool) :
    ImageUnshared (HeapImage.ofList index l)
      (CertiLean.Runtime.ownedArguments flags [HeapImage.listTail l.length]) :=
  CertiLean.Source.Ownership.Invariant.ImageUnshared.sublist
    (fun a _ => by
      have counted := (HeapImage.ownedAddressCount_listCells index a 0 l.reverse).1
      rw [Nat.zero_add, List.length_reverse] at counted
      exact counted)
    (CertiLean.Runtime.ownedArguments_sublist _ _)

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}

/--
**A covered module called on placed arguments returns at the top level (claim level 1, all
programs).** For a covered module `P` over `primitives` with signatures `signatures`
(`CoveredModule`), a name that `signatures` maps to `signature`, arguments placed by a heap image
(`ImageArguments`) of the parameter types (`typed`), whose owned arguments share no object with
each other or with the object fields of the image (`unshared`), fixed by the cast to the parameter
types of the generated function in the memory built from any initial memory `initialMemory`
(`casted`), and every headroom with `1 + (headroom + signature.cost) < 2 ^ 31`: some world carries
the `HeapBoundary` of the source state of the image in the placed memory, and every closed call of
`P` of the name on the source arguments from that state is matched, at every call continuation
`continuation` (`stop` or a caller frame), by the call of the generated C function on the C
arguments: it steps to a state that returns a value to `continuation.callContinuation`, the
returning state of `Source.Claim.clightRun`, related to the source result in a world extending
the first.

From `HeapBoundary.of_imageArguments` and the top-level call of `CoveredModule.coveredCalls` with
no caller frame (`CountedClightCallReturn.returning`), at `Entry` for the owned arguments
(`ImageArguments.entry`), in the heap scope (`HeapImage.source_childrenPresent`,
`HeapImage.source_cascadeHeap`).
-/
theorem CoveredModule.returning_of_imageArguments
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures)
    {name : Name} {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + signature.cost) < 2 ^ 31)
    (typed : ParametersTyped signature.callee.declaration.params.toList inputs.sources)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (signature.callee.lowered.function.parameters.map Prod.snd)
        (inputs.targets initialMemory)) :
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + signature.cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave name inputs.sources inputs.image.source
              finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal signature.callee.lowered.function)
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  CountedClightCallReturn.returning_of_imageArguments inputs initialMemory room
    (fun call => ((module.coveredCalls signature_eq call).2 []
        (by rw [List.append_nil]; exact inputs.entry unshared)
        ⟨HeapImage.source_childrenPresent inputs.wellFormed, HeapImage.source_cascadeHeap _⟩
        inputs.allocated).1 typed headroom room) casted

/-- **`ReturnsCorrectly` for a covered module, neither level 2 nor level 3.** For a covered module
`P` (`CoveredModule`), a name that `signatures` maps to `signature`, inputs `A` placed by the
`ImageArguments` `arguments a`, with the parameter types (`typed`), owned arguments that share no
object with each other or with the object fields of the image (`unshared`) and Clight arguments
cast to the parameter types in every memory (`casted`), and every headroom with
`1 + (headroom + signature.cost) < 2 ^ 31`: if the closed call of `name` on the placed source
arguments of every input `a` returns the scalar `result (spec a)`, the generated function of `name`
returns `scalarValue (result (spec a))` from every call on the memory and arguments placed in some
memory, at every call continuation (`CoveredModule.returning_of_imageArguments`,
`BlockAllocation.ValueRelation.eq_scalarValue`). -/
theorem CoveredModule.returnsCorrectly_of_imageArguments
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures)
    {name : Name} {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature) {A B : Type}
    (arguments : A → ImageArguments)
    (typed : ∀ a,
      ParametersTyped signature.callee.declaration.params.toList (arguments a).sources)
    (unshared : ∀ a,
      ImageUnshared (arguments a).image
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) (arguments a).values))
    (casted : ∀ a initialMemory,
      ArgumentsCasted program runtime ((arguments a).image.target initialMemory).1
        (signature.callee.lowered.function.parameters.map Prod.snd)
        ((arguments a).targets initialMemory))
    {headroom : Nat} (room : 1 + (headroom + signature.cost) < 2 ^ 31)
    (result : B → CertiLean.Runtime.Scalar)
    (injective : ∀ b b',
      CertiLean.EndToEnd.scalarValue (result b) =
          CertiLean.EndToEnd.scalarValue (result b') → b = b')
    (spec : A → B)
    (source : ∀ a, ∃ finalState,
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name (arguments a).sources (arguments a).image.source finalState
        (.scalar (result (spec a)))) :
    Source.Claim.ReturnsCorrectly
      (Source.Claim.clightRun program runtime signature.callee.lowered.function)
      ((Source.Claim.clightSetupInputs program runtime fun a initialMemory =>
          (((arguments a).image.target initialMemory).1,
            (arguments a).targets initialMemory)).atCalls
        fun _ _ represented => represented)
      (Source.Claim.clightOutputs program runtime
        (fun b => CertiLean.EndToEnd.scalarValue (result b)) injective)
      spec := by
  rintro a ⟨callArguments, memory, continuation⟩ ⟨⟨initialMemory, memory_eq, arguments_eq⟩, isCall⟩
  obtain ⟨_, -, returns⟩ := module.returning_of_imageArguments signature_eq (arguments a)
    initialMemory room (typed a) (unshared a) (casted a initialMemory)
  obtain ⟨_, call⟩ := source a
  obtain ⟨value, finalMemory, _, traces, steps, -, related⟩ := returns call isCall
  dsimp only at memory_eq arguments_eq
  subst memory_eq arguments_eq
  exact ⟨value, ⟨traces, finalMemory, steps⟩, related.eq_scalarValue⟩

end CertiLean.CompCert.V318.Concrete.Runtime
