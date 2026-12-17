/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredImage
import CertiLean.Simulation.Concrete.Heap.CoveredReadModule

/-!
# Covered read calls on the arguments of a heap image, from warm worlds

The analogue of `CoveredModule.returning_of_imageArguments` (`Heap/CoveredImage.lean`) for a
module whose bodies read ground statics and once cells (`CoveredReadModule above`):

* `CountedClightCallReturnAt.returning`: a top-level counted call from the caller worlds of a
  premise returns at every call continuation from a world with the premise.
* `CoveredEntryRefinesWarm above projectionIds primitives P name signature`: for arguments placed
  by a heap image, some world carries the `HeapBoundary` of the image and maps no object to a block
  of the caller's initial memory, and for every set of valid caller blocks that the world avoids,
  when `above` holds there, every closed call of `P` of the
  name is matched by the call of the generated function at every call continuation. At
  `above := fun _ _ _ => True` the premise is trivial.
* `CoveredReadModule.coveredEntryRefinesWarm`: every signature of a `CoveredReadModule above` has
  `CoveredEntryRefinesWarm above`, for every program, module, premise and tables.
* `HeapImage.heapBoundary_sourceFrom`: an image placed after a caller state with the
  `HeapBoundary`, whose objects may be of any kind (static strings included), gives the
  `HeapBoundary` of the state after the image in a world that extends the caller's world.
* `HeapImage.sourceFrom_entry`: the state after an image placed after uncounted objects (persistent
  statics) is at `Entry` for the roots of the image.
* `CoveredEntryRefinesWarmFrom above projectionIds primitives P name signature`: the claim of
  `CoveredEntryRefinesWarm` for arguments placed by an image after a caller state with the
  `HeapBoundary` whose objects are uncounted (the persistent statics of the caller, static strings
  included), from a world that extends the caller's world.
* `CoveredReadModule.coveredEntryRefinesWarmFrom`: every signature of a `CoveredReadModule above`
  has `CoveredEntryRefinesWarmFrom above`, for every program, module, premise and tables.
* `CoveredEntryRefinesWarmFrom.coveredEntryRefinesWarm`: the claim after a caller state gives
  `CoveredEntryRefinesWarm` (the empty caller state).
-/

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
open CertiLean.Source.Ownership.Invariant (Entry ImageUnshared)

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}

/-- **A top-level counted call from the worlds of a premise returns at every call continuation.**
Under the premises of `CountedClightCallReturnAt premise` at a caller world where `premise`
holds, the call of `function` with a call continuation `continuation` steps to a state that
returns the result value to `continuation.callContinuation`, with a result value related to
`result` in a world extending `allocation`, as `CountedClightCallReturn.returning`. -/
theorem CountedClightCallReturnAt.returning
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    {headroom finalHeadroom : Nat} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (run :
      CountedClightCallReturnAt premise program runtime projectionIds function resultTyped
        headroom finalHeadroom arguments state finalState result)
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    (call : continuation.IsCall)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (counts : CountsReady headroom allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (holds : premise reserved allocation memory)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues continuation memory)
        traces (.returning resultValue continuation.callContinuation finalMemory) ∧
      allocation.Extends finalAllocation ∧
      finalAllocation.ValueRelation result resultValue := by
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, -, -, -,
      valueRelated, -⟩ :=
    run reserved allocation memory argumentValues relation counts valid holds related casted
  refine ⟨resultValue, finalMemory, finalAllocation, traces, ?_, extension, valueRelated⟩
  rw [ClightSemantics.Continuation.callContinuation_of_isCall call]
  exact steps.rebase call

/-- **The claim of the covered read route from warm worlds (claim level 1 under `above`).** For
the name `name` of the module `P` over `primitives` at the counted signature `signature`: for
arguments placed by a heap image (`ImageArguments`) of the parameter types, whose owned arguments
share no object with each other or with the object fields of the image (`ImageUnshared`), cast to
the parameter types of the generated function in the memory built from `initialMemory`, and every
headroom with `1 + (headroom + signature.cost) < 2 ^ 31`, some world carries the `HeapBoundary` of
the source state of the image in the placed memory and maps no object to a block valid in
`initialMemory` (the image objects get fresh blocks, so the blocks of the caller's memory, such as
the globals of the statics, are avoided), and for every set `reserved` of blocks valid
in that memory that no object of the world maps to (the caller's blocks, such as the globals of
the statics), when `above` holds at `reserved`, that world and memory, every closed call of `P` of
the name on the source arguments from that state is matched, at every call continuation, by the
call of the generated function: it steps to a state that returns a value related to the source
result in a world extending the first. At `reserved := LocalBlock HeapImage.noLocals` (no block)
both conditions on `reserved` hold. -/
def CoveredEntryRefinesWarm (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives) (P : List (Decl .impure)) (name : Name)
    (signature : CountedSignature certified program runtime) : Prop :=
  ∀ (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat},
    1 + (headroom + signature.cost) < 2 ^ 31 →
    ParametersTyped signature.callee.declaration.params.toList inputs.sources →
    ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) inputs.values) →
    ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (signature.callee.lowered.function.parameters.map Prod.snd)
        (inputs.targets initialMemory) →
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + signature.cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        (allocation.embedding.Avoids fun block => initialMemory.validBlock block) ∧
        ∀ reserved : Block → Prop,
          (∀ block, reserved block → (inputs.image.target initialMemory).1.validBlock block) →
          allocation.embedding.Avoids reserved →
          above reserved allocation (inputs.image.target initialMemory).1 →
          ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
            Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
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
                  finalAllocation.ValueRelation result resultValue

/-- **Every signature of a covered read module has the claim of the covered read route from warm
worlds, for all programs.** For a `CoveredReadModule above` `P` and a name that `signatures` maps
to `signature`, `CoveredEntryRefinesWarm above` holds: the world of
`HeapBoundary.of_imageArgumentsFresh`
and, from it, the top-level call of `CoveredReadModule.coveredCalls` with no caller frame
(`CountedClightCallReturnAt.returning`), at `Entry` for the owned arguments
(`ImageArguments.entry`), in the heap scope, at every set of reserved blocks of the caller. -/
theorem CoveredReadModule.coveredEntryRefinesWarm
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (module :
      CoveredReadModule above projectionIds primitives P signatures pointers cells value)
    {name : Name} {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature) :
    CoveredEntryRefinesWarm above projectionIds primitives P name signature := by
  intro inputs initialMemory headroom room typed unshared casted
  obtain ⟨allocation, ⟨boundary, related, -⟩, fresh⟩ :=
    HeapBoundary.of_imageArgumentsFresh projectionIds inputs initialMemory room
  refine ⟨allocation, boundary, fresh, fun reserved valid avoids holds _ _ call _ isCall => ?_⟩
  exact
    (((module.coveredCalls call).1 signature signature_eq).2 []
        (by rw [List.append_nil]; exact inputs.entry unshared)
        ⟨HeapImage.source_childrenPresent inputs.wellFormed, HeapImage.source_cascadeHeap _⟩
        inputs.allocated).1 typed headroom room |>.returning isCall
      { boundary.relation with avoidsReserved := avoids } boundary.counts valid ⟨holds, valid⟩
      related casted

/-- **Input placement after a caller state.** For a source state `base` with the `HeapBoundary`
(no shape claims, the blocks of no local reserved) in `baseMemory` at the world `baseAllocation`,
whose objects have the C values `objects` (`base.next = objects.length`, and every image value
well-formed among them related at `baseAllocation`), every image `image` well-formed after them,
and every headroom with `1 + headroom < 2 ^ 31`: some world carries the `HeapBoundary` of
`HeapImage.sourceFrom base image` in the memory `(HeapImage.targetFrom baseMemory objects image).1`
that places the image after `baseMemory`, relates every image value well-formed among all objects
to its C value, extends `baseAllocation` (every object of `base`, such as a static string of the
caller, keeps its block), and avoids every set of blocks valid in `baseMemory` that
`baseAllocation` avoids. The objects of `base` may be of any kind (their counts come from the
boundary of `base`); the image objects are constructors with count 1. `HeapBoundary.of_heapImage`
is the case of the empty state. -/
theorem HeapImage.heapBoundary_sourceFrom (ids : ProjectionHeaderClight.Identifiers)
    (image : HeapImage) {base : CertiLean.Runtime.State} {objects : List Value}
    {baseAllocation : BlockAllocation} {baseMemory : Memory.State} {headroom : Nat}
    (boundary :
      HeapBoundary ids (LocalBlock HeapImage.noLocals) (fun _ => none) headroom baseAllocation
        base baseMemory)
    (next_eq : base.next = objects.length)
    (values :
      ∀ value : ImageValue, value.WellFormed objects.length →
        baseAllocation.ValueRelation value.source (value.target objects))
    (wellFormed : HeapImage.WellFormedFrom objects.length image)
    (room : 1 + headroom < 2 ^ 31) :
    ∃ allocation,
      HeapBoundary ids (LocalBlock HeapImage.noLocals) (fun _ => none) headroom allocation
          (HeapImage.sourceFrom base image) (HeapImage.targetFrom baseMemory objects image).1 ∧
        (∀ value : ImageValue, value.WellFormed (objects.length + image.length) →
          allocation.ValueRelation value.source
            (value.target (HeapImage.targetFrom baseMemory objects image).2)) ∧
        baseAllocation.Extends allocation ∧
        ∀ reserved : Block → Prop, (∀ block, reserved block → baseMemory.validBlock block) →
          baseAllocation.embedding.Avoids reserved → allocation.embedding.Avoids reserved := by
  have locals :
      Memory.LocalAllocationInvariant CompositeEnvironment.empty HeapImage.noLocals
        baseMemory := by
    constructor <;> intros <;> simp_all [HeapImage.noLocals]
  obtain ⟨allocation, relation, related, avoids, extension, -⟩ :=
    HeapImage.exists_stateRelation_targetFrom ids image objects baseAllocation base baseMemory
      ⟨boundary.relation, locals⟩ next_eq values wellFormed
  refine
    ⟨allocation,
      ⟨⟨relation.runtime.sourceWellFormed.heapBelowNext, fun _ value _ => Shaped.none _ value⟩,
        relation.runtime, ?_⟩,
      related, extension, avoids⟩
  intro address object lookup
  by_cases below : address < base.next
  · rw [HeapImage.sourceFrom_heap_below base image address below] at lookup
    exact boundary.counts.preserveTarget boundary.relation extension
      (HeapImage.preservesExistingBlocks_targetFrom image baseMemory objects) address object
      lookup
  · have bound : address < base.next + image.length := by
      rw [← HeapImage.next_sourceFrom, relation.runtime.sourceNext_eq]
      exact relation.runtime.heapAddressBelow lookup
    obtain ⟨j, rfl⟩ : ∃ j, address = base.next + j :=
      ⟨address - base.next, (Nat.add_sub_of_le (Nat.le_of_not_lt below)).symm⟩
    have object_eq :=
      (HeapImage.sourceFrom_heap_add base image j (Nat.lt_of_add_lt_add_left bound)).symm.trans
        lookup
    obtain rfl := Option.some.inj object_eq
    exact
      ⟨(relation.runtime.constructors _ _ _ _ _ lookup rfl).headerRead.rcRead, room,
        fun _ => relation.runtime.countWritable lookup rfl nofun⟩

/-- **The state after an image placed after uncounted objects is at `Entry`.** For a source state
`base` whose objects lie below its `next`, are present at every address below it, are all
uncounted (persistent statics: `count?` is `none`) and own no edge into an address at or beyond
`next`, an image `image` and roots `roots` well-formed among all objects, with no object of the
image referenced twice among the object fields of the image and `roots`: the state
`HeapImage.sourceFrom base image` is at `Entry` for the source values of `roots`. Every image
object has count 1; the objects of `base` have no count to cover. `HeapImage.source_entry` is the
case of the empty state. -/
theorem HeapImage.sourceFrom_entry {image : HeapImage} {base : CertiLean.Runtime.State}
    {roots : List ImageValue} (below : base.HeapBelowNext)
    (present : ∀ address, address < base.next → (base.heap address).isSome)
    (uncounted :
      ∀ address object, base.heap address = some object →
        object.header.references.count? = none)
    (edges : ∀ target, base.next ≤ target → base.heapOwnedCount target = 0)
    (formed : ∀ value ∈ roots, value.WellFormed (base.next + image.length))
    (unshared :
      ∀ index, base.next ≤ index → index < base.next + image.length →
        CertiLean.Runtime.ownedAddressCount index
          ((image.flatMap (·.objectFields) ++ roots).map ImageValue.source) ≤ 1) :
    Entry (roots.map ImageValue.source) (HeapImage.sourceFrom base image)
      (HeapImage.sourceFrom base image) := by
  have next_eq : (HeapImage.sourceFrom base image).next = base.next + image.length :=
    HeapImage.sourceFrom_next image base
  have laterBelow : (HeapImage.sourceFrom base image).HeapBelowNext :=
    HeapImage.sourceFrom_heapBelowNext image base below
  refine ⟨CertiLean.Source.Ownership.Invariant.Rel.refl _, laterBelow,
    fun address object references lookup count => ?_, fun address member => ?_⟩
  · by_cases old : address < base.next
    · rw [HeapImage.sourceFrom_heap_below base image address old] at lookup
      rw [uncounted address object lookup] at count
      cases count
    · have bound : address < base.next + image.length :=
        next_eq ▸ laterBelow address object lookup
      obtain ⟨j, rfl⟩ : ∃ j, address = base.next + j :=
        ⟨address - base.next, (Nat.add_sub_of_le (Nat.le_of_not_lt old)).symm⟩
      have object_eq :=
        (HeapImage.sourceFrom_heap_add base image j (Nat.lt_of_add_lt_add_left bound)).symm.trans
          lookup
      obtain rfl := Option.some.inj object_eq
      have one : references = 1 := (Option.some.inj count).symm
      have counted :
          (HeapImage.sourceFrom base image).heapOwnedCount (base.next + j) =
            CertiLean.Runtime.ownedAddressCount (base.next + j)
              ((image.flatMap (·.objectFields)).map ImageValue.source) := by
        have hcount := HeapImage.sourceFrom_heapOwnedCountExcept image base (base.next + j)
        simp only [CertiLean.Runtime.State.heapOwnedCountExcept,
          CertiLean.Runtime.Heap.ownedCountUpToExcept_nil] at hcount
        have baseZero := edges (base.next + j) (Nat.le_add_right _ _)
        simp only [CertiLean.Runtime.State.heapOwnedCount] at baseZero ⊢
        rw [hcount, baseZero, Nat.zero_add]
      have shared := unshared (base.next + j) (Nat.le_add_right _ _) bound
      rw [List.map_append, CertiLean.Runtime.ownedAddressCount_append] at shared
      rw [counted, CertiLean.Runtime.ownedAddressCount_nil, one]
      omega
  · obtain ⟨value, value_mem, source_eq⟩ := List.mem_map.mp member
    cases value with
    | tagged _ => cases source_eq
    | ref index =>
        cases source_eq
        exact HeapImage.sourceFrom_isSome image base present address
          (next_eq ▸ formed _ value_mem)

/-- **The claim of the covered read route from warm worlds after a caller state (claim level 1
under `above`).** For the name `name` of the module `P` over `primitives` at the counted signature
`signature`: for a caller state `base` with the `HeapBoundary` in `baseMemory` at the world
`baseAllocation` (headroom `headroom + signature.cost`, with `1 + (headroom + signature.cost) <
2 ^ 31`), whose objects have the C values `objects` (`base.next = objects.length`, every image
value well-formed among them related at `baseAllocation`), are present at every address below
`next`, are uncounted (the persistent statics of the caller, such as static strings) with children
that are image values well-formed below `next`, and own no edge into an address at or beyond
`next`; an image `image` well-formed after them; and arguments `values` well-formed among all
objects, whose owned arguments share no image object with each other or with the object fields of
the image, of the parameter types and cast to the parameter types of the generated function in
the memory `(HeapImage.targetFrom baseMemory objects image).1`: some world carries the
`HeapBoundary` of `HeapImage.sourceFrom base image` in that memory, extends `baseAllocation`
(every caller object keeps its block) and avoids every set of blocks valid in `baseMemory` that
`baseAllocation` avoids, and for every set `reserved` of blocks valid in the placed memory that
the world avoids, when `above` holds at `reserved`, that world and memory, every closed call of
`P` of the name on the source arguments from `HeapImage.sourceFrom base image` is matched, at
every call continuation, by the call of the generated function: it steps to a state that returns
a value related to the source result in a world extending the first. -/
def CoveredEntryRefinesWarmFrom (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives) (P : List (Decl .impure)) (name : Name)
    (signature : CountedSignature certified program runtime) : Prop :=
  ∀ (base : CertiLean.Runtime.State) (baseAllocation : BlockAllocation)
    (baseMemory : Memory.State) (objects : List Value) (image : HeapImage)
    (values : List ImageValue) {headroom : Nat},
    1 + (headroom + signature.cost) < 2 ^ 31 →
    HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
        (headroom + signature.cost) baseAllocation base baseMemory →
    base.next = objects.length →
    (∀ value : ImageValue, value.WellFormed objects.length →
      baseAllocation.ValueRelation value.source (value.target objects)) →
    (∀ address, address < base.next → (base.heap address).isSome) →
    (∀ address object, base.heap address = some object →
      object.header.references = .uncounted ∧
        ∃ fields : List ImageValue,
          object.payload.synchronousChildren? = some (fields.map ImageValue.source) ∧
            ∀ value ∈ fields, value.WellFormed base.next) →
    (∀ target, base.next ≤ target → base.heapOwnedCount target = 0) →
    HeapImage.WellFormedFrom objects.length image →
    (∀ value ∈ values, value.WellFormed (objects.length + image.length)) →
    (∀ index, objects.length ≤ index → index < objects.length + image.length →
      CertiLean.Runtime.ownedAddressCount index
        ((image.flatMap (·.objectFields) ++
            CertiLean.Runtime.ownedArguments
              (signature.callee.declaration.params.toList.map (·.borrow)) values).map
          ImageValue.source) ≤ 1) →
    ParametersTyped signature.callee.declaration.params.toList (values.map ImageValue.source) →
    ArgumentsCasted program runtime (HeapImage.targetFrom baseMemory objects image).1
        (signature.callee.lowered.function.parameters.map Prod.snd)
        (values.map (ImageValue.target (HeapImage.targetFrom baseMemory objects image).2)) →
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + signature.cost) allocation (HeapImage.sourceFrom base image)
          (HeapImage.targetFrom baseMemory objects image).1 ∧
        baseAllocation.Extends allocation ∧
        (∀ reserved : Block → Prop, (∀ block, reserved block → baseMemory.validBlock block) →
          baseAllocation.embedding.Avoids reserved → allocation.embedding.Avoids reserved) ∧
        ∀ reserved : Block → Prop,
          (∀ block, reserved block →
            (HeapImage.targetFrom baseMemory objects image).1.validBlock block) →
          allocation.embedding.Avoids reserved →
          above reserved allocation (HeapImage.targetFrom baseMemory objects image).1 →
          ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
            Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave name (values.map ImageValue.source)
                (HeapImage.sourceFrom base image) finalState result →
            ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
              continuation.IsCall →
              ∃ resultValue finalMemory finalAllocation traces,
                ClightSemantics.Steps (clightModel program runtime)
                    (Clight1FunctionEntry program runtime)
                    (.calling (.internal signature.callee.lowered.function)
                      (values.map
                        (ImageValue.target (HeapImage.targetFrom baseMemory objects image).2))
                      continuation (HeapImage.targetFrom baseMemory objects image).1)
                    traces
                    (.returning resultValue continuation.callContinuation finalMemory) ∧
                  allocation.Extends finalAllocation ∧
                  finalAllocation.ValueRelation result resultValue

/-- **Every signature of a covered read module has the claim of the covered read route from warm
worlds after a caller state, for all programs.** For a `CoveredReadModule above` `P` and a name
that `signatures` maps to `signature`, `CoveredEntryRefinesWarmFrom above` holds: the world of
`HeapImage.heapBoundary_sourceFrom` and, from it, the top-level call of
`CoveredReadModule.coveredCalls` with no caller frame (`CountedClightCallReturnAt.returning`), at
`Entry` for the owned arguments (`HeapImage.sourceFrom_entry`), with every child present and
every object uncounted or a single-threaded constructor, at every set of reserved blocks of the
caller. -/
theorem CoveredReadModule.coveredEntryRefinesWarmFrom
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (module :
      CoveredReadModule above projectionIds primitives P signatures pointers cells value)
    {name : Name} {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature) :
    CoveredEntryRefinesWarmFrom above projectionIds primitives P name signature := by
  intro base baseAllocation baseMemory objects image values headroom room boundary next_eq
    baseValues present baseObjects edges wellFormed formed unshared typed casted
  obtain ⟨allocation, laterBoundary, related, extension, avoidsLater⟩ :=
    HeapImage.heapBoundary_sourceFrom projectionIds image boundary next_eq baseValues wellFormed
      room
  refine ⟨allocation, laterBoundary, extension, avoidsLater,
    fun reserved valid avoids holds _ _ call _ isCall => ?_⟩
  have laterNext : (HeapImage.sourceFrom base image).next = objects.length + image.length := by
    rw [HeapImage.sourceFrom_next, next_eq]
  have allPresent :
      ∀ address, address < (HeapImage.sourceFrom base image).next →
        ((HeapImage.sourceFrom base image).heap address).isSome :=
    HeapImage.sourceFrom_isSome image base present
  have entry :
      Entry
        (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow))
            (values.map ImageValue.source) ++ [])
        (HeapImage.sourceFrom base image) (HeapImage.sourceFrom base image) := by
    rw [List.append_nil, CertiLean.Runtime.ownedArguments_map]
    refine HeapImage.sourceFrom_entry boundary.invariant.heapBelowNext present
      (fun address object lookup => by
        simp [(baseObjects address object lookup).1, CertiLean.Runtime.RefCount.count?])
      edges (fun value member => ?_) (by rw [next_eq]; exact unshared)
    rw [next_eq]
    exact formed value ((CertiLean.Runtime.ownedArguments_sublist _ _).subset member)
  have allocated :
      ∀ address, CertiLean.Runtime.Value.heap address ∈ values.map ImageValue.source →
        ((HeapImage.sourceFrom base image).heap address).isSome := by
    intro address member
    obtain ⟨value, value_mem, source_eq⟩ := List.mem_map.mp member
    cases value with
    | tagged _ => cases source_eq
    | ref index =>
        cases source_eq
        have bound : address < objects.length + image.length := formed _ value_mem
        rw [← laterNext] at bound
        exact allPresent address bound
  have childrenPresent :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent (HeapImage.sourceFrom base image) := by
    intro address object lookup
    have formedFrom : HeapImage.WellFormedFrom base.next image := by
      rw [next_eq]
      exact wellFormed
    obtain ⟨fields, children, fieldsFormed⟩ :=
      HeapImage.sourceFrom_children image base formedFrom
        (fun address object lookup => (baseObjects address object lookup).2) address object lookup
    refine ⟨_, children, fun child member => ?_⟩
    obtain ⟨field, field_mem, rfl⟩ := List.mem_map.mp member
    cases field with
    | tagged _ => trivial
    | ref index => exact allPresent index (fieldsFormed _ field_mem)
  have cascadeHeap : (HeapImage.sourceFrom base image).CascadeHeap :=
    HeapImage.sourceFrom_heap
      (P := fun object =>
        object.header.references = .uncounted ∨
          ∃ references objectFields usizeFields scalarBytes,
            object.header.references = .singleThreaded references ∧
              object.payload = .constructor objectFields usizeFields scalarBytes)
      (fun _ _ => .inr ⟨1, _, _, _, rfl, rfl⟩) image base
      (fun address object lookup => .inl (baseObjects address object lookup).1)
  have argumentsRelated :
      ∀ arguments : List ImageValue,
        (∀ value ∈ arguments, value.WellFormed (objects.length + image.length)) →
          allocation.ArgumentsRelation (arguments.map ImageValue.source)
            (arguments.map
              (ImageValue.target (HeapImage.targetFrom baseMemory objects image).2)) := by
    intro arguments
    induction arguments with
    | nil => intro _; exact .nil
    | cons value rest ih =>
        intro argumentsFormed
        exact
          .cons (related value (argumentsFormed value (.head _)))
            (ih fun other member => argumentsFormed other (.tail _ member))
  exact
    (((module.coveredCalls call).1 signature signature_eq).2 [] entry
        ⟨childrenPresent, cascadeHeap⟩ allocated).1 typed headroom room |>.returning isCall
      { laterBoundary.relation with avoidsReserved := avoids } laterBoundary.counts valid
      ⟨holds, valid⟩ (argumentsRelated values formed) casted

/-- **The claim after a caller state gives the claim from the empty state.**
`CoveredEntryRefinesWarmFrom above` gives `CoveredEntryRefinesWarm above`: at the empty caller
state with no objects, in the world of `HeapBoundary.of_heapImage` of the empty image in the
initial memory, every premise on the caller state holds (no object, no edge), and that world
avoids the blocks of the initial memory, so the image world does too. -/
theorem CoveredEntryRefinesWarmFrom.coveredEntryRefinesWarm
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Decl .impure)} {name : Name}
    {signature : CountedSignature certified program runtime}
    (claim : CoveredEntryRefinesWarmFrom above projectionIds primitives P name signature) :
    CoveredEntryRefinesWarm above projectionIds primitives P name signature := by
  intro inputs initialMemory headroom room typed unshared casted
  obtain ⟨baseAllocation, baseBoundary, -, baseValues, baseAvoids⟩ :=
    HeapBoundary.of_heapImage projectionIds [] trivial initialMemory room
  obtain ⟨allocation, boundary, -, avoidsLater, calls⟩ :=
    claim CertiLean.Runtime.State.empty baseAllocation initialMemory [] inputs.image
      inputs.values room baseBoundary rfl baseValues
      (fun _ below => absurd below (Nat.not_lt_zero _)) (fun _ _ lookup => by cases lookup)
      (fun _ _ => rfl) inputs.wellFormed
      (fun value member => by
        rw [List.length_nil, Nat.zero_add]
        exact inputs.valuesWellFormed value member)
      (fun index _ bound => unshared index (by
        rw [List.length_nil, Nat.zero_add] at bound
        exact bound))
      typed casted
  exact ⟨allocation, boundary, avoidsLater _ (fun _ valid => valid) baseAvoids, calls⟩

end CertiLean.CompCert.V318.Concrete.Runtime
