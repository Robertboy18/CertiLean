/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.KnownRelease
import CertiLean.Simulation.Concrete.Data.ReleaseCascade

/-!
# The known-layout release `lean_dec_ref_known` against the source release

`lean_dec_ref_known(o, n)` of `lean.h` runs `lean_dec` on the first `n` object fields of an
exclusive constructor while the constructor is still allocated, and then frees it. The source
release erases the constructor first and releases the field prefix from the erased state
(`ReferenceDecrement.knownExclusive_release`, which holds on every heap). This module pairs the
two:

* `SynchronousRelease.split_append`: a depth-first release of `first ++ rest` to the empty
  worklist releases `first` completely before `rest`.
* `BlockAllocation.AvoidsLive.release`: a reserved family that holds the block of no live object
  holds none after a release run either.
* `AllocationStateRelation.eraseObject`, `GeneratedFunctionStateRelation.eraseObject` and
  `CountsReady.eraseObject`: the relations hold of the state with an object erased and the same
  memory; `AllocationStateRelation.free_of_avoidsLive`,
  `GeneratedFunctionStateRelation.free_of_avoidsLive` and `CountsReady.free_of_avoidsLive`: they
  survive a free of a block that no live object has; `MpzHeaders.keepsErase`: the headers of the
  big numbers survive the erasure.
* `GeneratedFunctionStateRelation.exists_heapRelease`: `lean_dec_ref` on the block of any heap
  object (`DecRefRuntimeLayer.Release`) against every source release of one pointer to it, when
  the objects that the release may touch are of the kinds that the cascade frees
  (`ReleaseKinds`).
* `GeneratedFunctionStateRelation.exists_knownDrops`: the loop of `lean_dec_ref_known` over the
  object fields of a constructor block (`RefCountRuntimeLayer.KnownDrops`) against the source
  release of the field prefix from a state where no live object has that block.
* `GeneratedFunctionStateRelation.avoidsLive_eraseObject`: no live object of the erased state
  has the block of the erased object; `GeneratedFunctionStateRelation.exists_constructorFree`: the
  free of the block of a counted constructor (`RefCountRuntimeLayer.ConstructorFree`) in a later
  memory and state where no live object has it.
* `GeneratedFunctionStateRelation.exists_knownExclusive`: the loop and the free
  (`RefCountRuntimeLayer.ConstructorFree`) of an exclusive constructor against the source release
  of its field prefix from the erased state.
* `GeneratedFunctionStateRelation.exists_knownCall`: the call `lean_dec_ref_known(o, n)`
  (`RefCountRuntimeLayer.Call`, both branches) against every source decrement
  `dec x 1 c false (some n)` of a heap object.
* `GeneratedFunctionStateRelation.exists_deleteCall`: the call `lean_del_object(o)`
  (`RefCountRuntimeLayer.Call.heapDel`) against the source deletion `del x` of a counted
  constructor (`DeleteObject.heap`).

All results hold for every source state and memory related by the state relation of the
generated function (compiler IR → C refinement): the releases on every heap where their worklist is
`ReleaseKinds ... closures bigs scalars arrays thunks`, for all values of the flags (when `closures`
holds, the release may free closures, and the closures of the heap are related to their blocks,
`EmbeddedClosureHeapRelation` for some code map; when `bigs` holds, it may free big numbers, and
their blocks have the headers of big numbers, `MpzHeaders`; when `scalars` holds, it may free
strings and scalar arrays, and their blocks have the headers of their kinds, `PayloadHeaders
Payload.ScalarOf true`; when `arrays` holds, it may free arrays, and when `thunks` holds, thunks and
references, and the blocks of the counted ones hold their headers and the words of their children,
`ContainersHeld`),
the deletion for every counted constructor. The kinds ask nothing of the counts: the source release
ends, so an object that it pops is allocated and its count is not zero.
The releases also keep every entry premise of the stated `Keeps` classes (`KeepsDecrement`,
`KeepsRelease`, `KeepsErase`, `KeepsFree`), so a simulation that carries such a premise survives
them.
-/

namespace CertiLean.Runtime

/-- A release step on a worklist `item :: first ++ rest` is the same step on `item :: first`
followed by `rest`. -/
theorem SynchronousReleaseStep.unappend {item : Value} {first rest worklist' : List Value}
    {state state' : State}
    (step : SynchronousReleaseStep (item :: (first ++ rest)) state worklist' state') :
    ∃ shorter, worklist' = shorter ++ rest ∧
      SynchronousReleaseStep (item :: first) state shorter state' := by
  cases step with
  | tagged => exact ⟨first, rfl, .tagged _ _ _⟩
  | uncounted lookup references => exact ⟨first, rfl, .uncounted lookup references⟩
  | nonfinal lookup decrement => exact ⟨first, rfl, .nonfinal lookup decrement⟩
  | final lookup final children =>
    exact ⟨_ ++ first, (List.append_assoc _ _ _).symm, .final lookup final children⟩

/-- A depth-first release run of `first ++ rest` to the empty worklist releases `first`
completely, to some `middle`, and then `rest` from `middle`. -/
theorem SynchronousRelease.split_append {first rest : List Value} {state final : State}
    (release : SynchronousRelease (first ++ rest) state [] final) :
    ∃ middle, SynchronousRelease first state [] middle ∧
      SynchronousRelease rest middle [] final := by
  suffices general : ∀ {worklist target : List Value} {state final : State},
      SynchronousRelease worklist state target final → target = [] →
        ∀ {first rest : List Value}, worklist = first ++ rest →
          ∃ middle, SynchronousRelease first state [] middle ∧
            SynchronousRelease rest middle [] final from
    general release rfl rfl
  intro worklist target state final run
  induction run with
  | refl worklist state =>
    intro empty first rest split
    subst empty
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp split.symm
    exact ⟨state, .refl _ _, .refl _ _⟩
  | tail step run next =>
    intro empty first rest split
    subst empty split
    cases first with
    | nil => exact ⟨_, .refl _ _, .tail step run⟩
    | cons item first =>
      obtain ⟨shorter, rfl, shortStep⟩ := SynchronousReleaseStep.unappend step
      obtain ⟨middle, firstRun, restRun⟩ := next rfl rfl
      exact ⟨middle, .tail shortStep firstRun, restRun⟩

/-- A release run to the empty worklist from the empty worklist keeps the state. -/
theorem SynchronousRelease.eq_of_nil {state final : State}
    (release : SynchronousRelease [] state [] final) : final = state := by
  cases release with
  | refl => rfl
  | tail step _ => cases step

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Runtime (ReleaseKinds SynchronousRelease SynchronousReleaseStep)

/-- `AvoidsLive` survives a release step: the step replaces or erases live objects only. -/
theorem BlockAllocation.AvoidsLive.releaseStep {allocation : BlockAllocation}
    {source later : CertiLean.Runtime.State} {reserved : Block → Prop}
    {worklist worklist' : List SourceValue} (avoids : allocation.AvoidsLive source reserved)
    (step : SynchronousReleaseStep worklist source worklist' later) :
    allocation.AvoidsLive later reserved := by
  cases step with
  | tagged => exact avoids
  | uncounted => exact avoids
  | nonfinal lookup _ => exact avoids.replaceObject lookup
  | final => exact avoids.eraseObject _

/-- `AvoidsLive` survives a release run. -/
theorem BlockAllocation.AvoidsLive.release {allocation : BlockAllocation}
    {source later : CertiLean.Runtime.State} {reserved : Block → Prop}
    {worklist worklist' : List SourceValue} (avoids : allocation.AvoidsLive source reserved)
    (release : SynchronousRelease worklist source worklist' later) :
    allocation.AvoidsLive later reserved := by
  induction release with
  | refl => exact avoids
  | tail step _ next => exact next (avoids.releaseStep step)

/-- The world-indexed state relation holds of the state with the object at `address` erased and
the same memory. -/
theorem AllocationStateRelation.eraseObject {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (address : SourceAddress) :
    AllocationStateRelation ids reserved allocation (source.eraseObject address) memory where
  sourceNext_eq := relation.sourceNext_eq
  targetNext_eq := relation.targetNext_eq
  sourceWellFormed :=
    CertiLean.Runtime.State.eraseObject_wellFormed _ _ relation.sourceWellFormed
  avoidsReserved := relation.avoidsReserved
  constructors := by
    intro candidate candidateObject objectFields usizeFields scalarBytes candidateLookup payload
    exact relation.constructors candidate candidateObject objectFields usizeFields scalarBytes
      (CertiLean.Runtime.State.eraseObject_heap_some candidateLookup).2 payload

/-- The world-indexed state relation survives a free of a block that no live object has. -/
theorem AllocationStateRelation.free_of_avoidsLive {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory freed : Memory.State} {block : Block}
    {low high : Int}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (avoids : allocation.AvoidsLive source (· = block))
    (freedEquation : memory.free block low high = some freed) :
    AllocationStateRelation ids reserved allocation source freed where
  sourceNext_eq := relation.sourceNext_eq
  targetNext_eq := (Memory.State.nextBlock_free freedEquation).trans relation.targetNext_eq
  sourceWellFormed := relation.sourceWellFormed
  avoidsReserved := relation.avoidsReserved
  constructors := by
    intro candidate candidateObject objectFields usizeFields scalarBytes candidateLookup payload
    exact
      (relation.constructors candidate candidateObject objectFields usizeFields scalarBytes
          candidateLookup payload).ofAgreesAt
        (Memory.State.nextBlock_free freedEquation)
        (Memory.State.free_agreesAt_of_ne (avoids candidateLookup) freedEquation)

namespace GeneratedFunctionStateRelation

/-- The generated-function state relation holds of the state with the object at `address` erased
and the same memory. -/
theorem eraseObject {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment} {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State} {memory : Memory.State}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (address : SourceAddress) :
    GeneratedFunctionStateRelation ids composites locals allocation (source.eraseObject address)
      memory :=
  ⟨relation.runtime.eraseObject address, relation.callerLocals⟩

/-- The generated-function state relation survives a free of a block that no live object has and
that is no local block. -/
theorem free_of_avoidsLive {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment} {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory freed : Memory.State} {block : Block} {low high : Int}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (avoids : allocation.AvoidsLive source (· = block)) (notLocal : ¬ LocalBlock locals block)
    (freedEquation : memory.free block low high = some freed) :
    GeneratedFunctionStateRelation ids composites locals allocation source freed where
  runtime := relation.runtime.free_of_avoidsLive avoids freedEquation
  callerLocals :=
    relation.callerLocals.free_of_ne
      (fun lookupLocal equal => notLocal ⟨_, _, equal ▸ lookupLocal⟩) freedEquation

end GeneratedFunctionStateRelation

/-- `CountsReady` holds of the state with the object at `address` erased and the same memory. -/
theorem CountsReady.eraseObject {headroom : Nat} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State}
    (counts : CountsReady headroom allocation source memory) (address : SourceAddress) :
    CountsReady headroom allocation (source.eraseObject address) memory :=
  fun candidate candidateObject candidateLookup =>
    counts candidate candidateObject
      (CertiLean.Runtime.State.eraseObject_heap_some candidateLookup).2

/-- The headers of the big numbers are an entry premise kept by the source erasure of a heap
object with no target write (`KeepsErase`): every big number of the erased heap is one of the
source heap, at the same block of the same memory. -/
theorem MpzHeaders.keepsErase : KeepsErase MpzHeaders :=
  fun _ _ headers _ _ value lookup payload below =>
    headers _ _ value (CertiLean.Runtime.State.eraseObject_heap_some lookup).2 payload below

/-- `CountsReady` survives a free of a block that no live object has. -/
theorem CountsReady.free_of_avoidsLive {headroom : Nat} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory freed : Memory.State} {block : Block}
    {low high : Int}
    (counts : CountsReady headroom allocation source memory)
    (avoids : allocation.AvoidsLive source (· = block))
    (freedEquation : memory.free block low high = some freed) :
    CountsReady headroom allocation source freed := by
  intro candidate candidateObject candidateLookup
  obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := counts candidate candidateObject candidateLookup
  have agreement := Memory.State.free_agreesAt_of_ne (avoids candidateLookup) freedEquation
  refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
  · unfold DecRef.CountAt at count ⊢
    rw [← agreement.load]
    exact count
  · rw [← agreement.validAccess]
    exact writable

namespace GeneratedFunctionStateRelation

/--
`lean_dec_ref` on the block of a heap object against the source release of one pointer to it,
when every object that the release may touch is of a kind that the cascade frees
(`ReleaseKinds ... closures bigs scalars arrays thunks`: uncounted, stuck, or a single-threaded
constructor, when `closures` holds a closure whose heap closures are related to their blocks, when
`bigs` holds a big number whose heap big numbers have their headers, when `scalars` holds a string
or a scalar array whose heap strings and scalar arrays have theirs, when `arrays` holds an array and
when `thunks` holds a thunk or a reference, with the counted ones of the heap at their blocks,
`ContainersHeld`). The counts have no premise: the release ends, so the object is allocated and its
count is not zero (`ReleaseRuns.root`). From a memory related to `source` with `CountsReady
headroom`, the effect of `lean_dec_ref` (`DecRefRuntimeLayer.Release`) exists, with no write for an
uncounted object, the store of the decremented count above 1 and the cold release of
`exists_coldRelease` at count
1. Its final memory is related to `later` with `CountsReady headroom`, keeps every entry premise
that is `KeepsDecrement` and `KeepsRelease`, agrees with `memory` on every local block and
preserves every reserved family that holds the block of no live object of `source`.
-/
theorem exists_heapRelease
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {closures bigs scalars arrays thunks : Bool}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (kinds : ReleaseKinds source [.heap address] closures bigs scalars arrays thunks)
    (release : SynchronousRelease [.heap address] source [] later)
    (closureHeap : closures = true →
      ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (headers : bigs = true → MpzHeaders allocation source memory)
    (scalarHeaders : scalars = true →
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory)
    (containers : (arrays || thunks) = true → ContainersHeld allocation source memory := by nofun) :
    ∃ finalMemory,
      DecRefRuntimeLayer.Release memory (allocation.embedding address) finalMemory ∧
        GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
        CountsReady headroom allocation later finalMemory ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise →
          premise allocation source memory → premise allocation later finalMemory) ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
        ∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
          memory.PreservesReservedBlocks reserved finalMemory := by
  obtain ⟨object, lookup, counted⟩ :=
    CertiLean.Runtime.ReleaseRuns.root ⟨kinds, later, release.synchronousReleaseAny⟩
      (List.mem_singleton_self _)
  obtain ⟨⟨rc, count, encodes⟩, _, writable⟩ := counts _ _ lookup
  rcases counted with uncounted | stuck | ⟨references, single, positive, _⟩
  · rw [uncounted] at encodes
    subst encodes
    have kept := release.eq_of_decrementNonfinal_self lookup
      (by rw [uncounted]; rfl) (by rw [uncounted]; intro final; cases final)
    subst kept
    exact ⟨memory, .persistent count, relation, counts, fun _ _ _ holds => holds,
      fun _ _ => Memory.State.AgreesAt.refl _ _,
      fun reserved _ => Memory.State.PreservesReservedBlocks.refl reserved memory⟩
  · rw [stuck] at encodes
    have kept := release.eq_of_decrementNonfinal_self lookup
      (by rw [stuck]; rfl) (by rw [stuck]; intro final; cases final)
    subst kept
    exact ⟨memory, .of_decRef count (CertiLean.Runtime.RcModel.decRef_of_isDropStopped encodes)
        (.inl ⟨rfl, rfl⟩), relation, counts, fun _ _ _ holds => holds,
      fun _ _ => Memory.State.AgreesAt.refl _ _,
      fun reserved _ => Memory.State.PreservesReservedBlocks.refl reserved memory⟩
  · rw [single] at encodes
    have encoded := encodes.2
    by_cases last : references = 1
    · subst last
      have one : rc = 1 := by
        rw [CertiLean.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
        simpa using encoded
      subst one
      obtain ⟨finalMemory, cold, finalRelation, finalCounts, keeps, agree, frame, _⟩ :=
        exists_coldRelease relation counts lookup single kinds release closureHeap headers
          scalarHeaders containers
      exact ⟨finalMemory, .cold count (by decide) (by decide) cold, finalRelation, finalCounts,
        keeps, agree, frame⟩
    · have countAbove : (1 : Int32) < rc := by
        rw [Int32.lt_iff_toInt_lt]
        simp only [Int32.reduceToInt]
        omega
      have notFinal : ¬ object.header.references.Final := by
        rw [single]
        intro final
        cases final
        exact last rfl
      have step := release.decrementNonfinal_of_not_final lookup notFinal false none
      obtain ⟨stored, store⟩ := DecRef.store_some (.int (rc - 1).toUInt32)
        (writable (by rw [single]; nofun))
      have effect : DecrementMemory memory _ stored :=
        ⟨rc, rc - 1, count, CertiLean.Runtime.RcModel.decRef_of_one_lt countAbove, store⟩
      obtain ⟨storedRelation, write⟩ := relation.decrement step effect
      exact ⟨stored, .decrement_of_lt count countAbove store, storedRelation,
        counts.decrement relation.runtime step effect,
        fun _ keepsDecrement _ holds => keepsDecrement relation.runtime step effect holds,
        fun block localBlock => write.agreesAt block localBlock,
        fun reserved avoids => Memory.State.PreservesReservedBlocks.store (avoids lookup) store⟩

/--
The loop of `lean_dec_ref_known` over the object fields of the constructor block `block`, from
field `index` on for `count` fields (`RefCountRuntimeLayer.KnownDrops`), against the source
release of those fields of `objectFields` from `source`, where no live object has `block`: the
word at byte `8 + 8 * position` of `block` is related to field `position` from `index` on. From
a memory related to `source` with `CountsReady headroom`, when the fields are
`ReleaseKinds ... closures bigs scalars arrays thunks` (with the closures of the heap related to
their blocks when `closures` holds, the big numbers with their headers when `bigs` holds, the
strings and scalar arrays with theirs when `scalars` holds, and the arrays, thunks and references at
their blocks when `arrays` or `thunks` holds), the loop exists, and its final memory is related to
the final state of the source release with `CountsReady headroom`, keeps every entry premise that is
`KeepsDecrement` and `KeepsRelease`, agrees with `memory` on every local block and preserves every
reserved family that holds the block of no live object of `source`.
-/
theorem exists_knownDrops
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {objectFields : List SourceValue}
    {block : Block}
    {closures bigs scalars arrays thunks : Bool} :
    ∀ (count : Nat) {index : Nat} {source later : CertiLean.Runtime.State}
      {memory : Memory.State},
      index + count ≤ objectFields.length →
      GeneratedFunctionStateRelation ids composites locals allocation source memory →
      CountsReady headroom allocation source memory →
      allocation.AvoidsLive source (· = block) →
      (∀ position value, objectFields[position]? = some value → index ≤ position →
        value.IsObject ∧ ∃ targetValue,
          ValueRelation allocation.embedding.toBlock value targetValue ∧
            memory.load .int64 block (Int.ofNat (8 + 8 * position)) = some targetValue) →
      ReleaseKinds source ((objectFields.drop index).take count) closures bigs scalars arrays
        thunks →
      SynchronousRelease ((objectFields.drop index).take count) source [] later →
      (closures = true →
        ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) →
      (bigs = true → MpzHeaders allocation source memory) →
      (scalars = true →
        PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory) →
      ((arrays || thunks) = true → ContainersHeld allocation source memory) →
      ∃ dropped,
        RefCountRuntimeLayer.KnownDrops block index count memory dropped ∧
          GeneratedFunctionStateRelation ids composites locals allocation later dropped ∧
          CountsReady headroom allocation later dropped ∧
          (∀ premise, KeepsDecrement premise → KeepsRelease premise →
            premise allocation source memory → premise allocation later dropped) ∧
          (∀ localBlock, LocalBlock locals localBlock → memory.AgreesAt dropped localBlock) ∧
          ∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
            memory.PreservesReservedBlocks reserved dropped := by
  intro count
  induction count with
  | zero =>
    intro index source later memory _ relation counts _ _ _ release _ _ _ _
    rw [List.take_zero] at release
    obtain rfl := release.eq_of_nil
    exact ⟨memory, .done, relation, counts, fun _ _ _ holds => holds,
      fun _ _ => Memory.State.AgreesAt.refl _ _,
      fun reserved _ => Memory.State.PreservesReservedBlocks.refl reserved memory⟩
  | succ count next =>
    intro index source later memory fit relation counts avoids fields kinds release closureHeap
      headers scalarHeaders containers
    have below : index < objectFields.length := by omega
    obtain ⟨value, field⟩ : ∃ value, objectFields[index]? = some value :=
      ⟨_, List.getElem?_eq_getElem below⟩
    have listEq : (objectFields.drop index).take (count + 1) =
        value :: (objectFields.drop (index + 1)).take count := by
      rw [List.drop_eq_getElem_cons below]
      have : objectFields[index] = value := by
        simpa [List.getElem?_eq_getElem below] using field
      rw [this]
      rfl
    rw [listEq] at kinds release
    obtain ⟨middle, firstRun, restRun⟩ :=
      CertiLean.Runtime.SynchronousRelease.split_append (first := [value]) release
    have firstKinds : ReleaseKinds source [value] closures bigs scalars arrays thunks :=
      kinds.mono fun _ member => List.mem_cons.mpr (.inl (List.mem_singleton.mp member))
    have restKinds :
        ReleaseKinds middle ((objectFields.drop (index + 1)).take count) closures bigs scalars
          arrays thunks :=
      kinds.release (firstRun.append _)
    obtain ⟨isObject, targetValue, related, load⟩ := fields index value field (Nat.le_refl _)
    have key : ∃ fieldMemory,
        (∀ dropped, RefCountRuntimeLayer.KnownDrops block (index + 1) count fieldMemory dropped →
          RefCountRuntimeLayer.KnownDrops block index (count + 1) memory dropped) ∧
          GeneratedFunctionStateRelation ids composites locals allocation middle fieldMemory ∧
          CountsReady headroom allocation middle fieldMemory ∧
          (∀ premise, KeepsDecrement premise → KeepsRelease premise →
            premise allocation source memory → premise allocation middle fieldMemory) ∧
          (∀ localBlock, LocalBlock locals localBlock →
            memory.AgreesAt fieldMemory localBlock) ∧
          ∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
            memory.PreservesReservedBlocks reserved fieldMemory := by
      match value, isObject with
      | .tagged payload, _ =>
        cases related
        have kept : middle = source := by
          cases firstRun with
          | tail step rest =>
            cases step
            exact rest.eq_of_nil
        subst kept
        exact ⟨memory, fun _ drops => .scalar load (taggedWord_mod_two payload) drops, relation,
          counts, fun _ _ _ holds => holds, fun _ _ => Memory.State.AgreesAt.refl _ _,
          fun reserved _ => Memory.State.PreservesReservedBlocks.refl reserved memory⟩
      | .heap fieldAddress, _ =>
        cases related
        obtain ⟨fieldMemory, fieldRelease, fieldRelation, fieldCounts, keeps, agree, frame⟩ :=
          exists_heapRelease relation counts firstKinds firstRun closureHeap headers
            scalarHeaders containers
        exact ⟨fieldMemory, fun _ drops => .heap load fieldRelease drops, fieldRelation,
          fieldCounts, keeps, agree, frame⟩
    obtain ⟨fieldMemory, extend, fieldRelation, fieldCounts, keeps, agree, frame⟩ := key
    have blockFrame := frame (· = block) avoids
    obtain ⟨dropped, drops, droppedRelation, droppedCounts, laterKeeps, laterAgree, laterFrame⟩ :=
      next (index := index + 1) (by omega) fieldRelation fieldCounts (avoids.release firstRun)
        (fun position value field after => by
          obtain ⟨isObject, targetValue, related, load⟩ :=
            fields position value field (by omega)
          refine ⟨isObject, targetValue, related, ?_⟩
          rw [← (blockFrame.agrees block rfl).load]
          exact load)
        restKinds restRun
        (fun isTrue => (closureHeap isTrue).elim fun code holds =>
          ⟨code, keeps _ (EmbeddedClosureHeapRelation.keepsDecrement code)
            (EmbeddedClosureHeapRelation.keepsRelease code) holds⟩)
        (fun isTrue =>
          keeps _ MpzHeaders.keepsDecrement MpzHeaders.keepsRelease (headers isTrue))
        (fun isTrue =>
          keeps _ PayloadHeaders.keepsDecrement PayloadHeaders.keepsRelease (scalarHeaders isTrue))
        (fun isTrue => keeps _ (AtBlocks.keepsDecrement HeldContainer.blockFact)
          (AtBlocks.keepsRelease HeldContainer.blockFact.transport) (containers isTrue))
    exact ⟨dropped, extend dropped drops, droppedRelation, droppedCounts,
      fun premise keepsDecrement keepsRelease holds =>
        laterKeeps premise keepsDecrement keepsRelease
          (keeps premise keepsDecrement keepsRelease holds),
      fun localBlock member => (agree localBlock member).trans (laterAgree localBlock member),
      fun reserved avoidsReserved =>
        (frame reserved avoidsReserved).trans
          (laterFrame reserved (avoidsReserved.release firstRun))⟩

/-- No live object of the state with the object at `address` erased has the block of `address`. -/
theorem avoidsLive_eraseObject {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment} {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State} {memory : Memory.State}
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (lookup : source.heap address = some object) :
    allocation.AvoidsLive (source.eraseObject address) (· = allocation.embedding address) := by
  intro candidate candidateObject candidateLookup equal
  obtain ⟨different, sourceLookup⟩ :=
    CertiLean.Runtime.State.eraseObject_heap_some candidateLookup
  exact different (allocation.embedding.injective_below
    (relation.runtime.heapAddressBelow sourceLookup) (relation.runtime.heapAddressBelow lookup)
    equal)

/--
`lean_free_object` (`RefCountRuntimeLayer.ConstructorFree`) of the block of a counted
constructor at `address` of `source`, in a later memory `laterMemory` that agrees with `memory`
at that block, related to a later state `later` with `CountsReady headroom` where no live object
has the block: the free exists, and its final memory is related to `later` with
`CountsReady headroom`, keeps every entry premise that is `KeepsFree`, agrees with `laterMemory`
on every local block and preserves every reserved family that does not hold the block.
-/
theorem exists_constructorFree
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (lookup : source.heap address = some object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (counted : object.header.references ≠ .uncounted)
    (laterRelation :
      GeneratedFunctionStateRelation ids composites locals allocation later laterMemory)
    (laterCounts : CountsReady headroom allocation later laterMemory)
    (avoids : allocation.AvoidsLive later (· = allocation.embedding address))
    (blockAgree : memory.AgreesAt laterMemory (allocation.embedding address)) :
    ∃ finalMemory,
      RefCountRuntimeLayer.ConstructorFree laterMemory (allocation.embedding address)
          finalMemory ∧
        GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
        CountsReady headroom allocation later finalMemory ∧
        (∀ premise, KeepsFree premise →
          premise allocation later laterMemory → premise allocation later finalMemory) ∧
        (∀ localBlock, LocalBlock locals localBlock →
          laterMemory.AgreesAt finalMemory localBlock) ∧
        ∀ reserved : Block → Prop, ¬ reserved (allocation.embedding address) →
          laterMemory.PreservesReservedBlocks reserved finalMemory := by
  have validObject := relation.runtime.sourceWellFormed.validObjects address object lookup
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
  obtain ⟨_, tagBound, _, fieldsBound, scalarBound, _⟩ := validObject
  have constructor :=
    relation.runtime.constructors address object objectFields usizeFields scalarBytes lookup
      payload
  have fieldsFit : objectFields.length < 256 := fieldsBound
  have scalarsFit : 8 * usizeFields.length + scalarBytes.length < 1024 := scalarBound
  have fits :
      constructorBlockBytes objectFields.length usizeFields.length scalarBytes.length <
        2 ^ 64 := by
    have := constructorBlockBytes_toNat_lt fieldsFit scalarsFit
    have := Int.self_le_toNat
      (constructorBlockBytes objectFields.length usizeFields.length scalarBytes.length)
    omega
  obtain ⟨freed, mallocFreed, freedEquation⟩ :=
    (constructor.headerRead.storage.ofAgreesAt blockAgree).mallocFree_exists counted fits
  have tagRead := constructor.layout.tagRead
  unfold Memory.dereference at tagRead
  rw [blockAgree.dereferenceLocation] at tagRead
  have notLocal := relation.runtime.heapBlock_not_reserved lookup
  exact ⟨freed, .intro tagRead (by omega) mallocFreed,
    laterRelation.free_of_avoidsLive avoids notLocal freedEquation,
    laterCounts.free_of_avoidsLive avoids freedEquation,
    fun _ keepsFree holds =>
      keepsFree laterRelation.runtime (fun found => avoids found) freedEquation holds,
    fun localBlock member =>
      Memory.State.free_agreesAt_of_ne (fun equal => notLocal (by subst equal; exact member))
        freedEquation,
    fun reserved notReserved =>
      { frontierMonotone := by
          rw [Memory.State.nextBlock_free freedEquation]
          exact Nat.le_refl _
        agrees := fun candidate member =>
          Memory.State.free_agreesAt_of_ne
            (fun equal => notReserved (by subst equal; exact member))
            freedEquation }⟩

/--
`lean_dec_ref_known(o, n)` on an exclusive constructor against the source release of its first
`objectCount` object fields from the state where it is erased
(`ReferenceDecrement.knownExclusive_release`): for a constructor of single-threaded count 1 at
`address`, from a memory related to `source` with `CountsReady headroom`, when the field prefix
is `ReleaseKinds ... closures bigs scalars arrays thunks` in the erased state (with the closures of
the heap related to their blocks when `closures` holds, the big numbers with their headers when
`bigs` holds, the strings and scalar arrays with theirs when `scalars` holds, and the arrays, thunks
and references at their blocks when `arrays` or `thunks` holds), the C finds the count 1, runs the
loop `RefCountRuntimeLayer.KnownDrops` over the prefix, whose final memory still holds the block,
and frees the block (`RefCountRuntimeLayer.ConstructorFree`). The final memory is related to the
final state of the source release with `CountsReady headroom`, keeps every entry premise that is
`KeepsDecrement`, `KeepsRelease`, `KeepsErase` and `KeepsFree` (the erasure comes first in the
source, the free last in the target), agrees with `memory` on every local block and preserves every
reserved family that holds the block of no live object of `source`.
-/
theorem exists_knownExclusive
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom objectCount : Nat}
    {source later : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {closures bigs scalars arrays thunks : Bool}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (single : object.header.references = .singleThreaded 1)
    (fit : objectCount ≤ objectFields.length)
    (kinds :
      ReleaseKinds (source.eraseObject address) (objectFields.take objectCount) closures bigs
        scalars arrays thunks)
    (release :
      SynchronousRelease (objectFields.take objectCount) (source.eraseObject address) [] later)
    (closureHeap : closures = true →
      ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (headers : bigs = true → MpzHeaders allocation source memory)
    (scalarHeaders : scalars = true →
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory)
    (containers : (arrays || thunks) = true → ContainersHeld allocation source memory := by nofun) :
    ∃ dropped finalMemory,
      DecRef.CountAt memory (allocation.embedding address) Offset.zero 1 ∧
        RefCountRuntimeLayer.KnownDrops (allocation.embedding address) 0 objectCount memory
          dropped ∧
        RefCountRuntimeLayer.ConstructorFree dropped (allocation.embedding address) finalMemory ∧
        GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
        CountsReady headroom allocation later finalMemory ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise → KeepsErase premise →
          KeepsFree premise →
          premise allocation source memory → premise allocation later finalMemory) ∧
        (∀ localBlock, LocalBlock locals localBlock → memory.AgreesAt finalMemory localBlock) ∧
        ∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
          memory.PreservesReservedBlocks reserved finalMemory := by
  obtain ⟨⟨rc, count, encodes⟩, _, _⟩ := counts _ _ lookup
  rw [single] at encodes
  have one : rc = 1 := by
    rw [CertiLean.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
    simpa using encodes.2
  subst one
  have avoidsBlock :
      allocation.AvoidsLive (source.eraseObject address) (· = allocation.embedding address) :=
    relation.avoidsLive_eraseObject lookup
  have validObject := relation.runtime.sourceWellFormed.validObjects address object lookup
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
  obtain ⟨_, _, _, _, _, isObjects⟩ := validObject
  obtain ⟨dropped, drops, droppedRelation, droppedCounts, droppedKeeps, droppedAgree,
      droppedFrame⟩ :=
    exists_knownDrops (objectFields := objectFields) objectCount (index := 0) (by omega)
      (relation.eraseObject address)
      (counts.eraseObject address) avoidsBlock
      (fun position value field _ => by
        obtain ⟨targetValue, related, load⟩ :=
          relation.runtime.objectFieldLoad lookup payload field
        exact ⟨isObjects value (List.mem_of_getElem? field), targetValue, related, load⟩)
      (by simpa only [List.drop_zero] using kinds) (by simpa only [List.drop_zero] using release)
      (fun isTrue => (closureHeap isTrue).elim fun code holds =>
        ⟨code, EmbeddedClosureHeapRelation.keepsErase code relation.runtime lookup holds⟩)
      (fun isTrue => MpzHeaders.keepsErase relation.runtime lookup (headers isTrue))
      (fun isTrue => (scalarHeaders isTrue).eraseObject address)
      (fun isTrue => AtBlocks.keepsErase HeldContainer.blockFact.transport relation.runtime lookup
        (containers isTrue))
  have blockAgree : memory.AgreesAt dropped (allocation.embedding address) :=
    (droppedFrame (· = allocation.embedding address) avoidsBlock).agrees _ rfl
  obtain ⟨freed, free, freedRelation, freedCounts, freedKeeps, freedAgree, freedFrame⟩ :=
    exists_constructorFree relation lookup payload
      (fun uncounted => by
        rw [single] at uncounted
        cases uncounted)
      droppedRelation droppedCounts (avoidsBlock.release release) blockAgree
  exact ⟨dropped, freed, count, drops, free, freedRelation, freedCounts,
    fun premise keepsDecrement keepsRelease keepsErase keepsFree holds =>
      freedKeeps premise keepsFree
        (droppedKeeps premise keepsDecrement keepsRelease
          (keepsErase relation.runtime lookup holds)),
    fun localBlock member => (droppedAgree localBlock member).trans (freedAgree localBlock member),
    fun reserved avoids =>
      (droppedFrame reserved (avoids.eraseObject address)).trans
        (freedFrame reserved (avoids lookup))⟩

/--
`lean_dec_ref_known(o, n)` against the source decrement `dec x 1 c false (some n)` of a heap
object (`ReferenceDecrement.knownShared` and `ReferenceDecrement.knownExclusive`), when every
object that the release of the object may touch is of a kind that the cascade frees
(`ReleaseKinds ... closures bigs scalars arrays thunks`, with the closures of the heap related to
their blocks when `closures` holds, the big numbers with their headers when `bigs` holds, the
strings and scalar arrays with theirs when `scalars` holds, and the arrays, thunks and references at
their blocks when `arrays` or `thunks` holds). The counts have no premise. From a memory related to
`source` with `CountsReady headroom`, the call of `lean_dec_ref_known` with the pointer to the block
of the object and the 32-bit word `objects` is a reference-count call of the runtime
(`RefCountRuntimeLayer.Call`): `lean_dec_ref` when the count is not 1 and the loop and the free of
`exists_knownExclusive` when it is. The final memory is related to the final source state with
`CountsReady headroom`, keeps every entry premise that is `KeepsDecrement`, `KeepsRelease`,
`KeepsErase` and `KeepsFree`, agrees with `memory` on every local block and preserves every reserved
family that holds the block of no live object of `source`.
-/
theorem exists_knownCall
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {objects : UInt32}
    {check : Bool}
    {closures bigs scalars arrays thunks : Bool}
    (base : Runtime.Interface)
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (kinds : ReleaseKinds source [.heap address] closures bigs scalars arrays thunks)
    (decrement :
      CertiLean.Runtime.ReferenceDecrement (.heap address) 1 check false
        (some objects.toNat) source later)
    (closureHeap : closures = true →
      ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (headers : bigs = true → MpzHeaders allocation source memory)
    (scalarHeaders : scalars = true →
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory)
    (containers : (arrays || thunks) = true → ContainersHeld allocation source memory := by nofun) :
    ∃ finalMemory,
      RefCountRuntimeLayer.Call base (RefCountRuntimeLayer.knownExternal LP64ClightContext.context)
          [.pointer (allocation.embedding address) Offset.zero, .int objects] memory
          base.emptyTrace .undefined finalMemory ∧
        GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
        CountsReady headroom allocation later finalMemory ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise → KeepsErase premise →
          KeepsFree premise →
          premise allocation source memory → premise allocation later finalMemory) ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
        ∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
          memory.PreservesReservedBlocks reserved finalMemory := by
  have known := decrement
  cases decrement with
  | knownShared _ lookup shared release =>
      obtain ⟨⟨rc, count, encodes⟩, _, _⟩ := counts _ _ lookup
      have notOne : rc ≠ 1 := by
        intro one
        subst one
        have exclusive := encodes.isExclusive
        rw [shared] at exclusive
        exact absurd exclusive (by decide)
      obtain ⟨finalMemory, effect, finalRelation, finalCounts, keeps, agree, frame⟩ :=
        relation.exists_heapRelease counts kinds release closureHeap headers scalarHeaders
          containers
      exact ⟨finalMemory, .heapDecKnownShared count notOne effect, finalRelation, finalCounts,
        fun premise keepsDecrement keepsRelease _ _ => keeps premise keepsDecrement keepsRelease,
        agree, frame⟩
  | knownExclusive _ lookup payload single _ _ =>
      obtain ⟨fit, release⟩ := known.knownExclusive_release lookup payload single
      obtain ⟨dropped, finalMemory, count, drops, free, finalRelation, finalCounts, keeps, agree,
        frame⟩ :=
        relation.exists_knownExclusive counts lookup payload single fit
          ((kinds.step (.final lookup (by rw [single]; exact .singleThreaded)
            (by rw [payload]; rfl))).mono fun _ member =>
              List.mem_append_left _ (List.mem_of_mem_take member))
          release closureHeap headers scalarHeaders containers
      exact ⟨finalMemory, .heapDecKnownExclusive count drops free, finalRelation, finalCounts,
        keeps, agree, frame⟩

/--
`lean_del_object(o)` against the source deletion of a heap object (`DeleteObject.heap`), for a
counted constructor at `address`: from a memory related to `source` with `CountsReady headroom`,
the call of `lean_del_object` with the pointer to the block of the object is the reference-count
call `RefCountRuntimeLayer.Call.heapDel`, the free of the block without a read of its fields
(`exists_constructorFree`). The final memory is related to the final source state, the state
with the object erased, with `CountsReady headroom`, keeps every entry premise that is
`KeepsErase` and `KeepsFree`, agrees with `memory` on every local block and preserves every
reserved family that holds the block of no live object of `source`.
-/
theorem exists_deleteCall
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (base : Runtime.Interface)
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (counted : object.header.references ≠ .uncounted)
    (delete : CertiLean.Runtime.DeleteObject (.heap address) source later) :
    ∃ finalMemory,
      RefCountRuntimeLayer.Call base
          (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_del_object")
          [.pointer (allocation.embedding address) Offset.zero] memory
          base.emptyTrace .undefined finalMemory ∧
        GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
        CountsReady headroom allocation later finalMemory ∧
        (∀ premise, KeepsErase premise → KeepsFree premise →
          premise allocation source memory → premise allocation later finalMemory) ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
        ∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
          memory.PreservesReservedBlocks reserved finalMemory := by
  cases delete with
  | heap =>
      obtain ⟨finalMemory, free, finalRelation, finalCounts, keeps, agree, frame⟩ :=
        exists_constructorFree relation lookup payload counted (relation.eraseObject address)
          (counts.eraseObject address) (relation.avoidsLive_eraseObject lookup)
          (Memory.State.AgreesAt.refl memory _)
      exact ⟨finalMemory, .heapDel free, finalRelation, finalCounts,
        fun premise keepsErase keepsFree holds =>
          keeps premise keepsFree (keepsErase relation.runtime lookup holds),
        agree, fun reserved avoids => frame reserved (avoids lookup)⟩

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime
