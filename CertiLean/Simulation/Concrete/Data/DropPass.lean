/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.ReleaseKinds
import CertiLean.Simulation.Concrete.Closure.Counts
import CertiLean.Simulation.Concrete.Data.AtBlocks
import CertiLean.Simulation.Concrete.Data.Release

/-!
# The `dec` pass of `lean_del_core` over the children of an object

`lean_del_core` frees an object by running `dec` on the word of each child: the object fields of a
constructor, the fixed arguments of a closure, the elements of an array, the value and the closure
of a thunk, the value of a reference. A child above count 1 is decremented, and a child at count 1
is pushed on the worklist and freed after its parent. This file pairs that pass with the source
release once, for the words of any object:

* `DropPass`: a part of the pass, from a source state and memory to later ones, that takes the
  source worklist `before` to `after`. The parts compose (`DropPass.trans`).
* `GeneratedFunctionStateRelation.exists_childDrop`: `dec` on one word that is related to an object
  value on the source worklist is such a part.
* `GeneratedFunctionStateRelation.exists_childDrops`: so is the pass over any number of consecutive
  words (`RefCountRuntimeLayer.FieldDrops`).
* `GeneratedFunctionStateRelation.exists_nullableDrops`: so is the pass over any list of words that
  may be null (`RefCountRuntimeLayer.NullableDrops`), as those of a thunk and of a reference.

The counts need no bound from the heap: the source release of the worklist ends
(`Runtime.ReleaseRuns`), and then an object of count 1 is on it at most once. The order of the
pushes does not matter, because a release that ends does so in every order with the same final state
(`Runtime.SynchronousReleaseAny`).

All results hold for every object, source state and memory related by the state relation of the
generated function.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Runtime (ReleaseReadyExcept ReleaseRuns SynchronousReleaseAny
  SynchronousReleaseStep)

/--
`allocation.AvoidsLive source reserved`: the family `reserved` holds the block of no live object
of `source`. A family that the embedding avoids is one (`AllocationStateRelation.avoidsLive`);
the block of an object that `source` no longer holds may be in it.
-/
def BlockAllocation.AvoidsLive (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
    (reserved : Block → Prop) : Prop :=
  ∀ {address : SourceAddress} {object : CertiLean.Runtime.HeapObject},
    source.heap address = some object → ¬ reserved (allocation.embedding address)

/-- A family that the embedding of a related allocation avoids holds no block of a live object. -/
theorem AllocationStateRelation.avoidsLive {ids : ProjectionHeaderClight.Identifiers}
    {relationReserved reserved : Block → Prop} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation ids relationReserved allocation source memory)
    (avoids : allocation.embedding.Avoids reserved) : allocation.AvoidsLive source reserved :=
  fun lookup => avoids _ (relation.heapAddressBelow lookup)

/-- `AvoidsLive` survives the replacement of a live object. -/
theorem BlockAllocation.AvoidsLive.replaceObject {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {reserved : Block → Prop} {address : SourceAddress}
    {object replacement : CertiLean.Runtime.HeapObject}
    (avoids : allocation.AvoidsLive source reserved) (lookup : source.heap address = some object) :
    allocation.AvoidsLive (source.replaceObject address replacement) reserved := by
  intro candidate candidateObject found
  by_cases same : candidate = address
  · subst same
    exact avoids lookup
  · exact avoids (by
      simpa [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same]
        using found)

/-- `AvoidsLive` survives the erasure of an object. -/
theorem BlockAllocation.AvoidsLive.eraseObject {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {reserved : Block → Prop}
    (avoids : allocation.AvoidsLive source reserved) (address : SourceAddress) :
    allocation.AvoidsLive (source.eraseObject address) reserved :=
  fun found => avoids (CertiLean.Runtime.State.eraseObject_heap_some found).2

/-- A pass over one word followed by a pass over the next `count` words is a pass over all of
them. -/
theorem RefCountRuntimeLayer.FieldDrops.cons {block : Block} {index count : Nat}
    {memory middle later : Memory.State} {todo middleTodo laterTodo : List Block}
    (first : RefCountRuntimeLayer.FieldDrops block index 1 memory todo middle middleTodo)
    (rest : RefCountRuntimeLayer.FieldDrops block (index + 1) count middle middleTodo later
      laterTodo) :
    RefCountRuntimeLayer.FieldDrops block index (count + 1) memory todo later laterTodo := by
  cases first with
  | next read fresh drop done =>
      cases done
      exact .next read fresh drop rest

/--
A part of the `dec` pass of `lean_del_core` over the children of the object at `address`, from the
source state `source` and `memory` to `later` and `dropped`. The object stays in both states; the
source release runs on the states without it. `run` is the C: from a memory and the worklist of
blocks it goes to a later memory and worklist. The part takes the source worklist `before`, which
holds the children still to drop and the addresses `pending`, to `after`, which holds
`laterPending`. The flags are those of `ReleaseRuns`.

* `drops`, `relation`, `next`: the C runs from `memory` with the blocks of `pending` to `dropped`
  with the blocks of `laterPending`, `dropped` is related to `later`, and no block is allocated.
* `keeps`: every premise that is `KeepsDecrement` is kept.
* `agrees`: `dropped` agrees with `memory` at every block that is not the block of another heap
  object: the pass writes only the counts of other objects.
* `kept`, `origin`, `reads`, `live`: the object at `address`, the addresses of the heap, the locals
  and the number of objects are kept.
* `runs`, `single`: the source release of `after` ends and meets only the kinds of the flags, and
  every address of `laterPending` holds an object of count 1.
* `release`, `held`: a source release of `after` to the end gives one of `before`, and
  `ReleaseReadyExcept cells` passes from `before` to `after`.
* `inner`: the C also runs from every memory `start` that preserves the blocks of `memory`, to one
  that preserves the blocks of `dropped`, with the frontier of `start`, and that agrees with `start`
  at every block that is not valid in `memory`.
-/
structure DropPass (ids : ProjectionHeaderClight.Identifiers) (composites : CompositeEnvironment)
    (locals : ClightSemantics.LocalEnvironmentData Block) (allocation : BlockAllocation)
    (closures bigs scalars arrays thunks : Bool) (address : SourceAddress)
    (run : Memory.State → List Block → Memory.State → List Block → Prop)
    (before : List SourceValue) (source : CertiLean.Runtime.State) (memory : Memory.State)
    (pending : List SourceAddress) (after : List SourceValue) (later : CertiLean.Runtime.State)
    (dropped : Memory.State) (laterPending : List SourceAddress) : Prop where
  drops : run memory (pending.map allocation.embedding) dropped
    (laterPending.map allocation.embedding)
  relation : GeneratedFunctionStateRelation ids composites locals allocation later dropped
  next : dropped.nextBlock = memory.nextBlock
  keeps : ∀ premise, KeepsDecrement premise → premise allocation source memory →
    premise allocation later dropped
  agrees : ∀ block, (∀ other object, source.heap other = some object → other ≠ address →
    block ≠ allocation.embedding other) → memory.AgreesAt dropped block
  kept : later.heap address = source.heap address
  origin : ∀ {other object}, later.heap other = some object →
    ∃ original, source.heap other = some original
  reads : ∀ fvarId, later.read fvarId = source.read fvarId
  live : (later.eraseObject address).liveCount = (source.eraseObject address).liveCount
  runs : ReleaseRuns (later.eraseObject address) after closures bigs scalars arrays thunks
  single : ∀ pendingAddress ∈ laterPending, ∃ pendingObject,
    (later.eraseObject address).heap pendingAddress = some pendingObject ∧
      pendingObject.header.references = .singleThreaded 1
  release : ∀ final, SynchronousReleaseAny after (later.eraseObject address) [] final →
    SynchronousReleaseAny before (source.eraseObject address) [] final
  held : ∀ cells,
    ReleaseReadyExcept cells (source.eraseObject address) before closures bigs scalars arrays
        thunks →
      ReleaseReadyExcept cells (later.eraseObject address) after closures bigs scalars arrays thunks
  inner : ∀ start, memory.PreservesExistingBlocks start → ∃ startDropped,
    run start (pending.map allocation.embedding) startDropped
        (laterPending.map allocation.embedding) ∧
      dropped.PreservesExistingBlocks startDropped ∧
      startDropped.nextBlock = start.nextBlock ∧
      ∀ block, ¬ memory.validBlock block → start.AgreesAt startDropped block

namespace DropPass

variable {ids : ProjectionHeaderClight.Identifiers} {composites : CompositeEnvironment}
  {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
  {closures bigs scalars arrays thunks : Bool} {address : SourceAddress}
  {run : Memory.State → List Block → Memory.State → List Block → Prop}
  {before middle after : List SourceValue} {source middleState later : CertiLean.Runtime.State}
  {memory middleMemory dropped : Memory.State}
  {pending middlePending laterPending : List SourceAddress}

/-- A part of the pass that changes neither the source state nor the memory: `dec` skips a word, or
pushes the block that it names. -/
theorem still (relation : GeneratedFunctionStateRelation ids composites locals allocation source
      memory)
    (drops : ∀ start, memory.PreservesExistingBlocks start →
      run start (pending.map allocation.embedding) start (laterPending.map allocation.embedding))
    (runs : ReleaseRuns (source.eraseObject address) after closures bigs scalars arrays thunks)
    (single : ∀ pendingAddress ∈ laterPending, ∃ pendingObject,
      (source.eraseObject address).heap pendingAddress = some pendingObject ∧
        pendingObject.header.references = .singleThreaded 1)
    (release : ∀ final, SynchronousReleaseAny after (source.eraseObject address) [] final →
      SynchronousReleaseAny before (source.eraseObject address) [] final)
    (held : ∀ cells,
      ReleaseReadyExcept cells (source.eraseObject address) before closures bigs scalars arrays
          thunks →
        ReleaseReadyExcept cells (source.eraseObject address) after closures bigs scalars arrays
          thunks) :
    DropPass ids composites locals allocation closures bigs scalars arrays thunks address run before
      source memory pending after source memory laterPending where
  drops := drops memory (Memory.State.PreservesExistingBlocks.refl memory)
  relation := relation
  next := rfl
  keeps := fun _ _ holds => holds
  agrees := fun _ _ => Memory.State.AgreesAt.refl _ _
  kept := rfl
  origin := fun found => ⟨_, found⟩
  reads := fun _ => rfl
  live := rfl
  runs := runs
  single := single
  release := release
  held := held
  inner := fun start preservation =>
    ⟨start, drops start preservation, preservation, rfl, fun _ _ => Memory.State.AgreesAt.refl _ _⟩

/-- Two parts of a pass, one after the other, are one part, for every C run that they give
together. -/
theorem trans {second both : Memory.State → List Block → Memory.State → List Block → Prop}
    (first : DropPass ids composites locals allocation closures bigs scalars arrays thunks address
      run before source memory pending middle middleState middleMemory middlePending)
    (next : DropPass ids composites locals allocation closures bigs scalars arrays thunks address
      second middle middleState middleMemory middlePending after later dropped laterPending)
    (together : ∀ {start passed final : Memory.State} {todo passedTodo finalTodo : List Block},
      run start todo passed passedTodo → second passed passedTodo final finalTodo →
        both start todo final finalTodo) :
    DropPass ids composites locals allocation closures bigs scalars arrays thunks address both
      before source memory pending after later dropped laterPending where
  drops := together first.drops next.drops
  relation := next.relation
  next := next.next.trans first.next
  keeps := fun premise keepsDecrement holds =>
    next.keeps premise keepsDecrement (first.keeps premise keepsDecrement holds)
  agrees := fun block others => (first.agrees block others).trans
    (next.agrees block fun other _ found different =>
      let ⟨original, lookup⟩ := first.origin found
      others other original lookup different)
  kept := next.kept.trans first.kept
  origin := fun found =>
    let ⟨_, lookup⟩ := next.origin found
    first.origin lookup
  reads := fun fvarId => (next.reads fvarId).trans (first.reads fvarId)
  live := next.live.trans first.live
  runs := next.runs
  single := next.single
  release := fun final run => first.release final (next.release final run)
  held := fun cells ready => next.held cells (first.held cells ready)
  inner := fun start preservation => by
    obtain ⟨passed, firstRun, toPassed, passedNext, passedAgrees⟩ := first.inner start preservation
    obtain ⟨final, nextRun, toFinal, finalNext, finalAgrees⟩ := next.inner passed toPassed
    refine ⟨final, together firstRun nextRun, toFinal, finalNext.trans passedNext,
      fun block notValid => (passedAgrees block notValid).trans (finalAgrees block ?_)⟩
    unfold Memory.State.validBlock at notValid ⊢
    rw [first.next]
    exact notValid

variable
  (pass : DropPass ids composites locals allocation closures bigs scalars arrays thunks address run
    before source memory pending after later dropped laterPending)
include pass

/-- The pass starts from every permutation of its first worklist. -/
theorem perm {start : List SourceValue} (perm : start.Perm before) :
    DropPass ids composites locals allocation closures bigs scalars arrays thunks address run start
      source memory pending after later dropped laterPending :=
  { pass with
    release := fun final run => (pass.release final run).perm perm
    held := fun cells ready => pass.held cells (ready.perm perm) }

/-- The pass keeps the block of the object whose children it drops. -/
theorem agreesAtBlock
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    {object : CertiLean.Runtime.HeapObject} (lookup : source.heap address = some object) :
    memory.AgreesAt dropped (allocation.embedding address) :=
  pass.agrees _ fun _ _ found different equal => different
    (allocation.embedding.address_unique (relation.runtime.heapAddressBelow found)
      (relation.runtime.heapAddressBelow lookup) equal.symm)

/-- The pass keeps every local block of the generated function. -/
theorem agreesAtLocal
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    {block : Block} (localBlock : LocalBlock locals block) : memory.AgreesAt dropped block :=
  pass.agrees _ fun _ _ found _ equal =>
    relation.runtime.heapBlock_not_reserved found (equal ▸ localBlock)

/-- The pass keeps every family of blocks that holds the block of no live object. -/
theorem preservesReserved {reserved : Block → Prop}
    (avoids : allocation.AvoidsLive source reserved) :
    memory.PreservesReservedBlocks reserved dropped where
  frontierMonotone := by
    rw [pass.next]
    exact Nat.le_refl _
  agrees := fun _ member => pass.agrees _ fun _ _ found _ equal => avoids found (equal ▸ member)

/-- A family that holds the block of no live object still does after the pass. -/
theorem avoidsLive {reserved : Block → Prop} (avoids : allocation.AvoidsLive source reserved) :
    allocation.AvoidsLive later reserved := fun found =>
  let ⟨_, lookup⟩ := pass.origin found
  avoids lookup

/-- The pass keeps `CountsReady`. -/
theorem countsReady {headroom : Nat} (counts : CountsReady headroom allocation source memory) :
    CountsReady headroom allocation later dropped :=
  pass.keeps _ (fun relation step effect counts => counts.decrement relation step effect) counts

end DropPass

namespace GeneratedFunctionStateRelation

variable {ids : ProjectionHeaderClight.Identifiers} {composites : CompositeEnvironment}
  {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
  {headroom : Nat} {closures bigs scalars arrays thunks : Bool} {address : SourceAddress}
  {object : CertiLean.Runtime.HeapObject} {rest : List SourceValue}

/--
**`dec` on one child, for every kind of object and every count of the child.** The word `index`
after the header of the block of the object at `address` is related to the object value `value`,
which is on the source worklist with the values `rest` and the addresses `pending`, all of count 1;
the source release of the worklist ends (`ReleaseRuns`). Then `dec` on the word is a part of the
pass (`DropPass`) that takes `value` off the worklist:

* a tagged value, an uncounted and a stuck object are skipped, by both;
* an object of count 1 stays on the source worklist, and the C pushes its block;
* an object above count 1 is decremented by both.
-/
theorem exists_childDrop {source : CertiLean.Runtime.State} {memory : Memory.State}
    {pending : List SourceAddress} {value : SourceValue} {index : Nat}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object) (isObject : value.IsObject)
    (child : ∃ word, ValueRelation allocation.embedding.toBlock value word ∧
      memory.load .int64 (allocation.embedding address) (Int.ofNat (8 + 8 * index)) = some word)
    (runs : ReleaseRuns (source.eraseObject address) (value :: (rest ++ pending.map .heap))
      closures bigs scalars arrays thunks)
    (single : ∀ pendingAddress ∈ pending, ∃ pendingObject,
      (source.eraseObject address).heap pendingAddress = some pendingObject ∧
        pendingObject.header.references = .singleThreaded 1) :
    ∃ later dropped laterPending,
      DropPass ids composites locals allocation closures bigs scalars arrays thunks address
        (RefCountRuntimeLayer.FieldDrops (allocation.embedding address) index 1)
        (value :: (rest ++ pending.map .heap)) source memory pending
        (rest ++ laterPending.map .heap) later dropped laterPending := by
  obtain ⟨word, related, load⟩ := child
  have valid : memory.validBlock (allocation.embedding address) :=
    relation.runtime.heapBlockValid lookup
  have loadAt : ∀ start, memory.PreservesExistingBlocks start →
      start.load .int64 (allocation.embedding address) (Int.ofNat (8 + 8 * index)) = some word :=
    fun start preservation => (preservation.load valid _ _).symm.trans load
  match value, isObject with
  | .tagged payload, _ =>
      cases related
      have step := SynchronousReleaseStep.tagged payload (rest ++ pending.map .heap)
        (source.eraseObject address)
      exact ⟨source, memory, pending, .still relation
        (fun start preservation =>
          .next (loadAt start preservation) rfl (.scalar (taggedWord_mod_two payload)) .done)
        (runs.step step) single (fun _ run => .tail (.step (.refl _) step) run)
        fun _ ready => ready.tail⟩
  | .heap child, _ =>
      cases related
      obtain ⟨childObject, erasedLookup, counted⟩ := runs.root (List.mem_cons_self ..)
      obtain ⟨different, childLookup⟩ :=
        CertiLean.Runtime.State.eraseObject_heap_some erasedLookup
      have childBelow := relation.runtime.heapAddressBelow childLookup
      have notPending : child ∉ pending := by
        intro member
        obtain ⟨pendingObject, pendingLookup, pendingSingle⟩ := single child member
        have bound := runs.count_le_one pendingLookup pendingSingle
        rw [List.count_cons] at bound
        have := List.count_pos_iff.mpr
          (List.mem_append_right rest
            (List.mem_map_of_mem (f := CertiLean.Runtime.Value.heap) member))
        simp only [beq_self_eq_true, ↓reduceIte] at bound
        omega
      have fresh :
          RefCountRuntimeLayer.fieldFresh (allocation.embedding address)
            (pending.map allocation.embedding)
            (.pointer (allocation.embedding child) Offset.zero) = true := by
        refine RefCountRuntimeLayer.fieldFresh_pointer.mpr
          ⟨fun same => different (allocation.embedding.address_unique childBelow
            (relation.runtime.heapAddressBelow lookup) same), fun member => ?_⟩
        obtain ⟨pendingAddress, member, same⟩ := List.mem_map.mp member
        obtain ⟨pendingObject, pendingLookup, _⟩ := single pendingAddress member
        have equal := allocation.embedding.address_unique
          (relation.runtime.heapAddressBelow
            (CertiLean.Runtime.State.eraseObject_heap_some pendingLookup).2) childBelow same
        exact notPending (equal ▸ member)
      obtain ⟨⟨rc, count, encodes⟩, _, writable⟩ := counts _ _ childLookup
      have childValid := relation.runtime.heapBlockValid childLookup
      -- The C skips an object that it never frees, as the source does.
      have skip : ∀ (step : SynchronousReleaseStep (.heap child :: (rest ++ pending.map .heap))
            (source.eraseObject address) (rest ++ pending.map .heap)
            (source.eraseObject address)),
          ¬ 1 < rc → rc ≠ 1 →
            rc.toUInt32 ≤ CertiLean.Runtime.RcModel.LEAN_RC_STICKY_DROP.toUInt32 →
          ∃ later dropped laterPending,
            DropPass ids composites locals allocation closures bigs scalars arrays thunks address
              (RefCountRuntimeLayer.FieldDrops (allocation.embedding address) index 1)
              (.heap child :: (rest ++ pending.map .heap)) source memory pending
              (rest ++ laterPending.map .heap) later dropped laterPending :=
        fun step notAbove notOne frozen => ⟨source, memory, pending, .still relation
          (fun start preservation => .next (loadAt start preservation) fresh
            (.neverFreed (count.of_preservesExistingBlocks childValid preservation) notAbove notOne
              frozen) .done)
          (runs.step step) single (fun _ run => .tail (.step (.refl _) step) run)
          fun _ ready => ready.tail⟩
      rcases counted with uncounted | stuck | ⟨references, childSingle, positive, _⟩
      · rw [uncounted] at encodes
        subst encodes
        exact skip (.uncounted erasedLookup uncounted) (by decide) (by decide) (by decide)
      · rw [stuck] at encodes
        obtain ⟨notAbove, notOne, -, frozen⟩ :=
          CertiLean.Runtime.RcModel.isDropStopped_frozen encodes
        exact skip (.stuck erasedLookup stuck) notAbove notOne frozen
      · rw [childSingle] at encodes
        have encoded := encodes.2
        by_cases last : references = 1
        · subst last
          have one : rc = 1 := by
            rw [CertiLean.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
            simpa using encoded
          subst one
          have perm :
              (CertiLean.Runtime.Value.heap child :: (rest ++ pending.map .heap)).Perm
                (rest ++ (child :: pending).map .heap) := by
            simpa using
              (List.perm_middle (a := CertiLean.Runtime.Value.heap child)
                (l₁ := rest) (l₂ := pending.map .heap)).symm
          exact ⟨source, memory, child :: pending, .still relation
            (fun start preservation => .next (loadAt start preservation) fresh
              (.last (count.of_preservesExistingBlocks childValid preservation)) .done)
            (runs.perm perm)
            (fun pendingAddress member => by
              rcases List.mem_cons.mp member with rfl | member
              · exact ⟨childObject, erasedLookup, childSingle⟩
              · exact single pendingAddress member)
            (fun _ run => run.perm perm) fun _ ready => ready.perm perm⟩
        · have countAbove : (1 : Int32) < rc := by
            rw [Int32.lt_iff_toInt_lt]
            simp only [Int32.reduceToInt]
            omega
          obtain ⟨smaller, rfl⟩ : ∃ smaller, references = smaller + 2 :=
            ⟨references - 2, by omega⟩
          have decrement :
              childObject.header.references.decrementNonfinal =
                some (.singleThreaded (smaller + 1)) := by
            rw [childSingle]
            rfl
          obtain ⟨stored, store⟩ := DecRef.store_some (.int (rc - 1).toUInt32)
            (writable (by rw [childSingle]; nofun))
          have step :=
            CertiLean.Runtime.DecrementNonfinal.heap (check := false)
              (knownObjects := none) childLookup decrement
          have effect : DecrementMemory memory _ stored :=
            ⟨rc, rc - 1, count, CertiLean.Runtime.RcModel.decRef_of_one_lt countAbove, store⟩
          obtain ⟨storedRelation, _⟩ := relation.decrement step effect
          have comm :=
            CertiLean.Runtime.State.eraseObject_replaceObject_comm source address
              child (childObject.withReferences (.singleThreaded (smaller + 1)))
              (Ne.symm different)
          have sourceStep := SynchronousReleaseStep.nonfinal (rest := rest ++ pending.map .heap)
            erasedLookup decrement
          rw [← comm] at sourceStep
          refine ⟨_, stored, pending, {
            drops := .next load fresh (.shared_of_lt count countAbove store) .done
            relation := storedRelation
            next := Memory.State.nextBlock_store store
            keeps := fun _ keepsDecrement holds =>
              keepsDecrement relation.runtime step effect holds
            agrees := fun block others =>
              Memory.State.store_agreesAt_of_ne (others _ _ childLookup different) store
            kept := by
              simp [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
                Ne.symm different]
            origin := fun {other _} found => by
              by_cases same : other = child
              · exact ⟨childObject, same ▸ childLookup⟩
              · exact ⟨_, by simpa [CertiLean.Runtime.State.replaceObject,
                  CertiLean.Runtime.Heap.insert, same] using found⟩
            reads := fun _ => by
              simp [CertiLean.Runtime.State.read, CertiLean.Runtime.State.replaceObject]
            live := by
              rw [comm]
              exact CertiLean.Runtime.State.liveCount_replaceObject erasedLookup
            runs := runs.step sourceStep
            single := fun pendingAddress member => ?_
            release := fun _ run => .tail (.step (.refl _) sourceStep) run
            held := fun cells ready => by
              rw [comm]
              exact ready.nonfinal erasedLookup decrement
            inner := fun start preservation => ?_ }⟩
          · obtain ⟨pendingObject, pendingLookup, pendingSingle⟩ := single pendingAddress member
            have other : pendingAddress ≠ child := fun equal => notPending (equal ▸ member)
            refine ⟨pendingObject, ?_, pendingSingle⟩
            rw [comm]
            simpa [CertiLean.Runtime.State.replaceObject,
              CertiLean.Runtime.Heap.insert, other] using pendingLookup
          · obtain ⟨startStored, startStore, storedPreservation⟩ :=
              preservation.storeExisting childValid store
            exact ⟨startStored, .next (loadAt start preservation) fresh
              (.shared_of_lt (count.of_preservesExistingBlocks childValid preservation)
                countAbove startStore) .done, storedPreservation,
              Memory.State.nextBlock_store startStore, fun block notValid =>
                Memory.State.store_agreesAt_of_ne
                  (fun equal => notValid (by rw [equal]; exact childValid)) startStore⟩

/--
**The `dec` pass over consecutive words, for every kind of object.** The words `index`,
`index + 1`, ... after the header of the block of the object at `address` are related to the object
values `values`, which are on the source worklist with the values `rest` and the addresses
`pending`, all of count 1, and the source release of the worklist ends. Then `FieldDrops` over these
words is a part of the pass (`DropPass`) that takes all of `values` off the worklist
(`exists_childDrop` for each word: the pass keeps the block of the object, so the later words are
still there).
-/
theorem exists_childDrops :
    ∀ (values : List SourceValue) {source : CertiLean.Runtime.State} {memory : Memory.State}
      {pending : List SourceAddress} {index : Nat},
      GeneratedFunctionStateRelation ids composites locals allocation source memory →
      CountsReady headroom allocation source memory →
      source.heap address = some object →
      CertiLean.Runtime.allObjectValues values →
      (∀ child value, values[child]? = some value →
        ∃ word, ValueRelation allocation.embedding.toBlock value word ∧
          memory.load .int64 (allocation.embedding address) (Int.ofNat (8 + 8 * (index + child))) =
            some word) →
      ReleaseRuns (source.eraseObject address) (values ++ (rest ++ pending.map .heap)) closures bigs
        scalars arrays thunks →
      (∀ pendingAddress ∈ pending, ∃ pendingObject,
        (source.eraseObject address).heap pendingAddress = some pendingObject ∧
          pendingObject.header.references = .singleThreaded 1) →
      ∃ later dropped laterPending,
        DropPass ids composites locals allocation closures bigs scalars arrays thunks address
          (RefCountRuntimeLayer.FieldDrops (allocation.embedding address) index values.length)
          (values ++ (rest ++ pending.map .heap)) source memory pending
          (rest ++ laterPending.map .heap) later dropped laterPending
  | [], source, memory, pending, _, relation, _, _, _, _, runs, single =>
      ⟨source, memory, pending,
        .still relation (fun _ _ => .done) runs single (fun _ run => run) fun _ ready => ready⟩
  | value :: values, source, memory, pending, index, relation, counts, lookup, objects, words, runs,
      single => by
      have assoc : ∀ pending : List SourceAddress,
          values ++ rest ++ pending.map .heap = values ++ (rest ++ pending.map .heap) :=
        fun _ => List.append_assoc ..
      obtain ⟨middleState, middleMemory, middlePending, first⟩ :=
        exists_childDrop (rest := values ++ rest) relation counts lookup
          (objects value (List.mem_cons_self ..)) (by simpa using words 0 value rfl)
          (by simpa only [List.cons_append, assoc] using runs) single
      simp only [assoc] at first
      obtain ⟨later, dropped, laterPending, second⟩ :=
        exists_childDrops values (index := index + 1) first.relation (first.countsReady counts)
          (first.kept.trans lookup)
          (fun value member => objects value (List.mem_cons_of_mem _ member))
          (fun child value found => by
            obtain ⟨word, related, load⟩ := words (child + 1) value (by simpa using found)
            refine ⟨word, related, ?_⟩
            rw [← (first.agreesAtBlock relation lookup).load, Nat.add_right_comm, Nat.add_assoc]
            exact load)
          first.runs first.single
      exact ⟨later, dropped, laterPending, first.trans second .cons⟩

/--
**The `dec` pass over words that may be null, for every kind of object.** Each entry of `cells` is
the index of a word after the header of the block of the object at `address` and what it holds
(`NullableHeld`): the C word of an object value, or null. The values are on the source worklist with
the values `rest` and the addresses `pending`, all of count 1, and the source release of the
worklist ends. Then `NullableDrops` over these words, in the order of `cells`, is a part of the pass
(`DropPass`) that takes the values off the worklist: a null word is skipped, and any other word is
`exists_childDrop`.
-/
theorem exists_nullableDrops :
    ∀ (cells : List (Nat × Option SourceValue)) {source : CertiLean.Runtime.State}
      {memory : Memory.State} {pending : List SourceAddress},
      GeneratedFunctionStateRelation ids composites locals allocation source memory →
      CountsReady headroom allocation source memory →
      source.heap address = some object →
      CertiLean.Runtime.allObjectValues (cells.filterMap Prod.snd) →
      (∀ cell ∈ cells,
        NullableHeld allocation memory (allocation.embedding address) cell.1 cell.2) →
      ReleaseRuns (source.eraseObject address)
        (cells.filterMap Prod.snd ++ (rest ++ pending.map .heap)) closures bigs scalars arrays
        thunks →
      (∀ pendingAddress ∈ pending, ∃ pendingObject,
        (source.eraseObject address).heap pendingAddress = some pendingObject ∧
          pendingObject.header.references = .singleThreaded 1) →
      ∃ later dropped laterPending,
        DropPass ids composites locals allocation closures bigs scalars arrays thunks address
          (RefCountRuntimeLayer.NullableDrops (allocation.embedding address) (cells.map Prod.fst))
          (cells.filterMap Prod.snd ++ (rest ++ pending.map .heap)) source memory pending
          (rest ++ laterPending.map .heap) later dropped laterPending
  | [], source, memory, pending, relation, _, _, _, _, runs, single =>
      ⟨source, memory, pending,
        .still relation (fun _ _ => .done) runs single (fun _ run => run) fun _ ready => ready⟩
  | (index, none) :: cells, source, memory, pending, relation, counts, lookup, objects, held, runs,
      single => by
      have null : memory.load .int64 (allocation.embedding address)
          (Int.ofNat (8 + 8 * index)) = some (.long 0) := held _ (List.mem_cons_self ..)
      obtain ⟨later, dropped, laterPending, pass⟩ :=
        exists_nullableDrops cells relation counts lookup objects
          (fun cell member => held cell (List.mem_cons_of_mem _ member)) runs single
      have skip : DropPass ids composites locals allocation closures bigs scalars arrays thunks
          address (fun start todo later laterTodo => later = start ∧ laterTodo = todo ∧
            start.load .int64 (allocation.embedding address) (Int.ofNat (8 + 8 * index)) =
              some (.long 0))
          (cells.filterMap Prod.snd ++ (rest ++ pending.map .heap)) source memory pending
          (cells.filterMap Prod.snd ++ (rest ++ pending.map .heap)) source memory pending :=
        .still relation
          (fun _ preservation => ⟨rfl, rfl,
            (preservation.load (relation.runtime.heapBlockValid lookup) _ _).symm.trans null⟩)
          runs single (fun _ run => run) fun _ ready => ready
      exact ⟨later, dropped, laterPending, skip.trans pass (by
        rintro _ _ _ _ _ _ ⟨rfl, rfl, read⟩ rest
        exact .null read rest)⟩
  | (index, some value) :: cells, source, memory, pending, relation, counts, lookup, objects, held,
      runs, single => by
      have assoc : ∀ pending : List SourceAddress,
          cells.filterMap Prod.snd ++ rest ++ pending.map .heap =
            cells.filterMap Prod.snd ++ (rest ++ pending.map .heap) :=
        fun _ => List.append_assoc ..
      obtain ⟨word, related, load⟩ :
          WordHeld allocation memory (allocation.embedding address) index value :=
        held _ (List.mem_cons_self ..)
      obtain ⟨middleState, middleMemory, middlePending, first⟩ :=
        exists_childDrop (rest := cells.filterMap Prod.snd ++ rest) relation counts lookup
          (objects value (List.mem_cons_self ..)) ⟨word, related.representation, load⟩
          (by rw [assoc]; exact runs) single
      simp only [assoc] at first
      obtain ⟨later, dropped, laterPending, second⟩ :=
        exists_nullableDrops cells first.relation (first.countsReady counts)
          (first.kept.trans lookup)
          (fun value member => objects value (List.mem_cons_of_mem _ member))
          (fun cell member => (held cell (List.mem_cons_of_mem _ member)).of_load
            (BlockAllocation.Extends.refl _)
            fun _ => ((first.agreesAtBlock relation lookup).load _ _).symm)
          first.runs first.single
      exact ⟨later, dropped, laterPending, first.trans second .drop⟩

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime
