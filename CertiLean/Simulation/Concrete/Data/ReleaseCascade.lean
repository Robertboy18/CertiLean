/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Closure.Release
import CertiLean.Simulation.Concrete.Data.DropPass
import CertiLean.Simulation.Concrete.Data.AtBlocks

/-!
# The release cascade of `lean_del_core`

`lean_del_core` frees an object by running `dec` on each child: a child above count 1 is
decremented, a child at count 1 is pushed on the worklist and freed after the parent (last in, first
out). This module pairs that loop with the source release for every kind of object that the loop
frees. The counts need no bound from the heap: the source release of the object ends, and a release
that ends does so in every order with the same final state (`Runtime.SynchronousReleaseAny`), so an
object of count 1 is on the worklist at most once. It is enough that every object that the release
may touch is of a kind that the loop frees (`Runtime.ReleaseKinds`), which
`Runtime.ReleaseReadyExcept cells` gives at every list `cells` of held-out reuse cells. The state
relation of every other object reads only its own block (`AllocationStateRelation.release`), so an
object that still names a freed one stays related:

* `PayloadHeaders`: the headers of the special kinds (`SpecialHeader`) at the blocks of the heap
  objects that a selection of payloads picks (only the counted ones, if asked), kept by every count
  write, every free of another block and every source erasure (`PayloadHeaders.keepsDecrement`,
  `.keepsRelease`, `.eraseObject`); `MpzHeaders` is its instance at the big numbers. The blocks of
  the arrays, thunks and references are `ContainersHeld` (`Data/AtBlocks.lean`).
* `GeneratedFunctionStateRelation.exists_objectRelease`: the release of one object of count 1. The
  `dec` pass over its children is `exists_childDrops` (`Data/DropPass.lean`), the same argument for
  the object fields of a constructor, the fixed arguments of a closure and the elements of an array,
  or `exists_nullableDrops` for the words of a thunk or a reference, which may be null. The free of
  the block and the rule of the kind follow: `ConstructorRelease`, `ClosureRelease`, `MpzRelease`,
  `ScalarRelease`, `ArrayRelease` or `CellRelease`.
* `GeneratedFunctionStateRelation.exists_cascadeOfRuns` (`exists_cascade` on a worklist that is
  `ReleaseReadyExcept cells`): the whole deletion loop (`Cascade`) from a worklist of objects of
  count 1 exists, and a source release of the same worklist in any order reaches a state related to
  its final memory with `CountsReady` restored. The loop frees constructors, and at the flags of
  `ReleaseRuns` closures that are related to their blocks (`EmbeddedClosureHeapRelation`), big
  numbers (`MpzHeaders`), strings and scalar arrays (`PayloadHeaders Payload.ScalarOf true`), and
  arrays, thunks and references (`ContainersHeld`).
* `GeneratedFunctionStateRelation.exists_coldRelease`: for an object of single-threaded count 1
  the cold release of `lean_dec_ref_cold` exists and its final memory is related to the final
  state of every source release `SynchronousRelease [.heap address]` of the object: the
  release in any order of `exists_cascade` ends where the depth-first one does
  (`SynchronousReleaseAny.final_unique`).

The loop and the cold release also run from every memory that preserves the blocks of the start
memory, to a memory that preserves the blocks of its final memory and differs from the start memory
only on the blocks valid in it, as the call step of `lean_dec_ref` asks
(`DecRef.exists_decRefColdExecution_of_coldRelease`). Each also returns the frames of the
kept-fields release (`LocatedEntryRelation.exists_finalReleaseStep_of_keptFields`): its final
memory keeps the allocation premises that are `KeepsDecrement` and `KeepsRelease`, agrees with
the start memory on every local block and preserves every reserved family that holds the block
of no live object (`BlockAllocation.AvoidsLive`), so the block of an object erased before the
release is kept. With it:

* `DecRef.exists_decRefCascadeExecution`: the complete Clight1 call `lean_dec_ref(o)` on such an
  object exists, and its final memory preserves the blocks of a memory related to the final
  state of the source release, with `CountsReady` restored.

All results hold for every source state and memory related by the state relation of the
generated function where the source release ends and its objects are `ReleaseKinds` (claim level
(1)). The loop of `lean_dec_ref_cold` is an external function: its behavior here is the contract
`RefCountRuntimeLayer.ColdRelease` of the reference-count runtime layer, a model of the loop of
Lean 4.37 `object.cpp`; the C++ implementation itself is not verified.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Runtime (ReleaseKinds ReleaseReadyExcept ReleaseRuns SynchronousReleaseAny)

/--
`PayloadHeaders select counted allocation source memory`: the block of every object of the heap of
`source` whose address is below `allocation.sourceNext` and whose payload `select` sends to a
special kind `kind` has the header of that kind (`SpecialHeader kind`), which `lean_del_core` reads
when it frees the block. When `counted = true`, only the objects whose count is not `uncounted`: the
runtime never frees a persistent object (`m_rc = 0`), and a ground string is one with no malloc
size word (`HeapObject.groundString`). The state relation puts every heap address below
`allocation.sourceNext` (`AllocationStateRelation.heapAddressBelow`).
-/
def PayloadHeaders (select : CertiLean.Runtime.Payload → CertiLean.Runtime.SpecialTag → Prop)
    (counted : Bool) (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ∀ address object kind, source.heap address = some object → select object.payload kind →
    (counted = true → object.header.references ≠ .uncounted) →
    address < allocation.sourceNext → SpecialHeader kind memory (allocation.embedding address)

namespace PayloadHeaders

variable {select : CertiLean.Runtime.Payload → CertiLean.Runtime.SpecialTag → Prop}
  {counted : Bool}

/-- The headers are an entry premise kept by the pair of a non-final source decrement of a heap
object and its target count write `DecrementMemory`, for every `select`: the write stores the
count word of the decremented block (`SpecialHeader.iff_of_storeCount`), and every other object's
block differs from the written one. A non-final decrement leaves an `uncounted` count `uncounted`
and makes no other count `uncounted`. -/
theorem keepsDecrement : KeepsDecrement (PayloadHeaders select counted) := by
  intro _ _ allocation _ _ _ _ address _ _ relation step effect headers
  cases step with
  | heap lookup decrement =>
      obtain ⟨_, _, _, _, stored⟩ := effect
      intro candidate candidateObject kind candidateLookup selected isCounted below
      by_cases same : candidate = address
      · subst candidate
        simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
          ↓reduceIte, Option.some.injEq] at candidateLookup
        subst candidateLookup
        refine (SpecialHeader.iff_of_storeCount stored).mpr
          (headers _ _ kind lookup selected (fun countedTrue uncounted => ?_) below)
        rw [uncounted] at decrement
        simp only [CertiLean.Runtime.RefCount.decrementNonfinal, Option.some.injEq]
          at decrement
        exact isCounted countedTrue decrement.symm
      · simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
          same, ↓reduceIte] at candidateLookup
        exact (SpecialHeader.iff_of_agreesAt (Memory.State.store_agreesAt_of_ne
          (fun equal => same (allocation.embedding.injective_below
            (relation.heapAddressBelow candidateLookup) (relation.heapAddressBelow lookup) equal))
          stored)).mpr (headers _ _ kind candidateLookup selected isCounted below)

/-- The headers are an entry premise kept by the pair of the source erasure of a heap object and
the free of a range of its block, for every `select`: every remaining object's block differs from
the freed one. -/
theorem keepsRelease : KeepsRelease (PayloadHeaders select counted) := by
  intro _ _ allocation source _ _ address _ _ _ relation lookup freedEquation headers
  intro candidate candidateObject kind candidateLookup selected isCounted below
  have same : candidate ≠ address := by
    intro equal
    subst equal
    simp [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase]
      at candidateLookup
  have sourceLookup : source.heap candidate = some candidateObject := by
    simpa [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase, same]
      using candidateLookup
  exact (SpecialHeader.iff_of_agreesAt (Memory.State.free_agreesAt_of_ne
    (fun equal => same (allocation.embedding.injective_below
      (relation.heapAddressBelow sourceLookup) (relation.heapAddressBelow lookup) equal))
    freedEquation)).mpr (headers _ _ kind sourceLookup selected isCounted below)

/-- The headers hold of the state with the object at `address` erased and the same memory. -/
theorem eraseObject {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory : Memory.State} (headers : PayloadHeaders select counted allocation source memory)
    (address : SourceAddress) :
    PayloadHeaders select counted allocation (source.eraseObject address) memory :=
  fun candidate object kind found =>
    headers candidate object kind (CertiLean.Runtime.State.eraseObject_heap_some found).2

end PayloadHeaders

/--
`MpzHeaders allocation source memory`: the block of every big number of the heap of `source` whose
address is below `allocation.sourceNext` has the header of a big number (`MpzHeader`), which
`lean_del_core` reads when it frees the block (`RefCountRuntimeLayer.MpzRelease`). The state
relation puts every heap address below it (`AllocationStateRelation.heapAddressBelow`).
-/
def MpzHeaders (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ∀ address object value, source.heap address = some object → object.payload = .mpz value →
    address < allocation.sourceNext → MpzHeader memory (allocation.embedding address)

namespace MpzHeaders

/-- `MpzHeaders` is `PayloadHeaders` at the big numbers. -/
private theorem iff_payloadHeaders {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State} :
    MpzHeaders allocation source memory ↔
      PayloadHeaders (fun payload kind => kind = .mpz ∧ ∃ value, payload = .mpz value) false
        allocation source memory :=
  ⟨fun headers _ _ _ lookup ⟨kindEq, value, payload⟩ _ below =>
      kindEq ▸ headers _ _ value lookup payload below,
    fun headers _ _ value lookup payload below =>
      headers _ _ .mpz lookup ⟨rfl, value, payload⟩ nofun below⟩

/-- The headers are an entry premise kept by the pair of a non-final source decrement of a heap
object and its target count write `DecrementMemory` (`PayloadHeaders.keepsDecrement`). -/
theorem keepsDecrement : KeepsDecrement MpzHeaders :=
  fun relation step effect headers =>
    iff_payloadHeaders.mpr
      (PayloadHeaders.keepsDecrement relation step effect (iff_payloadHeaders.mp headers))

/-- The headers are an entry premise kept by the pair of the source erasure of a heap object and
the free of a range of its block (`PayloadHeaders.keepsRelease`). -/
theorem keepsRelease : KeepsRelease MpzHeaders :=
  fun relation lookup freedEquation headers =>
    iff_payloadHeaders.mpr
      (PayloadHeaders.keepsRelease relation lookup freedEquation (iff_payloadHeaders.mp headers))

end MpzHeaders

namespace GeneratedFunctionStateRelation

/--
**The release of one object by `lean_del_core`, for every kind that the loop frees.** The object at
`address` has single-threaded count 1 and a payload of the flags (`Payload.Cascades`): a
constructor; a closure, whose block is related to it (`closureHeap`); a big number, a string or a
scalar array, with the header of its kind (`headers`, `scalarHeaders`); or an array (`arrays`), or a
thunk or a reference (`thunks`), with its header and the words of its children (`containers`). A
string, an array and a scalar array have the capacity word that the C reads for the size of the
block (`SpecialHeader.sized`), after the pass too. Its children are on the
source worklist with the addresses `pending`, all of count 1, and the source release of that
worklist ends. Then there are a C pass over the children (`run`, a `DropPass` that takes them off
the worklist), a free of the block after it, and the release rule of the kind: from every memory
`start` that preserves the blocks of `memory`, the pass, the free and the loop on the later worklist
make the loop (`RefCountRuntimeLayer.Cascade`) on the block and `pending`.
-/
theorem exists_objectRelease
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {closures bigs scalars arrays thunks : Bool}
    {source : CertiLean.Runtime.State} {memory : Memory.State}
    {pending : List SourceAddress} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} {children : List SourceValue}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (closureHeap : closures = true → ∃ code,
      EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (headers : bigs = true → MpzHeaders allocation source memory)
    (scalarHeaders : scalars = true →
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory)
    (containers : (arrays || thunks) = true → ContainersHeld allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (cascades : object.payload.Cascades closures bigs scalars arrays thunks)
    (released : object.payload.synchronousChildren? = some children)
    (runs : ReleaseRuns (source.eraseObject address) (children ++ pending.map .heap) closures bigs
      scalars arrays thunks)
    (pendingSingle : ∀ pendingAddress ∈ pending, ∃ pendingObject,
      (source.eraseObject address).heap pendingAddress = some pendingObject ∧
        pendingObject.header.references = .singleThreaded 1) :
    ∃ run later dropped laterPending freed,
      DropPass ids composites locals allocation closures bigs scalars arrays thunks address run
          (children ++ pending.map .heap) source memory pending (laterPending.map .heap) later
          dropped laterPending ∧
        dropped.mallocFree (allocation.embedding address) = some freed ∧
        ∀ {start startDropped startFreed final : Memory.State},
          memory.PreservesExistingBlocks start →
          run start (pending.map allocation.embedding) startDropped
            (laterPending.map allocation.embedding) →
          startDropped.mallocFree (allocation.embedding address) = some startFreed →
          RefCountRuntimeLayer.Cascade startFreed (laterPending.map allocation.embedding) final →
            RefCountRuntimeLayer.Cascade start
              (allocation.embedding address :: pending.map allocation.embedding) final := by
  have valid := relation.runtime.heapBlockValid lookup
  have below := relation.runtime.heapAddressBelow lookup
  have validObject := relation.runtime.sourceWellFormed.validObjects address object lookup
  have objects := cascades.children_objects validObject released
  have notUncounted : object.header.references ≠ .uncounted := by
    rw [single]
    nofun
  have read : ∀ {start : Memory.State}, memory.PreservesExistingBlocks start →
      ∀ {type offset bitfield value},
        Memory.dereference type memory (allocation.embedding address) offset bitfield value →
          Memory.dereference type start (allocation.embedding address) offset bitfield value := by
    intro start toStart type offset bitfield value dereference
    unfold Memory.dereference at dereference ⊢
    rw [← toStart.dereferenceLocation valid]
    exact dereference
  -- An object with a special header is freed after the pass, which keeps its block.
  have freeOf : ∀ {kind : CertiLean.Runtime.SpecialTag} {dropped : Memory.State},
      SpecialHeader kind memory (allocation.embedding address) →
        memory.AgreesAt dropped (allocation.embedding address) →
          ∃ freed, dropped.mallocFree (allocation.embedding address) = some freed :=
    fun header agreement =>
      let ⟨freed, _, mallocFreed, _⟩ :=
        ((SpecialHeader.iff_of_agreesAt agreement).mpr header).mallocFree
      ⟨freed, mallocFreed⟩
  -- An object without children has an empty pass.
  have empty : children = [] →
      DropPass ids composites locals allocation closures bigs scalars arrays thunks address
        (fun start todo later laterTodo => later = start ∧ laterTodo = todo)
        (children ++ pending.map .heap) source memory pending (pending.map .heap) source memory
        pending := by
    rintro rfl
    exact .still relation (fun _ _ => ⟨rfl, rfl⟩) runs pendingSingle (fun _ run => run)
      fun _ ready => ready
  rcases cascades with ⟨objectFields, usizeFields, scalarBytes, payload⟩ |
    ⟨freed, function, arity, fixedArgs, payload, fit⟩ | ⟨freed, value, payload⟩ |
    ⟨freed, kind, scalarOf⟩ | ⟨elements, found, fit⟩
  · rw [payload] at released
    simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq] at released
    subst released
    have constructor :=
      relation.runtime.constructors address object objectFields usizeFields scalarBytes lookup
        payload
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
    obtain ⟨_, tagBound, otherEq, fieldsBound, scalarBound, _⟩ := validObject
    have fieldsFit : objectFields.length < 256 := fieldsBound
    have scalarsFit : 8 * usizeFields.length + scalarBytes.length < 1024 := scalarBound
    obtain ⟨later, dropped, laterPending, pass⟩ :=
      exists_childDrops (rest := []) (index := 0) objectFields relation counts lookup objects
        (fun child value found => by
          rw [Nat.zero_add]
          exact relation.runtime.objectFieldLoad lookup payload found) runs pendingSingle
    have droppedConstructor :=
      pass.relation.runtime.constructors address object objectFields usizeFields scalarBytes
        (pass.kept.trans lookup) payload
    have fits :
        constructorBlockBytes objectFields.length usizeFields.length scalarBytes.length <
          2 ^ 64 := by
      have := constructorBlockBytes_toNat_lt fieldsFit scalarsFit
      have := Int.self_le_toNat
        (constructorBlockBytes objectFields.length usizeFields.length scalarBytes.length)
      omega
    obtain ⟨freed, mallocFreed, _⟩ :=
      droppedConstructor.headerRead.storage.mallocFree_exists notUncounted fits
    have otherRead := constructor.headerRead.otherRead (by omega)
    rw [otherEq] at otherRead
    exact ⟨_, later, dropped, laterPending, freed, pass, mallocFreed,
      fun toStart startDrops startFree rest =>
        .next
          (.intro (read toStart constructor.layout.tagRead) (by omega) (read toStart otherRead)
            (Nat.lt_trans fieldsFit (by decide)) startDrops startFree)
          rest⟩
  · rw [payload] at released
    simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq] at released
    subst released
    obtain ⟨code, closureRelation⟩ := closureHeap freed
    have block := closureRelation address object function arity fixedArgs lookup payload
    obtain ⟨later, dropped, laterPending, pass⟩ :=
      exists_childDrops (rest := []) (index := 2) fixedArgs relation counts lookup objects
        (fun child value found =>
          let ⟨word, related, load⟩ := block.fixedArgumentLoad found
          ⟨word, related.representation, load⟩) runs pendingSingle
    have droppedBlock :=
      (pass.keeps _ (EmbeddedClosureHeapRelation.keepsDecrement code) closureRelation)
        address object function arity fixedArgs (pass.kept.trans lookup) payload
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
    obtain ⟨_, tag, _⟩ := validObject
    have nonnegative : 0 ≤ closureAllocationBytes fixedArgs.length := by
      simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]
      omega
    have fits : closureAllocationBytes fixedArgs.length < 2 ^ 64 := by
      simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]
      omega
    exact ⟨_, later, dropped, laterPending, _, pass,
      Memory.State.mallocFree_eq_clearRange (droppedBlock.sizeWord notUncounted) nonnegative fits
        (droppedBlock.freeable notUncounted),
      fun toStart startDrops startFree rest =>
        .closure
          (.intro (read toStart (block.tagRead tag))
            ((toStart.load valid _ _).symm.trans (block.fixedRead fit))
            (Nat.lt_of_lt_of_le fit (by decide)) startDrops startFree)
          rest⟩
  · rw [payload] at released
    simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq] at released
    have header := headers freed address object value lookup payload below
    obtain ⟨freed, mallocFreed⟩ := freeOf header (Memory.State.AgreesAt.refl _ _)
    refine ⟨_, source, memory, pending, freed, empty released.symm, mallocFreed, ?_⟩
    rintro start _ startFreed final toStart ⟨rfl, -⟩ startFree rest
    exact .mpz (.intro (read toStart header.tagRead) startFree) rest
  · have childless : children = [] := by
      rcases scalarOf with ⟨_, _, _, _, _, payload⟩ | ⟨_, _, _, _, _, payload⟩ <;>
        rw [payload] at released <;>
        simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq]
          at released <;>
        exact released.symm
    have header :=
      scalarHeaders freed address object kind lookup scalarOf (fun _ => notUncounted) below
    obtain ⟨freed, mallocFreed⟩ := freeOf header (Memory.State.AgreesAt.refl _ _)
    refine ⟨_, source, memory, pending, freed, empty childless, mallocFreed, ?_⟩
    rintro start _ startFreed final toStart ⟨rfl, -⟩ startFree rest
    exact .scalar (.intro (scalarOf.imp And.left And.left) (read toStart header.tagRead)
      (header.sized.of_agreesAt (toStart.agrees _ valid)) startFree) rest
  · obtain rfl : children = elements :=
      Option.some.inj (released.symm.trans (CertiLean.Runtime.Payload.elements?_spec found).1)
    have held := containers (CertiLean.Runtime.Payload.elements?_flag found) address object lookup
      ⟨1, single⟩
    rcases held.array_or_words (CertiLean.Runtime.Payload.elements?_true found) with
      ⟨size, capacity, payload⟩ | ⟨kind, cells, words, header, cellsHeld, perm⟩
    · rw [payload] at held
      obtain ⟨header, sizeRead, words⟩ := held
      rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
      obtain ⟨_, _, _, _, length, _⟩ := validObject
      obtain ⟨later, dropped, laterPending, pass⟩ :=
        exists_childDrops (rest := []) (index := 2) children relation counts lookup objects
          (fun child value found =>
            let ⟨word, related, load⟩ := words child value found
            ⟨word, related.representation, load⟩) runs pendingSingle
      obtain ⟨freed, mallocFreed⟩ := freeOf header (pass.agreesAtBlock relation lookup)
      refine ⟨_, later, dropped, laterPending, freed, pass, mallocFreed,
        fun toStart startDrops startFree rest =>
          .array
            (.intro (read toStart header.tagRead) ((toStart.load valid _ _).symm.trans sizeRead)
              ?_ (header.sized.of_agreesAt ((toStart.agrees _ valid).trans startDrops.agreesAt))
              startFree)
            rest⟩
      rw [UInt64.toNat_ofNat_of_lt' (show size < 2 ^ 64 by omega), ← length]
      exact startDrops
    · obtain ⟨later, dropped, laterPending, pass⟩ :=
        exists_nullableDrops (rest := []) cells relation counts lookup
          (fun value member => objects value (perm.mem_iff.mpr member)) cellsHeld
          (runs.perm (perm.append_right _)) pendingSingle
      obtain ⟨freed, mallocFreed⟩ := freeOf header (pass.agreesAtBlock relation lookup)
      exact ⟨_, later, dropped, laterPending, freed, pass.perm (perm.append_right _), mallocFreed,
        fun toStart startDrops startFree rest =>
          .cell (.intro words (read toStart header.tagRead) startDrops startFree) rest⟩

/--
The deletion loop of `lean_dec_ref_cold` on the worklist of the blocks of `pending`, each a source
object of single-threaded count 1, from a memory related to `source` with `CountsReady headroom`, on
a heap where the worklist is `ReleaseRuns state worklist closures bigs scalars arrays thunks` (its
source release ends, and every object that it reaches is uncounted, stuck, or a single-threaded
constructor, or a closure when `closures = true`, or a big number when `bigs = true`, or a string or
a scalar array when `scalars = true`, or an array when `arrays = true`, or a thunk or a reference
when `thunks = true`). The state relation gives the blocks of the constructors; for the other kinds
the blocks are a premise at each flag: every closure of the heap is related to its block
(`EmbeddedClosureHeapRelation`, for some code map), the block of every big number below
`allocation.sourceNext` has the header of a big number (`MpzHeaders`), the block of every counted
string and scalar array below it has the header of its kind (`PayloadHeaders Payload.ScalarOf
true`), and the block of every counted array, thunk and reference has its header and the words of
its children (`ContainersHeld`): the loop frees only counted objects. Then a run of `Cascade` from
`memory` exists, one release rule for each freed object (`exists_objectRelease`), and a source
release of `pending` in any order (`SynchronousReleaseAny`) reaches a state `later` with the same
locals, related to the final memory with `CountsReady headroom`. A child that reaches count 1 is
pushed on the worklist by the C and stays on the source worklist until the C frees it (`DropPass`).
The induction is on `bound`, at least the number of objects of `source`. The same loop runs from
every memory `inner` that preserves the blocks of `memory`, to a memory that preserves the blocks of
the final memory, has the frontier of `inner` and agrees with `inner` on every block that is not
valid in `memory`. The loop keeps every premise that is `KeepsDecrement` and `KeepsRelease`, agrees
with `memory` on every local block and preserves every reserved family that holds the block of no
live object of `source`, the frames of the kept-fields release.
-/
theorem exists_cascadeOfRuns
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {closures bigs scalars arrays thunks : Bool} :
    ∀ (bound : Nat) {source : CertiLean.Runtime.State} {memory : Memory.State}
      {pending : List SourceAddress},
      source.liveCount ≤ bound →
      GeneratedFunctionStateRelation ids composites locals allocation source memory →
      (closures = true → ∃ code,
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) →
      (bigs = true → MpzHeaders allocation source memory) →
      (scalars = true →
        PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory) →
      ((arrays || thunks) = true → ContainersHeld allocation source memory) →
      CountsReady headroom allocation source memory →
      ReleaseRuns source (pending.map .heap) closures bigs scalars arrays thunks →
      (∀ pendingAddress ∈ pending, ∃ pendingObject,
        source.heap pendingAddress = some pendingObject ∧
          pendingObject.header.references = .singleThreaded 1) →
      ∃ later finalMemory,
        RefCountRuntimeLayer.Cascade memory (pending.map allocation.embedding) finalMemory ∧
          SynchronousReleaseAny (pending.map .heap) source [] later ∧
          GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
          CountsReady headroom allocation later finalMemory ∧
          (∀ premise, KeepsDecrement premise → KeepsRelease premise →
            premise allocation source memory → premise allocation later finalMemory) ∧
          (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
          (∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
            memory.PreservesReservedBlocks reserved finalMemory) ∧
          (∀ fvarId, later.read fvarId = source.read fvarId) ∧
          ∀ inner, memory.PreservesExistingBlocks inner →
            ∃ innerFinal,
              RefCountRuntimeLayer.Cascade inner (pending.map allocation.embedding) innerFinal ∧
                finalMemory.PreservesExistingBlocks innerFinal ∧
                innerFinal.nextBlock = inner.nextBlock ∧
                ∀ block, ¬ memory.validBlock block → inner.AgreesAt innerFinal block
  | _, source, memory, [], _, relation, _, _, _, _, counts, _, _ =>
      ⟨source, memory, .done, .refl _ _, relation, counts, fun _ _ _ holds => holds,
        fun _ _ => Memory.State.AgreesAt.refl _ _,
        fun reserved _ => Memory.State.PreservesReservedBlocks.refl reserved memory,
        fun _ => rfl, fun inner preservation =>
        ⟨inner, .done, preservation, rfl, fun _ _ => Memory.State.AgreesAt.refl _ _⟩⟩
  | bound, source, memory, address :: pending, live, relation, closureHeap, headers,
      scalarHeaders, containers, counts, ready, single => by
      obtain ⟨object, lookup, objectSingle⟩ := single address (List.mem_cons_self ..)
      have cascades : object.payload.Cascades closures bigs scalars arrays thunks := by
        rcases ready.kinds address object (.root (List.mem_cons_self ..)) lookup with
          uncounted | stuck | ⟨_, _, cascades⟩
        · rw [objectSingle] at uncounted
          cases uncounted
        · rw [objectSingle] at stuck
          cases stuck
        · exact cascades
      obtain ⟨children, released⟩ := cascades.exists_children
      have final : object.header.references.Final := by
        rw [objectSingle]
        exact .singleThreaded
      have notPending : address ∉ pending := by
        intro member
        have countOne := ready.count_le_one lookup objectSingle
        have := List.count_pos_iff.mpr
          (List.mem_map_of_mem (f := CertiLean.Runtime.Value.heap) member)
        rw [List.map_cons, List.count_cons] at countOne
        simp only [beq_self_eq_true, ↓reduceIte] at countOne
        omega
      obtain ⟨run, later, dropped, laterPending, freed, pass, mallocFreed, headRelease⟩ :=
        exists_objectRelease relation closureHeap headers scalarHeaders containers counts lookup
          objectSingle cascades released (ready.step (.final lookup final released))
          (fun pendingAddress member => by
            obtain ⟨pendingObject, pendingLookup, pendingSingle⟩ :=
              single pendingAddress (List.mem_cons_of_mem _ member)
            have other : pendingAddress ≠ address := fun equal => notPending (equal ▸ member)
            exact ⟨pendingObject, by
              simpa [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase,
                other] using pendingLookup, pendingSingle⟩)
      have valid := relation.runtime.heapBlockValid lookup
      have keptLookup := pass.kept.trans lookup
      obtain ⟨_, _, freedEquation⟩ := Memory.State.mallocFree_eq_some mallocFreed
      have erasedLive := CertiLean.Runtime.State.liveCount_eraseObject lookup
        (relation.runtime.sourceWellFormed.heapBelowNext _ _ lookup)
      have laterLive := pass.live
      -- The pass and the free keep every premise that both effects keep.
      have keeps : ∀ premise, KeepsDecrement premise → KeepsRelease premise →
          premise allocation source memory →
            premise allocation (later.eraseObject address) freed :=
        fun _ keepsDecrement keepsRelease holds =>
          keepsRelease pass.relation.runtime keptLookup freedEquation
            (pass.keeps _ keepsDecrement holds)
      cases bound with
      | zero => omega
      | succ bound =>
          obtain ⟨finalState, finalMemory, cascade, finalRun, finalRelation, finalCounts,
              finalKeeps, finalLocal, finalFrame, finalReads, innerCascade⟩ :=
            exists_cascadeOfRuns bound (by omega) (pass.relation.release keptLookup freedEquation)
              (fun freed => (closureHeap freed).imp fun code =>
                keeps _ (EmbeddedClosureHeapRelation.keepsDecrement code)
                  (EmbeddedClosureHeapRelation.keepsRelease code))
              (fun freed => keeps _ MpzHeaders.keepsDecrement MpzHeaders.keepsRelease
                (headers freed))
              (fun freed => keeps _ PayloadHeaders.keepsDecrement PayloadHeaders.keepsRelease
                (scalarHeaders freed))
              (fun freed => keeps _ (AtBlocks.keepsDecrement HeldContainer.blockFact)
                (AtBlocks.keepsRelease HeldContainer.blockFact.transport) (containers freed))
              ((pass.countsReady counts).release pass.relation.runtime keptLookup freedEquation)
              pass.runs pass.single
          refine ⟨finalState, finalMemory,
            headRelease (Memory.State.PreservesExistingBlocks.refl memory) pass.drops mallocFreed
              cascade,
            .tail (.step (List.Perm.refl _) (.final lookup final released))
              (pass.release _ finalRun),
            finalRelation, finalCounts,
            fun _ keepsDecrement keepsRelease holds =>
              finalKeeps _ keepsDecrement keepsRelease (keeps _ keepsDecrement keepsRelease holds),
            fun block localBlock =>
              (pass.agreesAtLocal relation localBlock).trans
                ((Memory.State.free_agreesAt_of_ne
                    (fun equal =>
                      pass.relation.runtime.heapBlock_not_reserved keptLookup
                        (by subst equal; exact localBlock))
                    freedEquation).trans
                  (finalLocal block localBlock)),
            fun reserved avoids => ?_,
            fun fvarId => (finalReads fvarId).trans (pass.reads fvarId),
            fun inner toInner => ?_⟩
          · have freeFrame : dropped.PreservesReservedBlocks reserved freed :=
              { frontierMonotone := by
                  rw [Memory.State.nextBlock_free freedEquation]
                  exact Nat.le_refl _
                agrees := fun block member =>
                  Memory.State.free_agreesAt_of_ne
                    (fun equal : block = allocation.embedding address =>
                      avoids lookup (equal ▸ member))
                    freedEquation }
            exact ((pass.preservesReserved avoids).trans freeFrame).trans
              (finalFrame reserved
                (BlockAllocation.AvoidsLive.eraseObject (pass.avoidsLive avoids) address))
          have freedNext : freed.nextBlock = memory.nextBlock :=
            (Memory.State.nextBlock_free freedEquation).trans pass.next
          obtain ⟨innerDropped, innerRun, droppedPreservation, droppedNext, droppedAgree⟩ :=
            pass.inner inner toInner
          obtain ⟨innerFreed, innerFree, freedPreservation⟩ :=
            droppedPreservation.mallocFreeExisting
              (pass.relation.runtime.heapBlockValid keptLookup) mallocFreed
          obtain ⟨innerFinal, innerRest, finalPreservation, finalNext, finalAgree⟩ :=
            innerCascade innerFreed freedPreservation
          refine ⟨innerFinal, headRelease toInner innerRun innerFree innerRest,
            finalPreservation,
            finalNext.trans ((Memory.State.nextBlock_mallocFree innerFree).trans droppedNext),
            fun block notValid => ?_⟩
          have freedNotValid : ¬ freed.validBlock block := by
            unfold Memory.State.validBlock at notValid ⊢
            rw [freedNext]
            exact notValid
          exact (droppedAgree block notValid).trans
            ((Memory.State.mallocFree_agreesAt_of_ne
                (fun equal => notValid (by rw [equal]; exact valid)) innerFree).trans
              (finalAgree block freedNotValid))

/-- `exists_cascadeOfRuns` on a worklist `ReleaseReadyExcept cells`: its source release ends by the
counts (`ReleaseReadyExcept.runs`). -/
theorem exists_cascade
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {closures bigs scalars arrays thunks : Bool}
    {cells : List SourceAddress} :
    ∀ (bound : Nat) {source : CertiLean.Runtime.State} {memory : Memory.State}
      {pending : List SourceAddress},
      source.liveCount ≤ bound →
      GeneratedFunctionStateRelation ids composites locals allocation source memory →
      (closures = true → ∃ code,
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) →
      (bigs = true → MpzHeaders allocation source memory) →
      (scalars = true →
        PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory) →
      ((arrays || thunks) = true → ContainersHeld allocation source memory) →
      CountsReady headroom allocation source memory →
      ReleaseReadyExcept cells source (pending.map .heap) closures bigs scalars arrays thunks →
      (∀ pendingAddress ∈ pending, ∃ pendingObject,
        source.heap pendingAddress = some pendingObject ∧
          pendingObject.header.references = .singleThreaded 1) →
      ∃ later finalMemory,
        RefCountRuntimeLayer.Cascade memory (pending.map allocation.embedding) finalMemory ∧
          SynchronousReleaseAny (pending.map .heap) source [] later ∧
          GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
          CountsReady headroom allocation later finalMemory ∧
          (∀ premise, KeepsDecrement premise → KeepsRelease premise →
            premise allocation source memory → premise allocation later finalMemory) ∧
          (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
          (∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
            memory.PreservesReservedBlocks reserved finalMemory) ∧
          (∀ fvarId, later.read fvarId = source.read fvarId) ∧
          ∀ inner, memory.PreservesExistingBlocks inner →
            ∃ innerFinal,
              RefCountRuntimeLayer.Cascade inner (pending.map allocation.embedding) innerFinal ∧
                finalMemory.PreservesExistingBlocks innerFinal ∧
                innerFinal.nextBlock = inner.nextBlock ∧
                ∀ block, ¬ memory.validBlock block → inner.AgreesAt innerFinal block :=
  fun bound _ _ _ live relation closureHeap headers scalarHeaders containers counts ready =>
    exists_cascadeOfRuns bound live relation closureHeap headers scalarHeaders containers counts
      (ready.runs relation.runtime.sourceWellFormed fun _ member => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
        trivial)

/--
The cold release of `lean_dec_ref_cold` on the block of a source object of single-threaded count 1,
on a heap where the worklist of the object is `ReleaseKinds source [.heap address] closures bigs
scalars arrays thunks` (`kinds`) and its source release ends (`release`), from a memory related to
`source` with `CountsReady headroom`. At each flag the blocks of its kind are a premise: every
closure is related to its block (`closureHeap`), every big number has the header of a big number at
its block (`headers`), every counted string and scalar array has the header of its kind at its block
(`scalarHeaders`), and every counted array, thunk and reference has its header and the words of its
children at its block (`containers`); the last two are closed by `nofun` at flags that are `false`.
The cold release exists (`ColdRelease.released`, the deletion loop of `exists_cascadeOfRuns`), and
its final memory is related, with `CountsReady headroom`, to the final state of every depth-first
source release of the object (`release`): a depth-first release is one in any order
(`SynchronousRelease.synchronousReleaseAny`), and two releases in any order to the empty worklist
end in the same state (`SynchronousReleaseAny.final_unique`). The same cold release runs from every
memory `inner` that preserves the blocks of `memory`, to a memory that preserves the blocks of the
final memory, has the frontier of `inner` and agrees with `inner` on every block that is not valid
in `memory`: the premise `call` of `exists_finalReleaseStep_of_keptFields`. Its final memory carries
the frames of `exists_cascadeOfRuns`: the kept premises, the local blocks and the reserved families.
-/
theorem exists_coldRelease
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {closures bigs scalars arrays thunks : Bool}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (kinds : ReleaseKinds source [.heap address] closures bigs scalars arrays thunks)
    (release : CertiLean.Runtime.SynchronousRelease [.heap address] source [] later)
    (closureHeap : closures = true →
      ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (headers : bigs = true → MpzHeaders allocation source memory)
    (scalarHeaders : scalars = true →
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
        nofun)
    (containers : (arrays || thunks) = true → ContainersHeld allocation source memory := by nofun) :
    ∃ finalMemory,
      RefCountRuntimeLayer.ColdRelease memory (allocation.embedding address) finalMemory ∧
        GeneratedFunctionStateRelation ids composites locals allocation later finalMemory ∧
        CountsReady headroom allocation later finalMemory ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise →
          premise allocation source memory → premise allocation later finalMemory) ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt finalMemory block) ∧
        (∀ reserved : Block → Prop, allocation.AvoidsLive source reserved →
          memory.PreservesReservedBlocks reserved finalMemory) ∧
        (∀ fvarId, later.read fvarId = source.read fvarId) ∧
        ∀ inner, memory.PreservesExistingBlocks inner →
          ∃ innerFinal,
            RefCountRuntimeLayer.ColdRelease inner (allocation.embedding address) innerFinal ∧
              finalMemory.PreservesExistingBlocks innerFinal ∧
              innerFinal.nextBlock = inner.nextBlock ∧
              ∀ block, ¬ memory.validBlock block → inner.AgreesAt innerFinal block := by
  obtain ⟨anyLater, finalMemory, cascade, run, finalRelation, finalCounts, keeps, agree, frame,
      reads, innerCascade⟩ :=
    exists_cascadeOfRuns (pending := [address]) source.liveCount (Nat.le_refl _) relation closureHeap
      headers scalarHeaders containers counts ⟨kinds, later, release.synchronousReleaseAny⟩
      (fun pendingAddress member => by
        rw [List.mem_singleton.mp member]
        exact ⟨object, lookup, single⟩)
  obtain rfl := run.final_unique release.synchronousReleaseAny
  obtain ⟨⟨rc, count, encodes⟩, _, _⟩ := counts _ _ lookup
  rw [single] at encodes
  have one : rc = 1 := by
    rw [CertiLean.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
    simpa using encodes.2
  subst one
  have valid := relation.runtime.heapBlockValid lookup
  exact ⟨finalMemory, .released count (by decide) cascade, finalRelation, finalCounts, keeps,
    agree, frame, reads,
    fun inner toInner =>
      let ⟨innerFinal, innerRun, rest⟩ := innerCascade inner toInner
      ⟨innerFinal,
        .released (count.of_preservesExistingBlocks valid toInner) (by decide) innerRun, rest⟩⟩

end GeneratedFunctionStateRelation

namespace DecRef

open CertiLean.EmitC.CtorReleaseHeaderClight

/--
**The call `lean_dec_ref(o)` that frees an object of count 1 and its children of count 1.**

On a memory related to `source` with `CountsReady headroom`, for a source object at `address` of
single-threaded count 1 whose worklist is `ReleaseKinds source [.heap address] closures` (every
object that the release reaches is uncounted, stuck, or a single-threaded constructor, or a closure
when `closures = true`), when `closures = true` with every closure
related to its block (`closureHeap`), and a depth-first source release of it to `later` (`release`):
a memory `cascadeMemory` related to `later` with `CountsReady headroom` and a complete Clight1 call
`lean_dec_ref(o)` on the object's block exist, and the final memory of the call preserves every
block of `cascadeMemory`. The call reads the count `1`, so its `lean_dec_ref_cold` runs the deletion
loop of `lean_del_core` (`GeneratedFunctionStateRelation.exists_coldRelease`), which frees every
constructor (and closure, when `closures = true`) of the release whose count reaches zero; that loop
is the external contract `RefCountRuntimeLayer.ColdRelease`, not a verified C++ implementation. The
program premises are those of `exists_decRefColdExecution_of_coldRelease`. The memory
`cascadeMemory` keeps every premise that is `KeepsDecrement` and `KeepsRelease`, agrees with
`memory` on every local block and preserves every reserved family that the embedding avoids.
-/
theorem exists_decRefCascadeExecution (program : CheckedProgram)
    (runtime : Runtime.Interface) {ids : Identifiers}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (pointerType :
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context =
        ids.projection.objectPointerType)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions)
    (decRefColdMember :
      (ids.decRefCold, .function (decRefColdFundef LP64ClightContext.context ids)) ∈
        program.input.definitions)
    (secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (getRcDistinct : ids.getRc ≠ ids.projection.objectParameter)
    (decRefColdDistinct : ids.decRefCold ≠ ids.projection.objectParameter)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {headroom : Nat}
    {source later : CertiLean.Runtime.State}
    {memory : Memory.State}
    {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    {closures : Bool}
    (relation :
      GeneratedFunctionStateRelation projectionIds composites locals allocation source memory)
    (counts : CountsReady headroom allocation source memory)
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (kinds : ReleaseKinds source [.heap address] closures)
    (release : CertiLean.Runtime.SynchronousRelease [.heap address] source [] later)
    (closureHeap : closures = true →
      ∃ code, EmbeddedClosureHeapRelation allocation.embedding code source.heap memory) :
    ∃ cascadeMemory finalMemory,
      GeneratedFunctionStateRelation projectionIds composites locals allocation later
          cascadeMemory ∧
        CountsReady headroom allocation later cascadeMemory ∧
        (∀ premise, KeepsDecrement premise → KeepsRelease premise →
          premise allocation source memory → premise allocation later cascadeMemory) ∧
        (∀ block, LocalBlock locals block → memory.AgreesAt cascadeMemory block) ∧
        (∀ reserved : Block → Prop, allocation.embedding.Avoids reserved →
          memory.PreservesReservedBlocks reserved cascadeMemory) ∧
        (∀ fvarId, later.read fvarId = source.read fvarId) ∧
        Nonempty
          (Σ entryMemory, Σ countMemory, Σ innerCountMemory, Σ callMemory,
            GeneratedMain.Clight1Execution.RefCount.DecRefColdExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime) ids
              (ToClight.externalFunction LP64ClightContext.context "lean_dec_ref_cold"
                (ToClight.externalSignature [ids.projection.objectPointerType] .void
                  Clight.defaultCallingConvention))
              (.pointer (allocation.embedding address) Offset.zero) (.int (1 : Int32).toUInt32)
              (Scalar.valueOfBool false) (.int (1 : Int32).toUInt32)
              (Scalar.valueOfBool true) .undefined memory entryMemory countMemory
              innerCountMemory callMemory finalMemory) ∧
        cascadeMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨cascadeMemory, _, cascadeRelation, cascadeCounts, keeps, agree, frame, reads, cold⟩ :=
    GeneratedFunctionStateRelation.exists_coldRelease relation counts lookup single
      kinds release closureHeap nofun
  obtain ⟨⟨rc, count, encodes⟩, _, _⟩ := counts _ _ lookup
  rw [single] at encodes
  have one : rc = 1 := by
    rw [CertiLean.Runtime.RcModel.toInt_eq_iff, Int32.toInt_one]
    simpa using encodes.2
  subst one
  obtain ⟨finalMemory, execution, preservation⟩ :=
    exists_decRefColdExecution_of_coldRelease program runtime includes pointerType objectLayout
      namesNodup getRcMember decRefColdMember secondDistinct callDistinct getRcDistinct
      decRefColdDistinct (relation.runtime.heapBlockValid lookup) count (by decide) (by decide)
      (cascadeRelation.runtime.targetNext_eq.trans relation.runtime.targetNext_eq.symm) cold
  exact ⟨cascadeMemory, finalMemory, cascadeRelation, cascadeCounts, keeps, agree,
    fun reserved avoids => frame reserved (relation.runtime.avoidsLive avoids), reads,
    execution, preservation⟩

end DecRef

end CertiLean.CompCert.V318.Concrete.Runtime
