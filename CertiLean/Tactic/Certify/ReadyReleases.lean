/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Held
public import CertiLean.Tactic.Certify.Route.Ready

/-!
# Releases in the memories of a counted body

The tie of a counted body (`RouteTie`) lets a release meet every kind of object that the loop of
`lean_dec_ref_cold` frees. This module runs such releases in the ready states of
`CertiLean.Tactic.Certify.Route.Ready`.

* `RouteTie.exists_coldRelease`: in every ready state, the source release of an object of a final
  count, of one thread or shared, is a cold release of its block, and the state after it is ready.
  The object is of any kind of the loop: a constructor, a closure, a big number, a string, a scalar
  array, a file, a lock, an array, a thunk or a reference, and so is every object that its release
  frees.
* `TieReady.exists_array`: from every ready state, a later memory holds one more counted array, of
  any elements that are related to C values, and is ready: the memory of
  `lean_mk_empty_array_with_capacity` and of one push for each element.
* `RouteTie.Fresh.singleThreadedArray`: the conditions of the tie hold for every array with a
  single-threaded count whose header, fields and slots are at its block and that can be written there.
  `RouteTie.Fresh.countedArray`: the case of a new array.
* `RouteTie.Fresh.cell`: the conditions of the tie hold for every thunk and reference whose header
  and words are at its block, at every count.
* `RouteTie.exists_containerRelease`: a closed instance with `floats` and `byteWrites` off.
  The heap holds a counted array of a constructor object, a thunk and a reference. Releasing the array
  frees every object.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (arrayAllocationMemory_countWritable)
open CertiLean.Source.Claim (ArrayFields ArraySlots ArrayWritable arrayDataOffset)
open CertiLean.Source.Model (arrayObject)
open CertiLean.Tactic.Certify.ArrayCall (ArrayBlock)

namespace TieReady

variable {projectionIds : ProjectionHeaderClight.Identifiers}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}

/-- **From every ready state a later memory holds one more counted array**, of any object elements
that are related to C values (`targets`) and whose size fits in 64 bits, and is ready: the memory of
`lean_mk_empty_array_with_capacity` and of one `lean_array_push` for each element. -/
theorem exists_array (keeps : KeepsAllocation fresh good)
    (ready : TieReady projectionIds good allocation state memory) {elements : List SourceValue}
    {targets : List Value} (lengths : targets.length = elements.length)
    (related : ∀ i (he : i < elements.length) (hv : i < targets.length),
      allocation.ValueRelation elements[i] targets[i])
    (objects : CertiLean.Runtime.allObjectValues elements)
    (fits : arrayDataOffset + 8 * elements.length < UInt64.size)
    (isFresh : ∀ (later : BlockAllocation) (laterMemory : Memory.State) (block : Block),
      allocation.Extends later →
        ArrayBlock laterMemory block (.singleThreaded 1) elements.length elements.length targets →
          SpecialHeader .array laterMemory block →
            fresh later (arrayObject elements.length elements) laterMemory block) :
    ∃ (later : BlockAllocation) (laterMemory : Memory.State), allocation.Extends later ∧
      memory.PreservesExistingBlocks laterMemory ∧
      TieReady projectionIds good later (state.allocate (arrayObject elements.length elements)).1
        laterMemory := by
  rw [← lengths] at fits
  obtain ⟨_, laterMemory, allocated, pushes, holds, valid, fields, exclusive, writable⟩ :=
    Contract.arrayLiteral_exists memory targets fits fun target member => by
      obtain ⟨index, inside, rfl⟩ := List.getElem_of_mem member
      exact EmbeddedValueRelation.canonicalFor_objectPointer
        (related index (lengths ▸ inside) inside) (objects _ (List.getElem_mem _)) _ _
  have preservation := pushes.preservesExistingBlocks (by simp [Memory.State.validBlock])
    (Contract.arrayAllocationMemory_preservesExistingBlocks allocated)
  obtain ⟨later, extension, laterReady⟩ :=
    ready.allocate keeps preservation (Nat.le_refl _) valid
      (CertiLean.Source.Model.ArrayOp.arrayObject_valid (Nat.le_refl _) objects)
      (fun _ _ _ => by simp [arrayObject]) (rc := 1) exclusive
      (show CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) 1 from ⟨by decide, by decide⟩)
      (by rw [pushes.validAccess]; exact arrayAllocationMemory_countWritable allocated)
      fun later extension => isFresh later laterMemory _ extension
        (by rw [← lengths]; exact .of_rep holds fields writable exclusive)
        (pushes.specialHeader.mpr (.arrayAllocation fits allocated))
  exact ⟨later, laterMemory, extension, preservation, laterReady⟩

end TieReady

namespace RouteTie

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {entry allocation : BlockAllocation} {projectionIds : ProjectionHeaderClight.Identifiers}
  {state later : CertiLean.Runtime.State} {memory : Memory.State} {block : Block}

/-- **An array object with a single-threaded count meets the conditions of the tie** at every block
with the header and the fields of an array that can be written, whose slots hold the C values of its
elements. -/
theorem Fresh.singleThreadedArray {object : CertiLean.Runtime.HeapObject} {count capacity : Nat}
    {elements : List SourceValue} {targets : List Value}
    (payload : object.payload = .array elements.length capacity elements)
    (single : object.header.references = .singleThreaded count)
    (tag : object.header.tag = CertiLean.Runtime.SpecialTag.array.encode)
    (header : SpecialHeader .array memory block)
    (fields : ArrayFields memory block elements.length capacity)
    (slots : ArraySlots memory block targets) (writable : ArrayWritable memory block capacity)
    (related : allocation.ArgumentsRelation elements targets) :
    Fresh need code strings ghost allocation object memory block (containers := true) := by
  obtain ⟨⟨_, _, other⟩, _⟩ := object
  cases payload
  cases single
  cases tag
  have length := related.length_eq.symm
  have each := fun i (he : i < elements.length) (hv : i < targets.length) => related.getElem he hv
  exact {
    released := fun _ =>
      ⟨.of_cascades (.inr (.inr (.inr (.inr ⟨_, rfl, by
          obtain ⟨-, -, -, le, fits⟩ := fields
          simp only [arrayDataOffset, UInt64.size] at fits
          omega⟩)))), fun _ => .array header fields slots length each⟩
    others := fun _ _ valid =>
      ⟨valid, (by decide : CertiLean.Runtime.SpecialTag.array.encode < UInt32.size), header.tagRead⟩
    reads := fun _ => ⟨fun _ _ _ payload => by
      cases payload
      exact ⟨targets, ⟨fields, length, slots, fun _ => writable, nofun⟩, each⟩,
      fun _ => ⟨nofun, nofun⟩⟩
    arrayWrites := fun _ _ _ _ _ payload => by
      cases payload
      exact writable
    tasks := fun _ _ => mallocFree_isSome_iff.mpr header.sizeWord }

/-- **A new array meets the conditions of the tie** (`Fresh.singleThreadedArray` at the count 1). -/
theorem Fresh.countedArray {capacity : Nat} {elements : List SourceValue} {targets : List Value}
    (array : ArrayBlock memory block (.singleThreaded 1) elements.length capacity targets)
    (header : SpecialHeader .array memory block)
    (related : ∀ i (he : i < elements.length) (hv : i < targets.length),
      allocation.ValueRelation elements[i] targets[i]) :
    Fresh need code strings ghost allocation (arrayObject capacity elements) memory block
      (containers := true) :=
  .singleThreadedArray rfl rfl rfl header array.1 array.2.2.1 (array.2.2.2.1 fun _ => nofun)
    (.of_getElem array.2.1.symm related)

/-- **A thunk or reference meets the conditions of the tie**, at every count, at every block with its
header and the words of its children (`ContainerBlock`). A reference must be writable there
(`RefWrites`), and so must both words of a thunk. -/
theorem Fresh.cell {object : CertiLean.Runtime.HeapObject} {children : List SourceValue}
    (valid : object.Valid CertiLean.RuntimeLimits.lean64)
    (cell : object.payload.elements? false true = some children)
    (held : ContainerBlock allocation object.payload memory block)
    (writes : RefWrites object.payload memory block := by exact nofun)
    (forces : ∀ value closure, object.payload = .thunk value closure →
      memory.validAccess .int64 block 8 .writable = true ∧
        memory.validAccess .int64 block 16 .writable = true := by exact nofun) :
    Fresh need code strings ghost allocation object memory block (containers := true) := by
  obtain ⟨header, payload⟩ := object
  have released (fits : ∃ children, payload.elements? true true = some children ∧
      children.length < 2 ^ 64) :
      ReleasedObjects.Fresh allocation ⟨header, payload⟩ memory block true :=
    ⟨.of_cascades (.inr (.inr (.inr (.inr fits)))), fun _ => held⟩
  have tagged {kind : CertiLean.Runtime.SpecialTag} (tag : header.tag = kind.encode)
      (special : SpecialHeader kind memory block) (inside : memory.validBlock block) :
      HeaderTagRelation memory block header.tag :=
    ⟨inside, tag ▸ (by cases kind <;> decide), tag ▸ special.tagRead⟩
  cases payload with
  | thunk value closure =>
      exact {
        released := fun _ => released ⟨_, rfl, by cases value <;> cases closure <;> simp⟩
        others := fun _ _ => tagged valid.2.1 held.1
        reads := fun _ => ⟨nofun, fun _ => ⟨nofun, fun _ _ payload => by
          cases payload
          obtain ⟨word, related, load⟩ := held.2.1
          exact ⟨word, load, related⟩⟩⟩
        tasks := fun _ _ =>
          have both := forces _ _ rfl
          ⟨both.1, both.2, mallocFree_isSome_iff.mpr held.1.sizeWord⟩ }
  | ref value =>
      exact {
        released := fun _ => released ⟨_, rfl, by cases value <;> simp⟩
        others := fun _ _ => tagged valid.2.1 held.1
        cellWrites := fun _ _ => writes
        tasks := fun _ _ => mallocFree_isSome_iff.mpr held.1.sizeWord }
  | _ => cases cell

/-- **In every ready state, the source release of an object of a final count is a cold release of its
block, and the state after it is ready.** The count is 1, or −1 in the C when the object is shared by
threads. With `drops` the tie says that the object, and every object that its release frees, is of a
kind that the loop of `lean_dec_ref_cold` frees and has at its block what the loop reads, so the only
premise is that the source release ends (`release`). -/
theorem exists_coldRelease (framed : ghost.Framed) (drops : need.drops = true)
    (ready : TieReady projectionIds (RouteTie need code strings ghost.headed entry) allocation state
      memory) {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (lookup : state.heap address = some object)
    (last : object.header.references.Final)
    (release : CertiLean.Runtime.SynchronousRelease [.heap address] state [] later) :
    ∃ finalMemory,
      RefCountRuntimeLayer.ColdRelease memory (allocation.embedding address) finalMemory ∧
        TieReady projectionIds (RouteTie need code strings ghost.headed entry) allocation later
          finalMemory := by
  obtain ⟨relation, counts, tied⟩ := ready
  have generated : GeneratedFunctionStateRelation projectionIds CompositeEnvironment.empty
      HeapImage.noLocals allocation state memory :=
    { runtime :=
        { relation with
          avoidsReserved := fun _ _ ⟨_, _, lookup⟩ => by simp [HeapImage.noLocals] at lookup }
      callerLocals := by constructor <;> intros <;> simp_all [HeapImage.noLocals] }
  obtain ⟨finalMemory, run, finalRelation, finalCounts, keeps, -⟩ :=
    generated.exists_coldRelease counts lookup last ((tied.released drops).1.kinds _) release
      (fun _ => ⟨code, tied.closureHeap (by simp [drops])⟩) (fun _ => tied.mpzHeaders)
      (fun _ => tied.scalarHeaders drops) fun _ => (tied.released drops).2
  have laws := step (projectionIds := projectionIds) (need := need) (code := code)
    (strings := strings) (entry := entry) framed.headed
  exact ⟨finalMemory, run, { finalRelation.runtime with avoidsReserved := fun _ _ => id },
    finalCounts, keeps _ laws.decrement laws.release tied⟩

/-- **A counted array of a constructor object, a thunk and a reference, whose release frees every
object of the heap.** With all switches except `floats` and `byteWrites` enabled, for any projection identifiers
there is a ready state whose heap holds the string `"Lean"`, a constructor object with that string, a forced
thunk of the number 5, a reference to the number 5 and the array of the last three, each with the
count 1. The source release of the array ends with an empty heap, and it is a cold release of the
block of the array (`RefCountRuntimeLayer.ColdRelease`), after which the state is ready again. -/
theorem exists_containerRelease (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ (code : Name → Value) (ghost : MpzGhost) (entry allocation : BlockAllocation)
      (state later : CertiLean.Runtime.State) (memory finalMemory : Memory.State),
      ghost.Framed ∧ ghost.headed.Route entry ∧
      TieReady projectionIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds) code True ghost.headed entry)
        allocation state memory ∧
      state.heap 0 = some (.initialString "Lean") ∧
      state.heap 1 = some (ConstructorImage.sourceObject ⟨1, [.ref 0], [], []⟩ [.heap 0]) ∧
      state.heap 2 = some ⟨⟨.singleThreaded 1, 251, 0⟩, .thunk (some (.tagged 5)) none⟩ ∧
      state.heap 3 = some ⟨⟨.singleThreaded 1, 253, 0⟩, .ref (some (.tagged 5))⟩ ∧
      state.heap 4 = some (arrayObject 3 [.heap 1, .heap 2, .heap 3]) ∧
      CertiLean.Runtime.SynchronousRelease [.heap 4] state [] later ∧
      (∀ address, later.heap address = none) ∧
      RefCountRuntimeLayer.ColdRelease memory (allocation.embedding 4) finalMemory ∧
      TieReady projectionIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds) code True ghost.headed entry)
        allocation later finalMemory := by
  obtain ⟨start, literal, -⟩ :=
    CertiLean.Source.Claim.exists_literalStringArgumentMemory Memory.empty "Lean"
  have framed := MpzGhost.withMalloc_framed (BlockAllocation.entry start.nextBlock)
    CertiLean.Runtime.Heap.empty
  have keeps := keepsAllocationWith (need := (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds))
    (code := fun _ => .pointer .one Offset.zero) (strings := True)
    (entry := BlockAllocation.entry start.nextBlock) framed.headed
  have five (world : BlockAllocation) : world.ValueRelation (.tagged 5) (.long (taggedWord 5)) :=
    { representation := .tagged _ (by decide), allocated := trivial }
  obtain ⟨_, _, -, -, first⟩ := exists_string (projectionIds := projectionIds) framed.headed
    (ready_empty (need := (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds))
      (code := fun _ => .pointer .one Offset.zero) (strings := True) start) literal (by decide)
  obtain ⟨_, _, -, -, second⟩ := first.exists_constructor (keeps false) ⟨1, [.ref 0], [], []⟩
    ⟨by decide, by decide, List.forall_mem_singleton.mpr Nat.zero_lt_one, by decide⟩
    fun _ _ _ => .constructor
  have thunk : (⟨⟨.singleThreaded 1, 251, 0⟩, .thunk (some (.tagged 5)) none⟩ :
      CertiLean.Runtime.HeapObject).Valid CertiLean.RuntimeLimits.lean64 :=
    ⟨Nat.one_pos, rfl, rfl, trivial, trivial⟩
  obtain ⟨_, _, -, -, third⟩ := second.exists_object (keeps true) thunk (fun _ _ _ => nofun)
    (rc := 1) ⟨by decide, by decide⟩ (words := [taggedWord 5, 0]) (bytes := [])
    fun _ _ _ held freeable => .cell thunk rfl
      ⟨held.specialHeader (kind := .thunk) (carrier := 0) (other := 0) freeable trivial,
        ⟨_, five _, held.contents.usizeRead 0 _ rfl⟩, held.contents.usizeRead 1 _ rfl⟩ nofun
      fun _ _ _ => ⟨held.writable 0 (by decide), held.writable 1 (by decide)⟩
  have ref : (⟨⟨.singleThreaded 1, 253, 0⟩, .ref (some (.tagged 5))⟩ :
      CertiLean.Runtime.HeapObject).Valid CertiLean.RuntimeLimits.lean64 :=
    ⟨Nat.one_pos, rfl, rfl, trivial⟩
  obtain ⟨world, _, -, -, fourth⟩ := third.exists_object (keeps true) ref (fun _ _ _ => nofun)
    (rc := 1) ⟨by decide, by decide⟩ (words := [taggedWord 5]) (bytes := [])
    fun _ _ _ held freeable => .cell ref rfl
      ⟨held.specialHeader (kind := .ref) (carrier := 0) (other := 0) freeable trivial,
        _, five _, held.contents.usizeRead 0 _ rfl⟩ fun _ _ => held.writable 0 (by decide)
  have next : world.sourceNext = 4 := fourth.1.sourceNext_eq.symm
  have related : ∀ i (_ : i < 3) (_ : i < 3), world.ValueRelation
      ([.heap 1, .heap 2, .heap 3] : List SourceValue)[i]
      [Value.pointer (world.embedding 1) Offset.zero, .pointer (world.embedding 2) Offset.zero,
        .pointer (world.embedding 3) Offset.zero][i]
    | 0, _, _ | 1, _, _ | 2, _, _ =>
      EmbeddedValueRelation.heap_iff.mpr ⟨by rw [next]; decide, rfl⟩
  obtain ⟨allocation, memory, -, -, fifth⟩ := fourth.exists_array (keeps true)
    (elements := [.heap 1, .heap 2, .heap 3]) (targets := [.pointer (world.embedding 1) Offset.zero,
      .pointer (world.embedding 2) Offset.zero, .pointer (world.embedding 3) Offset.zero]) rfl
    related (by simp [CertiLean.Runtime.allObjectValues, CertiLean.Runtime.Value.IsObject])
    (by decide) fun _ _ _ extension array header => .countedArray array header fun i he hv =>
      (related i he hv).transport extension
  have releases := fun later
      (release : CertiLean.Runtime.SynchronousRelease [.heap 4] _ [] later) =>
    And.intro release (exists_coldRelease framed rfl fifth rfl .singleThreaded release)
  obtain ⟨release, finalMemory, run, final⟩ := releases _
    (.tail (.final rfl .singleThreaded rfl) (.tail (.final rfl .singleThreaded rfl)
      (.tail (.final rfl .singleThreaded rfl) (.tail (.final rfl .singleThreaded rfl)
        (.tail (.tagged ..) (.tail (.final rfl .singleThreaded rfl)
          (.tail (.tagged ..) (.refl _ _))))))))
  refine ⟨_, _, _, allocation, _, _, memory, finalMemory, framed, inferInstance, fifth, rfl, rfl,
    rfl, rfl, rfl, release, fun address => ?_, run, final⟩
  match address with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | _ + 5 => rfl

end RouteTie

end CertiLean.CompCert.V318.Concrete.Runtime
