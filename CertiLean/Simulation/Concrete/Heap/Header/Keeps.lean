/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ObjTagCallee
public import CertiLean.Simulation.Concrete.Heap.Header.Heap
public import CertiLean.Simulation.Contract.RouteLine

/-!
# The header tags of the heap objects other than constructors along the contract line

The constructor heap relation of `AllocationStateRelation` already reads the tag of every
constructor object. `OtherHeaders` states the header tag relation for every other heap object, of
any kind (a closure, a string, a big number, an array and every other kind), at a valid block.
With `AllocationStateRelation` it gives the header relation of the whole heap
(`OtherHeaders.headers`), the premise of the run of the `lean_obj_tag` callee on a discriminant of
any kind (`ObjectTagCalleeRuns.of_headers`).

`OtherHeaders` has every law that the contract line asks of its predicate `good` of the world,
the source state and the memory (`CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops` and
the other theorems of the contract line), so the line keeps it through every step of a body and
the calls keep it through the call contract:

* `OtherHeaders.headers`, `EmbeddedHeaderHeapRelation.others`: the header relation of the whole
  heap from `OtherHeaders` and `AllocationStateRelation`, and `OtherHeaders` from the header
  relation of the whole heap;
* `OtherHeaders.write`, `.freeList`, `.allocateConstructor`: `OtherHeaders` after the write of a
  source local with the assignment of a local block, after the release of blocks that the world
  avoids, and after the allocation of a constructor object at every later world and memory that
  keeps the block of every older object;
* `OtherHeaders.allocate`: `OtherHeaders` after the allocation of an object of any kind whose new
  block holds its tag, at every later world and memory that preserves every existing block;
* `OtherHeaders.tieKeeps`: the laws of `TieKeeps`;
* `OtherHeaders.keepsIncrementZero`, `.keepsDecrement`, `.keepsRelease`, `.keepsErase`,
  `.keepsFree`, `.keepsPreserveTarget`, `.keepsReplaceStore`: the laws `KeepsIncrementZero`,
  `KeepsDecrement`, `KeepsRelease`, `KeepsErase`, `KeepsFree`, `KeepsPreserveTarget` and
  `KeepsReplaceStore` (a store at byte 4 or above into the block of an object replaced by a
  constructor); `Heap/Header/Steps.lean` adds `OtherHeaders.keepsLetAssign` and `.keepsJump`, the
  laws `KeepsLetAssign` and `KeepsJump`;
* `ObjectTagCalleeRuns.of_others`: the run of the `lean_obj_tag` callee on a discriminant of any
  kind when one entry premise gives `OtherHeaders`.

Every result holds for every program, every world, every memory and every heap. The relation at
the entry of a body is a premise of the contract line; `Heap/HeaderAlloc.lean` constructs it at
heaps of constructors, closures and big numbers tied by a headed ghost and after the allocation
of a string or a big number.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- Every heap object of `heap` that is not a constructor and whose block is valid in `memory`
has its tag in the header of that block (`HeaderTagRelation`). At a state with the allocation
state relation every heap block is valid (`AllocationStateRelation.heapBlockValid`). -/
def OtherHeaders {sourceNext : SourceAddress} {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext)
    (heap : CertiLean.Runtime.Heap) (memory : Memory.State) : Prop :=
  ∀ address object, heap address = some object →
    (¬ ∃ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes) →
    memory.validBlock (embedding address) →
    HeaderTagRelation memory (embedding address) object.header.tag

/-- The header relation of the whole heap gives `OtherHeaders`. -/
theorem EmbeddedHeaderHeapRelation.others {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {heap : CertiLean.Runtime.Heap}
    {memory : Memory.State} (relation : EmbeddedHeaderHeapRelation embedding heap memory) :
    OtherHeaders embedding heap memory :=
  fun address object lookup _ _ => relation address object lookup

namespace OtherHeaders

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
  {memory laterMemory : Memory.State}

/-- `OtherHeaders` with the allocation state relation gives the header relation of the whole
heap: constructors from the constructor heap relation (`EmbeddedHeaderHeapRelation.ofConstructors`),
every other object from `OtherHeaders` at its valid block. -/
theorem headers (relation : AllocationStateRelation ids reserved allocation state memory)
    (others : OtherHeaders allocation.embedding state.heap memory) :
    EmbeddedHeaderHeapRelation allocation.embedding state.heap memory :=
  EmbeddedHeaderHeapRelation.ofConstructors relation.constructors fun address object lookup => by
    by_cases kind :
        ∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes
    · exact Or.inl kind
    · exact Or.inr (others address object lookup kind (relation.heapBlockValid lookup))

/-- The write of a source local with the assignment of a local block keeps `OtherHeaders`: the
block of an allocated source address is not a local block
(`AllocationStateRelation.heapBlock_not_reserved` after the assignment). -/
theorem write {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {fvarId : Lean.FVarId}
    {value : CertiLean.Runtime.Value} {identifier : Clight.Ident} {block : Block}
    {localType assignedType : Clight.CType} {offset : Offset} {bitfield : Bitfield}
    {assigned : Value}
    (others : OtherHeaders allocation.embedding state.heap memory)
    (laterRelation :
      GeneratedFunctionStateRelation ids composites locals allocation (state.write fvarId value)
        laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield assigned =
        some laterMemory) :
    OtherHeaders allocation.embedding (state.write fvarId value).heap laterMemory := by
  intro address object found kind valid
  have different : allocation.embedding address ≠ block := fun equal =>
    laterRelation.runtime.heapBlock_not_reserved found
      (by rw [equal]; exact laterRelation.localBlock lookup)
  have frontier := Memory.nextBlock_assignLocation assignment
  refine (others address object found kind ?_).ofAgreesAt frontier
    (Memory.assignLocation_agreesAt_of_ne different assignment)
  change _ < _ at valid ⊢
  rw [frontier] at valid
  exact valid

/-- The release of blocks of `reserved`, which the world avoids, keeps `OtherHeaders`. -/
theorem freeList {ranges : List (Block × Int × Int)}
    (others : OtherHeaders allocation.embedding state.heap memory)
    (relation : AllocationStateRelation ids reserved allocation state laterMemory)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some laterMemory) :
    OtherHeaders allocation.embedding state.heap laterMemory := by
  intro address object found kind valid
  have frontier := Memory.State.nextBlock_freeList freedEquation
  refine (others address object found kind ?_).ofAgreesAt frontier
    (Memory.State.freeList_agreesAt_of_blocks_ne
      (fun range member equal =>
        relation.avoidsReserved address (relation.heapAddressBelow found)
          (by rw [equal]; exact freedReserved range member))
      freedEquation)
  change _ < _ at valid ⊢
  rw [frontier] at valid
  exact valid

/-- The allocation of a constructor object and the write of a source local keep `OtherHeaders`
at every later world and every memory that keeps the block of each older object: the new object
is a constructor, and every older object keeps its block (`BlockAllocation.Extends.toBlock_eq`)
and the contents of that block. -/
theorem allocateConstructor {laterAllocation : BlockAllocation}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List CertiLean.Runtime.Value}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value}
    (others : OtherHeaders allocation.embedding state.heap memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (agrees :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.AgreesAt laterMemory (allocation.embedding address)) :
    OtherHeaders laterAllocation.embedding
      ((state.allocateConstructor info fields).1.write fvarId value).heap laterMemory := by
  intro address object found kind valid
  by_cases fresh : address = state.next
  · subst fresh
    have allocated :
        (state.allocateConstructor info fields).1.heap state.next = some object := found
    rw [CertiLean.Runtime.State.allocateConstructor_lookup] at allocated
    cases allocated
    exact (kind ⟨_, _, _, rfl⟩).elim
  · have old : state.heap address = some object :=
      (CertiLean.Runtime.State.allocate_preserves_lookup state
        (CertiLean.Runtime.HeapObject.initialConstructor info fields) address
        fresh).symm.trans found
    rw [extension.toBlock_eq (relation.heapAddressBelow old)] at valid ⊢
    exact (others address object old kind (relation.heapBlockValid old)).agrees valid
      (agrees old)

/-- The allocation of an object of any kind at the source frontier keeps `OtherHeaders` at every
later world and every memory that preserves every existing block, when the block of the new object
holds its tag once it is valid (`fresh`): every older object keeps its block
(`BlockAllocation.Extends.toBlock_eq`) and its header (`HeaderTagRelation.transport`). -/
theorem allocate {laterAllocation : BlockAllocation} {object : CertiLean.Runtime.HeapObject}
    (others : OtherHeaders allocation.embedding state.heap memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks laterMemory)
    (fresh :
      laterMemory.validBlock (laterAllocation.embedding allocation.sourceNext) →
        HeaderTagRelation laterMemory (laterAllocation.embedding allocation.sourceNext)
          object.header.tag) :
    OtherHeaders laterAllocation.embedding (state.allocate object).1.heap laterMemory := by
  intro address candidate found kind valid
  by_cases new : address = state.next
  · subst new
    rw [CertiLean.Runtime.State.allocate_lookup] at found
    cases found
    rw [relation.sourceNext_eq] at valid ⊢
    exact fresh valid
  · have old : state.heap address = some candidate :=
      (CertiLean.Runtime.State.allocate_preserves_lookup state object address new).symm.trans
        found
    rw [extension.toBlock_eq (relation.heapAddressBelow old)]
    exact (others address candidate old kind (relation.heapBlockValid old)).transport preservation

/-- `OtherHeaders` is kept by the pair of a source increment and its target effect. -/
theorem keepsIncrementZero :
    KeepsIncrementZero fun allocation source memory =>
      OtherHeaders allocation.embedding source.heap memory := by
  intro _ _ _ _ _ _ _ _ _ _ relation bound step effect others
  exact EmbeddedHeaderHeapRelation.others
    (EmbeddedHeaderHeapRelation.keepsIncrementZero relation bound step effect
      (headers relation others))

/-- `OtherHeaders` is kept by the pair of a non-final source decrement and its count write. -/
theorem keepsDecrement :
    KeepsDecrement fun allocation source memory =>
      OtherHeaders allocation.embedding source.heap memory := by
  intro _ _ _ _ _ _ _ _ _ _ relation step effect others
  exact EmbeddedHeaderHeapRelation.others
    (EmbeddedHeaderHeapRelation.keepsDecrement relation step effect (headers relation others))

/-- `OtherHeaders` is kept by the source erasure of a heap object and the free of a range of its
block. -/
theorem keepsRelease :
    KeepsRelease fun allocation source memory =>
      OtherHeaders allocation.embedding source.heap memory := by
  intro _ _ _ _ _ _ _ _ _ _ relation lookup freedEquation others
  exact EmbeddedHeaderHeapRelation.others
    (EmbeddedHeaderHeapRelation.keepsRelease relation lookup freedEquation
      (headers relation others))

/-- `OtherHeaders` is kept by the source erasure of a heap object with no target write. -/
theorem keepsErase :
    KeepsErase fun allocation source memory =>
      OtherHeaders allocation.embedding source.heap memory := by
  intro _ _ _ _ _ _ _ relation lookup others
  exact EmbeddedHeaderHeapRelation.others
    (EmbeddedHeaderHeapRelation.keepsErase relation lookup (headers relation others))

/-- `OtherHeaders` is kept by the free of a range of a block that holds no live object. -/
theorem keepsFree :
    KeepsFree fun allocation source memory =>
      OtherHeaders allocation.embedding source.heap memory := by
  intro _ _ _ _ _ _ _ _ _ relation avoids freedEquation others
  exact EmbeddedHeaderHeapRelation.others
    (EmbeddedHeaderHeapRelation.keepsFree relation avoids freedEquation
      (headers relation others))

/-- `OtherHeaders` is kept by target-only activity that preserves every existing block, for a
world that extends the earlier one. -/
theorem keepsPreserveTarget :
    KeepsPreserveTarget fun allocation source memory =>
      OtherHeaders allocation.embedding source.heap memory := by
  intro _ _ _ _ _ _ _ relation extension preservation others
  exact EmbeddedHeaderHeapRelation.others
    (EmbeddedHeaderHeapRelation.keepsPreserveTarget relation extension preservation
      (headers relation others))

/-- `OtherHeaders` is kept by the replacement of a heap object by a constructor object with a
store at byte 4 or above into its block: the replacement is a constructor, and every other
object's block differs from the stored one (the embedding is injective below the source
frontier). -/
theorem keepsReplaceStore :
    KeepsReplaceStore fun allocation source memory =>
      OtherHeaders allocation.embedding source.heap memory := by
  intro _ _ allocation _ _ _ address _ _ _ _ _ relation lookup _ constructor _ storedEquation
    others candidate candidateObject candidateLookup kind _
  by_cases same : candidate = address
  · subst candidate
    simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
      ↓reduceIte, Option.some.injEq] at candidateLookup
    subst candidateLookup
    exact (kind constructor).elim
  · simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same,
      ↓reduceIte] at candidateLookup
    have different : allocation.embedding candidate ≠ allocation.embedding address :=
      fun equal =>
        same
          (allocation.embedding.injective_below (relation.heapAddressBelow candidateLookup)
            (relation.heapAddressBelow lookup) equal)
    exact (others candidate candidateObject candidateLookup kind
        (relation.heapBlockValid candidateLookup)).ofAgreesAt
      (Memory.State.nextBlock_store storedEquation)
      (Memory.State.store_agreesAt_of_ne different storedEquation)

/-- `OtherHeaders` has the laws of `TieKeeps`. -/
theorem tieKeeps (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds fun allocation state memory =>
      OtherHeaders allocation.embedding state.heap memory where
  preserve := fun _ _ _ _ _ _ others relation extension preserved =>
    keepsPreserveTarget relation extension preserved others
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ others laterRelation lookup assignment =>
    OtherHeaders.write others laterRelation lookup assignment
  freeList := fun _ _ _ _ _ _ others relation freedReserved freedEquation =>
    OtherHeaders.freeList others relation freedReserved freedEquation
  heap := fun _ _ later _ others same => by
    show OtherHeaders _ later.heap _
    rw [same]
    exact others
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ others relation extension agrees =>
    OtherHeaders.allocateConstructor others relation extension
      fun _ _ found => (agrees found).agrees _ rfl

end OtherHeaders

namespace ObjectTagCalleeRuns

/-- **The callee runs on a discriminant of any kind when an entry premise gives `OtherHeaders`.**
When `premise` is one of the entry premises and gives `OtherHeaders` at its world, source state
and memory, and every value of `discriminant` in the source states of `invariant` is a tagged
scalar below `2^32` or a heap object of any kind (`ObjectHeaderDiscriminant`), the callee runs at
every entry: the allocation state relation of the entry and `OtherHeaders` give the header
relation of the whole heap (`OtherHeaders.headers`). -/
theorem of_others {program : CheckedProgram} {base : Runtime.Interface}
    {ids : GeneratedMain.InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {invariant : CertiLean.Runtime.State → Prop}
    {premises : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    {discriminant : Lean.FVarId}
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (member : premise ∈ premises)
    (others : ∀ allocation state memory, premise allocation state memory →
      OtherHeaders allocation.embedding state.heap memory)
    (discriminants :
      ∀ (sourceState : CertiLean.Runtime.State) (value : CertiLean.Runtime.Value),
        invariant sourceState →
        sourceState.read discriminant = some value →
        ObjectHeaderDiscriminant sourceState value) :
    ObjectTagCalleeRuns program base ids projectionIds invariant premises discriminant :=
  of_headers slice
    (fun _ allocation sourceState memory _ held relation =>
      OtherHeaders.headers relation (others allocation sourceState memory (held premise member)))
    discriminants

end ObjectTagCalleeRuns

end CertiLean.CompCert.V318.Concrete.Runtime
