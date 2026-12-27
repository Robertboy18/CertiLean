/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.All
public import CertiLean.Simulation.Concrete.Closure.BodyReady
public import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls
public import CertiLean.Simulation.Concrete.Heap.Cell.Compact
public import CertiLean.Tactic.Certify.Route.Mark

/-!
# The C objects of a source heap

`ObjectHeld need code strings allocation object memory block` says that `block` holds in `memory` the
object of `lean.h` of the source object `object`: the count, the header, and the fields, arguments,
elements, bytes and children of its kind, each value in the world `allocation`. `HeapHeld` says it of
every object present in the source heap. It does not require a reachable heap or check that the
counts agree with the number of owning references.

`need` and `strings` choose the parts, with the switches of the tie of a counted body (`RouteTie`):
the scalar fields are asked only when a body reads one, for example. `RouteNeeds.all` and `True` ask
every part that the route knows. Some contents are in no part: scalar array elements whose width is
neither one nor eight bytes, the closure of a thunk that no release frees, the state of tasks and promises,
and which C++ object an external object points to.

* `ObjectHeld.transport`: an object is held in every later world and memory that keep its block.
* `HeapHeld.step`: a heap stays held through any change after which every object is an old one at a
  kept block, or is held itself. Its cases are `HeapHeld.allocate`, a new object of any kind,
  `HeapHeld.update`, a change of an object in place, `HeapHeld.erase`, a release, and
  `HeapHeld.other`, a change of blocks that hold no object.
* `HeapHeld.tieHeld`: at a held heap a counted body has all that it asks of its caller: the state
  relation, the counts and the tie `RouteTie`, at the same switches.
* `TieHeld.heapHeld`: conversely these facts give a held heap. So a held heap is exactly what a
  counted body asks, object by object.
* `StepsTo.heapHeld`: what a call of the runtime makes of a held heap under the tie of the route is
  a held heap.
* `HeapHeld.of_all`: a heap held in every part is held at every choice of the parts.

A release leaves persistent and drop-stopped objects in place. It decrements a single-threaded
count above one. At one it frees the object and releases its owned references, whose targets may
survive. For a negative count above the drop-stop threshold, Lean atomically adds one and frees
the object if the old count was −1 (Lean 4.37, object.cpp:472–487). When `need.drops` is true,
`HeapObject.Released` asks that the C loop frees a counted object if a release of the source model
can free it: a closure has fewer than `2 ^ 16` fixed arguments and an array fewer than `2 ^ 64`
elements. It asks nothing of a task, a promise and an external object of a class that is not plain
(`PlainClass`), whose last release has no step in the source model, and nothing of an object that is
persistent or stuck.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall (ArrayBlock ReadTie)
open CertiLean.Tactic.Certify.ByteArrayCall (ByteArrayHeld byteArrayHeld_agrees)

/-- **The C object of a source object**, in the parts that `need` and `strings` choose. `block` holds
in `memory` the object of `lean.h` of `object`, at the world `allocation` and with the C functions
`code` of the closures. The count, the header and the object fields of a constructor object and the
layout and the digits of a big number are always asked. -/
structure ObjectHeld (need : RouteNeeds) (code : Name → Value) (strings : Prop)
    (allocation : BlockAllocation) (object : CertiLean.Runtime.HeapObject) (memory : Memory.State)
    (block : Block) : Prop where
  /-- The block is one of the memory. -/
  valid : memory.validBlock block
  /-- The word `m_rc` encodes the count, and can be written unless the object is persistent. -/
  counts : CountsReady.Fresh 0 allocation object memory block
  /-- A constructor object has its header and its object fields. -/
  constructor : ∀ ids objectFields usizeFields scalarBytes,
    object.payload = .constructor objectFields usizeFields scalarBytes →
      EmbeddedConstructorBlockRelation ids allocation.embedding object.header objectFields
        usizeFields scalarBytes memory block
  /-- **A big number is an `mpz_object` with this value**: the block has the header and the size that `malloc 24`
  gives, and the pointer at byte 16 leads to a place where the table of the world has the digits of the value
  (`DigitTable.ghost`). Even a persistent number needs the size word at −8 and freeable storage (`MpzHeader`), so
  this excludes compact read-only numbers. The digits themselves are not in the memory of the model. -/
  bigNumber : ∀ value, object.payload = .mpz value →
    allocation.digits.ghost.mpzOf memory block = some value
  /-- The C loop of the release frees the object if it is counted and a release of the source model
  can free it, and the words that the loop reads are at the block. -/
  released : need.drops = true → ReleasedObjects.Fresh allocation object memory block true
  /-- A string, a scalar array, a file or a lock that is not persistent has the header that its
  release reads, a file and a lock with the word of a plain class at byte 8. -/
  headers : need.drops = true → ∀ kind, object.payload.ScalarOf kind →
    object.header.references ≠ .uncounted → SpecialHeader kind memory block
  /-- A closure has its C function, its arity and its fixed arguments. -/
  closure : (need.drops || need.closures) = true → ∀ function arity fixedArgs,
    object.payload = .closure function arity fixedArgs →
      ClosureBlockRelation allocation.embedding code object.header function arity fixedArgs memory
        block
  /-- The byte `m_tag` is the tag. -/
  tag : need.tags = true → HeaderTagRelation memory block object.header.tag
  /-- A constructor object has its `size_t` fields and its scalar bytes. -/
  scalars : need.scalars = true → ∀ objectFields usizeFields scalarBytes,
    object.payload = .constructor objectFields usizeFields scalarBytes →
      ConstructorScalarRelation objectFields usizeFields scalarBytes memory block
  /-- An array has its size, its capacity and its elements, and under `strings` a string has its
  bytes and a forced thunk its value. These array and string reads require `m_other = 0`,
  excluding the linear mark (`0x80`). -/
  reads : need.arrays = true → @ReadTie.Fresh .constant strings allocation object memory block
  /-- A byte array has its bytes. -/
  byteArrays : need.bytes = true →
    ByteArrayHeld object.payload memory (.pointer block Offset.zero)
  /-- Binary64 loads carry the bits of the eight-byte elements. -/
  floatArrays : need.floats = true →
    Tactic.Certify.ScalarArrayCall.Held .float object.payload memory (.pointer block Offset.zero)
  /-- A string update can copy the capacity of a persistent string. -/
  stringCaps : need.drops = true → need.stringWrites = true →
    StringCaps object.payload memory block
  /-- Counted strings have space for writes through the recorded capacity. -/
  stringAreas : need.drops = true → need.stringWrites = true →
    object.header.references ≠ .uncounted → StringAreas object.payload memory block
  /-- An array that is not persistent can be written. -/
  writes : need.writes = true → object.header.references ≠ .uncounted →
    ArrayWrites object.payload memory block
  /-- An external object has the word of its class and a pointer to some C++ object. -/
  externals : need.handles = true → ExternalHeld object.payload memory block
  /-- A reference that is not persistent can be written. -/
  cells : need.cells = true → object.header.references ≠ .uncounted →
    RefWrites object.payload memory block
  /-- A task or a promise with a count has its header and its words. -/
  tasks : need.tasks = true → HeldTask allocation object memory block

variable {need : RouteNeeds} {strings : Prop} {projectionIds : ProjectionHeaderClight.Identifiers}
  {code : Name → Value} {reserved : Block → Prop} {allocation later : BlockAllocation}
  {state laterState : CertiLean.Runtime.State} {memory laterMemory : Memory.State} {block : Block}
  {object : CertiLean.Runtime.HeapObject}

/-- A constructor block stays related through a later world and a memory that agrees at the block,
in which the block is valid. -/
theorem EmbeddedConstructorBlockRelation.transportAt {ids : ProjectionHeaderClight.Identifiers}
    {header : CertiLean.Runtime.Header} {objectFields : List SourceValue}
    {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (relation : EmbeddedConstructorBlockRelation ids allocation.embedding header objectFields
      usizeFields scalarBytes memory block)
    (extension : allocation.Extends later) (valid : laterMemory.validBlock block)
    (agreement : memory.AgreesAt laterMemory block) :
    EmbeddedConstructorBlockRelation ids later.embedding header objectFields usizeFields scalarBytes
      laterMemory block := by
  have below : ∀ address, CertiLean.Runtime.Value.heap address ∈ objectFields →
      address < allocation.sourceNext := fun address member => by
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.1 member
    exact relation.objectFieldsAllocated index _ found
  have moved := relation.reembed (embedding' := later.embedding) (rename := id)
    (fun address member => extension.toBlock_eq (below address member))
    (fun address _ under => Nat.lt_of_lt_of_le under extension.sourceBound) valid agreement
  rwa [List.map_id'' (fun value => by cases value <;> rfl) objectFields] at moved

/-- The relation of a constructor block holds for every choice of the identifiers of the projections:
they give the type of a field, which is a pointer for each choice. -/
theorem EmbeddedConstructorBlockRelation.anyIds {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {ids : ProjectionHeaderClight.Identifiers}
    {header : CertiLean.Runtime.Header} {objectFields : List SourceValue}
    {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (relation : EmbeddedConstructorBlockRelation ids embedding header objectFields usizeFields
      scalarBytes memory block) (others : ProjectionHeaderClight.Identifiers) :
    EmbeddedConstructorBlockRelation others embedding header objectFields usizeFields scalarBytes
      memory block :=
  ⟨⟨⟨relation.layout.validBlock, relation.layout.tagFits, relation.layout.tagRead,
    relation.layout.objectFieldRead⟩, relation.objectFieldsAllocated⟩, relation.headerRead⟩

/-- An object held in every part is held at each choice of the parts. -/
theorem ObjectHeld.of_all (held : ObjectHeld .all code True allocation object memory block) :
    ObjectHeld need code strings allocation object memory block where
  valid := held.valid
  counts := held.counts
  constructor := held.constructor
  bigNumber := held.bigNumber
  released := fun _ => held.released rfl
  headers := fun _ => held.headers rfl
  closure := fun _ => held.closure rfl
  tag := fun _ => held.tag rfl
  scalars := fun _ => held.scalars rfl
  reads := fun _ => ⟨(held.reads rfl).1, fun _ => (held.reads rfl).2 trivial⟩
  byteArrays := fun _ => held.byteArrays rfl
  floatArrays := fun _ => held.floatArrays rfl
  stringCaps := fun _ _ => held.stringCaps rfl rfl
  stringAreas := fun _ _ => held.stringAreas rfl rfl
  writes := fun _ => held.writes rfl
  externals := fun _ => held.externals rfl
  cells := fun _ => held.cells rfl
  tasks := fun _ => held.tasks rfl

/-- **An object is held in every later world and memory that keep its block**, when the worlds have the same table of
digits. -/
theorem ObjectHeld.transport (held : ObjectHeld need code strings allocation object memory block)
    (extension : allocation.Extends later) (digits : later.digits = allocation.digits)
    (frontier : memory.nextBlock.toNat ≤ laterMemory.nextBlock.toNat)
    (agreement : memory.AgreesAt laterMemory block) :
    ObjectHeld need code strings later object laterMemory block := by
  letI : ObjectReading := .constant
  have valid : laterMemory.validBlock block := Nat.lt_of_lt_of_le held.valid frontier
  have header : ∀ {kind}, SpecialHeader kind memory block → SpecialHeader kind laterMemory block :=
    (SpecialHeader.iff_of_agreesAt agreement).mpr
  refine
    { valid
      counts := ?_
      constructor := fun ids _ _ _ payload =>
        (held.constructor ids _ _ _ payload).transportAt extension valid agreement
      bigNumber := fun value payload => by
        rw [digits, allocation.digits.ghost_framed.agrees agreement]
        exact held.bigNumber value payload
      released := fun on => ⟨(held.released on).1,
        HeldContainer.blockFact.transport extension agreement (held.released on).2⟩
      headers := fun on kind select counted => header (held.headers on kind select counted)
      closure := fun on _ _ _ payload => (held.closure on _ _ _ payload).transportAt extension
        ⟨frontier, fun _ same => same ▸ agreement⟩
      tag := fun on => (held.tag on).agrees valid agreement
      scalars := fun on _ _ _ payload => (held.scalars on _ _ _ payload).ofAgreesAt agreement
      reads := fun on =>
        ⟨fun _ _ _ payload => ?_, fun used => ⟨fun _ _ _ _ payload => ?_, fun _ _ payload => ?_⟩⟩
      byteArrays := fun on => byteArrayHeld_agrees (held.byteArrays on) agreement
      floatArrays := fun on =>
        Tactic.Certify.ScalarArrayCall.held_agrees .float (held.floatArrays on) agreement
      stringCaps := fun d w => stringCaps_reads.agrees (held.stringCaps d w) agreement
      stringAreas := fun d w c => stringAreas_reads.agrees (held.stringAreas d w c) agreement
      writes := fun on counted => arrayWrites_reads.agrees (held.writes on counted) agreement
      externals := fun on => externalHeld_reads.agrees (held.externals on) agreement
      cells := fun on counted => refWrites_reads.agrees (held.cells on counted) agreement
      tasks := fun on => HeldTask.blockFact.transport extension agreement (held.tasks on) }
  · obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := held.counts
    refine ⟨⟨rc, ?_, encodes⟩, fits, fun counted => ?_⟩
    · unfold DecRef.CountAt at count ⊢
      rw [← agreement.load]
      exact count
    · rw [← agreement.validAccess]
      exact writable counted
  · obtain ⟨values, array, related⟩ := (held.reads on).1 _ _ _ payload
    exact ⟨values, array.ofAgreesAt agreement, fun index inElements inValues =>
      BlockAllocation.ValueRelation.transport extension (related index inElements inValues)⟩
  · obtain ⟨text, same, holds⟩ := ((held.reads on).2 used).1 _ _ _ _ payload
    exact ⟨text, same,
      CertiLean.Tactic.Certify.StringCall.stringRep_holds_ofAgreesAt holds agreement⟩
  · obtain ⟨word, load, related⟩ := ((held.reads on).2 used).2 _ _ payload
    exact ⟨word, (agreement.load _ _).symm.trans load,
      BlockAllocation.ValueRelation.transport extension related⟩

/-- **A heap of C objects**, in the parts that `need` and `strings` choose. Every object of the heap
of `state` is held at its block in `memory`, in the world `allocation`, whose frontiers are those of
`state` and `memory`. The blocks `reserved` are blocks of the memory, and none is the block of an
address. -/
structure HeapHeld (need : RouteNeeds) (code : Name → Value) (strings : Prop)
    (reserved : Block → Prop) (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop where
  sourceNext_eq : state.next = allocation.sourceNext
  targetNext_eq : memory.nextBlock = allocation.targetNext
  wellFormed : state.WellFormed RuntimeLimits.lean64
  avoidsReserved : allocation.embedding.Avoids reserved
  reservedValid : ∀ block, reserved block → memory.validBlock block
  objects : AtBlocks (ObjectHeld need code strings) allocation state memory

namespace HeapHeld

/-- **A heap stays held through every change that keeps or makes objects.** After it each object of
the heap is an older one, at a block that the memory change keeps, or it is held at its block. The
later world extends the earlier one, with the same table of digits and with the frontiers of the later state and
memory. -/
theorem step (held : HeapHeld need code strings reserved allocation state memory)
    (extension : allocation.Extends later) (digits : later.digits = allocation.digits)
    (sourceNext : laterState.next = later.sourceNext)
    (targetNext : laterMemory.nextBlock = later.targetNext)
    (wellFormed : laterState.WellFormed RuntimeLimits.lean64)
    (objects : ∀ address object, laterState.heap address = some object →
      state.heap address = some object ∧
          memory.AgreesAt laterMemory (allocation.embedding address) ∨
        ObjectHeld need code strings later object laterMemory (later.embedding address)) :
    HeapHeld need code strings reserved later laterState laterMemory where
  sourceNext_eq := sourceNext
  targetNext_eq := targetNext
  wellFormed := wellFormed
  avoidsReserved := fun address below isReserved => by
    by_cases old : address < allocation.sourceNext
    · exact held.avoidsReserved address old (extension.toBlock_eq old ▸ isReserved)
    · have fresh := extension.fresh (Nat.le_of_not_lt old) below
      have valid : (later.embedding address).toNat < memory.nextBlock.toNat :=
        held.reservedValid _ isReserved
      rw [held.targetNext_eq] at valid
      exact absurd valid (Nat.not_lt_of_le fresh)
  reservedValid := fun block isReserved => by
    have bound := extension.targetBound
    rw [← held.targetNext_eq, ← targetNext] at bound
    exact Nat.lt_of_lt_of_le (held.reservedValid block isReserved) bound
  objects := fun address object found => by
    rcases objects address object found with ⟨old, agreement⟩ | new
    · have below : address < allocation.sourceNext :=
        held.sourceNext_eq ▸ held.wellFormed.heapBelowNext address object old
      have bound := extension.targetBound
      rw [← held.targetNext_eq, ← targetNext] at bound
      have same : later.embedding address = allocation.embedding address :=
        extension.toBlock_eq below
      rw [same]
      exact (held.objects address object old).transport extension digits bound agreement
    · exact new

/-- A heap held in every part is held at every choice of the parts. -/
theorem of_all (held : HeapHeld .all code True reserved allocation state memory) :
    HeapHeld need code strings reserved allocation state memory :=
  { held with objects := fun address object found => (held.objects address object found).of_all }

/-- **A new object of any kind and count** leaves a held heap, when it is held at its block and the
change of the memory keeps every older block. -/
theorem allocate (held : HeapHeld need code strings reserved allocation state memory)
    (valid : object.Valid RuntimeLimits.lean64) (extension : allocation.Extends later)
    (digits : later.digits = allocation.digits) (sourceNext : state.next + 1 = later.sourceNext)
    (targetNext : laterMemory.nextBlock = later.targetNext)
    (kept : memory.PreservesExistingBlocks laterMemory)
    (new : ObjectHeld need code strings later object laterMemory (later.embedding state.next)) :
    HeapHeld need code strings reserved later (state.allocate object).1 laterMemory :=
  held.step extension digits sourceNext targetNext (state.allocate_wellFormed object held.wellFormed valid)
    fun address found lookup => by
      rcases CertiLean.Runtime.Heap.insert_cases lookup with ⟨rfl, rfl⟩ | old
      · exact .inr new
      · exact .inl ⟨old, kept.agrees _ (held.objects address found old).valid⟩

/-- **A change of blocks that hold no object** leaves a held heap, in a world that differs in the
frontier of the memory only: new blocks, and stores into the local variables of a caller, into its
literals or into the static variables of the program. -/
theorem other (held : HeapHeld need code strings reserved allocation state memory)
    (frontier : memory.nextBlock.toNat ≤ laterMemory.nextBlock.toNat)
    (agrees : ∀ address object, state.heap address = some object →
      memory.AgreesAt laterMemory (allocation.embedding address)) :
    ∃ bound, HeapHeld need code strings reserved
      (allocation.weakenTarget laterMemory.nextBlock bound) state laterMemory :=
  have bound : allocation.targetNext.toNat ≤ laterMemory.nextBlock.toNat :=
    held.targetNext_eq ▸ frontier
  ⟨bound, held.step (allocation.weakenTarget_extends _ bound) rfl held.sourceNext_eq rfl
    held.wellFormed fun address object found => .inl ⟨found, agrees address object found⟩⟩

/-- The pointer to the block of an object of the heap is the C value of its address. -/
theorem pointer (held : HeapHeld need code strings reserved allocation state memory)
    {address : SourceAddress} (found : state.heap address = some object) :
    allocation.ValueRelation (.heap address)
      (.pointer (allocation.embedding address) Offset.zero) :=
  EmbeddedValueRelation.heap_iff.mpr
    ⟨held.sourceNext_eq ▸ held.wellFormed.heapBelowNext address object found, rfl⟩

/-- A change of the memory at the block of one object keeps the blocks of the other objects. -/
theorem keepsOthers (held : HeapHeld need code strings reserved allocation state memory)
    {address : SourceAddress} {previous : CertiLean.Runtime.HeapObject}
    (found : state.heap address = some previous)
    (agrees : ∀ block, block ≠ allocation.embedding address → memory.AgreesAt laterMemory block)
    (other : SourceAddress) (object : CertiLean.Runtime.HeapObject) (different : other ≠ address)
    (lookup : state.heap other = some object) :
    memory.AgreesAt laterMemory (allocation.embedding other) :=
  have below : ∀ {source object}, state.heap source = some object →
      source < allocation.sourceNext := fun lookup =>
    held.sourceNext_eq ▸ held.wellFormed.heapBelowNext _ _ lookup
  agrees _ fun same =>
    different (allocation.embedding.injective_below (below lookup) (below found) same)

/-- **A change of one object in place** leaves a held heap, when the object is held after it and no
other block changes: a new count, field or element, or a push that fits. -/
theorem update (held : HeapHeld need code strings reserved allocation state memory)
    {address : SourceAddress} {previous replacement : CertiLean.Runtime.HeapObject}
    (found : state.heap address = some previous)
    (valid : replacement.Valid RuntimeLimits.lean64)
    (frontier : laterMemory.nextBlock = memory.nextBlock)
    (agrees : ∀ block, block ≠ allocation.embedding address → memory.AgreesAt laterMemory block)
    (new : ObjectHeld need code strings allocation replacement laterMemory
      (allocation.embedding address)) :
    HeapHeld need code strings reserved allocation (state.replaceObject address replacement)
      laterMemory :=
  held.step (.refl _) rfl held.sourceNext_eq (frontier.trans held.targetNext_eq)
    (state.replaceObject_wellFormed address previous replacement held.wellFormed found valid)
    fun other object lookup => by
      rcases CertiLean.Runtime.State.replaceObject_heap_some lookup with
        ⟨rfl, rfl⟩ | ⟨different, old⟩
      · exact .inr new
      · exact .inl ⟨old, held.keepsOthers found agrees other object different old⟩

/-- **The release of one object** leaves a held heap, when no other block changes. -/
theorem erase (held : HeapHeld need code strings reserved allocation state memory)
    {address : SourceAddress} {previous : CertiLean.Runtime.HeapObject}
    (found : state.heap address = some previous)
    (frontier : laterMemory.nextBlock = memory.nextBlock)
    (agrees : ∀ block, block ≠ allocation.embedding address → memory.AgreesAt laterMemory block) :
    HeapHeld need code strings reserved allocation (state.eraseObject address) laterMemory :=
  held.step (.refl _) rfl held.sourceNext_eq (frontier.trans held.targetNext_eq)
    (state.eraseObject_wellFormed address held.wellFormed) fun other object lookup =>
      have ⟨different, old⟩ := CertiLean.Runtime.State.eraseObject_heap_some lookup
      .inl ⟨old, held.keepsOthers found agrees other object different old⟩

/-- The state relation at a held heap, for every choice of the identifiers of the projections. -/
theorem relation (held : HeapHeld need code strings reserved allocation state memory)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    AllocationStateRelation projectionIds reserved allocation state memory where
  sourceNext_eq := held.sourceNext_eq
  targetNext_eq := held.targetNext_eq
  sourceWellFormed := held.wellFormed
  avoidsReserved := held.avoidsReserved
  constructors := fun address object _ _ _ found payload =>
    (held.objects address object found).constructor projectionIds _ _ _ payload

/-- **What a counted body asks of its caller holds at every held heap**, at the same switches: the
state relation, the counts, and the tie at the ghost that a claim takes from the world of the call
(`MpzGhost.withMalloc`), with this world as the entry. -/
theorem tieHeld (held : HeapHeld need code strings reserved allocation state memory)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieHeld projectionIds reserved 0
      (RouteTie need code strings (MpzGhost.withMalloc allocation state.heap).headed allocation)
      allocation state memory where
  relation := held.relation projectionIds
  counts := fun address object found => (held.objects address object found).counts
  tied :=
    { mpz := ⟨.refl allocation, fun address object value _ found payload =>
        (held.objects address object found).bigNumber value payload⟩
      released := fun on =>
        ⟨fun address object found => ((held.objects address object found).released on).1,
          fun address object found => ((held.objects address object found).released on).2⟩
      scalarHeaders := fun on address object kind found select counted _ =>
        (held.objects address object found).headers on kind select (counted rfl)
      closureHeap := fun on address object _ _ _ found payload =>
        (held.objects address object found).closure on _ _ _ payload
      others := fun on address object found _ _ => (held.objects address object found).tag on
      scalarHeap := fun on address object _ _ _ found payload =>
        (held.objects address object found).scalars on _ _ _ payload
      reads := fun on =>
        ⟨fun address object _ _ _ found payload =>
            ((held.objects address object found).reads on).1 _ _ _ payload,
          fun used =>
            ⟨fun address object _ _ _ _ found payload =>
                (((held.objects address object found).reads on).2 used).1 _ _ _ _ payload,
              fun address object _ _ found payload =>
                (((held.objects address object found).reads on).2 used).2 _ _ payload⟩⟩
      -- RouteNeeds embeds with byte writes disabled. Array contents alone
      -- say nothing about the writable extent of a scalar buffer.
      byteSpace := nofun
      byteOwner := nofun
      byteArrays := fun on address object found =>
        (held.objects address object found).byteArrays on
      floatArrays := fun on address object found =>
        (held.objects address object found).floatArrays on
      stringCaps := fun d w address object found _ =>
        (held.objects address object found).stringCaps d w
      stringAreas := fun d w address object found counted =>
        (held.objects address object found).stringAreas d w (counted rfl)
      arrayWrites := fun on address object found counted =>
        (held.objects address object found).writes on (counted rfl)
      externals := fun on address object found _ =>
        (held.objects address object found).externals on
      cellWrites := fun on address object found counted =>
        (held.objects address object found).cells on (counted rfl)
      tasks := fun on address object found => (held.objects address object found).tasks on }

end HeapHeld

/-- **The facts that a counted body carries are a heap of C objects**, at every choice of the parts
and at the ghost of any table of digits: the state relation, the counts and the tie give each object of
the heap at its block, in the world with this table. So a memory at which a call ended with these facts
is again one from which the next call can start, with the table of the first one. -/
theorem TieHeld.heapHeld {digits : DigitTable} {entry : BlockAllocation}
    (held : TieHeld projectionIds reserved 0 (RouteTie need code strings digits.ghost entry)
      allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block) :
    HeapHeld need code strings reserved (allocation.withDigits digits) state memory where
  sourceNext_eq := held.relation.sourceNext_eq
  targetNext_eq := held.relation.targetNext_eq
  wellFormed := held.relation.sourceWellFormed
  avoidsReserved := held.relation.avoidsReserved
  reservedValid := reservedValid
  objects := fun address object found => by
    have tied := held.tied
    have below := held.relation.heapAddressBelow found
    exact
      { valid := by
          unfold Memory.State.validBlock
          rw [held.relation.targetNext_eq]
          exact allocation.embedding.maps_below below
        counts := held.counts address object found
        constructor := fun ids _ _ _ payload =>
          (held.relation.constructors address object _ _ _ found payload).anyIds ids
        bigNumber := fun value payload => tied.mpz.2 below found payload
        released := fun on => ⟨(tied.released on).1 address object found,
          (tied.released on).2 address object found⟩
        headers := fun on kind select counted =>
          tied.scalarHeaders on address object kind found select (fun _ => counted) below
        closure := fun on _ _ _ payload => tied.closureHeap on address object _ _ _ found payload
        tag := fun on => (tied.others on).headers held.relation address object found
        scalars := fun on _ _ _ payload => tied.scalarHeap on address object _ _ _ found payload
        reads := fun on => ⟨fun _ _ _ payload => (tied.reads on).1 address object _ _ _ found payload,
          fun used => ⟨fun _ _ _ _ payload =>
              ((tied.reads on).2 used).1 address object _ _ _ _ found payload,
            fun _ _ payload => ((tied.reads on).2 used).2 address object _ _ found payload⟩⟩
        byteArrays := fun on => tied.byteArrays on address object found
        floatArrays := fun on => tied.floatArrays on address object found
        stringCaps := fun d w => tied.stringCaps d w address object found nofun
        stringAreas := fun d w c => tied.stringAreas d w address object found fun _ => c
        writes := fun on counted => tied.arrayWrites on address object found fun _ => counted
        externals := fun on => tied.externals on address object found nofun
        cells := fun on counted => tied.cellWrites on address object found fun _ => counted
        tasks := fun on => tied.tasks on address object found }

/-- **What a call of the runtime makes of a held heap is a held heap**, when it leaves the relation,
the counts and the tie of the route (`StepsTo`), at every choice of the parts and at the ghost of any
table of digits, in the world with this table. -/
theorem StepsTo.heapHeld {projectionIds : ProjectionHeaderClight.Identifiers} {digits : DigitTable}
    {entry : BlockAllocation}
    (steps : StepsTo (WithCounts 0 (RouteTie need code strings digits.ghost entry)) projectionIds
      reserved allocation memory later laterState laterMemory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block) :
    HeapHeld need code strings reserved (later.withDigits digits) laterState laterMemory :=
  TieHeld.heapHeld ⟨steps.relation, steps.tied.1, steps.tied.2⟩ fun block inside =>
    steps.frame.validBlock (reservedValid block inside)

end CertiLean.CompCert.V318.Concrete.Runtime
