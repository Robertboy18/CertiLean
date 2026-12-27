/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent
public import CertiLean.Simulation.Concrete.Body.MarkWalk
public import CertiLean.Tactic.Certify.Route.Tie

/-!
# New counts, persistent values and reserved stores under the tie of a counted body

The cold path of a once cell stores the value of its initializer in a slot, marks the objects that
the value reaches as persistent, and sets the flag of the cell. This file proves that the facts that
a counted body carries survive each of these steps.

* `TieHeld projectionIds reserved room good`: these facts, namely the state relation, the counts of
  the heap and the tie `good`.
* `RouteTie.recount`: they survive a new count of an object, in the source heap and at the count
  word of its block, when the new count is 0, or the old one was a number, of one thread or shared, or the
  object keeps its count and only the word changes.
* `RouteTie.markPersistent`: every source run of `lean_mark_persistent` has a run of its walk on the
  memory, after which they hold. `RouteTie.markRun` is the form for any worklist.
* `TieHeld.storeReserved`: they survive a store into a reserved block, for every tie that survives a
  jump.

**Which objects the walk can mark** (`RouteNeeds.Marks`). It reads the header, and the children, of
each object from its block, so a part of the tie must describe the block:

| object | condition |
|---|---|
| constructor, big number | none |
| closure | `drops` or `closures`, and fewer than `2 ^ 16` fixed arguments |
| string, scalar array | `drops` or `tags` |
| array | `arrays` |

A thunk, a task, a promise, a reference, an external object and an array of structures have no rule
in the source walk, so no source run marks one. Only the objects that the walk visits matter
(`RouteNeeds.MarkReady`), and an object that is persistent already is not marked.

All results hold for every program, need, code map, world, memory and framed ghost.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall (ReadTie ArrayBlock worklistOfSlots)
open CertiLean.Tactic.Certify.ByteArrayCall (byteArrayTie_withReferences)

/-- **The facts that a counted body carries**: the state relation, with the objects outside the
blocks `reserved`, the counts of the heap, each with room for `room` more references, and the tie
`good`. -/
structure TieHeld (projectionIds : ProjectionHeaderClight.Identifiers) (reserved : Block → Prop)
    (room : Nat) (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State) :
    Prop where
  relation : AllocationStateRelation projectionIds reserved allocation state memory
  counts : CountsReady room allocation state memory
  tied : good allocation state memory

/-- The facts of a counted body do not read the table of digits of the current world. -/
theorem TieHeld.withDigits {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {room : Nat} {need : RouteConfig} {code : Name → Value}
    {strings : Prop} {ghost : MpzGhost} {entry allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (held : TieHeld projectionIds reserved room (RouteTie need code strings ghost entry) allocation
      state memory) (digits : DigitTable) :
    TieHeld projectionIds reserved room (RouteTie need code strings ghost entry)
      (allocation.withDigits digits) state memory :=
  ⟨held.relation.withDigits digits, held.counts, held.tied.withDigits digits⟩

section Recount

variable {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {room : Nat} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
  {memory stored : Memory.State} {address : SourceAddress}
  {object : CertiLean.Runtime.HeapObject} {references : CertiLean.Runtime.RefCount} {rc : Int32}

/-- After the replacement of an object and a store into its block, an object of the heap is the
replacement, or an older object at a block that the store keeps. -/
theorem AllocationStateRelation.replaceObject_cases
    {replacement found : CertiLean.Runtime.HeapObject} {other : SourceAddress}
    {chunk : Clight.MemoryChunk} {offset : Int} {value : Value}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (lookup : state.heap address = some object)
    (store : memory.store chunk (allocation.embedding address) offset value = some stored)
    (later : (state.replaceObject address replacement).heap other = some found) :
    other = address ∧ found = replacement ∨
      state.heap other = some found ∧ memory.AgreesAt stored (allocation.embedding other) := by
  by_cases same : other = address
  · subst same
    exact .inl ⟨rfl, Option.some.inj
      (later.symm.trans (CertiLean.Runtime.Heap.insert_self state.heap other replacement))⟩
  · have old : state.heap other = some found :=
      (CertiLean.Runtime.Heap.insert_other _ _ _ _ same).symm.trans later
    exact .inr ⟨old, Memory.State.store_agreesAt_of_ne (fun equal =>
      same (allocation.embedding.injective_below (relation.heapAddressBelow old)
        (relation.heapAddressBelow lookup) equal)) store⟩

/-- **The state relation survives a new count of an object**, with the store of its encoding at the
count word. -/
theorem AllocationStateRelation.recount
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (lookup : state.heap address = some object) (encodes : references.Encodes rc)
    (store :
      memory.store .int32 (allocation.embedding address) 0 (.int rc.toUInt32) = some stored) :
    AllocationStateRelation projectionIds reserved allocation
      (state.replaceObject address (object.withReferences references)) stored :=
  relation.replaceObject_store
    (CertiLean.Runtime.State.replaceObject_wellFormed _ _ _ _ relation.sourceWellFormed lookup
      (CertiLean.Runtime.HeapObject.withReferences_valid _ _
        (relation.sourceWellFormed.validObjects _ _ lookup) (by
          cases references <;> first | trivial | exact encodes.1)))
    lookup store fun _ _ _ payload =>
      (relation.constructors address object _ _ _ lookup payload).storeCount
        (objectFields_length_lt_of_wellFormed relation.sourceWellFormed address object _ _ _ lookup
          payload) store encodes

/-- **The counts survive a new count of an object** with room for `room` more references, with the
store of its encoding at the count word. -/
theorem CountsReady.recount (counts : CountsReady room allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (lookup : state.heap address = some object) (encodes : references.Encodes rc)
    (fits : references.IncrementFits room)
    (store :
      memory.store .int32 (allocation.embedding address) 0 (.int rc.toUInt32) = some stored) :
    CountsReady room allocation
      (state.replaceObject address (object.withReferences references)) stored := by
  intro other found later
  rw [Memory.State.validAccess_store store]
  rcases relation.replaceObject_cases lookup store later with ⟨rfl, rfl⟩ | ⟨old, agrees⟩
  · exact ⟨⟨rc, DecRef.CountAt.of_store (offset := Offset.zero) store, encodes⟩, fits,
      fun _ => Memory.State.validAccess_of_store store⟩
  · obtain ⟨⟨count, read, encoded⟩, room, writable⟩ := counts other found old
    exact ⟨⟨count, (agrees.load .int32 0).symm.trans read, encoded⟩, room, writable⟩

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {entry : BlockAllocation}

/-- **The facts of a counted body survive a new count.** Let the object at `address` get the count
`references`, and let the count word of its block get the encoding `rc` of `references`. The new
count is 0 (the object becomes persistent), or the old one was a number, of one thread or shared
(`RefCount.count?`), or the count stays and only its word changes, as for a frozen one. The new one has room for
`room` more references. Then the state relation, the counts and the tie hold again. A count that was 0 stays 0:
the tie has no header of a persistent string, scalar array, file or lock. -/
theorem RouteTie.recount (framed : ghost.Framed)
    (held : TieHeld projectionIds reserved room (RouteTie need code strings ghost entry) allocation
      state memory)
    (lookup : state.heap address = some object)
    (recounts : references = .uncounted ∨
      (∃ before, object.header.references.count? = some before) ∨ references = object.header.references)
    (encodes : references.Encodes rc) (fits : references.IncrementFits room)
    (store :
      memory.store .int32 (allocation.embedding address) 0 (.int rc.toUInt32) = some stored) :
    TieHeld projectionIds reserved room (RouteTie need code strings ghost entry) allocation
      (state.replaceObject address (object.withReferences references)) stored where
  relation := held.relation.recount lookup encodes store
  counts := held.counts.recount held.relation lookup encodes fits store
  tied :=
    have still : references ≠ .uncounted → object.header.references ≠ .uncounted := by
      intro counted zero
      rcases recounts with rfl | ⟨_, number⟩ | same
      · exact counted rfl
      · rw [zero] at number
        cases number
      · exact counted (same.trans zero)
    have before : ∀ count, references.count? = some count →
        ∃ before, object.header.references.count? = some before := by
      intro count counted
      rcases recounts with rfl | number | same
      · cases counted
      · exact number
      · exact ⟨count, same ▸ counted⟩
    { mpz := held.tied.mpz.of_readings (fun _ _ _ => framed.storeCount store _)
        (CertiLean.Runtime.State.payloads_replaceObject lookup _)
      released := fun on => (held.tied.released on).recount held.relation lookup before store
      scalarHeaders := fun on other found kind later selected isCounted below => by
        rcases held.relation.replaceObject_cases lookup store later with ⟨rfl, rfl⟩ | ⟨old, agrees⟩
        · exact (SpecialHeader.iff_of_storeCount store).mpr
            (held.tied.scalarHeaders on _ _ kind lookup selected (fun _ => still (isCounted rfl))
              below)
        · exact (SpecialHeader.iff_of_agreesAt agrees).mpr
            (held.tied.scalarHeaders on _ _ kind old selected isCounted below)
      closureHeap := fun on other found function arity fixedArgs later payload => by
        rcases held.relation.replaceObject_cases lookup store later with ⟨rfl, rfl⟩ | ⟨old, agrees⟩
        · exact (held.tied.closureHeap on _ _ _ _ _ lookup payload).storeCount store encodes
        · exact (held.tied.closureHeap on _ _ _ _ _ old payload).ofAgreesAt
            (Memory.State.nextBlock_store store) agrees
      others := fun on => EmbeddedHeaderHeapRelation.others
        (((held.tied.others on).headers held.relation).insert_withReferences lookup
          |>.store_int32_zero store)
      scalarHeap := fun on => EmbeddedConstructorScalarHeapRelation.store_int32_zero
        (EmbeddedConstructorScalarHeapRelation.insert_withReferences (held.tied.scalarHeap on)
          lookup) store
      reads := fun on => (held.tied.reads on).withReferences held.relation lookup (.inl ⟨_, store⟩)
      floatArrays := fun on =>
        CertiLean.Tactic.Certify.ByteArrayCall.scalar_withReferences .float (held.tied.floatArrays on)
          held.relation lookup (.inl ⟨_, store⟩)
      byteSpace := fun on => PayloadPart.recount byteSpace_reads (held.tied.byteSpace on)
        held.relation lookup store still
      byteOwner := fun on => PayloadPart.recount byteOwner_reads (held.tied.byteOwner on)
        held.relation lookup store still
      byteArrays := fun on =>
        byteArrayTie_withReferences (held.tied.byteArrays on) held.relation lookup
          (.inl ⟨_, store⟩)
      stringCaps := fun drops writing =>
        PayloadPart.recount stringCaps_reads (held.tied.stringCaps drops writing) held.relation
          lookup store still
      stringAreas := fun drops writing =>
        PayloadPart.recount stringAreas_reads (held.tied.stringAreas drops writing) held.relation
          lookup store still
      arrayWrites := fun on =>
        PayloadPart.recount arrayWrites_reads (held.tied.arrayWrites on) held.relation lookup store
          still
      externals := fun on => PayloadPart.recount externalHeld_reads (held.tied.externals on)
        held.relation lookup store still
      cellWrites := fun on => PayloadPart.recount refWrites_reads (held.tied.cellWrites on)
        held.relation lookup store still
      tasks := fun on => (held.tied.tasks on).recount held.relation lookup still store }

end Recount

/-- **The facts of a counted body survive a store into a reserved block**, for every tie that
survives a jump (`KeepsJumpUp`, for `RouteTie` the law `KeepsRouteStep.jump` of `RouteTie.step`): no
object has its block there. -/
theorem TieHeld.storeReserved {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {room : Nat}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory stored : Memory.State}
    {chunk : Clight.MemoryChunk} {block : Block} {offset : Int} {value : Value}
    (keeps : KeepsJumpUp good)
    (held : TieHeld projectionIds reserved room good allocation state memory)
    (blockReserved : reserved block)
    (store : memory.store chunk block offset value = some stored) :
    TieHeld projectionIds reserved room good allocation state stored := by
  have agrees : ∀ address object, state.heap address = some object →
      memory.AgreesAt stored (allocation.embedding address) := fun _ _ lookup =>
    Memory.State.store_agreesAt_of_ne
      (fun same => held.relation.heapBlock_not_reserved lookup (same ▸ blockReserved)) store
  exact
    { relation := held.relation.storeReserved blockReserved store
      counts := held.counts.of_agreesAt held.relation (.refl _) agrees
      tied := keeps held.relation rfl (.refl _)
        (by rw [Memory.State.nextBlock_store store]; exact Nat.le_refl _) agrees held.tied }

/-! ## The walk of `lean_mark_persistent` -/

/-- **The walk marks the block of an array** and pushes its elements. -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.ArrayBlock.marksBlock {reading : ObjectReading}
    {input : Clight.ProgramInput} {memory : Memory.State} {block : Block}
    {references : CertiLean.Runtime.RefCount} {size capacity : Nat} {values : List Value}
    {blocks : SourceAddress → Block} {elements : List SourceValue}
    (array : ArrayBlock memory block references size capacity values)
    (length : elements.length = values.length)
    (slots : ∀ i (he : i < elements.length) (hv : i < values.length),
      ValueRelation blocks elements[i] values[i])
    (unmarked : Unmarked input memory block) : MarksBlock input blocks memory block elements := by
  intro stored store rest
  obtain ⟨_, nonzero, counted⟩ := unmarked.counted
  obtain ⟨_, same, _, kept⟩ := array.clearCount (Memory.State.validAccess_of_store store)
  cases store.symm.trans same
  obtain ⟨_, header⟩ := array.1.1
  refine ⟨values, worklistOfSlots length slots,
    .array counted nonzero unmarked.heap header ?_ store (kept.pushChildren rest)⟩
  rw [extractBitfield_setHeaderTagOther _ _ _ (by decide)] <;> rfl

/-- **The objects whose blocks the tie at `need` describes for the walk of `lean_mark_persistent`**:
every constructor and big number, a closure with `drops` or `closures` and fewer than `2 ^ 16` fixed
arguments, a string or a scalar array with `drops` or `tags`, an array with `arrays`, and a finished
task with `tasks`. The walk has no rule for an object of another kind, so nothing is asked of it. -/
def RouteNeeds.Marks (need : RouteNeeds) : CertiLean.Runtime.Payload → Prop
  | .closure _ _ fixedArgs => (need.drops || need.closures) = true ∧ fixedArgs.length < 2 ^ 16
  | .array .. => need.arrays = true
  | .scalarArray .. | .string .. => (need.drops || need.tags) = true
  | .task (.finished _) => need.tasks = true
  | _ => True

/-- **What the walk of `lean_mark_persistent` from the worklist `sources` needs**: a counted object
that it visits (`MarkReach`) is not at the block of a global symbol of `input`, and the tie at
`need` describes its block if the walk has a rule for its kind (`RouteNeeds.Marks`). -/
def RouteNeeds.MarkReady (need : RouteNeeds) (input : Clight.ProgramInput)
    (allocation : BlockAllocation) (sources : List SourceValue) (state : CertiLean.Runtime.State) :
    Prop :=
  ∀ ⦃address object⦄, MarkReach state.heap sources address → state.heap address = some object →
    object.header.references ≠ .uncounted →
      (∀ identifier, (Global.ofProgram input).findSymbol identifier ≠
        some (allocation.embedding address)) ∧ need.Marks object.payload

/-- **The walk of `lean_mark_persistent` from `sources` marks only objects from the address `next`
on, and the tie at `need` describes their blocks**: a counted object that the walk visits
(`MarkReach`) has an address of at least `next` and a payload that `RouteNeeds.Marks` allows. This
is a condition on the source state alone. -/
def RouteNeeds.MarksFrom (need : RouteNeeds) (next : SourceAddress) (sources : List SourceValue)
    (state : CertiLean.Runtime.State) : Prop :=
  ∀ ⦃address object⦄, MarkReach state.heap sources address → state.heap address = some object →
    object.header.references ≠ .uncounted → next ≤ address ∧ need.Marks object.payload

/-- **The walk can mark these objects in every world that extends `start`**, when the blocks of
the global symbols of `input` lie below the frontier of `start`: an object that is new since
`start` is at a block from that frontier on. -/
theorem RouteNeeds.MarksFrom.markReady {need : RouteNeeds} {input : Clight.ProgramInput}
    {start allocation : BlockAllocation} {sources : List SourceValue}
    {state : CertiLean.Runtime.State} (marks : need.MarksFrom start.sourceNext sources state)
    (extension : start.Extends allocation)
    (below : ∀ ⦃address object⦄, state.heap address = some object → address < allocation.sourceNext)
    (globals : ∀ identifier block, (Global.ofProgram input).findSymbol identifier = some block →
      block.toNat < start.targetNext.toNat) :
    need.MarkReady input allocation sources state := fun _ _ reaches lookup counted =>
  have ⟨new, allowed⟩ := marks reaches lookup counted
  ⟨fun identifier symbol => Nat.not_lt.mpr (extension.fresh new (below lookup))
    (globals identifier _ symbol), allowed⟩

/-- A value that reaches only constructors (`ConstructorReach`) meets `RouteNeeds.MarksFrom` at
every `need`, when every counted object of the heap has an address of at least `next`. -/
theorem RouteNeeds.MarksFrom.of_constructors {need : RouteNeeds} {next : SourceAddress}
    {state : CertiLean.Runtime.State} {value : SourceValue}
    (constructors : ConstructorReach state.heap value)
    (new : ∀ ⦃address object⦄, state.heap address = some object →
      object.header.references ≠ .uncounted → next ≤ address) :
    need.MarksFrom next [value] state := by
  intro address object reaches lookup counted
  refine ⟨new lookup counted, ?_⟩
  cases reaches.constructorReach constructors with
  | constructor found payload _ =>
      cases lookup.symm.trans found
      rw [payload]
      trivial

namespace RouteTie

variable {input : Clight.ProgramInput} {projectionIds : ProjectionHeaderClight.Identifiers}
  {reserved : Block → Prop} {room : Nat} {need : RouteConfig} {code : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State}
  {memory : Memory.State}

/-- **The tie gives the step of the walk at every object that `RouteNeeds.Marks` allows.** -/
theorem marksBlock {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    {children : List SourceValue}
    (held : TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
      allocation state memory)
    (lookup : state.heap address = some object) (counted : object.header.references ≠ .uncounted)
    (pushed : object.payload.persistentChildren? = some children)
    (heap : ∀ identifier, (Global.ofProgram input).findSymbol identifier ≠
      some (allocation.embedding address))
    (marks : need.Marks object.payload) :
    MarksBlock input allocation.embedding.toBlock memory (allocation.embedding address)
      children := by
  have valid := (held.relation.sourceWellFormed.validObjects address object lookup).2
  obtain ⟨⟨rc, read, encodes⟩, -⟩ := held.counts address object lookup
  have unmarked : Unmarked input memory (allocation.embedding address) :=
    ⟨⟨_, encodes.toUInt32_ne_zero counted, read⟩, heap⟩
  have below := held.relation.heapAddressBelow lookup
  have scalar : ∀ kind, object.payload.ScalarOf kind → object.header.tag = kind.encode →
      248 ≤ kind.encode → kind.encode ≤ 250 → (need.drops || need.tags) = true →
        MarksBlock input allocation.embedding.toBlock memory (allocation.embedding address) [] := by
    intro kind selected tag low high on
    rcases Bool.or_eq_true_iff.mp on with on | on
    · exact marksBlock_of_tagRead
        (held.tied.scalarHeaders on _ _ kind lookup selected (fun _ => counted) below).tagRead low
        high unmarked
    · exact marksBlock_of_tagRead
        (tag ▸ (((held.tied.others on).headers held.relation) _ _ lookup).tagRead) low high unmarked
  cases payload : object.payload with
  | constructor objectFields usizeFields scalarBytes =>
      rw [payload] at valid pushed
      cases pushed
      have limit : RuntimeLimits.lean64.maxCtorTag = 243 := rfl
      exact (held.relation.constructors _ _ _ _ _ lookup payload).marksBlock
        (by have := valid.1; omega) valid.2.1
        (objectFields_length_lt_of_wellFormed held.relation.sourceWellFormed _ _ _ _ _ lookup
          payload) unmarked
  | closure function arity fixedArgs =>
      rw [payload] at valid pushed marks
      cases pushed
      exact (held.tied.closureHeap marks.1 _ _ _ _ _ lookup payload).marksBlock valid.1 marks.2
        unmarked
  | array size capacity elements =>
      rw [payload] at valid pushed marks
      cases pushed
      obtain ⟨values, block, related⟩ := (held.tied.reads marks).1 _ _ _ _ _ lookup payload
      exact block.marksBlock (valid.2.2.2.1.trans block.2.1.symm)
        (fun i he hv => (related i he hv).representation) unmarked
  | scalarArray elementBytes size capacity bytes =>
      rw [payload] at valid pushed marks
      cases pushed
      exact scalar .scalarArray (.inr (.inl ⟨rfl, _, _, _, _, payload⟩)) valid.1 (by decide)
        (by decide) marks
  | string size capacity utf8Length bytes =>
      rw [payload] at valid pushed marks
      cases pushed
      exact scalar .string (.inl ⟨rfl, _, _, _, _, payload⟩) valid.1 (by decide) (by decide) marks
  | mpz value =>
      rw [payload] at pushed
      cases pushed
      exact marksBlock_of_tagRead (held.tied.mpzHeaders _ _ value lookup payload below).tagRead
        (by decide) (by decide) unmarked
  | task state =>
      rw [payload] at valid pushed marks
      cases state with
      | finished value =>
          cases pushed
          obtain ⟨header, ⟨word, related, load⟩, -⟩ :
              TaskBlock allocation (.task (.finished value)) memory
                (allocation.embedding address) :=
            payload ▸ held.tied.tasks marks address object lookup counted
          exact marksBlock_of_task header.tagRead load related.representation valid.2.2 unmarked
      | _ => cases pushed
  | _ =>
      rw [payload] at pushed
      cases pushed

/-- **The walk of `lean_mark_persistent` on the memory follows the source walk under the tie of a
counted body**, from every worklist: a source run of the loop from `sources`, at objects that the
walk can mark (`RouteNeeds.MarkReady`), has a run of the walk from every related worklist, after
which the state relation, the counts and the tie hold. The walk keeps every reserved block, and it
can mark every object that it still visits. -/
theorem markRun (framed : ghost.Framed) {later : CertiLean.Runtime.State}
    {sources sources' : List SourceValue} {targets : List Value}
    (held : TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
      allocation state memory)
    (ready : need.MarkReady input allocation sources state)
    (related : ObjectWorklistRelation allocation.embedding.toBlock sources targets)
    (run : CertiLean.Runtime.MarkPersistentRun sources state sources' later) :
    ∃ targets' marked, MarkPersistentMemoryRun input targets memory targets' marked ∧
      ObjectWorklistRelation allocation.embedding.toBlock sources' targets' ∧
        TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
          allocation later marked ∧
          need.MarkReady input allocation sources' later ∧
            memory.PreservesReservedBlocks reserved marked := by
  refine run.walk
    (good := fun sources state later =>
      TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry) allocation
          state later ∧
        need.MarkReady input allocation sources state ∧
          memory.PreservesReservedBlocks reserved later)
    ?_ ?_ ?_ ⟨held, ready, .refl _ _⟩ related
  · exact fun _ _ _ _ ⟨held, ready, preserved⟩ =>
      ⟨held, fun _ _ reaches => ready (reaches.mono fun _ => List.mem_cons_of_mem _), preserved⟩
  · intro _ _ _ _ _ ⟨held, _⟩ lookup zero
    obtain ⟨⟨rc, read, encodes⟩, -⟩ := held.counts _ _ lookup
    rw [zero] at encodes
    obtain rfl : rc = 0 := encodes
    exact read
  · intro address rest state later object children ⟨held, ready, preserved⟩ lookup counted pushed
    obtain ⟨heap, marks⟩ := ready (.root List.mem_cons_self) lookup counted
    obtain ⟨stored, store⟩ := later.store_exists_of_validAccess _ _ _ (.int 0)
      ((held.counts _ _ lookup).2.2 counted)
    refine ⟨stored, store, marksBlock held lookup counted pushed heap marks,
      recount framed.headed held lookup (.inl rfl) (rc := 0) rfl trivial store, ?_,
      preserved.trans ⟨?_, fun block blockReserved => ?_⟩⟩
    · intro other found reaches later isCounted
      rcases CertiLean.Runtime.Heap.insert_cases later with ⟨_, rfl⟩ | old
      · exact absurd rfl isCounted
      · exact ready (.of_mark lookup pushed reaches) old isCounted
    · rw [Memory.State.nextBlock_store store]
      exact Nat.le_refl _
    · refine Memory.State.store_agreesAt_of_ne (fun same => ?_) store
      exact held.relation.heapBlock_not_reserved lookup (by rw [← same]; exact blockReserved)

/-- **`lean_mark_persistent` under the tie of a counted body.** Let the source run of
`lean_mark_persistent(value)` end in `later`, let `target` be the word of `value`, and let the walk
be able to mark every object that it visits (`RouteNeeds.MarkReady`). Then the walk on the memory
has a run from `target`, after which the state relation, the counts and the tie hold at `later`,
and which keeps every reserved block. -/
theorem markPersistent (framed : ghost.Framed) {later : CertiLean.Runtime.State}
    {value : SourceValue} {target : Value}
    (held : TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry)
      allocation state memory)
    (ready : need.MarkReady input allocation [value] state)
    (related : allocation.ValueRelation value target)
    (run : CertiLean.Runtime.MarkPersistent value state later) :
    ∃ marked, MarkPersistentMemoryRun input [target] memory [] marked ∧
      TieHeld projectionIds reserved room (RouteTie need code strings ghost.headed entry) allocation
        later marked ∧ memory.PreservesReservedBlocks reserved marked := by
  obtain ⟨_, marked, walk, rest, held, -, preserved⟩ :=
    markRun framed held ready (.cons related.representation .nil) run
  cases rest
  exact ⟨marked, walk, held, preserved⟩

end RouteTie

end CertiLean.CompCert.V318.Concrete.Runtime
