/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.PrimFrame

/-!
# The state without a cell, with the address of the cell out of the range

A call beside a cell that no other object reaches runs from the state without the cell
(`State.CellOut`, `CallFrameKeep`). In that state the address of the cell is free but still below
`next`, and `AllocationStateRelation.avoidsReserved` keeps every reserved block apart from the
block of every address below `next`, present or not. So the block of the cell cannot be a
reserved block of the C run of the call. This file moves the address of the cell out of the
range and back, for every state, cell, world and memory:

* `skipAddress cell` keeps the addresses below `cell` and moves the others one up; it is
  injective and never `cell`. `compactAddress cell` is its inverse away from `cell`.
* `State.compactCell state cell`: the state whose object at `address` is the object of `state` at
  `skipAddress cell address` renamed by `compactAddress cell`, with the locals renamed the same
  way and `next` one lower.
* `State.HeapRenamed rename state image`: `image` is `state` with its heap addresses renamed by
  the injective `rename`, with no object outside the range of `rename` and corresponding
  allocations. `State.CellOut.heapRenamed_compactCell`: the state without the cell is the compact
  state renamed by `skipAddress cell`.
* `BlockAllocation.compactCell`: the world whose block of `address` is the block of
  `skipAddress cell address`, with the source frontier one lower.
* `AllocationStateRelation.compactCell`: the compact state is related to the same memory in that
  world with the block of the cell reserved as well. The C memory is not changed.
* `CountsReady.compactCell`: the counts of the compact state are ready in that world and the same
  memory, as those of the state.
* `CountsReady.entry_of_agreesAt`: the count of an object stays ready in a memory that keeps its
  block.
* `EmbeddedConstructorBlockRelation.reembed`: a constructor block stays related in another world
  and a memory that agrees with the first on the block, with its object fields renamed, when the
  other world gives every renamed field the block of the field.
* `BlockAllocation.expandCell world cell block`: the world of a compact state with `cell` put back
  at `block`, every other address at the block of its compact address in `world`
  (`BlockAllocation.expandCell_skipAddress`). `BlockAllocation.extends_expandCell`: it extends the
  world of the state with the cell when `world` extends the compact world.
* `AllocationStateRelation.expandCell`: a later compact state related in a world that extends the
  compact world, renamed by `skipAddress cell` and with the cell put back, is related to the
  later memory in an extension of the first world, when that memory keeps the block of the cell.
-/

@[expose] public section

namespace CertiLean.Runtime

/-! ### The renaming -/

/-- The address `address` of a state without `cell`, with the addresses at and above `cell` moved
one up and those below `cell` kept. -/
def skipAddress (cell address : Nat) : Nat :=
  if address < cell then address else address + 1

/-- The inverse of `skipAddress cell` away from `cell`: the addresses above `cell` move one down,
the others are kept. -/
def compactAddress (cell address : Nat) : Nat :=
  if address ≤ cell then address else address - 1

/-- `skipAddress cell` never gives `cell`. -/
theorem skipAddress_ne (cell address : Nat) : skipAddress cell address ≠ cell := by
  unfold skipAddress
  split <;> omega

/-- `skipAddress cell` is injective. -/
theorem skipAddress_injective (cell : Nat) : Function.Injective (skipAddress cell) := by
  intro left right same
  unfold skipAddress at same
  split at same <;> split at same <;> omega

/-- `skipAddress cell` undoes `compactAddress cell` away from `cell`. -/
theorem skipAddress_compactAddress {cell address : Nat} (other : address ≠ cell) :
    skipAddress cell (compactAddress cell address) = address := by
  unfold skipAddress compactAddress
  split <;> split <;> omega

/-- An address below `next - 1` goes below `next`. -/
theorem skipAddress_lt {cell address next : Nat} (below : address < next - 1) :
    skipAddress cell address < next := by
  unfold skipAddress
  split <;> omega

/-- An address whose image is below `next`, for a cell below `next`, is below `next - 1`. -/
theorem lt_pred_of_skipAddress_lt {cell address next : Nat} (cellBelow : cell < next)
    (below : skipAddress cell address < next) : address < next - 1 := by
  unfold skipAddress at below
  split at below <;> omega

/-- An address below `next` other than a cell below `next` goes below `next - 1`. -/
theorem compactAddress_lt {cell address next : Nat} (cellBelow : cell < next)
    (other : address ≠ cell) (below : address < next) : compactAddress cell address < next - 1 := by
  unfold compactAddress
  split <;> omega

/-- The allocations from `next - 1` go to the allocations from `next`, for a cell below `next`. -/
theorem skipAddress_pred_add {cell next : Nat} (cellBelow : cell < next) (k : Nat) :
    skipAddress cell (next - 1 + k) = next + k := by
  unfold skipAddress
  split <;> omega

/-- `compactAddress cell` undoes `skipAddress cell`. -/
theorem compactAddress_skipAddress (cell address : Nat) :
    compactAddress cell (skipAddress cell address) = address := by
  unfold compactAddress skipAddress
  split <;> split <;> omega

/-! ### Renamed values and objects -/

/-- Renaming twice is renaming by the composite. -/
theorem Value.rename_rename (first second : Address → Address) (value : Value) :
    (value.rename first).rename second = value.rename (second ∘ first) := by
  cases value <;> rfl

/-- Renaming twice is renaming by the composite, as functions. -/
theorem Value.rename_comp (first second : Address → Address) :
    Value.rename second ∘ Value.rename first = Value.rename (second ∘ first) :=
  funext (Value.rename_rename first second)

/-- Renaming twice is renaming by the composite. -/
theorem TaskState.rename_rename (first second : Address → Address) (state : TaskState) :
    (state.rename first).rename second = state.rename (second ∘ first) := by
  cases state <;> simp [TaskState.rename, Value.rename_rename]

/-- Renaming twice is renaming by the composite. -/
theorem Payload.rename_rename (first second : Address → Address) (payload : Payload) :
    (payload.rename first).rename second = payload.rename (second ∘ first) := by
  cases payload <;>
    simp [Payload.rename, List.map_map, Option.map_map, Value.rename_comp, Value.rename_rename,
      TaskState.rename_rename]

/-- Renaming twice is renaming by the composite. -/
theorem HeapObject.rename_rename (first second : Address → Address) (object : HeapObject) :
    (object.rename first).rename second = object.rename (second ∘ first) := by
  simp [HeapObject.rename, Payload.rename_rename]

/-- A renamed value is an object value exactly when the value is. -/
theorem Value.isObject_rename (rename : Address → Address) (value : Value) :
    (value.rename rename).IsObject ↔ value.IsObject := by
  cases value <;> exact Iff.rfl

/-- Renamed values are object values exactly when the values are. -/
theorem allObjectValues_map_rename (rename : Address → Address) (values : List Value) :
    allObjectValues (values.map (Value.rename rename)) ↔ allObjectValues values := by
  simp [allObjectValues, Value.isObject_rename]

/-- A renamed optional value is an object value exactly when the optional value is. -/
theorem optionalObjectValue_map_rename (rename : Address → Address) (value : Option Value) :
    optionalObjectValue (value.map (Value.rename rename)) ↔ optionalObjectValue value := by
  cases value <;> simp [optionalObjectValue, Value.isObject_rename]

/-- A renamed task state is valid exactly when the task state is. -/
theorem TaskState.valid_rename (rename : Address → Address) (state : TaskState) :
    (state.rename rename).Valid ↔ state.Valid := by
  cases state <;> simp [TaskState.rename, TaskState.Valid, Value.isObject_rename]

/-- Renaming keeps a valid object valid, for every renaming: the header, the lengths and the
kinds of the values are kept. -/
theorem HeapObject.Valid.rename {limits : RuntimeLimits} {object : HeapObject}
    (valid : object.Valid limits) (rename : Address → Address) :
    (object.rename rename).Valid limits := by
  obtain ⟨header, payload⟩ := object
  obtain ⟨live, shape⟩ := valid
  refine ⟨live, ?_⟩
  cases payload <;> simp only [HeapObject.rename, Payload.rename] <;>
    (try simp only [allObjectValues_map_rename, optionalObjectValue_map_rename,
      TaskState.valid_rename, Value.isObject_rename, List.length_map]) <;>
    first
      | exact shape
      | exact ⟨shape.1, shape.2.1, (Value.isObject_rename _ _).2 shape.2.2⟩

/-! ### The compact state -/

/-- The state `state` with the addresses above `cell` moved one down: its object at `address` is
the object of `state` at `skipAddress cell address` renamed by `compactAddress cell`, its locals
are renamed the same way and its `next` is one lower. -/
def State.compactCell (state : State) (cell : Address) : State where
  locals fvarId := (state.locals fvarId).map (Value.rename (compactAddress cell))
  heap address :=
    (state.heap (skipAddress cell address)).map (HeapObject.rename (compactAddress cell))
  next := state.next - 1

/-- `image` is `state` with its heap addresses renamed by `rename`: `rename` is injective, the
object of `image` at `rename address` is the object of `state` at `address` renamed, `image` has
no object outside the range of `rename`, and the allocations correspond. The locals are not
related. -/
structure State.HeapRenamed (rename : Address → Address) (state image : State) : Prop where
  injective : Function.Injective rename
  heap : ∀ address,
    image.heap (rename address) = (state.heap address).map (HeapObject.rename rename)
  outside : ∀ address, (∀ source, rename source ≠ address) → image.heap address = none
  next : ∀ k, rename (state.next + k) = image.next + k

/-- The cell of a state at `CellOut` lies below `next`. -/
theorem State.CellOut.cell_lt {state : State} {cell : Address} {object : HeapObject}
    (out : state.CellOut cell object) : cell < state.next :=
  out.belowNext cell object out.lookup

/-- Every object of a state at `CellOut` other than the cell comes back from the compact state:
renaming it by `compactAddress cell` and then by `skipAddress cell` gives it back, as no value of
it is `.heap cell`. -/
theorem State.CellOut.rename_compactAddress {state : State} {cell address : Address}
    {object found : HeapObject} (out : state.CellOut cell object) (other : address ≠ cell)
    (lookup : state.heap address = some found) :
    (found.rename (compactAddress cell)).rename (skipAddress cell) = found := by
  obtain ⟨children, childrenF⟩ := out.synchronous address found other lookup
  rw [HeapObject.rename_rename]
  exact HeapObject.rename_eq_self childrenF fun value member =>
    Value.rename_eq_self fun target same => skipAddress_compactAddress fun atCell =>
      out.child_ne other lookup childrenF member (atCell ▸ same)

/-- The state without the cell is the compact state renamed by `skipAddress cell`, for every
state at `CellOut`. -/
theorem State.CellOut.heapRenamed_compactCell {state : State} {cell : Address}
    {object : HeapObject} (out : state.CellOut cell object) :
    State.HeapRenamed (skipAddress cell) ((state.eraseObject cell).compactCell cell)
      (state.eraseObject cell) where
  injective := skipAddress_injective cell
  heap address := by
    show (state.eraseObject cell).heap (skipAddress cell address) =
      Option.map (HeapObject.rename (skipAddress cell))
        (Option.map (HeapObject.rename (compactAddress cell))
          ((state.eraseObject cell).heap (skipAddress cell address)))
    have other := skipAddress_ne cell address
    rw [State.eraseObject_heap_other other]
    cases lookup : state.heap (skipAddress cell address) with
    | none => rfl
    | some found => exact congrArg some (out.rename_compactAddress other lookup).symm
  outside address outsideA := by
    by_cases same : address = cell
    · subst same
      exact Heap.erase_self _ _
    · exact absurd (skipAddress_compactAddress same) (outsideA _)
  next k := skipAddress_pred_add out.cell_lt k

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime (skipAddress compactAddress skipAddress_ne skipAddress_injective
  skipAddress_compactAddress skipAddress_lt lt_pred_of_skipAddress_lt compactAddress_lt
  compactAddress_skipAddress)

/-! ### The compact world -/

/-- The world `allocation` with the addresses above `cell` moved one down: the block of `address`
is the block of `skipAddress cell address`, the source frontier is one lower and the target
frontier is kept. -/
def BlockAllocation.compactCell (allocation : BlockAllocation) (cell : SourceAddress) :
    BlockAllocation where
  sourceNext := allocation.sourceNext - 1
  targetNext := allocation.targetNext
  digits := allocation.digits
  embedding :=
    { toBlock := fun address => allocation.embedding.toBlock (skipAddress cell address)
      maps_below := fun below => allocation.embedding.maps_below (skipAddress_lt below)
      injective_below := fun leftBelow rightBelow same =>
        skipAddress_injective cell
          (allocation.embedding.injective_below (skipAddress_lt leftBelow)
            (skipAddress_lt rightBelow) same) }

/-- A value related by `blocks` is related by `blocks'` after the renaming `rename`, when
`blocks'` of the renamed address of the value is `blocks` of its address. -/
theorem ValueRelation.rename {blocks blocks' : SourceAddress → Block}
    {rename : SourceAddress → SourceAddress} {source : SourceValue} {target : Value}
    (relation : ValueRelation blocks source target)
    (agree : ∀ address, source = .heap address → blocks' (rename address) = blocks address) :
    ValueRelation blocks' (source.rename rename) target := by
  cases source with
  | heap address =>
    cases relation
    rw [← agree address rfl]
    exact .heap _
  | tagged _ =>
    cases relation
    constructor
    assumption
  | scalar _ => cases relation <;> constructor

/-- A value below `next` is below `next'` after `rename`, when `rename` sends its address there. -/
theorem ValueAllocatedBelow.rename {next next' : SourceAddress}
    {rename : SourceAddress → SourceAddress} {value : SourceValue}
    (allocated : ValueAllocatedBelow next value)
    (below : ∀ address, value = .heap address → address < next → rename address < next') :
    ValueAllocatedBelow next' (value.rename rename) := by
  cases value with
  | heap address => exact below address rfl allocated
  | tagged _ => trivial
  | scalar _ => trivial

/-- A constructor block of the world `embedding` in `memory` is a constructor block of the world
`embedding'` in `memory'` with its fields renamed by `rename`, for every pair of worlds, renaming
and pair of memories: `embedding'` gives every renamed field address the block that `embedding`
gives the address, `rename` keeps the field addresses below the source frontier, and `memory'`
has the block and agrees with `memory` at it. -/
theorem EmbeddedConstructorBlockRelation.reembed {ids : ProjectionHeaderClight.Identifiers}
    {sourceNext sourceNext' : SourceAddress} {targetNext targetNext' : Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {embedding' : BlockEmbedding sourceNext' targetNext'}
    {rename : SourceAddress → SourceAddress} {header : CertiLean.Runtime.Header}
    {objectFields : List SourceValue} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {memory memory' : Memory.State} {block : Block}
    (relation : EmbeddedConstructorBlockRelation ids embedding header objectFields usizeFields
      scalarBytes memory block)
    (agree : ∀ address, CertiLean.Runtime.Value.heap address ∈ objectFields →
      embedding'.toBlock (rename address) = embedding.toBlock address)
    (below : ∀ address, CertiLean.Runtime.Value.heap address ∈ objectFields →
      address < sourceNext → rename address < sourceNext')
    (valid : memory'.validBlock block) (agreement : memory.AgreesAt memory' block) :
    EmbeddedConstructorBlockRelation ids embedding' header
      (objectFields.map (CertiLean.Runtime.Value.rename rename)) usizeFields scalarBytes
      memory' block where
  layout :=
    { validBlock := valid
      tagFits := relation.layout.tagFits
      tagRead := by
        have tagRead := relation.layout.tagRead
        unfold Memory.dereference at tagRead ⊢
        rw [← agreement.dereferenceLocation]
        exact tagRead
      objectFieldRead := fun index sourceValue field => by
        rw [List.getElem?_map] at field
        obtain ⟨value, original, rfl⟩ := Option.map_eq_some_iff.1 field
        obtain ⟨targetValue, related, read⟩ :=
          relation.layout.objectFieldRead index value original
        refine ⟨targetValue, related.rename fun address same =>
          agree address (same ▸ List.mem_of_getElem? original), ?_⟩
        unfold Memory.dereference at read ⊢
        rw [← agreement.dereferenceLocation]
        exact read }
  objectFieldsAllocated index sourceValue field := by
    rw [List.getElem?_map] at field
    obtain ⟨value, original, rfl⟩ := Option.map_eq_some_iff.1 field
    exact (relation.objectFieldsAllocated index value original).rename fun address same =>
      below address (same ▸ List.mem_of_getElem? original)
  headerRead := by
    rw [List.length_map]
    exact relation.headerRead.ofAgreesAt agreement

/-- The compact state of the state without a cell at `CellOut` is related to the same memory in
the compact world, with the block of the cell reserved as well, for every reserved family, world,
state and memory: the compact world maps no address to the block of the cell. -/
theorem AllocationStateRelation.compactCell {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {cell : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (out : state.CellOut cell object) :
    AllocationStateRelation ids
      (fun block => reserved block ∨ block = allocation.embedding.toBlock cell)
      (allocation.compactCell cell) ((state.eraseObject cell).compactCell cell) memory := by
  have cellBelow : cell < allocation.sourceNext := relation.sourceNext_eq ▸ out.cell_lt
  have lookupOf : ∀ address found,
      ((state.eraseObject cell).compactCell cell).heap address = some found →
      ∃ original, state.heap (skipAddress cell address) = some original ∧
        original.rename (compactAddress cell) = found := by
    intro address found lookup
    obtain ⟨original, lookupE, renamed⟩ := Option.map_eq_some_iff.1 lookup
    exact ⟨original, (CertiLean.Runtime.State.eraseObject_heap_other
      (skipAddress_ne cell address)).symm.trans lookupE, renamed⟩
  refine ⟨?_, relation.targetNext_eq, ⟨?_, ?_⟩, ?_, ?_⟩
  · show state.next - 1 = allocation.sourceNext - 1
    rw [relation.sourceNext_eq]
  · intro address found lookup
    obtain ⟨original, lookupS, -⟩ := lookupOf address found lookup
    exact lt_pred_of_skipAddress_lt out.cell_lt
      (relation.sourceWellFormed.heapBelowNext _ original lookupS)
  · intro address found lookup
    obtain ⟨original, lookupS, rfl⟩ := lookupOf address found lookup
    exact (relation.sourceWellFormed.validObjects _ original lookupS).rename _
  · intro address below
    rintro (isReserved | same)
    · exact relation.avoidsReserved _ (skipAddress_lt below) isReserved
    · exact skipAddress_ne cell address
        (allocation.embedding.injective_below (skipAddress_lt below) cellBelow same)
  · intro address found objectFields usizeFields scalarBytes lookup payload
    obtain ⟨original, lookupS, rfl⟩ := lookupOf address found lookup
    have other := skipAddress_ne cell address
    cases payloadO : original.payload with
    | constructor fields usizes bytes =>
      have shape : CertiLean.Runtime.Payload.constructor
          (fields.map (CertiLean.Runtime.Value.rename (compactAddress cell))) usizes bytes =
          .constructor objectFields usizeFields scalarBytes := by
        rw [← payload]
        show _ = original.payload.rename (compactAddress cell)
        rw [payloadO]
        rfl
      cases shape
      have childrenO : original.payload.synchronousChildren? = some fields := by
        rw [payloadO]
        rfl
      have away : ∀ address, CertiLean.Runtime.Value.heap address ∈ fields → address ≠ cell :=
        fun address member same =>
          out.child_ne other lookupS childrenO member (congrArg CertiLean.Runtime.Value.heap same)
      have related := relation.constructors _ original _ _ _ lookupS payloadO
      exact related.reembed
        (fun address member => by
          show allocation.embedding.toBlock (skipAddress cell (compactAddress cell address)) = _
          rw [skipAddress_compactAddress (away address member)])
        (fun address member below => compactAddress_lt cellBelow (away address member) below)
        related.layout.validBlock (Memory.State.AgreesAt.refl memory _)
    | _ =>
      exfalso
      revert payload
      show original.payload.rename (compactAddress cell) = _ → False
      rw [payloadO]
      intro equal
      cases equal


/-- **The counts carry over to the compact world**, for every headroom, world, state, memory and
cell: an object of the compact state is the object of the state at `skipAddress cell` with its
payload renamed and its header kept, and its block in `allocation.compactCell cell` is the block
of that address in `allocation`. -/
theorem CountsReady.compactCell {headroom : Nat} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State} {cell : SourceAddress}
    (counts : CountsReady headroom allocation state memory) :
    CountsReady headroom (allocation.compactCell cell) ((state.eraseObject cell).compactCell cell)
      memory := by
  intro address found lookup
  obtain ⟨original, lookupE, rfl⟩ := Option.map_eq_some_iff.1 lookup
  exact counts (skipAddress cell address) original
    ((CertiLean.Runtime.State.eraseObject_heap_other (skipAddress_ne cell address)).symm.trans
      lookupE)

/-- **The count of an object stays ready in a memory that keeps its block**, for every headroom,
world, state, memories, address and object at the address: the count word and the access to it
are read from the block, which the later memory keeps. -/
theorem CountsReady.entry_of_agreesAt {headroom : Nat} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory memory' : Memory.State} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    (counts : CountsReady headroom allocation state memory)
    (lookup : state.heap address = some object)
    (agreement : memory.AgreesAt memory' (allocation.embedding address)) :
    (∃ rc : Int32, DecRef.CountAt memory' (allocation.embedding address) Offset.zero rc ∧
        object.header.references.Encodes rc) ∧
      object.header.references.IncrementFits headroom ∧
      (object.header.references ≠ .uncounted →
        memory'.validAccess .int32 (allocation.embedding address) 0 .writable = true) := by
  obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := counts address object lookup
  refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
  · unfold DecRef.CountAt at count ⊢
    rw [← agreement.load]
    exact count
  · rw [← agreement.validAccess]
    exact writable

/-! ### The expanded world -/

/-- `omega` over addresses: `SourceAddress` and `Address` are unfolded to `Nat` first. -/
local macro "addr_omega" : tactic =>
  `(tactic| ((try simp only [SourceAddress, CertiLean.Runtime.Address] at *); omega))

/-- The world `world` of a compact state with the address `cell` put back at the block `block`:
`cell` takes `block`, every other address the block of its compact address, and the source
frontier is one higher. `block` is below the target frontier and no address of `world` takes
it. -/
def BlockAllocation.expandCell (world : BlockAllocation) (cell : SourceAddress) (block : Block)
    (cellBelow : cell ≤ world.sourceNext) (blockBelow : block.toNat < world.targetNext.toNat)
    (avoids : world.embedding.Avoids (· = block)) : BlockAllocation where
  sourceNext := world.sourceNext + 1
  targetNext := world.targetNext
  digits := world.digits
  embedding :=
    { toBlock := fun address =>
        if address = cell then block else world.embedding.toBlock (compactAddress cell address)
      maps_below := fun {address} below => by
        by_cases same : address = cell
        · rw [ite_eq_left same]
          exact blockBelow
        · rw [ite_eq_right same]
          have compact := compactAddress_lt (Nat.lt_succ_of_le cellBelow) same below
          exact world.embedding.maps_below (by addr_omega)
      injective_below := fun {left right} leftBelow rightBelow equal => by
        have compactBelow : ∀ {address}, address < world.sourceNext + 1 → address ≠ cell →
            compactAddress cell address < world.sourceNext := fun below other => by
          have compact := compactAddress_lt (Nat.lt_succ_of_le cellBelow) other below
          addr_omega
        by_cases leftCell : left = cell <;> by_cases rightCell : right = cell
        · rw [leftCell, rightCell]
        · rw [ite_eq_left leftCell, ite_eq_right rightCell] at equal
          exact absurd equal.symm (avoids _ (compactBelow rightBelow rightCell))
        · rw [ite_eq_right leftCell, ite_eq_left rightCell] at equal
          exact absurd equal (avoids _ (compactBelow leftBelow leftCell))
        · rw [ite_eq_right leftCell, ite_eq_right rightCell] at equal
          have same := world.embedding.injective_below (compactBelow leftBelow leftCell)
            (compactBelow rightBelow rightCell) equal
          rw [← skipAddress_compactAddress leftCell, ← skipAddress_compactAddress rightCell, same] }

/-- The expanded world gives `skipAddress cell address` the block that `world` gives
`address`. -/
theorem BlockAllocation.expandCell_skipAddress (world : BlockAllocation) (cell : SourceAddress)
    (block : Block) (cellBelow : cell ≤ world.sourceNext)
    (blockBelow : block.toNat < world.targetNext.toNat)
    (avoids : world.embedding.Avoids (· = block)) (address : SourceAddress) :
    (world.expandCell cell block cellBelow blockBelow avoids).embedding.toBlock
        (skipAddress cell address) = world.embedding.toBlock address := by
  show (if skipAddress cell address = cell then block else _) = _
  rw [ite_eq_right (skipAddress_ne cell address), compactAddress_skipAddress]

/-- A world `world` that extends the compact world of `allocation` and `cell`, expanded with the
block of `cell` in `allocation`, extends `allocation`, for every such pair of worlds and cell
below the source frontier. -/
theorem BlockAllocation.extends_expandCell {allocation world : BlockAllocation}
    {cell : SourceAddress} (cellBelow' : cell < allocation.sourceNext)
    (extension : (allocation.compactCell cell).Extends world) (cellBelow : cell ≤ world.sourceNext)
    (blockBelow : (allocation.embedding.toBlock cell).toNat < world.targetNext.toNat)
    (avoids : world.embedding.Avoids (· = allocation.embedding.toBlock cell)) :
    allocation.Extends
      (world.expandCell cell (allocation.embedding.toBlock cell) cellBelow blockBelow avoids) := by
  have sourceBound : allocation.sourceNext - 1 ≤ world.sourceNext := extension.sourceBound
  refine ⟨?_, extension.targetBound, fun {address} below => ?_, fun {address} above below => ?_⟩
  · show allocation.sourceNext ≤ world.sourceNext + 1
    addr_omega
  · show (if address = cell then _ else _) = _
    by_cases same : address = cell
    · rw [ite_eq_left same, same]
    · rw [ite_eq_right same]
      have compact := compactAddress_lt cellBelow' same below
      rw [extension.toBlock_eq compact]
      show allocation.embedding.toBlock (skipAddress cell (compactAddress cell address)) = _
      rw [skipAddress_compactAddress same]
  · have below' : address < world.sourceNext + 1 := below
    have other : address ≠ cell := by addr_omega
    show allocation.targetNext.toNat ≤ (if address = cell then _ else _ : Block).toNat
    rw [ite_eq_right other]
    have compact : compactAddress cell address = address - 1 := by
      have above' : ¬ address ≤ cell := by addr_omega
      unfold compactAddress
      rw [ite_eq_right above']
    rw [compact]
    exact extension.fresh (show allocation.sourceNext - 1 ≤ address - 1 by addr_omega)
      (show address - 1 < world.sourceNext by addr_omega)

/-- **The cell put back.** Let `state` be related to `memory` in the world `allocation` and have a
cell at `CellOut`, and let a compact state `compact` be related to a memory `memory'` in a world
`world` that extends the compact world of `allocation`, with the block of the cell reserved; let
`image` be `compact` renamed by `skipAddress cell` (`State.HeapRenamed`), and let `memory'` keep
the block of the cell. Then `image` with the cell put back is related to `memory'` in a world
that extends `allocation` and gives every renamed address the block of the address in `world`.
This holds for every reserved family, pair of worlds, pair of states, pair of memories and cell;
the memory is not changed. -/
theorem AllocationStateRelation.expandCell {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation world : BlockAllocation}
    {state compact image : CertiLean.Runtime.State} {memory memory' : Memory.State}
    {cell : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (out : state.CellOut cell object)
    (later : AllocationStateRelation ids
      (fun block => reserved block ∨ block = allocation.embedding.toBlock cell) world compact
      memory')
    (extension : (allocation.compactCell cell).Extends world)
    (renamed : CertiLean.Runtime.State.HeapRenamed (skipAddress cell) compact image)
    (preservation :
      memory.PreservesReservedBlocks (· = allocation.embedding.toBlock cell) memory') :
    ∃ expanded : BlockAllocation, allocation.Extends expanded ∧
      (∀ address, expanded.embedding.toBlock (skipAddress cell address) =
        world.embedding.toBlock address) ∧
      AllocationStateRelation ids reserved expanded
        { image with heap := image.heap.insert cell object } memory' := by
  have cellBelow' : cell < allocation.sourceNext := relation.sourceNext_eq ▸ out.cell_lt
  have sourceBound : allocation.sourceNext - 1 ≤ world.sourceNext := extension.sourceBound
  have cellBelow : cell ≤ world.sourceNext := by addr_omega
  have blockBelow : (allocation.embedding.toBlock cell).toNat < world.targetNext.toNat :=
    Nat.lt_of_lt_of_le (allocation.embedding.maps_below cellBelow') extension.targetBound
  have avoids : world.embedding.Avoids (· = allocation.embedding.toBlock cell) :=
    fun address below same => later.avoidsReserved address below (.inr same)
  have imageNext : image.next = world.sourceNext + 1 := by
    have next := renamed.next 0
    rw [later.sourceNext_eq] at next
    have notBelow : ¬ world.sourceNext + 0 < cell := by addr_omega
    unfold skipAddress at next
    rw [ite_eq_right notBelow] at next
    addr_omega
  have lookupOf : ∀ address found, address ≠ cell → image.heap address = some found →
      ∃ original, compact.heap (compactAddress cell address) = some original ∧
        original.rename (skipAddress cell) = found := by
    intro address found other lookup
    rw [← skipAddress_compactAddress other, renamed.heap] at lookup
    exact Option.map_eq_some_iff.1 lookup
  have toBlockOf : ∀ address, address ≠ cell →
      (world.expandCell cell (allocation.embedding.toBlock cell) cellBelow blockBelow
        avoids).embedding.toBlock address =
        world.embedding.toBlock (compactAddress cell address) :=
    fun address other => ite_eq_right other
  have toBlockCell : (world.expandCell cell (allocation.embedding.toBlock cell) cellBelow
      blockBelow avoids).embedding.toBlock cell = allocation.embedding.toBlock cell := ite_eq_left rfl
  refine ⟨world.expandCell cell (allocation.embedding.toBlock cell) cellBelow blockBelow avoids,
    BlockAllocation.extends_expandCell cellBelow' extension cellBelow blockBelow avoids,
    BlockAllocation.expandCell_skipAddress world cell _ cellBelow blockBelow avoids,
    ⟨imageNext, later.targetNext_eq, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro address found lookup
    change image.heap.insert cell object address = some found at lookup
    show address < image.next
    by_cases same : address = cell
    · addr_omega
    · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at lookup
      obtain ⟨original, lookupC, -⟩ := lookupOf address found same lookup
      have compactLt := later.sourceWellFormed.heapBelowNext _ original lookupC
      rw [later.sourceNext_eq] at compactLt
      have skipped := skipAddress_lt (cell := cell) (next := world.sourceNext + 1)
        (show compactAddress cell address < world.sourceNext + 1 - 1 by addr_omega)
      rw [skipAddress_compactAddress same] at skipped
      addr_omega
  · intro address found lookup
    change image.heap.insert cell object address = some found at lookup
    by_cases same : address = cell
    · rw [same, CertiLean.Runtime.Heap.insert_self] at lookup
      cases lookup
      exact relation.sourceWellFormed.validObjects _ _ out.lookup
    · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at lookup
      obtain ⟨original, lookupC, rfl⟩ := lookupOf address found same lookup
      exact (later.sourceWellFormed.validObjects _ original lookupC).rename _
  · intro address below isReserved
    by_cases same : address = cell
    · rw [same, toBlockCell] at isReserved
      exact relation.avoidsReserved _ cellBelow' isReserved
    · rw [toBlockOf address same] at isReserved
      have below' : address < world.sourceNext + 1 := below
      exact later.avoidsReserved _ (by
          have compact := compactAddress_lt (Nat.lt_succ_of_le cellBelow) same below'
          addr_omega) (.inl isReserved)
  · intro address found objectFields usizeFields scalarBytes lookup payload
    change image.heap.insert cell object address = some found at lookup
    by_cases same : address = cell
    · rw [same, CertiLean.Runtime.Heap.insert_self] at lookup
      cases lookup
      rw [same, toBlockCell]
      have related := relation.constructors _ object _ _ _ out.lookup payload
      have keep : objectFields.map (CertiLean.Runtime.Value.rename id) = objectFields :=
        List.map_id'' (fun value => by cases value <;> rfl) objectFields
      have moved := related.reembed (embedding' := (world.expandCell cell
          (allocation.embedding.toBlock cell) cellBelow blockBelow avoids).embedding)
        (rename := id) (memory' := memory')
        (fun field member => by
          by_cases fieldCell : field = cell
          · rw [fieldCell]
            exact toBlockCell
          · rw [id_eq, toBlockOf field fieldCell]
            obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.1 member
            have fieldBelow : field < allocation.sourceNext :=
              related.objectFieldsAllocated index _ atIndex
            rw [extension.toBlock_eq (compactAddress_lt cellBelow' fieldCell fieldBelow)]
            show allocation.embedding.toBlock (skipAddress cell (compactAddress cell field)) = _
            rw [skipAddress_compactAddress fieldCell])
        (fun field _ fieldBelow => show field < world.sourceNext + 1 by addr_omega)
        (show (allocation.embedding.toBlock cell).toNat < memory'.nextBlock.toNat from
          Nat.lt_of_lt_of_le related.layout.validBlock preservation.frontierMonotone)
        (preservation.agrees _ rfl)
      rw [keep] at moved
      exact moved
    · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at lookup
      obtain ⟨original, lookupC, rfl⟩ := lookupOf address found same lookup
      cases payloadO : original.payload with
      | constructor fields usizes bytes =>
        have shape : CertiLean.Runtime.Payload.constructor
            (fields.map (CertiLean.Runtime.Value.rename (skipAddress cell))) usizes bytes =
            .constructor objectFields usizeFields scalarBytes := by
          rw [← payload]
          show _ = original.payload.rename (skipAddress cell)
          rw [payloadO]
          rfl
        cases shape
        have related := later.constructors _ original _ _ _ lookupC payloadO
        rw [toBlockOf address same]
        exact related.reembed
          (fun field _ => BlockAllocation.expandCell_skipAddress world cell _ cellBelow blockBelow
            avoids field)
          (fun field _ fieldBelow => skipAddress_lt (show field < world.sourceNext + 1 - 1 by addr_omega))
          related.layout.validBlock (Memory.State.AgreesAt.refl memory' _)
      | _ =>
        exfalso
        revert payload
        show original.payload.rename (skipAddress cell) = _ → False
        rw [payloadO]
        intro equal
        cases equal

end CertiLean.CompCert.V318.Concrete.Runtime
