/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Once.Initial
public import CertiLean.EndToEnd.Contract.HeaderWarmShaped
public import CertiLean.EndToEnd.Contract.TablesInitial

/-!
# The warm claim of a shaped body at the inline-closure header, at the initial memory

`HeaderContractWarmShapedCallRefines` (EndToEnd/Contract/HeaderWarmShaped.lean) states the run of
a body that reads a table of statics and a table of once cells from every caller world where the
counts are ready (`CountsReady`), the predicate `good` holds, the statics are placed at the
emitter context and the cells are warm. This file gives such a world at the initial memory of the
program after the stores of the values of a table of once cells, so that the claim of a body that
reads once cells and no ground static needs no premise about the caller world.

The world has an empty source heap and the entry world at the frontier of the memory. A once read
under `Primitives.withWarmCells` returns the stored value when it is persistent in the source
state (`WarmCellRead`), which every tagged value is: a body that reads cells holding tagged values
runs in that world. A read of a heap value needs the object in the source heap, which this world
does not have: tables of ground statics have their world in
EndToEnd/Contract/HeaderWarmShapedGround.lean.

* `emptySourceAt`: the source state with no local and no heap object at a frontier.
* `allocationStateRelation_emptySourceAt`: that state is related at every projection identifiers
  to every world at the frontier of the memory that avoids the reserved blocks.
* `HeaderWarmShapedRunsFrom`: the conclusion of `HeaderContractWarmShapedCallRefines` from one
  caller world, memory and source state, with no premise about that world.
* `OnceStatics.warm_of_coldStores`: storing the value of each cold once cell of a table into its
  slot and the state 1 into its cell makes the table warm and leaves every other block unchanged.
* `OnceStatics.warm_of_coldObjectStores`: allocating a fresh non-constructor object (a string, a
  big number) for each cold once cell of a table and storing its pointer into the slot makes the
  table warm in a world related to a source state holding the objects.
* `HeaderWarmShapedCellInitialRuns`, `HeaderContractWarmShapedCallRefines.cellInitialRuns`: the
  run from the entry world at the initial memory with the values of a table of once cells stored,
  for a table that passes `OnceStatics.cellsDefinedCheck`, and the claim with no ground statics.

## Scope

Every input, every predicate `good` that holds at an empty source heap at its own entry world,
every table of once cells, every parameter shape and every body: the theorems are not about one
example. They state a call from one world, not the startup of the whole program, and give no
source run.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The blocks of the slot and cell globals of the table `cells` in `Global.ofProgram input`. -/
def CellBlock (input : Clight.ProgramInput) (cells : List (Name × Clight.Ident × Clight.Ident))
    (block : Block) : Prop :=
  ∃ entry ∈ cells, (Global.ofProgram input).findSymbol entry.2.1 = some block ∨
    (Global.ofProgram input).findSymbol entry.2.2 = some block

/--
**Storing the values of cold once cells makes them warm.** For a table whose cells are all cold in
`memory` (`ColdOrWarm` with every source cell empty: the slot and the state word of each cell are
writable), whose slot and cell identifiers are pairwise distinct (`distinct`), and whose stored
values have words in `allocation` that read back at the slot chunk of the value (`targets`), the
stores of the word of each value into its slot and of the state 1 into its cell give a memory
where the table is warm, with the frontier of `memory`, that agrees with `memory` at every block
that is no slot or cell block of the table (`CellBlock`). The stores take place in the order of
the table, from its last entry to its first.
-/
theorem warm_of_coldStores {input : Clight.ProgramInput} {reserved : Block → Prop}
    {allocation : BlockAllocation} {value : Name → SourceValue} :
    ∀ {cells : List (Name × Clight.Ident × Clight.Ident)} {memory : Memory.State},
      (OnceStatics.mk cells value).ColdOrWarm input (fun _ => none) reserved allocation memory →
      (cells.flatMap fun entry => [entry.2.1, entry.2.2]).Nodup →
      (∀ entry ∈ cells, ∃ target,
        EmbeddedValueRelation allocation.embedding (value entry.1) target ∧
          Memory.decode (slotChunk (value entry.1))
            (Memory.encode (slotChunk (value entry.1)) target) = target) →
      ∃ warmMemory : Memory.State,
        (OnceStatics.mk cells value).Warm input reserved allocation warmMemory ∧
          warmMemory.nextBlock = memory.nextBlock ∧
          ∀ block, ¬ CellBlock input cells block → memory.AgreesAt warmMemory block
  | [], memory, _, _, _ =>
      ⟨memory, (fun _ member => nomatch member), rfl,
        fun block _ => Memory.State.AgreesAt.refl memory block⟩
  | entry :: rest, memory, cold, distinct, targets => by
      have symbols := Global.ofProgram_symbolsDistinct input
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append] at distinct
      obtain ⟨slotNot, distinct⟩ := List.nodup_cons.mp distinct
      obtain ⟨cellNot, restDistinct⟩ := List.nodup_cons.mp distinct
      have listed : ∀ {identifier : Clight.Ident} {other}, other ∈ rest →
          (identifier = other.2.1 ∨ identifier = other.2.2) →
            identifier ∈ rest.flatMap fun entry => [entry.2.1, entry.2.2] := by
        intro identifier other member named
        refine List.mem_flatMap.mpr ⟨other, member, ?_⟩
        rcases named with rfl | rfl <;> simp
      have slotRest : ∀ other ∈ rest, ¬ (entry.2.1 = other.2.1 ∨ entry.2.1 = other.2.2) :=
        fun other member named => slotNot (List.mem_cons_of_mem _ (listed member named))
      have cellRest : ∀ other ∈ rest, ¬ (entry.2.2 = other.2.1 ∨ entry.2.2 = other.2.2) :=
        fun other member named => cellNot (listed member named)
      obtain ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, -, either⟩ :=
        cold entry List.mem_cons_self
      obtain ⟨-, slotCell, -, slotWritable, cellWritable⟩ :=
        either.resolve_right fun ⟨_, _, filled, _⟩ => by simp at filled
      obtain ⟨middle, restWarm, restNext, restAgrees⟩ := warm_of_coldStores
        (cells := rest) (fun other member => cold other (List.mem_cons_of_mem _ member))
        restDistinct (fun other member => targets other (List.mem_cons_of_mem _ member))
      -- The slot and the cell of the first entry are no slot or cell block of the rest.
      have away : ∀ identifier, (identifier = entry.2.1 ∨ identifier = entry.2.2) →
          ∀ block, (Global.ofProgram input).findSymbol identifier = some block →
            ¬ CellBlock input rest block := by
        rintro identifier named block symbol ⟨other, member, otherSlot | otherCell⟩
        · have same := symbols.injective _ _ _ symbol otherSlot
          rcases named with rfl | rfl
          · exact slotRest other member (.inl same)
          · exact cellRest other member (.inl same)
        · have same := symbols.injective _ _ _ symbol otherCell
          rcases named with rfl | rfl
          · exact slotRest other member (.inr same)
          · exact cellRest other member (.inr same)
      have slotAgrees := restAgrees slot (away _ (.inl rfl) slot slotSymbol)
      have cellAgrees := restAgrees cell (away _ (.inr rfl) cell cellSymbol)
      obtain ⟨target, related, readBack⟩ := targets entry List.mem_cons_self
      obtain ⟨stored, storeSlot⟩ := middle.store_exists_of_validAccess
        (slotChunk (value entry.1)) slot 0 target
        (by rw [← slotAgrees.validAccess]; exact slotWritable)
      obtain ⟨final, storeCell⟩ := stored.store_exists_of_validAccess .int32 cell 0 (.int 1)
        (by rw [Memory.State.validAccess_store storeSlot, ← cellAgrees.validAccess]
            exact cellWritable)
      -- Every block other than the slot and the cell keeps its contents through both stores.
      have keeps : ∀ block, block ≠ slot → block ≠ cell → middle.AgreesAt final block :=
        fun block notSlot notCell =>
          (Memory.State.store_agreesAt_of_ne notSlot storeSlot).trans
            (Memory.State.store_agreesAt_of_ne notCell storeCell)
      have restBlock : ∀ block, CellBlock input rest block → block ≠ slot ∧ block ≠ cell :=
        fun block inRest => ⟨fun same => away _ (.inl rfl) slot slotSymbol (same ▸ inRest),
          fun same => away _ (.inr rfl) cell cellSymbol (same ▸ inRest)⟩
      refine ⟨final, ?_, ?_, ?_⟩
      · intro other member
        rcases List.mem_cons.mp member with rfl | member
        · refine ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, cellReserved, ?_, ?_,
            related⟩
          · rw [Memory.State.load_store_same storeCell]
            rfl
          · rw [← (Memory.State.store_agreesAt_of_ne slotCell storeCell).load,
              Memory.State.load_store_same storeSlot, readBack]
        · obtain ⟨otherSlot, otherCell, otherTarget, otherSlotSymbol, otherSlotReserved,
            otherCellSymbol, otherCellReserved, state, load, otherRelated⟩ := restWarm other member
          have slotApart := restBlock otherSlot ⟨other, member, .inl otherSlotSymbol⟩
          have cellApart := restBlock otherCell ⟨other, member, .inr otherCellSymbol⟩
          exact ⟨otherSlot, otherCell, otherTarget, otherSlotSymbol, otherSlotReserved,
            otherCellSymbol, otherCellReserved,
            by rw [← (keeps otherCell cellApart.1 cellApart.2).load, state],
            by rw [← (keeps otherSlot slotApart.1 slotApart.2).load, load], otherRelated⟩
      · rw [Memory.State.nextBlock_store storeCell, Memory.State.nextBlock_store storeSlot,
          restNext]
      · intro block outside
        have notSlot : block ≠ slot := fun same =>
          outside ⟨entry, List.mem_cons_self, .inl (same ▸ slotSymbol)⟩
        have notCell : block ≠ cell := fun same =>
          outside ⟨entry, List.mem_cons_self, .inr (same ▸ cellSymbol)⟩
        exact (restAgrees block fun inRest => outside (by
          obtain ⟨other, member, symbol⟩ := inRest
          exact ⟨other, List.mem_cons_of_mem _ member, symbol⟩)).trans (keeps block notSlot notCell)

/-- The words of object values read back at their slot chunk, the 64-bit word
(`slotChunk_of_isObject`, `decode_encode_int64_of_object`): the premise `targets` of
`warm_of_coldStores` at a table whose stored values are objects related to some word. -/
theorem readBack_of_isObject {allocation : BlockAllocation} {value : SourceValue} {target : Value}
    (related : EmbeddedValueRelation allocation.embedding value target)
    (isObject : CertiLean.Runtime.Value.IsObject value) :
    Memory.decode (slotChunk value) (Memory.encode (slotChunk value) target) = target := by
  rw [slotChunk_of_isObject isObject]
  exact decode_encode_int64_of_object related.representation isObject

/-- A table that is cold at the values `value` is cold at every values `other` with the same slot
chunks at its cells: a cold cell reads no stored value, only the writable slot of its chunk. -/
theorem ColdOrWarm.ofSlotChunk {input : Clight.ProgramInput} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State}
    {cells : List (Name × Clight.Ident × Clight.Ident)} {value other : Name → SourceValue}
    (cold : (OnceStatics.mk cells value).ColdOrWarm input (fun _ => none) reserved allocation
      memory)
    (same : ∀ entry ∈ cells, slotChunk (other entry.1) = slotChunk (value entry.1)) :
    (OnceStatics.mk cells other).ColdOrWarm input (fun _ => none) reserved allocation memory := by
  intro entry member
  obtain ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked,
    coldCase | ⟨_, _, filled, _⟩⟩ := cold entry member
  · obtain ⟨empty, apart, state, slotWritable, cellWritable⟩ := coldCase
    refine ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked,
      .inl ⟨empty, apart, state, ?_, cellWritable⟩⟩
    change memory.validAccess (slotChunk (other entry.1)) slot 0 .writable = true
    rw [same entry member]
    exact slotWritable
  · cases filled

/-- For every list `placed` of objects with their source addresses and blocks whose objects are
those of the names of the table `cells` (`objectOf`), some values give each cell the source address
of an entry of `placed` holding the object of its name. -/
theorem exists_placedValues {α : Type} (objectOf : Name → CertiLean.Runtime.HeapObject) :
    ∀ (cells : List (Name × α))
      (placed : List (CertiLean.Runtime.HeapObject × SourceAddress × Block)),
      placed.map Prod.fst = cells.map (fun entry => objectOf entry.1) →
      ∃ stored : Name → SourceValue, ∀ entry ∈ cells, ∃ object ∈ placed,
        object.1 = objectOf entry.1 ∧ stored entry.1 = .heap object.2.1
  | [], _, _ => ⟨fun _ => .tagged 0, fun _ member => nomatch member⟩
  | _ :: _, [], objects => nomatch objects
  | first :: rest, object :: placed, objects => by
    simp only [List.map_cons, List.cons.injEq] at objects
    obtain ⟨stored, holds⟩ := exists_placedValues objectOf rest placed objects.2
    refine ⟨fun name => if name = first.1 then .heap object.2.1 else stored name, ?_⟩
    intro entry member
    by_cases same : entry.1 = first.1
    · exact ⟨object, List.mem_cons_self, by rw [same]; exact objects.1, by simp [same]⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact absurd rfl same
      · obtain ⟨other, otherMember, otherObject, otherStored⟩ := holds entry member
        exact ⟨other, List.mem_cons_of_mem _ otherMember, otherObject, by simp [same, otherStored]⟩

/--
**Storing fresh non-constructor objects into cold once cells makes them warm.** For a table cold
in `memory` at values with the 64-bit slot chunk of an object (`int64`), whose slot and cell
identifiers are pairwise distinct (`distinct`), in a world related to the source state `source` at
reserved blocks that are valid (`reservedValid`), and an object `objectOf` of each name of the
table that is valid and no constructor: allocating the objects of the cells, one fresh block each
(`AllocationStateRelation.allocateNonConstructorObjects`), gives a world related at the same
reserved blocks that extends the allocation, a memory that preserves the existing blocks, and a
source state that keeps every object of `source`, with values `stored` giving each cell the source
address of its own object; storing the pointer of each cell's object into its slot and the state 1
into its cell (`warm_of_coldStores`) then makes the table warm at the stored values, with the
frontier of the memory with the objects and agreeing with it at every block that is no slot or cell
block of the table. Every input, every world and every such table: the once cells of initializers
that return a string or a big number.
-/
theorem warm_of_coldObjectStores {input : Clight.ProgramInput}
    {ids : CertiLean.EmitC.ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State} {memory : Memory.State}
    {cells : List (Name × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (cold : (OnceStatics.mk cells value).ColdOrWarm input (fun _ => none) reserved allocation
      memory)
    (int64 : ∀ entry ∈ cells, slotChunk (value entry.1) = .int64)
    (distinct : (cells.flatMap fun entry => [entry.2.1, entry.2.2]).Nodup)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (objectOf : Name → CertiLean.Runtime.HeapObject)
    (valid : ∀ entry ∈ cells, (objectOf entry.1).Valid CertiLean.RuntimeLimits.lean64)
    (nonConstructor : ∀ entry ∈ cells, ∀ objectFields usizeFields scalarBytes,
      (objectOf entry.1).payload ≠ .constructor objectFields usizeFields scalarBytes) :
    ∃ (finalAllocation : BlockAllocation) (finalSource : CertiLean.Runtime.State)
      (objectMemory : Memory.State) (stored : Name → SourceValue),
      AllocationStateRelation ids reserved finalAllocation finalSource objectMemory ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesExistingBlocks objectMemory ∧
      (∀ address object, source.heap address = some object →
        finalSource.heap address = some object) ∧
      (∀ entry ∈ cells, ∃ address, stored entry.1 = .heap address ∧
        finalSource.heap address = some (objectOf entry.1)) ∧
      ∃ warmMemory : Memory.State,
        (OnceStatics.mk cells stored).Warm input reserved finalAllocation warmMemory ∧
          warmMemory.nextBlock = objectMemory.nextBlock ∧
          ∀ block, ¬ CellBlock input cells block → objectMemory.AgreesAt warmMemory block := by
  obtain ⟨finalAllocation, finalSource, objectMemory, finalRelation, extension, preserves,
      -, keeps, placed, placedObjects, placedRelated⟩ :=
    relation.allocateNonConstructorObjects (cells.map fun entry => objectOf entry.1)
      reservedValid
      (fun object member => by
        obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp member
        exact valid entry entryMember)
      (fun object member => by
        obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp member
        exact nonConstructor entry entryMember)
  obtain ⟨stored, storedHeap⟩ := exists_placedValues objectOf cells placed placedObjects
  have objectsCold :
      (OnceStatics.mk cells stored).ColdOrWarm input (fun _ => none) reserved finalAllocation
        objectMemory :=
    (cold.ofSlotChunk fun entry member => by
      obtain ⟨_, _, _, isHeap⟩ := storedHeap entry member
      rw [isHeap, int64 entry member]
      rfl).transport extension (preserves.preservesReservedBlocks reservedValid)
  obtain ⟨warmMemory, warm, warmNext, agrees⟩ :=
    warm_of_coldStores objectsCold distinct fun entry member => by
      obtain ⟨object, objectMember, -, isHeap⟩ := storedHeap entry member
      change ∃ target, EmbeddedValueRelation finalAllocation.embedding (stored entry.1) target ∧
        Memory.decode (slotChunk (stored entry.1))
          (Memory.encode (slotChunk (stored entry.1)) target) = target
      rw [isHeap]
      exact ⟨_, (placedRelated object objectMember).2,
        readBack_of_isObject (placedRelated object objectMember).2 trivial⟩
  refine ⟨finalAllocation, finalSource, objectMemory, stored, finalRelation, extension, preserves,
    keeps, fun entry member => ?_, warmMemory, warm, warmNext, agrees⟩
  obtain ⟨object, objectMember, isObject, isHeap⟩ := storedHeap entry member
  exact ⟨object.2.1, isHeap, isObject ▸ (placedRelated object objectMember).1⟩

end CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics


namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeContext ParametersShaped)

/-- The source state with no local, no heap object and the frontier `next`. -/
def emptySourceAt (next : SourceAddress) : CertiLean.Runtime.State where
  locals := fun _ => none
  heap := CertiLean.Runtime.Heap.empty
  next := next

/-- The empty source state holds no heap object. -/
theorem emptySourceAt_heap_ne {next address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} : (emptySourceAt next).heap address ≠ some object :=
  by simp [emptySourceAt, CertiLean.Runtime.Heap.empty]

/-- The empty source state at the source frontier of a world `allocation` is related to
`allocation` and `memory` at every projection identifiers `ids` and every reserved set that the
world avoids, when the target frontier of the world is that of `memory`: with no heap object the
well-formedness and the constructor relation hold. -/
theorem allocationStateRelation_emptySourceAt {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (frontier : allocation.targetNext = memory.nextBlock)
    (avoids : allocation.embedding.Avoids reserved) :
    AllocationStateRelation ids reserved allocation (emptySourceAt allocation.sourceNext)
      memory where
  sourceNext_eq := rfl
  targetNext_eq := frontier.symm
  sourceWellFormed :=
    ⟨fun _ _ lookup => (emptySourceAt_heap_ne lookup).elim,
      fun _ _ lookup => (emptySourceAt_heap_ne lookup).elim⟩
  avoidsReserved := avoids
  constructors := fun _ _ _ _ _ lookup _ => (emptySourceAt_heap_ne lookup).elim

/-- The empty source state is `CountsReady` at every headroom, world and memory. -/
theorem countsReady_emptySourceAt (headroom : Nat) (allocation : BlockAllocation)
    (next : SourceAddress) (memory : Memory.State) :
    CountsReady headroom allocation (emptySourceAt next) memory :=
  fun _ _ lookup => (emptySourceAt_heap_ne lookup).elim

/--
`HeaderContractWarmShapedCallRefines` from one caller world: with the entry world `allocation` and
the entry heap of `state`, in the model of the closed calls of `declaration` over the source
primitives that read the stored values of the tables `pointers` and `cells` with the values
`value`, every terminating run of the body `code` entered with arguments of the parameter types
and the parameter shapes of `shapes`, bound in the frame `Source.Model.enter state`, to `result`
in `bodyState`, gives for every argument values that `allocation` relates to the arguments and
that are cast to the parameter types of `function` the run of the call of `function` in
`clightModel program (headerContractRuntime program allocation state.heap)` from `memory`, with
the reserved blocks `reserved`: the final world extends `allocation`, the reserved blocks are
preserved, the final world is related to `Source.Model.leave state bodyState` and the final memory
at the generated-main projection identifiers, the counts are ready at headroom `0` and `good` holds
there, and the returned value is related to `result`, which has the generated type of the result
type of `declaration`.
-/
def HeaderWarmShapedRunsFrom
    (good : BlockAllocation → CertiLean.Runtime.Heap → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (shapes : ShapeContext) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (state : CertiLean.Runtime.State) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value) (entryState bodyState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value)).closeCalls
            [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value)).closeCalls
            [declaration]))
        JoinEnv.empty entryState code (.returned result bodyState) →
    ∀ (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment
        (clightModel program (headerContractRuntime program allocation state.heap)))
      (callerTemps : ClightSemantics.TempEnvironment
        (clightModel program (headerContractRuntime program allocation state.heap)))
      (continuation : ClightSemantics.Continuation
        (clightModel program (headerContractRuntime program allocation state.heap)))
      (temporary : Clight.Ident),
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (headerContractRuntime program allocation state.heap) memory
          (function.parameters.map Prod.snd) argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps
            (clightModel program (headerContractRuntime program allocation state.heap))
            (Laws.Clight1FunctionEntry program
              (headerContractRuntime program allocation state.heap))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation Program.GeneratedMainInlineHeader.identifiers.projection reserved
          finalAllocation (Source.Model.leave state bodyState) finalMemory ∧
        WithCounts 0 (good allocation state.heap) finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/-- The tie of the entry ghost holds at the empty source state at its own entry world: an instance
of the premise `start` of `HeaderContractWarmShapedCallRefines.cellInitialRuns` at the predicate
of the constructor claims (`MpzGhost.withWord_mpzTied`). -/
theorem mpzTied_emptySourceAt (allocation : BlockAllocation) (memory : Memory.State) :
    MpzTied (MpzGhost.withWord allocation CertiLean.Runtime.Heap.empty) allocation allocation
      (emptySourceAt allocation.sourceNext) memory :=
  MpzGhost.withWord_mpzTied allocation (emptySourceAt allocation.sourceNext) memory

/--
The run of a shaped body that reads once cells and no ground static, at the memory where the
initial memory of the program holds the stored values of the cells: `program` has an initial
memory `memory`, and some memory `warmMemory` with the frontier of `memory`, which agrees with it
at every block that is no slot or cell block of the table (`OnceStatics.CellBlock`), and from
which the body runs in the world `BlockAllocation.entry` at that frontier, at every table of
digits, with the blocks of all
global symbols as the reserved set and the empty source state (`HeaderWarmShapedRunsFrom`): no
premise about the caller world is left.
-/
def HeaderWarmShapedCellInitialRuns
    (good : BlockAllocation → CertiLean.Runtime.Heap → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (shapes : ShapeContext)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ warmMemory : Memory.State, warmMemory.nextBlock = memory.nextBlock ∧
      (∀ block, ¬ OnceStatics.CellBlock program.input
          (cells.map fun entry => (entry.1, entry.2.2)) block →
        memory.AgreesAt warmMemory block) ∧
      ∀ digits, HeaderWarmShapedRunsFrom good program shapes [] cells value
        (fun block => ∃ identifier,
          (Global.ofProgram program.input).findSymbol identifier = some block)
        (BlockAllocation.entry memory.nextBlock digits) warmMemory (emptySourceAt 0) function
        declaration code

/-- **The warm claim of a shaped body with once cells and no ground statics, at the initial
memory with the stored values in the cells.** For a table of once cells `cells` that passes
`OnceStatics.cellsDefinedCheck` on the lowered definitions of `input` at chunks `chunk` at least as
wide as the slot chunks of the values (`fits`), whose slot and cell identifiers are pairwise
distinct (`distinct`) and whose values have words in the entry world that read back at their slot
chunk (`targets`, for instance `OnceStatics.readBack_of_isObject`), a predicate `good` that holds
at the empty source state at its own entry world (`start`) and the claim
`HeaderContractWarmShapedCallRefines` with no ground statics give
`HeaderWarmShapedCellInitialRuns`: the cells are cold at the initial memory
(`Closing.Input.onceInitialWorld`), the stores of their values make them warm
(`OnceStatics.warm_of_coldStores`), the blocks of the global symbols stay valid at the unchanged
frontier, and the entry world avoids every block. -/
theorem HeaderContractWarmShapedCallRefines.cellInitialRuns {input : Closing.Input}
    {good : BlockAllocation → CertiLean.Runtime.Heap → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop}
    (start : ∀ allocation memory,
      good allocation CertiLean.Runtime.Heap.empty allocation
        (emptySourceAt allocation.sourceNext) memory)
    {shapes : ShapeContext} {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue} {chunk : Name → Clight.MemoryChunk} {digits : DigitTable}
    (fits : ∀ entry ∈ cells.map (fun entry => (entry.1, entry.2.2)),
      Memory.chunkSize (OnceStatics.slotChunk (value entry.1)) ≤ Memory.chunkSize (chunk entry.1))
    (checked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      (cells.map fun entry => (entry.1, entry.2.2)) chunk = true)
    (distinct : ((cells.map fun entry => (entry.1, entry.2.2)).flatMap
      fun entry => [entry.2.1, entry.2.2]).Nodup)
    (targets : ∀ entry ∈ cells.map (fun entry => (entry.1, entry.2.2)), ∀ next, ∃ target,
      EmbeddedValueRelation (BlockAllocation.entry next digits).embedding (value entry.1) target ∧
        Memory.decode (OnceStatics.slotChunk (value entry.1))
          (Memory.encode (OnceStatics.slotChunk (value entry.1)) target) = target)
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : HeaderContractWarmShapedCallRefines good input.program shapes input.directContext []
      cells value function declaration code) :
    HeaderWarmShapedCellInitialRuns good input.program shapes cells value function declaration
      code := by
  obtain ⟨memory, initialized⟩ := input.initialMemory_exists
  have cold := (input.onceInitialWorld initialized).2
    (statics := ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩)
    (BlockAllocation.entry memory.nextBlock digits) fits checked
  obtain ⟨warmMemory, warm, warmNext, agrees⟩ := OnceStatics.warm_of_coldStores cold distinct
    fun entry member => targets entry member memory.nextBlock
  refine ⟨memory, initialized, warmMemory, warmNext, agrees, ?_⟩
  intro digits arguments entryState bodyState result typed shaped bound execution argumentValues
    caller callerLocals callerTemps continuation temporary related casted
  exact refines (BlockAllocation.entry memory.nextBlock digits) CertiLean.Runtime.Heap.empty arguments
    (emptySourceAt 0) entryState bodyState result
    typed shaped (fun _ _ lookup => (emptySourceAt_heap_ne lookup).elim) bound execution _
    (BlockAllocation.entry memory.nextBlock digits) warmMemory
    argumentValues caller callerLocals callerTemps continuation temporary
    (allocationStateRelation_emptySourceAt warmNext.symm
      fun _ below => absurd below (Nat.not_lt_zero _))
    ⟨countsReady_emptySourceAt 0 _ _ warmMemory, start _ warmMemory⟩
    (fun _ ⟨_, symbol⟩ => by
      have valid := Global.initialMemory_findSymbol_validBlock
        input.programCertificate.definitionNamesNodup initialized symbol
      unfold Memory.State.validBlock at valid ⊢
      rw [warmNext]
      exact valid)
    ⟨StaticValues.placed_nil _ _ _ _ _, warm⟩ related casted

end CertiLean.EndToEnd
