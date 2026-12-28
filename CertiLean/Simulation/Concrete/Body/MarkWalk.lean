/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Once.Cold
public import CertiLean.Simulation.Concrete.Closure.Counts

/-!
# The walk of `lean_mark_persistent` under any invariant

`lean_mark_persistent(v)` sets the count of every object that `v` reaches to 0. Its loop on the
source heap is `MarkPersistentStep`, its loop on a memory `MarkPersistentMemoryStep`. This file
proves that the loop on the memory follows the loop on the source heap under every invariant of the
worklist, the source state and the memory, and proves the step of each kind of object once.

* `Unmarked input memory block`: what the walk asks of every block that it marks, a count word other
  than 0 and no global symbol.
* `MarksBlock input blocks memory block children`: with the store of 0 at the count word, one step
  of the walk pops a pointer to `block` and pushes words related to `children`.
* `EmbeddedConstructorBlockRelation.marksBlock`, `ClosureBlockRelation.marksBlock`,
  `marksBlock_of_tagRead`, `marksBlock_of_task`: the blocks of constructors, of closures with fewer
  than `2 ^ 16` fixed arguments (`m_num_fixed` has 16 bits), of scalar arrays, strings and big
  numbers, and of finished tasks.
* `MarkPersistentRun.walk`: the walk follows every source run under an invariant `good` that gives
  the step of each object and survives it.
* `MarkReach heap sources address`: the walk from the worklist `sources` can visit `address`. A walk
  reaches no new address after it marks one (`MarkReach.of_mark`), and a value that reaches only
  constructors (`ConstructorReach`) leads the walk to constructors only
  (`MarkReach.constructorReach`).
* `OnceStatics.ColdOrWarm.exists_fill`: the stores with which a cold once read fills its cell
  (`OnceStatics.FillStores`) exist for every value, leave the cell warm and unlocked, and keep every
  property of source states and memories that the walk and the stores into reserved blocks keep.

All results hold for every program, heap and memory.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-! ## One step at a block -/

/-- **What the walk asks of every block that it marks**: the count word is not 0, and the block is
not that of a global symbol of `input`. -/
structure Unmarked (input : Clight.ProgramInput) (memory : Memory.State) (block : Block) :
    Prop where
  counted : ∃ count : UInt32, count ≠ 0 ∧ memory.load .int32 block 0 = some (.int count)
  heap : ∀ identifier, (Global.ofProgram input).findSymbol identifier ≠ some block

/-- **The walk marks the block `block` and pushes `children`**: whenever 0 can be stored at the
count word, one step of the walk (`MarkPersistentMemoryStep`) pops a pointer to the block from every
worklist, ends in the memory after that store, and pushes words related to `children`, the last one
on top. -/
def MarksBlock (input : Clight.ProgramInput) (blocks : SourceAddress → Block)
    (memory : Memory.State) (block : Block) (children : List SourceValue) : Prop :=
  ∀ ⦃stored : Memory.State⦄, memory.store .int32 block 0 (.int 0) = some stored →
    ∀ rest : List Value, ∃ pushed, ObjectWorklistRelation blocks children pushed ∧
      MarkPersistentMemoryStep input (.pointer block Offset.zero :: rest) memory
        (pushed.reverse ++ rest) stored

/-- The loop over the trailing pointers of a block pushes the words that they hold, the last one on
top. -/
theorem pushTrailingFields_eq {memory : Memory.State} {block : Block} {values : List Value}
    (loads : ∀ index value, values[index]? = some value →
      memory.load .int64 block ((24 + 8 * index : Nat) : Int) = some value) (rest : List Value) :
    pushTrailingFields memory block values.length rest = some (values.reverse ++ rest) := by
  have upTo : ∀ count, count ≤ values.length →
      pushTrailingFields memory block count rest = some ((values.take count).reverse ++ rest) := by
    intro count
    induction count with
    | zero => intro _; rfl
    | succ index ih =>
        intro within
        have previous := ih (Nat.le_of_succ_le within)
        have load := loads index values[index] (List.getElem?_eq_getElem within)
        unfold pushTrailingFields at previous ⊢
        rw [List.range_succ, List.foldlM_append, previous, List.take_succ_eq_append_getElem within,
          List.reverse_append]
        simp [-Int.natCast_add, load]
  simpa using upTo values.length (Nat.le_refl _)

section Blocks

variable {input : Clight.ProgramInput} {memory : Memory.State} {block : Block}
  {sourceNext : SourceAddress} {targetNext : Block}
  {embedding : BlockEmbedding sourceNext targetNext} {header : CertiLean.Runtime.Header}

/-- **The walk marks the block of a constructor object** and pushes its object fields. -/
theorem EmbeddedConstructorBlockRelation.marksBlock {ids : ProjectionHeaderClight.Identifiers}
    {objectFields : List SourceValue} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (relation : EmbeddedConstructorBlockRelation ids embedding header objectFields usizeFields
      scalarBytes memory block)
    (tag : header.tag < 244) (other : header.other = objectFields.length)
    (small : objectFields.length < 256) (unmarked : Unmarked input memory block) :
    MarksBlock input embedding.toBlock memory block objectFields := by
  intro stored store rest
  obtain ⟨words, related, loads⟩ := ObjectWorklistRelation.exists_of_getElem?
    (blocks := embedding.toBlock)
    (reads := fun index child =>
      memory.loadPointer .int64 block (Layout.constructorObjectFieldOffset index) = some child)
    objectFields fun index value found => by
      obtain ⟨word, related, load⟩ := relation.layout.objectFieldRead index value found
      exact ⟨word, related, load⟩
  obtain ⟨_, nonzero, counted⟩ := unmarked.counted
  refine ⟨words, related, .mark counted nonzero unmarked.heap relation.headerRead.headerWordRead
    ?_ ?_ loads store⟩
  · rw [extractBitfield_packedConstructorHeader _ _ _ (by omega)]
    simp only [UInt32.toNat_ofNat']
    omega
  · rw [extractBitfield_otherByte_packedConstructorHeader _ _ _ (by omega), related.length_eq,
      ← other]
    simp only [UInt32.toNat_ofNat']
    omega

/-- **The walk marks the block of a closure** with fewer than `2 ^ 16` fixed arguments and pushes
them. -/
theorem ClosureBlockRelation.marksBlock {code : Name → Value} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue}
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    (tag : header.tag = CertiLean.Runtime.SpecialTag.closure.encode)
    (small : fixedArgs.length < 2 ^ 16) (unmarked : Unmarked input memory block) :
    MarksBlock input embedding.toBlock memory block fixedArgs := by
  intro stored store rest
  have kept := relation.storeCount (references := .uncounted) (rc := 0) store rfl
  obtain ⟨words, related, loads⟩ := ObjectWorklistRelation.exists_of_getElem?
    (blocks := embedding.toBlock)
    (reads := fun index child =>
      stored.load .int64 block ((24 + 8 * index : Nat) : Int) = some child)
    fixedArgs fun index value found => by
      obtain ⟨word, related, load⟩ := kept.fixedArgumentRead index value found
      exact ⟨word, related.representation, load⟩
  obtain ⟨_, nonzero, counted⟩ := unmarked.counted
  obtain ⟨_, headerRead⟩ := relation.headerWordRead
  refine ⟨words, related, .closure counted nonzero unmarked.heap headerRead ?_ store ?_⟩
  · rw [extractBitfield_setHeaderTagOther _ _ _ (by rw [tag]; decide), tag]
    rfl
  · have length : (UInt16.ofNat fixedArgs.length).toUInt32.toNat = words.length := by
      rw [related.length_eq, UInt16.toNat_toUInt32, UInt16.toNat_ofNat_of_lt' small]
    simp only [pushClosureChildren, kept.fixedCountRead, halfwordValue, Option.bind_eq_bind,
      Option.bind_some, length]
    exact pushTrailingFields_eq loads rest

/-- A read of the `m_tag` byte of a header gives the header word at byte 4 with this tag. -/
private theorem headerWord_of_tagRead {tag : Nat}
    (read : Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag)))
    (small : tag < 256) :
    ∃ word, memory.load .int32 block 4 = some (.int word) ∧
      (Memory.extractBitfield .i32 .unsigned 24 8 word).toNat = tag := by
  have packedOffset : Int.ofNat (Layout.packedHeaderOffset).toNat = 4 := by decide
  unfold Memory.dereference at read
  simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
    ProjectionHeaderClight.signedIntType, Memory.bitfieldCarrierChunk, packedOffset] at read
  split at read
  · split at read
    · rename_i word loaded
      have field : Memory.extractBitfield .i32 .unsigned 24 8 word = UInt32.ofNat tag :=
        Value.int.inj (Option.some.inj read)
      exact ⟨word, loaded, by
        rw [field, UInt32.toNat_ofNat_of_lt' (by simp only [UInt32.size]; omega)]⟩
    · cases read
  · cases read

/-- **The walk marks the block of an object without children** (a scalar array, a string or a big
number, by the `m_tag` byte of its header) and pushes nothing. -/
theorem marksBlock_of_tagRead {blocks : SourceAddress → Block} {tag : Nat}
    (read : Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag)))
    (low : 248 ≤ tag) (high : tag ≤ 250) (unmarked : Unmarked input memory block) :
    MarksBlock input blocks memory block [] := by
  intro stored store rest
  obtain ⟨_, nonzero, counted⟩ := unmarked.counted
  obtain ⟨_, header, value⟩ := headerWord_of_tagRead read (by omega)
  exact ⟨[], .nil, .atom counted nonzero unmarked.heap header
    ⟨by rw [value]; exact low, by rw [value]; exact high⟩ store⟩

/-- **The walk marks the block of a task that has finished** with a value whose word is `word` and
pushes this word. It is not null, so `lean_task_get` gives it back and does not wait. -/
theorem marksBlock_of_task {blocks : SourceAddress → Block} {value : SourceValue} {word : Value}
    (read : Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
      (.int (UInt32.ofNat CertiLean.Runtime.SpecialTag.task.encode)))
    (load : memory.load .int64 block 8 = some word) (related : ValueRelation blocks value word)
    (object : value.IsObject) (unmarked : Unmarked input memory block) :
    MarksBlock input blocks memory block [value] := by
  intro stored store rest
  obtain ⟨_, nonzero, counted⟩ := unmarked.counted
  obtain ⟨_, header, tag⟩ := headerWord_of_tagRead read (by decide)
  have kept : stored.load .int64 block 8 = some word :=
    (Memory.State.load_store_other_same_block store (.inl (by decide))).trans load
  exact ⟨[word], .cons related .nil,
    .task counted nonzero unmarked.heap header tag store kept (related.ne_null object)⟩

end Blocks

/-! ## The walk -/

/-- **The walk of `lean_mark_persistent` follows the source walk under every invariant.** Let `good`
be a property of the worklist, the source state and the memory that survives the removal of the top
of the worklist (`pop`), gives a count word 0 for an uncounted object on top (`uncounted`), and at a
counted object on top gives the store of 0 at its count word, a step of the walk that pushes its
children (`MarksBlock`), and `good` after it (`mark`). Then every source run from a worklist related
to `targets` has a run of the memory walk from `targets` that ends with a related worklist and
`good`. -/
theorem _root_.CertiLean.Runtime.MarkPersistentRun.walk {input : Clight.ProgramInput}
    {blocks : SourceAddress → Block}
    {good : List SourceValue → CertiLean.Runtime.State → Memory.State → Prop}
    (pop : ∀ ⦃value rest state memory⦄, good (value :: rest) state memory → good rest state memory)
    (uncounted : ∀ ⦃address rest state memory object⦄, good (.heap address :: rest) state memory →
      state.heap address = some object → object.header.references = .uncounted →
        memory.load .int32 (blocks address) 0 = some (.int 0))
    (mark : ∀ ⦃address rest state memory object children⦄,
      good (.heap address :: rest) state memory → state.heap address = some object →
        object.header.references ≠ .uncounted →
          object.payload.persistentChildren? = some children →
            ∃ stored, memory.store .int32 (blocks address) 0 (.int 0) = some stored ∧
              MarksBlock input blocks memory (blocks address) children ∧
                good (children.reverse ++ rest)
                  (state.replaceObject address (object.withReferences .uncounted)) stored)
    {sources sources' : List SourceValue} {state state' : CertiLean.Runtime.State}
    (run : CertiLean.Runtime.MarkPersistentRun sources state sources' state') :
    ∀ {memory : Memory.State} {targets : List Value}, good sources state memory →
      ObjectWorklistRelation blocks sources targets →
        ∃ targets' marked, MarkPersistentMemoryRun input targets memory targets' marked ∧
          ObjectWorklistRelation blocks sources' targets' ∧ good sources' state' marked := by
  induction run with
  | refl => exact fun held related => ⟨_, _, .refl _ _, related, held⟩
  | @tail _ sources' _ _ state' _ step _ ih =>
      intro memory targets held related
      obtain ⟨_, _, next, related, held⟩ :
          ∃ targets' marked, MarkPersistentMemoryStep input targets memory targets' marked ∧
            ObjectWorklistRelation blocks sources' targets' ∧ good sources' state' marked := by
        cases step with
        | tagged =>
            rcases related with _ | ⟨_ | ⟨_, fits⟩ | _, tail⟩
            refine ⟨_, _, .scalar ?_, tail, pop held⟩
            unfold taggedWord
            simp only [UInt64.toNat_ofNat']
            omega
        | persistent lookup zero =>
            rcases related with _ | ⟨_ | _ | _, tail⟩
            exact ⟨_, _, .persistent (uncounted held lookup zero), tail, pop held⟩
        | mark lookup counted pushed =>
            rcases related with _ | ⟨_ | _ | _, tail⟩
            obtain ⟨_, store, marks, kept⟩ := mark held lookup counted pushed
            obtain ⟨_, children, next⟩ := marks store _
            exact ⟨_, _, next, children.reverse.append tail, kept⟩
      obtain ⟨targets', marked, walk, result⟩ := ih held related
      exact ⟨targets', marked, .tail next walk, result⟩

/-! ## The objects that the walk visits -/

/-- **The walk of `lean_mark_persistent` from the worklist `sources` can visit `address`**: it is on
the worklist, or a child (`Payload.persistentChildren?`) of an object that the walk can visit. -/
inductive MarkReach (heap : CertiLean.Runtime.Heap) (sources : List SourceValue) :
    SourceAddress → Prop where
  | root {address : SourceAddress} (member : .heap address ∈ sources) :
      MarkReach heap sources address
  | child {holder address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
      {children : List SourceValue} (reaches : MarkReach heap sources holder)
      (lookup : heap holder = some object)
      (pushed : object.payload.persistentChildren? = some children)
      (member : .heap address ∈ children) : MarkReach heap sources address

namespace MarkReach

variable {heap : CertiLean.Runtime.Heap} {address other : SourceAddress}

/-- A larger worklist reaches more. -/
theorem mono {sources larger : List SourceValue} (members : ∀ value ∈ sources, value ∈ larger)
    (reaches : MarkReach heap sources address) : MarkReach heap larger address := by
  induction reaches with
  | root member => exact .root (members _ member)
  | child _ lookup pushed member ih => exact .child ih lookup pushed member

/-- **The walk reaches no new address after it marks an object** and pushes its children. -/
theorem of_mark {object : CertiLean.Runtime.HeapObject} {children rest : List SourceValue}
    (lookup : heap address = some object)
    (pushed : object.payload.persistentChildren? = some children)
    (reaches : MarkReach (heap.insert address (object.withReferences .uncounted))
      (children.reverse ++ rest) other) :
    MarkReach heap (.heap address :: rest) other := by
  induction reaches with
  | root member =>
      rcases List.mem_append.mp member with member | member
      · exact .child (.root List.mem_cons_self) lookup pushed (List.mem_reverse.mp member)
      · exact .root (List.mem_cons_of_mem _ member)
  | @child holder _ found values _ foundLookup foundPushed member ih =>
      by_cases same : holder = address
      · subst same
        rw [CertiLean.Runtime.Heap.insert_self] at foundLookup
        cases foundLookup
        exact .child ih lookup foundPushed member
      · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at foundLookup
        exact .child ih foundLookup foundPushed member

/-- From a value that reaches only constructors the walk visits only such values. -/
theorem constructorReach {value : SourceValue} (constructors : ConstructorReach heap value)
    (reaches : MarkReach heap [value] address) : ConstructorReach heap (.heap address) := by
  induction reaches with
  | root member => exact List.mem_singleton.mp member ▸ constructors
  | child _ lookup pushed member ih =>
      cases ih with
      | constructor found payload fields =>
          cases lookup.symm.trans found
          rw [payload] at pushed
          exact fields _ (Option.some.inj pushed ▸ member)

end MarkReach

/-! ## The stores around the walk -/

/-- **The word of every value reads back at the slot chunk of the value**: storing the word of
`value` into a slot at that chunk and loading it again gives the same word. -/
theorem OnceStatics.decode_encode_slotChunk {blocks : SourceAddress → Block} {value : SourceValue}
    {target : Value} (related : ValueRelation blocks value target) :
    Memory.decode (slotChunk value) (Memory.encode (slotChunk value) target) = target := by
  cases value with
  | tagged | heap => exact decode_encode_int64_of_object related trivial
  | scalar scalar =>
      have typed := GeneratedValueType.scalar scalar
      obtain ⟨surface, emission⟩ : ∃ surface, Direct.ofImpureType scalar.impureType = .ok surface :=
        by cases scalar <;> exact ⟨_, rfl⟩
      obtain ⟨type, lowering⟩ :
          ∃ type, ToClight.ofType LP64ClightContext.context surface = .ok type := by
        cases scalar <;> cases Except.ok.inj (emission.symm.trans rfl) <;>
          simp [ToClight.ofType, ToClight.sizeType, ToClight.intType, LP64ClightContext.context,
            Surface.TargetModel.lp64, Pure.pure, Except.pure]
      exact Memory.decode_encode_of_canonical (typed.accessMode_slotChunk emission lowering)
        (typed.canonicalFor emission lowering related)

/-- **The source step of a cold once read after its initializer**, from `state` to `later`, for the
result `value` of the initializer: `lean_obj_once_cold` marks an object persistent
(`MarkPersistent`), and the cold path of a scalar leaves the state. -/
def _root_.CertiLean.Runtime.MarkCell (value : SourceValue)
    (state later : CertiLean.Runtime.State) : Prop :=
  match value with
  | .scalar _ => later = state
  | _ => CertiLean.Runtime.MarkPersistent value state later

/-- **The walk of a cold once read** on the word `target` of `value`: the walk of
`lean_mark_persistent` for an object, and nothing for a scalar. -/
def MarkCellMemory (input : Clight.ProgramInput) (value : SourceValue) (target : Value)
    (stored marked : Memory.State) : Prop :=
  match value with
  | .scalar _ => marked = stored
  | _ => MarkPersistentMemoryRun input [target] stored [] marked

/-- **The stores of a cold once read after its initializer** (the rules `cold` and `scalarCold` of
`OnceColdRuntimeLayer.Call`), from `memory` to `filled`: the word `target` of `value` into the slot
at its chunk, the walk (`MarkCellMemory`), 1 into the state of the cell and 0 into its lock. -/
def OnceStatics.FillStores (input : Clight.ProgramInput) (value : SourceValue) (target : Value)
    (slot cell : Block) (memory filled : Memory.State) : Prop :=
  ∃ stored marked published, memory.store (slotChunk value) slot 0 target = some stored ∧
    MarkCellMemory input value target stored marked ∧
      marked.store .int32 cell 0 (.int 1) = some published ∧
        published.store .int32 cell 4 (.int 0) = some filled

/-- The stores around a given memory walk. The lock and flag writes
are the same for all choices of walk. -/
def OnceStatics.FillStoresWith (mark : Memory.State → Memory.State → Prop)
    (value : SourceValue) (target : Value)
    (slot cell : Block) (memory filled : Memory.State) : Prop :=
  ∃ stored marked published, memory.store (slotChunk value) slot 0 target = some stored ∧
    mark stored marked ∧ marked.store .int32 cell 0 (.int 1) = some published ∧
      published.store .int32 cell 4 (.int 0) = some filled

/-- Place the result, perform a walk preserving the reserved blocks,
and set the flag and lock. The walk must preserve the state relation. -/
theorem OnceStatics.ColdOrWarm.exists_fillWith (mark : Memory.State → Memory.State → Prop)
    {input : Clight.ProgramInput}
    {reserved : Block → Prop} {allocation : BlockAllocation} {name : Name}
    {slotIdent cellIdent : Clight.Ident} {value : SourceValue} {target : Value}
    {memory : Memory.State} {good : CertiLean.Runtime.State → Memory.State → Prop}
    {state later : CertiLean.Runtime.State}
    (cold : (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).ColdOrWarm input
      (fun _ => none) reserved allocation memory)
    (related : allocation.ValueRelation value target) (held : good state memory)
    (keeps : ∀ ⦃state before after chunk block offset word⦄, reserved block → good state before →
      before.store chunk block offset word = some after → good state after)
    (walk : ∀ ⦃stored⦄, good state stored → ∃ marked,
      mark stored marked ∧ good later marked ∧
        stored.PreservesReservedBlocks reserved marked) :
    ∃ slot cell filled, (Global.ofProgram input).findSymbol slotIdent = some slot ∧
      (Global.ofProgram input).findSymbol cellIdent = some cell ∧
        FillStoresWith mark value target slot cell memory filled ∧ good later filled ∧
          (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm input reserved
            allocation filled ∧ OnceCellUnlocked filled cell ∧
              memory.PreservesReservedBlocks
                (fun block => reserved block ∧ block ≠ slot ∧ block ≠ cell) filled := by
  obtain ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, ⟨-, lockWritable⟩,
    ⟨-, distinct, -, slotWritable, stateWritable⟩ | ⟨_, _, filled, _⟩⟩ :=
    cold (name, slotIdent, cellIdent) List.mem_cons_self
  · have frame : ∀ {before after : Memory.State} {chunk block offset word},
        before.store chunk block offset word = some after → block = slot ∨ block = cell →
          before.PreservesReservedBlocks
            (fun block => reserved block ∧ block ≠ slot ∧ block ≠ cell) after :=
      fun {_ _ _ _ _ _} store written =>
        { frontierMonotone := by
            rw [Memory.State.nextBlock_store store]
            exact Nat.le_refl _
          agrees := fun _ outside => Memory.State.store_agreesAt_of_ne
            (fun same => written.elim (fun slotBlock => outside.2.1 (same.trans slotBlock))
              fun cellBlock => outside.2.2 (same.trans cellBlock)) store }
    obtain ⟨stored, storeSlot⟩ := memory.store_exists_of_validAccess _ _ _ target slotWritable
    obtain ⟨marked, walked, after, preserved⟩ := walk (keeps slotReserved held storeSlot)
    have writable : ∀ offset, memory.validAccess .int32 cell offset .writable = true →
        marked.validAccess .int32 cell offset .writable = true := fun offset access => by
      rw [← (preserved.agrees cell cellReserved).validAccess,
        Memory.State.validAccess_store storeSlot]
      exact access
    obtain ⟨published, storeState⟩ :=
      marked.store_exists_of_validAccess _ _ _ (.int 1) (writable 0 stateWritable)
    obtain ⟨filled, release⟩ := published.store_exists_of_validAccess .int32 cell 4 (.int 0)
      (by rw [Memory.State.validAccess_store storeState]; exact writable 4 lockWritable)
    refine ⟨slot, cell, filled, slotSymbol, cellSymbol,
      ⟨stored, marked, published, storeSlot, walked, storeState, release⟩,
      keeps cellReserved (keeps cellReserved after storeState) release, fun entry member => ?_,
      .of_store_zero release,
      (((frame storeSlot (.inl rfl)).trans (preserved.mono fun _ inside => inside.1)).trans
        (frame storeState (.inr rfl))).trans (frame release (.inr rfl))⟩
    obtain rfl := List.mem_singleton.mp member
    refine ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, cellReserved, ?_, ?_, related⟩
    · rw [Memory.State.load_store_other_same_block (readChunk := .int32) (readOffset := 0) release
          (by decide), Memory.State.load_store_same storeState]
      rfl
    · rw [← (Memory.State.store_agreesAt_of_ne distinct release).load,
        ← (Memory.State.store_agreesAt_of_ne distinct storeState).load,
        ← (preserved.agrees slot slotReserved).load, Memory.State.load_store_same storeSlot,
        decode_encode_slotChunk related.representation]
  · cases filled

/-- **A cold cell can be filled with every value.** Let the one-entry table of
`(name, slotIdent, cellIdent)` be cold in `memory`, and let `target` be the word of `value`. Let
`good` be a property of source states and memories that every store into a reserved block keeps, and
that the walk carries from `state` to `later` without a change of a reserved block. Then the stores
of the cold read exist (`OnceStatics.FillStores`), `good` holds after them at `later`, the cell is
warm with `value` and unlocked, and every reserved block other than the slot and the cell is
unchanged. -/
theorem OnceStatics.ColdOrWarm.exists_fill {input : Clight.ProgramInput}
    {reserved : Block → Prop} {allocation : BlockAllocation} {name : Name}
    {slotIdent cellIdent : Clight.Ident} {value : SourceValue} {target : Value}
    {memory : Memory.State} {good : CertiLean.Runtime.State → Memory.State → Prop}
    {state later : CertiLean.Runtime.State}
    (cold : (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).ColdOrWarm input
      (fun _ => none) reserved allocation memory)
    (related : allocation.ValueRelation value target) (held : good state memory)
    (keeps : ∀ ⦃state before after chunk block offset word⦄, reserved block → good state before →
      before.store chunk block offset word = some after → good state after)
    (walk : ∀ ⦃stored⦄, good state stored → ∃ marked,
      MarkCellMemory input value target stored marked ∧ good later marked ∧
        stored.PreservesReservedBlocks reserved marked) :
    ∃ slot cell filled, (Global.ofProgram input).findSymbol slotIdent = some slot ∧
      (Global.ofProgram input).findSymbol cellIdent = some cell ∧
        FillStores input value target slot cell memory filled ∧ good later filled ∧
          (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm input reserved
            allocation filled ∧ OnceCellUnlocked filled cell ∧
              memory.PreservesReservedBlocks
                (fun block => reserved block ∧ block ≠ slot ∧ block ≠ cell) filled :=
  exists_fillWith (MarkCellMemory input value target) cold related held keeps walk

end CertiLean.CompCert.V318.Concrete.Runtime
