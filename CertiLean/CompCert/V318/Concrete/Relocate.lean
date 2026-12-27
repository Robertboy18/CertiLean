/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.FreeOrder
public import CertiLean.CompCert.V318.Concrete.Model
public import CertiLean.CompCert.V318.Rename
public import CertiLean.CompCert.V318.Semantics.Steps

import all CertiLean.CompCert.V318.Semantics.Model

/-!
# Block relocation of the concrete memory

Linking moves the global blocks of a C file: in the program of a link, the globals of each file
sit at other blocks than in the file's own program, and a run of one file's code in the link
reads and writes the blocks of the link. This file states an injective renumbering of blocks on
the concrete memory of `Concrete/Memory/Basic.lean`:

* `Value.relocate blocks` renames the block of a pointer and keeps every other value;
  `Memory.MemValue.relocate blocks` renames the value of a fragment cell and keeps bytes and
  undefined cells;
* `Memory.State.Relocates blocks memory relocated`: `blocks` is injective, every valid block of
  `memory` goes to a valid block of `relocated`, the cells of `relocated` at `blocks block` are
  those of `memory` at `block` relocated, the current and maximal permissions there are those of
  `memory`, `blocks` maps the frontier of `memory` to that of `relocated` and commutes with the
  successor at and above it (so an allocation in both memories keeps the relation);
  `Memory.State.Relocates.refl` is its instance at the identity;
* the memory operations keep it: `load`, `loadBytes`, `store`, `storeBytes`, `allocate`, `free`,
  `freeList` and `dropPermission` of `relocated` at the relocated block, offset and value are
  those of `memory` relocated, and the queries `hasPermission`, `rangePermission`,
  `validAccess`, `validPointer` and `weakValidPointer` agree; so do the typed accesses through a
  pointer, `loadPointer` and `storePointer`, the dereference of a location
  (`Memory.dereferenceLocation_relocate`) and the assignment to one
  (`Memory.assignLocation_relocate`);
* the scalar operations keep it: `Scalar.cast`, `Scalar.boolValue`, `Scalar.unary`,
  `Scalar.binary` and `Scalar.switchArgument` of relocated values in `relocated` are the
  relocated results in `memory` (`Scalar.cast_relocate` and the others);
* the allocation of the globals keeps it, for two global environments of which the second holds
  every symbol of the first at its renumbered block (`Global.allocateGlobals_relocate`);
* `EvalRelocation blocks names program program' ...` adds to it one composite environment, the
  symbols of `program` at their renumbered blocks in `program'`, and a frame of `program'` whose
  local variables and temporaries are those of `program` under the names `names`
  (`Clight.Renaming`), renumbered by `blocks` (`EvalRelocation.refl` is its instance at the
  identity); under it the Clight r-values, l-values and call arguments of `ClightSemantics` in
  `clightModel program`, with their local names renamed (`Clight.Expr.renameLocals`), evaluate in
  `clightModel program'` to the relocated values and the renumbered locations
  (`EvalRelocation.expr`, `EvalRelocation.lvalue`, `EvalRelocation.exprList`);
* `StateRelocation blocks renamings program program' runtime` relates two Clight states at one
  control point, each frame of the second with its local names renamed by a renaming of
  `renamings`: renumbered frames (`FrameRelocation`: the local variables at renumbered blocks under
  their new names, so the same list up to the order by `FrameRelocation.elements`, and relocated
  temporaries), continuations of the renamed statements with related caller frames
  (`ContinuationRelocation`), relocated values and relocated memories. `StepRelocation` adds to the
  data of `EvalRelocation` the functions of `program` at their renumbered blocks in `program'`, each
  with its local names renamed by one of `renamings`, and asks that the external calls of the
  runtime and the two function entries succeed on relocated arguments and memories with relocated
  results (`StepRelocation.refl` is its instance at the identity). Under it every Clight step and
  every finite run of `clightModel program` from a related state is a step or run of
  `clightModel program'` with the same traces to a related state (`StepRelocation.step`,
  `StepRelocation.steps`); the label search of a `goto` moves along (`findLabel_relocate`) and so
  does the freeing of the local variables at a return (`FrameRelocation.blocksOfLocals`), where the
  order of the freed blocks can change (`Memory.State.freeList_perm`). `StepRelocation.returning`
  is the case of a call that returns to the empty continuation when no block moves: the function
  with other local names returns the same value in the same memory with the same traces;
* the function entry of `clightModel` (`ClightSemantics.functionEntry1` with `allocator`) moves
  along a relocation between two programs with one composite environment: the local variables are
  allocated at the renumbered blocks and the parameters stored there (`functionEntry1_relocate`,
  from `allocateVariables_relocate` and `bindParameters_relocate`), so that
  `StepRelocation.ofRenamed` builds a step relocation between these entries for functions with
  renamed local names, and `StepRelocation.ofFunctionEntry1` for the same functions.

A renaming must leave the names of the definitions of the program alone (`StepRelocation.fixes`),
because a body names a global function or variable in the same way as a local one. The external
calls stay a premise of `StepRelocation`: no theorem here relocates `runtime.externalCall`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318

/-- The value `value` with the block of a pointer renamed by `blocks`; every other value is
kept. -/
def Value.relocate (blocks : Block → Block) : Value → Value
  | .undefined => .undefined
  | .int bits => .int bits
  | .long bits => .long bits
  | .float bits => .float bits
  | .single bits => .single bits
  | .pointer block offset => .pointer (blocks block) offset

/-- Relocating by the identity keeps every value. -/
@[simp]
theorem Value.relocate_id (value : Value) : value.relocate id = value := by
  cases value <;> rfl

/-- Relocating by an injective renumbering is injective. -/
theorem Value.relocate_injective {blocks : Block → Block} (injective : Function.Injective blocks)
    {left right : Value} (same : left.relocate blocks = right.relocate blocks) : left = right := by
  cases left <;> cases right <;> simp only [Value.relocate, Value.pointer.injEq, Value.int.injEq,
    Value.long.injEq, Value.float.injEq, Value.single.injEq, reduceCtorEq] at same ⊢
  all_goals first | exact same | exact ⟨injective same.1, same.2⟩

namespace Memory

/-- The cell `cell` with the value of a fragment relocated by `blocks` (`Value.relocate`); bytes
and undefined cells are kept. -/
def MemValue.relocate (blocks : Block → Block) : MemValue → MemValue
  | .undefined => .undefined
  | .byte value => .byte value
  | .fragment value quantity index => .fragment (value.relocate blocks) quantity index

/-- Relocating by the identity keeps every cell. -/
@[simp]
theorem MemValue.relocate_id (cell : MemValue) : cell.relocate id = cell := by
  cases cell <;> simp [MemValue.relocate]

/-- Relocating cells by an injective renumbering is injective. -/
theorem MemValue.relocate_injective {blocks : Block → Block}
    (injective : Function.Injective blocks) {left right : MemValue}
    (same : left.relocate blocks = right.relocate blocks) : left = right := by
  cases left <;> cases right <;> simp only [MemValue.relocate, MemValue.byte.injEq,
    MemValue.fragment.injEq, reduceCtorEq] at same ⊢
  all_goals first
    | exact same
    | exact ⟨Value.relocate_injective injective same.1, same.2⟩

/-- Relocating cell lists by an injective renumbering is injective. -/
theorem MemValue.map_relocate_injective {blocks : Block → Block}
    (injective : Function.Injective blocks) :
    ∀ {left right : List MemValue},
      left.map (MemValue.relocate blocks) = right.map (MemValue.relocate blocks) → left = right
  | [], [], _ => rfl
  | _ :: _, [], same => by simp at same
  | [], _ :: _, same => by simp at same
  | leftCell :: left, rightCell :: right, same => by
      simp only [List.map_cons, List.cons.injEq] at same
      rw [MemValue.relocate_injective injective same.1, map_relocate_injective injective same.2]

variable {blocks : Block → Block}

/-- Relocation keeps the bytes of a cell list. -/
theorem projectBytes_relocate (cells : List MemValue) :
    projectBytes (cells.map (MemValue.relocate blocks)) = projectBytes cells := by
  induction cells with
  | nil => rfl
  | cons cell cells inductionHypothesis =>
      cases cell <;> simp only [List.map_cons, MemValue.relocate, projectBytes,
        inductionHypothesis]

/-- Relocation keeps injected bytes. -/
theorem injectBytes_relocate (bytes : List UInt8) :
    (injectBytes bytes).map (MemValue.relocate blocks) = injectBytes bytes := by
  simp only [injectBytes, List.map_map]
  rfl

/-- Relocation keeps undefined cells. -/
theorem undefinedCells_relocate (count : Nat) :
    (undefinedCells count).map (MemValue.relocate blocks) = undefinedCells count := by
  simp only [undefinedCells, List.map_replicate]
  rfl

/-- The fragments of a relocated value are the relocated fragments. -/
theorem injectValueRec_relocate (value : Value) (quantity : Quantity) (count : Nat) :
    (injectValueRec value quantity count).map (MemValue.relocate blocks) =
      injectValueRec (value.relocate blocks) quantity count := by
  induction count with
  | zero => rfl
  | succ count inductionHypothesis =>
      simp only [injectValueRec, List.map_cons, MemValue.relocate, inductionHypothesis]

/-- The fragments of a relocated value are the relocated fragments. -/
theorem injectValue_relocate (quantity : Quantity) (value : Value) :
    (injectValue quantity value).map (MemValue.relocate blocks) =
      injectValue quantity (value.relocate blocks) :=
  injectValueRec_relocate value quantity quantity.size

/-- Under an injective renumbering, the value of relocated fragments is the relocated value. -/
theorem projectValue_relocate (injective : Function.Injective blocks) (quantity : Quantity)
    (cells : List MemValue) :
    projectValue quantity (cells.map (MemValue.relocate blocks)) =
      (projectValue quantity cells).relocate blocks := by
  cases cells with
  | nil => rfl
  | cons cell cells =>
      cases cell with
      | undefined => rfl
      | byte _ => rfl
      | fragment value fragmentQuantity index =>
          have mapped :
              (MemValue.fragment value fragmentQuantity index :: cells).map
                  (MemValue.relocate blocks) =
                .fragment (value.relocate blocks) fragmentQuantity index ::
                  cells.map (MemValue.relocate blocks) := rfl
          rw [mapped]
          simp only [projectValue]
          rw [← injectValue_relocate, ← mapped]
          by_cases same : MemValue.fragment value fragmentQuantity index :: cells =
              injectValue quantity value
          · rw [ite_eq_left (congrArg (List.map (MemValue.relocate blocks)) same), ite_eq_left same]
          · rw [ite_eq_right fun mappedSame =>
                same (MemValue.map_relocate_injective injective mappedSame),
              ite_eq_right same]
            rfl

/-- `loadResult` commutes with relocation. -/
theorem loadResult_relocate (chunk : Clight.MemoryChunk) (value : Value) :
    loadResult chunk (value.relocate blocks) = (loadResult chunk value).relocate blocks := by
  cases chunk <;> cases value <;> first
    | rfl
    | (simp only [loadResult, Value.relocate]; split <;> rfl)

/-- `encode` commutes with relocation. -/
theorem encode_relocate (chunk : Clight.MemoryChunk) (value : Value) :
    encode chunk (value.relocate blocks) = (encode chunk value).map (MemValue.relocate blocks) := by
  cases value <;> cases chunk <;>
    simp only [encode, Value.relocate, injectBytes_relocate, undefinedCells_relocate,
      injectValue_relocate]

/-- Under an injective renumbering, `decode` commutes with relocation. -/
theorem decode_relocate (injective : Function.Injective blocks) (chunk : Clight.MemoryChunk)
    (cells : List MemValue) :
    decode chunk (cells.map (MemValue.relocate blocks)) =
      (decode chunk cells).relocate blocks := by
  unfold decode
  rw [projectBytes_relocate]
  cases projectBytes cells with
  | some bytes =>
      cases chunk <;> first
        | rfl
        | exact loadResult_relocate .bool (.int _)
  | none =>
      cases chunk <;> first
        | rfl
        | (simp only; rw [projectValue_relocate injective, loadResult_relocate])

/-- Reading cells of a relocated block is relocating the cells read. -/
theorem getCells_relocate (contents : Int → MemValue) :
    ∀ (offset : Int) (count : Nat),
      getCells (fun query => (contents query).relocate blocks) offset count =
        (getCells contents offset count).map (MemValue.relocate blocks)
  | _, 0 => rfl
  | offset, count + 1 => by
      simp only [getCells, List.map_cons, getCells_relocate contents (offset + 1) count]

/-- Writing relocated cells into a relocated block is relocating the written block. -/
theorem setCells_relocate :
    ∀ (cells : List MemValue) (offset : Int) (contents : Int → MemValue),
      setCells (cells.map (MemValue.relocate blocks)) offset
          (fun query => (contents query).relocate blocks) =
        fun query => (setCells cells offset contents query).relocate blocks
  | [], _, _ => rfl
  | cell :: cells, offset, contents => by
      have updated :
          updateOffset (fun query => (contents query).relocate blocks) offset
              (cell.relocate blocks) =
            fun query => (updateOffset contents offset cell query).relocate blocks := by
        funext query
        simp only [updateOffset]
        split <;> rfl
      simp only [List.map_cons, setCells]
      rw [updated, setCells_relocate cells (offset + 1)]

/--
`relocated` is `memory` with its blocks renumbered by `blocks`: `blocks` is injective, takes
every valid block of `memory` to a valid block of `relocated`, the cells of `relocated` at
`blocks block` are those of `memory` at `block` relocated (`MemValue.relocate`), its current and
maximal permissions there are those of `memory` at `block`, `blocks` takes the frontier of
`memory` to that of `relocated`, and commutes with the successor at and above the frontier of
`memory` (the blocks that later allocations return). Blocks of `relocated` outside the image of
`blocks`, such as the globals of the other C file of a link, are unconstrained.
-/
structure State.Relocates (blocks : Block → Block) (memory relocated : State) : Prop where
  /-- The renumbering is injective. -/
  injective : Function.Injective blocks
  /-- Valid blocks go to valid blocks. -/
  validBlock : ∀ block, memory.validBlock block → relocated.validBlock (blocks block)
  /-- The cells at a renumbered block are the relocated cells. -/
  contents : ∀ block offset,
    relocated.contents (blocks block) offset = (memory.contents block offset).relocate blocks
  /-- The current permissions at a renumbered block are those at the block. -/
  currentPermission : ∀ block offset,
    relocated.currentPermission (blocks block) offset = memory.currentPermission block offset
  /-- The maximal permissions at a renumbered block are those at the block. -/
  maximumPermission : ∀ block offset,
    relocated.maximumPermission (blocks block) offset = memory.maximumPermission block offset
  /-- The frontier goes to the frontier. -/
  nextBlock : blocks memory.nextBlock = relocated.nextBlock
  /-- At and above the frontier, the renumbering commutes with the successor. -/
  succ : ∀ block, memory.nextBlock.toNat ≤ block.toNat →
    blocks (FrontendHelpers.positiveSucc block) = FrontendHelpers.positiveSucc (blocks block)

namespace State.Relocates

variable {memory relocated : State}

/-- Every memory is its own relocation by the identity. -/
theorem refl (memory : State) : memory.Relocates id memory where
  injective _ _ same := same
  validBlock _ valid := valid
  contents _ _ := (MemValue.relocate_id _).symm
  currentPermission _ _ := rfl
  maximumPermission _ _ := rfl
  nextBlock := rfl
  succ _ _ := rfl

/-- The cells of a renumbered block, as a function. -/
theorem contents_eq (relocates : memory.Relocates blocks relocated) (block : Block) :
    relocated.contents (blocks block) =
      fun offset => (memory.contents block offset).relocate blocks :=
  funext (relocates.contents block)

/-- Permission queries at a renumbered block agree. -/
theorem hasPermission (relocates : memory.Relocates blocks relocated) (kind : PermissionKind)
    (block : Block) (offset : Int) (requested : Permission) :
    relocated.hasPermission kind (blocks block) offset requested =
      memory.hasPermission kind block offset requested := by
  cases kind <;>
    simp only [State.hasPermission, State.permissionAt, relocates.currentPermission,
      relocates.maximumPermission]

/-- Range-permission queries at a renumbered block agree. -/
theorem rangePermission (relocates : memory.Relocates blocks relocated) (kind : PermissionKind)
    (block : Block) (low high : Int) (requested : Permission) :
    relocated.rangePermission kind (blocks block) low high requested =
      memory.rangePermission kind block low high requested := by
  simp only [State.rangePermission, relocates.hasPermission]

/-- Access checks at a renumbered block agree. -/
theorem validAccess (relocates : memory.Relocates blocks relocated) (chunk : Clight.MemoryChunk)
    (block : Block) (offset : Int) (requested : Permission) :
    relocated.validAccess chunk (blocks block) offset requested =
      memory.validAccess chunk block offset requested := by
  simp only [State.validAccess, relocates.rangePermission]

/-- Pointer validity at a renumbered block agrees. -/
theorem validPointer (relocates : memory.Relocates blocks relocated) (block : Block)
    (offset : Int) :
    relocated.validPointer (blocks block) offset = memory.validPointer block offset :=
  relocates.hasPermission .current block offset .nonempty

/-- One-past-aware pointer validity at a renumbered block agrees. -/
theorem weakValidPointer (relocates : memory.Relocates blocks relocated) (block : Block)
    (offset : Int) :
    relocated.weakValidPointer (blocks block) offset = memory.weakValidPointer block offset := by
  simp only [State.weakValidPointer, relocates.validPointer]

/-- A typed load at a renumbered block is the relocated load. -/
theorem load (relocates : memory.Relocates blocks relocated) (chunk : Clight.MemoryChunk)
    (block : Block) (offset : Int) :
    relocated.load chunk (blocks block) offset =
      (memory.load chunk block offset).map (Value.relocate blocks) := by
  unfold State.load
  rw [relocates.validAccess]
  split
  · rw [relocates.contents_eq, getCells_relocate, decode_relocate relocates.injective]
    rfl
  · rfl

/-- A byte-range read at a renumbered block is the relocated read. -/
theorem loadBytes (relocates : memory.Relocates blocks relocated) (block : Block)
    (offset count : Int) :
    relocated.loadBytes (blocks block) offset count =
      (memory.loadBytes block offset count).map (List.map (MemValue.relocate blocks)) := by
  unfold State.loadBytes
  rw [relocates.rangePermission]
  split
  · rw [relocates.contents_eq, getCells_relocate]
    rfl
  · rfl

/-- Writing a block of both memories keeps the relation when the written cells correspond. -/
theorem updateContents (relocates : memory.Relocates blocks relocated) (block : Block)
    (cells : Int → MemValue) :
    State.Relocates blocks { memory with contents := updateBlock memory.contents block cells }
      { relocated with
        contents := updateBlock relocated.contents (blocks block)
          fun offset => (cells offset).relocate blocks } where
  injective := relocates.injective
  validBlock := relocates.validBlock
  contents query offset := by
    simp only [updateBlock]
    by_cases same : query = block
    · rw [ite_eq_left (congrArg blocks same), ite_eq_left same]
    · rw [ite_eq_right fun mapped => same (relocates.injective mapped), ite_eq_right same,
        relocates.contents]
  currentPermission := relocates.currentPermission
  maximumPermission := relocates.maximumPermission
  nextBlock := relocates.nextBlock
  succ := relocates.succ

/-- A typed store at a renumbered block of the relocated value succeeds with the relocated
store. -/
theorem store (relocates : memory.Relocates blocks relocated) {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value} {stored : State}
    (storing : memory.store chunk block offset value = some stored) :
    ∃ relocatedStored,
      relocated.store chunk (blocks block) offset (value.relocate blocks) =
          some relocatedStored ∧
        stored.Relocates blocks relocatedStored := by
  unfold State.store at storing ⊢
  rw [relocates.validAccess]
  split at storing
  · rename_i valid
    cases storing
    refine ⟨_, ite_eq_left valid, ?_⟩
    have cells := setCells_relocate (blocks := blocks) (encode chunk value) offset
      (memory.contents block)
    rw [← encode_relocate, ← relocates.contents_eq] at cells
    rw [cells]
    exact relocates.updateContents block _
  · cases storing

/-- A byte-range write at a renumbered block of the relocated cells succeeds with the relocated
write. -/
theorem storeBytes (relocates : memory.Relocates blocks relocated) {block : Block}
    {offset : Int} {cells : List MemValue} {stored : State}
    (storing : memory.storeBytes block offset cells = some stored) :
    ∃ relocatedStored,
      relocated.storeBytes (blocks block) offset (cells.map (MemValue.relocate blocks)) =
          some relocatedStored ∧
        stored.Relocates blocks relocatedStored := by
  unfold State.storeBytes at storing ⊢
  rw [List.length_map, relocates.rangePermission]
  split at storing
  · rename_i valid
    cases storing
    refine ⟨_, ite_eq_left valid, ?_⟩
    rw [relocates.contents_eq, setCells_relocate]
    exact relocates.updateContents block _
  · cases storing

/-- Allocation in both memories returns the renumbered block and keeps the relation. -/
theorem allocate (relocates : memory.Relocates blocks relocated) (low high : Int) :
    (relocated.allocate low high).2 = blocks (memory.allocate low high).2 ∧
      (memory.allocate low high).1.Relocates blocks (relocated.allocate low high).1 := by
  refine ⟨relocates.nextBlock.symm, ?_⟩
  have fresh : ∀ query, blocks query = relocated.nextBlock ↔ query = memory.nextBlock :=
    fun query => ⟨fun same => relocates.injective (same.trans relocates.nextBlock.symm),
      fun same => same ▸ relocates.nextBlock⟩
  refine
    { injective := relocates.injective
      validBlock := ?_
      contents := ?_
      currentPermission := ?_
      maximumPermission := ?_
      nextBlock := ?_
      succ := ?_ }
  · intro query valid
    simp only [State.allocate, State.validBlock, FrontendHelpers.positiveSucc_toNat] at valid ⊢
    by_cases same : query = memory.nextBlock
    · rw [same, relocates.nextBlock]
      omega
    · have below : query.toNat < memory.nextBlock.toNat := by
        have different : query.toNat ≠ memory.nextBlock.toNat :=
          fun equal => same (Clight.Positive.toNat_injective equal)
        omega
      have := relocates.validBlock query below
      simp only [State.validBlock] at this
      omega
  · intro query offset
    simp only [State.allocate, updateBlock]
    by_cases same : query = memory.nextBlock
    · rw [ite_eq_left ((fresh query).mpr same), ite_eq_left same]
      rfl
    · rw [ite_eq_right fun mapped => same ((fresh query).mp mapped), ite_eq_right same,
        relocates.contents]
  · intro query offset
    simp only [State.allocate, updateBlock]
    by_cases same : query = memory.nextBlock
    · rw [ite_eq_left ((fresh query).mpr same), ite_eq_left same]
    · rw [ite_eq_right fun mapped => same ((fresh query).mp mapped), ite_eq_right same,
        relocates.currentPermission]
  · intro query offset
    simp only [State.allocate, updateBlock]
    by_cases same : query = memory.nextBlock
    · rw [ite_eq_left ((fresh query).mpr same), ite_eq_left same]
    · rw [ite_eq_right fun mapped => same ((fresh query).mp mapped), ite_eq_right same,
        relocates.maximumPermission]
  · simp only [State.allocate]
    rw [relocates.succ _ (Nat.le_refl _), relocates.nextBlock]
  · intro query above
    simp only [State.allocate, FrontendHelpers.positiveSucc_toNat] at above
    exact relocates.succ query (by omega)

/-- Clearing a renumbered range keeps the correspondence of permissions. -/
theorem clearRange_relocate (injective : Function.Injective blocks)
    {map relocatedMap : Block → Int → Option Permission}
    (agree : ∀ query offset, relocatedMap (blocks query) offset = map query offset)
    (block : Block) (low high : Int) (query : Block) (offset : Int) :
    clearRange relocatedMap (blocks block) low high (blocks query) offset =
      clearRange map block low high query offset := by
  simp only [clearRange]
  by_cases same : query = block
  · subst same
    simp only [true_and, agree]
  · have different : blocks query ≠ blocks block := fun mapped => same (injective mapped)
    simp only [different, same, false_and, ite_false, agree]

/-- Freeing a renumbered range succeeds with the relocated free. -/
theorem free (relocates : memory.Relocates blocks relocated) {block : Block} {low high : Int}
    {freed : State} (freeing : memory.free block low high = some freed) :
    ∃ relocatedFreed,
      relocated.free (blocks block) low high = some relocatedFreed ∧
        freed.Relocates blocks relocatedFreed := by
  unfold State.free at freeing ⊢
  rw [relocates.rangePermission]
  split at freeing
  · rename_i valid
    cases freeing
    exact ⟨_, ite_eq_left valid,
      { injective := relocates.injective
        validBlock := relocates.validBlock
        contents := relocates.contents
        currentPermission :=
          clearRange_relocate relocates.injective relocates.currentPermission block low high
        maximumPermission :=
          clearRange_relocate relocates.injective relocates.maximumPermission block low high
        nextBlock := relocates.nextBlock
        succ := relocates.succ }⟩
  · cases freeing

/-- Freeing a list of renumbered ranges succeeds with the relocated frees. -/
theorem freeList :
    ∀ {memory relocated : State} (_ : memory.Relocates blocks relocated)
      {ranges : List (Block × Int × Int)} {freed : State},
      memory.freeList ranges = some freed →
        ∃ relocatedFreed,
          relocated.freeList (ranges.map fun range => (blocks range.1, range.2)) =
              some relocatedFreed ∧
            freed.Relocates blocks relocatedFreed
  | _, _, relocates, [], _, freeing => by
      cases freeing
      exact ⟨_, rfl, relocates⟩
  | _, _, relocates, (block, low, high) :: ranges, _, freeing => by
      simp only [State.freeList] at freeing
      split at freeing
      · cases freeing
      · rename_i firstFreed firstFreeing
        obtain ⟨relocatedFirst, relocatedFreeing, firstRelocates⟩ := relocates.free firstFreeing
        obtain ⟨relocatedFreed, rest, restRelocates⟩ := freeList firstRelocates freeing
        refine ⟨relocatedFreed, ?_, restRelocates⟩
        simp only [List.map_cons, State.freeList, relocatedFreeing]
        exact rest

/-- Dropping the permission of a renumbered range succeeds with the relocated drop. -/
theorem dropPermission (relocates : memory.Relocates blocks relocated) {block : Block}
    {low high : Int} {permission : Permission} {dropped : State}
    (dropping : memory.dropPermission block low high permission = some dropped) :
    ∃ relocatedDropped,
      relocated.dropPermission (blocks block) low high permission = some relocatedDropped ∧
        dropped.Relocates blocks relocatedDropped := by
  unfold State.dropPermission at dropping ⊢
  rw [relocates.rangePermission]
  split at dropping
  · rename_i valid
    cases dropping
    have agree : ∀ (map relocatedMap : Block → Int → Option Permission),
        (∀ query offset, relocatedMap (blocks query) offset = map query offset) →
          ∀ query offset,
            (if blocks query = blocks block ∧ low ≤ offset ∧ offset < high then some permission
              else relocatedMap (blocks query) offset) =
            (if query = block ∧ low ≤ offset ∧ offset < high then some permission
              else map query offset) := by
      intro map relocatedMap agreeing query offset
      by_cases same : query = block
      · subst same
        simp only [true_and, agreeing]
      · have different : blocks query ≠ blocks block :=
          fun mapped => same (relocates.injective mapped)
        simp only [different, same, false_and, ite_false, agreeing]
    exact ⟨_, ite_eq_left valid,
      { injective := relocates.injective
        validBlock := relocates.validBlock
        contents := relocates.contents
        currentPermission := agree _ _ relocates.currentPermission
        maximumPermission := agree _ _ relocates.maximumPermission
        nextBlock := relocates.nextBlock
        succ := relocates.succ }⟩
  · cases dropping

end State.Relocates

end Memory

namespace Scalar

open Memory

variable {blocks : Block → Block} {memory relocated : Memory.State}
  {composites : CompositeEnvironment}

/-- A truth value is kept by relocation. -/
@[simp]
theorem valueOfBool_relocate (truth : Bool) :
    (valueOfBool truth).relocate blocks = valueOfBool truth := by
  cases truth <;> rfl

/-- One-past-aware pointer validity of the scalar context at a renumbered block agrees. -/
theorem weakValidPointer_relocate (relocates : memory.Relocates blocks relocated) (block : Block)
    (offset : Offset) :
    (scalarContext composites).weakValidPointer relocated (blocks block) offset =
      (scalarContext composites).weakValidPointer memory block offset := by
  simp only [Context.weakValidPointer, scalarContext, relocates.validPointer]

/-- **A cast of a relocated value is the relocated cast.** -/
theorem cast_relocate (relocates : memory.Relocates blocks relocated) (value : Value)
    (source target : Clight.CType) :
    cast (scalarContext composites) (value.relocate blocks) source target relocated =
      (cast (scalarContext composites) value source target memory).map (Value.relocate blocks) := by
  unfold cast
  split <;> cases value <;> (try dsimp only [Value.relocate]) <;>
    first
      | rfl
      | (simp only [Option.map_some, valueOfBool_relocate]; done)
      | (simp only [Option.map_map, Function.comp_def]; dsimp only [Value.relocate]; (try rfl)
         done)
      | (simp only [weakValidPointer_relocate relocates]
         split <;> simp_all [Value.relocate, valueOfBool])
      | (split <;> simp_all [Value.relocate])

/-- **The truth value of a relocated value is that of the value.** -/
theorem boolValue_relocate (relocates : memory.Relocates blocks relocated) (value : Value)
    (type : Clight.CType) :
    boolValue (scalarContext composites) (value.relocate blocks) type relocated =
      boolValue (scalarContext composites) value type memory := by
  unfold boolValue
  split <;> cases value <;> simp only [Value.relocate, weakValidPointer_relocate relocates]

/-- **A comparison of relocated pointers or longs is the comparison of the values**, under an
injective renumbering: same-block and validity tests agree. -/
theorem pointerCompare_relocate (relocates : memory.Relocates blocks relocated)
    (comparison : Comparison) (left right : Value) :
    pointerCompare (scalarContext composites) relocated comparison (left.relocate blocks)
        (right.relocate blocks) =
      pointerCompare (scalarContext composites) memory comparison left right := by
  cases left <;> cases right <;>
    simp only [pointerCompare, Value.relocate, weakValidPointer_relocate relocates]
  rename_i leftBlock leftOffset rightBlock rightOffset
  by_cases same : leftBlock = rightBlock
  · subst same
    simp only [ite_true]
  · have different : blocks leftBlock ≠ blocks rightBlock :=
      fun mapped => same (relocates.injective mapped)
    simp only [different, same, ite_false, scalarContext, relocates.validPointer]
    rfl

/-- The integer operations return no pointer, at either width. -/
theorem evaluateWord_relocate {W : Type} {width : Nat} [FixedWord W width] {wrap : W → Value}
    (scalar : ∀ bits, (wrap bits).relocate blocks = wrap bits) (operation : Clight.BinaryOperation)
    (signedness : Clight.Signedness) (left right : W) :
    (evaluateWord wrap operation signedness left right).map (Value.relocate blocks) =
      evaluateWord wrap operation signedness left right := by
  cases operation <;> simp only [evaluateWord, Option.map_some, Option.map_none,
    Option.map_map, Function.comp_def, valueOfBool_relocate, comparisonOfOperation, scalar]

/-- The float operations return no pointer, at either format. -/
theorem evaluateFloat_relocate {Word Model : Type} [FloatModel Model] [FloatFormat Word Model]
    [AndOp Word] [OrOp Word] [XorOp Word] [DecidableEq Word] [OfNat Word 0]
    {wrap : Word → Value} (scalar : ∀ bits, (wrap bits).relocate blocks = wrap bits)
    (operation : Clight.BinaryOperation) (left right : Word) :
    (evaluateFloat wrap operation left right).map (Value.relocate blocks) =
      evaluateFloat wrap operation left right := by
  cases operation <;> simp only [evaluateFloat, Option.map_some, Option.map_none,
    valueOfBool_relocate, comparisonOfOperation, scalar]

/-- **The usual arithmetic of relocated values is the relocated arithmetic.** -/
theorem binaryArithmetic_relocate (relocates : memory.Relocates blocks relocated)
    (operation : Clight.BinaryOperation) (left : Value) (leftType : Clight.CType) (right : Value)
    (rightType : Clight.CType) :
    binaryArithmetic (scalarContext composites) operation (left.relocate blocks) leftType
        (right.relocate blocks) rightType relocated =
      (binaryArithmetic (scalarContext composites) operation left leftType right rightType
        memory).map (Value.relocate blocks) := by
  unfold binaryArithmetic
  simp only [cast_relocate relocates]
  cases cast (scalarContext composites) left leftType
      (binaryArithmeticType (classifyBinaryArithmetic leftType rightType)) memory with
  | none => rfl
  | some convertedLeft =>
      cases cast (scalarContext composites) right rightType
          (binaryArithmeticType (classifyBinaryArithmetic leftType rightType)) memory with
      | none => rfl
      | some convertedRight =>
          simp only [Option.map_some]
          cases classifyBinaryArithmetic leftType rightType <;> cases convertedLeft <;>
            cases convertedRight <;>
            simp only [Value.relocate, Option.map_none,
              evaluateWord_relocate (wrap := Value.int) (fun _ => rfl),
              evaluateWord_relocate (wrap := Value.long) (fun _ => rfl),
              evaluateFloat_relocate (wrap := Value.float) (fun _ => rfl),
              evaluateFloat_relocate (wrap := Value.single) (fun _ => rfl)]

/-- **Pointer addition on relocated values is the relocated addition.** -/
theorem add_relocate (relocates : memory.Relocates blocks relocated) (left : Value)
    (leftType : Clight.CType) (right : Value) (rightType : Clight.CType) :
    add (scalarContext composites) (left.relocate blocks) leftType (right.relocate blocks)
        rightType relocated =
      (add (scalarContext composites) left leftType right rightType memory).map
        (Value.relocate blocks) := by
  unfold add
  split
  all_goals first
    | exact binaryArithmetic_relocate relocates _ _ _ _ _
    | (cases left <;> cases right <;> rfl)

/-- **Pointer subtraction on relocated values is the relocated subtraction**, under an
injective renumbering. -/
theorem subtract_relocate (relocates : memory.Relocates blocks relocated) (left : Value)
    (leftType : Clight.CType) (right : Value) (rightType : Clight.CType) :
    subtract (scalarContext composites) (left.relocate blocks) leftType (right.relocate blocks)
        rightType relocated =
      (subtract (scalarContext composites) left leftType right rightType memory).map
        (Value.relocate blocks) := by
  unfold subtract
  split
  · cases left <;> cases right <;> rfl
  · cases left <;> cases right <;> simp only [subtractPointers, Value.relocate, Option.map_none]
    rename_i leftBlock leftOffset rightBlock rightOffset
    by_cases same : leftBlock = rightBlock
    · subst same
      simp only [ite_true]
      split
      · cases FixedWord.div? .signed (FixedWord.sub leftOffset rightOffset) _ <;> rfl
      · rfl
    · have different : blocks leftBlock ≠ blocks rightBlock :=
        fun mapped => same (relocates.injective mapped)
      simp only [different, same, ite_false, Option.map_none]
  · cases left <;> cases right <;> rfl
  · exact binaryArithmetic_relocate relocates _ _ _ _ _

/-- **A comparison of relocated values is the comparison of the values.** -/
theorem compare_relocate (relocates : memory.Relocates blocks relocated)
    (comparison : Comparison) (left : Value) (leftType : Clight.CType) (right : Value)
    (rightType : Clight.CType) :
    compare (scalarContext composites) comparison (left.relocate blocks) leftType
        (right.relocate blocks) rightType relocated =
      (compare (scalarContext composites) comparison left leftType right rightType memory).map
        (Value.relocate blocks) := by
  unfold compare
  have pointers : ∀ first second : Value,
      (pointerCompare (scalarContext composites) relocated comparison (first.relocate blocks)
          (second.relocate blocks)).map valueOfBool =
        ((pointerCompare (scalarContext composites) memory comparison first second).map
          valueOfBool).map (Value.relocate blocks) := by
    intro first second
    rw [pointerCompare_relocate relocates, Option.map_map]
    simp only [Function.comp_def, valueOfBool_relocate]
  split
  · exact pointers left right
  · cases right <;> first | rfl | exact pointers left (.long _)
  · cases left <;> first | rfl | exact pointers (.long _) right
  · cases right <;> first | rfl | exact pointers left (.long _) | exact pointers left (.pointer _ _)
  · cases left <;>
      first | rfl | exact pointers (.long _) right | exact pointers (.pointer _ _) right
  · exact binaryArithmetic_relocate relocates _ _ _ _ _

/-- **A unary operation on a relocated value is the relocated operation.** -/
theorem unary_relocate (relocates : memory.Relocates blocks relocated)
    (operation : Clight.UnaryOperation) (value : Value) (type : Clight.CType) :
    unary (scalarContext composites) operation (value.relocate blocks) type relocated =
      (unary (scalarContext composites) operation value type memory).map
        (Value.relocate blocks) := by
  cases operation
  · simp only [unary, notBool, boolValue_relocate relocates, Option.map_map, Function.comp_def,
      valueOfBool_relocate]
  · simp only [unary, notInt]
    cases classifyNotInt type <;> cases value <;> rfl
  · simp only [unary, negative]
    cases classifyNegative type <;> cases value <;> rfl
  · simp only [unary, absFloat]
    cases classifyNegative type <;> cases value <;> rfl

/-- **A binary operation on relocated values is the relocated operation**, under an injective
renumbering. -/
theorem binary_relocate (relocates : memory.Relocates blocks relocated)
    (operation : Clight.BinaryOperation) (left : Value) (leftType : Clight.CType) (right : Value)
    (rightType : Clight.CType) :
    binary (scalarContext composites) operation (left.relocate blocks) leftType
        (right.relocate blocks) rightType relocated =
      (binary (scalarContext composites) operation left leftType right rightType memory).map
        (Value.relocate blocks) := by
  cases operation
  all_goals simp only [binary, comparisonOfOperation]
  all_goals first
    | exact add_relocate relocates _ _ _ _
    | exact subtract_relocate relocates _ _ _ _
    | exact binaryArithmetic_relocate relocates _ _ _ _ _
    | exact compare_relocate relocates _ _ _ _ _
    | (unfold shift
       split <;> cases classifyShift leftType rightType <;> cases left <;> cases right <;> first
        | rfl
        | (simp only [Option.map_map, Function.comp_def, Value.relocate]))

/-- The switch argument of a relocated value is that of the value. -/
theorem switchArgument_relocate (value : Value) (type : Clight.CType) :
    switchArgument (value.relocate blocks) type = switchArgument value type := by
  unfold switchArgument
  split <;> cases value <;> rfl

end Scalar

namespace Memory

/-- **A relocation by the identity is equality.** -/
theorem State.Relocates.eq_of_id {memory relocated : State}
    (relocates : memory.Relocates id relocated) : relocated = memory := by
  cases memory
  cases relocated
  simp only [State.mk.injEq]
  refine ⟨funext fun block => funext fun offset => ?_, funext fun block => funext fun offset => ?_,
    funext fun block => funext fun offset => ?_, relocates.nextBlock.symm⟩
  · simpa using relocates.contents block offset
  · exact relocates.currentPermission block offset
  · exact relocates.maximumPermission block offset

end Memory

namespace Global

open Memory

variable {blocks : Block → Block} {environment relocatedEnvironment : Environment}

/-- Storing zero bytes at a renumbered block keeps the relocation. -/
theorem storeZeroBytes_relocate {memory relocated : State}
    (relocates : memory.Relocates blocks relocated) {block : Block} {offset : Int} {count : Nat}
    {stored : State} (storing : storeZeroBytes memory block offset count = some stored) :
    ∃ relocatedStored,
      storeZeroBytes relocated (blocks block) offset count = some relocatedStored ∧
        stored.Relocates blocks relocatedStored := by
  induction count generalizing memory relocated offset with
  | zero =>
      cases storing
      exact ⟨relocated, rfl, relocates⟩
  | succ count inductionHypothesis =>
      simp only [storeZeroBytes] at storing ⊢
      cases zeroing : memory.store .int8Unsigned block offset (.int 0) with
      | none =>
          rw [zeroing] at storing
          cases storing
      | some zeroed =>
          rw [zeroing] at storing
          obtain ⟨relocatedZeroed, relocatedZeroing, zeroedRelocates⟩ := relocates.store zeroing
          simp only [Value.relocate] at relocatedZeroing
          rw [relocatedZeroing]
          exact inductionHypothesis zeroedRelocates storing

/-- Zero filling a renumbered block keeps the relocation. -/
theorem storeZeros_relocate {memory relocated : State}
    (relocates : memory.Relocates blocks relocated) {block : Block} {offset count : Int}
    {stored : State} (storing : storeZeros memory block offset count = some stored) :
    ∃ relocatedStored,
      storeZeros relocated (blocks block) offset count = some relocatedStored ∧
        stored.Relocates blocks relocatedStored :=
  storeZeroBytes_relocate relocates storing

/-- **Storing a global initializer at a renumbered block keeps the relocation**, when the
relocated environment holds every symbol at its renumbered block. -/
theorem storeInitData_relocate
    (symbols : ∀ identifier block, environment.findSymbol identifier = some block →
      relocatedEnvironment.findSymbol identifier = some (blocks block))
    {memory relocated : State} (relocates : memory.Relocates blocks relocated) {block : Block}
    {offset : Int} {initializer : Clight.InitData} {stored : State}
    (storing : storeInitData environment memory block offset initializer = some stored) :
    ∃ relocatedStored,
      storeInitData relocatedEnvironment relocated (blocks block) offset initializer =
          some relocatedStored ∧
        stored.Relocates blocks relocatedStored := by
  cases initializer with
  | space =>
      cases storing
      exact ⟨relocated, rfl, relocates⟩
  | addressOf identifier pointerOffset =>
      simp only [storeInitData] at storing ⊢
      cases found : environment.findSymbol identifier with
      | none =>
          rw [found] at storing
          cases storing
      | some target =>
          rw [found] at storing
          rw [symbols identifier target found]
          exact relocates.store storing
  | int8 => exact relocates.store storing
  | int16 => exact relocates.store storing
  | int32 => exact relocates.store storing
  | int64 => exact relocates.store storing
  | float32 => exact relocates.store storing
  | float64 => exact relocates.store storing

/-- Storing an initializer list at a renumbered block keeps the relocation. -/
theorem storeInitDataList_relocate
    (symbols : ∀ identifier block, environment.findSymbol identifier = some block →
      relocatedEnvironment.findSymbol identifier = some (blocks block))
    {block : Block} (initializers : List Clight.InitData) :
    ∀ {memory relocated : State} {offset : Int} {stored : State},
      memory.Relocates blocks relocated →
        storeInitDataList environment block memory offset initializers = some stored →
          ∃ relocatedStored,
            storeInitDataList relocatedEnvironment (blocks block) relocated offset
                initializers = some relocatedStored ∧
              stored.Relocates blocks relocatedStored := by
  induction initializers with
  | nil =>
      intro memory relocated offset stored relocates storing
      cases storing
      exact ⟨relocated, rfl, relocates⟩
  | cons initializer rest inductionHypothesis =>
      intro memory relocated offset stored relocates storing
      simp only [storeInitDataList] at storing ⊢
      cases storingFirst : storeInitData environment memory block offset initializer with
      | none =>
          rw [storingFirst] at storing
          cases storing
      | some first =>
          rw [storingFirst] at storing
          obtain ⟨relocatedFirst, relocatedStoring, firstRelocates⟩ :=
            storeInitData_relocate symbols relocates storingFirst
          rw [relocatedStoring]
          exact inductionHypothesis firstRelocates storing

/-- **Allocating and initializing one global keeps the relocation**, when the relocated
environment holds every symbol at its renumbered block. -/
theorem allocateGlobal_relocate
    (symbols : ∀ identifier block, environment.findSymbol identifier = some block →
      relocatedEnvironment.findSymbol identifier = some (blocks block))
    {memory relocated : State} (relocates : memory.Relocates blocks relocated)
    {entry : Clight.Ident × Clight.GlobDef} {allocated : State}
    (allocating : allocateGlobal environment memory entry = some allocated) :
    ∃ relocatedAllocated,
      allocateGlobal relocatedEnvironment relocated entry = some relocatedAllocated ∧
        allocated.Relocates blocks relocatedAllocated := by
  rcases entry with ⟨identifier, definition⟩
  cases definition with
  | function function =>
      obtain ⟨blockEq, allocatedRelocates⟩ := relocates.allocate 0 1
      cases allocationEquation : memory.allocate 0 1 with
      | mk afterAllocation block =>
          cases relocatedEquation : relocated.allocate 0 1 with
          | mk relocatedAfter relocatedBlock =>
              rw [allocationEquation, relocatedEquation] at allocatedRelocates blockEq
              dsimp only at allocatedRelocates blockEq
              subst blockEq
              simp only [allocateGlobal, allocationEquation] at allocating
              simp only [allocateGlobal, relocatedEquation]
              exact allocatedRelocates.dropPermission allocating
  | «variable» globalVariable =>
      obtain ⟨blockEq, allocatedRelocates⟩ :=
        relocates.allocate 0 (initDataListSize globalVariable.initializers)
      cases allocationEquation :
          memory.allocate 0 (initDataListSize globalVariable.initializers) with
      | mk afterAllocation block =>
          cases relocatedEquation :
              relocated.allocate 0 (initDataListSize globalVariable.initializers) with
          | mk relocatedAfter relocatedBlock =>
              rw [allocationEquation, relocatedEquation] at allocatedRelocates blockEq
              dsimp only at allocatedRelocates blockEq
              subst blockEq
              cases zeroedEquation : storeZeros afterAllocation block 0
                  (initDataListSize globalVariable.initializers) with
              | none =>
                  simp [allocateGlobal, allocationEquation, zeroedEquation] at allocating
              | some zeroed =>
                  cases initializedEquation : storeInitDataList environment block zeroed 0
                      globalVariable.initializers with
                  | none =>
                      simp [allocateGlobal, allocationEquation, zeroedEquation,
                        initializedEquation] at allocating
                  | some initialized =>
                      simp only [allocateGlobal, allocationEquation, zeroedEquation,
                        initializedEquation] at allocating
                      obtain ⟨relocatedZeroed, relocatedZeroing, zeroedRelocates⟩ :=
                        storeZeros_relocate allocatedRelocates zeroedEquation
                      obtain ⟨relocatedInitialized, relocatedInitializing,
                          initializedRelocates⟩ :=
                        storeInitDataList_relocate symbols _ zeroedRelocates initializedEquation
                      obtain ⟨relocatedDropped, relocatedDropping, droppedRelocates⟩ :=
                        initializedRelocates.dropPermission allocating
                      refine ⟨relocatedDropped, ?_, droppedRelocates⟩
                      simp only [allocateGlobal, relocatedEquation, relocatedZeroing,
                        relocatedInitializing, relocatedDropping]

/-- **Allocating and initializing a list of globals keeps the relocation**, when the relocated
environment holds every symbol at its renumbered block. -/
theorem allocateGlobals_relocate
    (symbols : ∀ identifier block, environment.findSymbol identifier = some block →
      relocatedEnvironment.findSymbol identifier = some (blocks block))
    (definitions : List (Clight.Ident × Clight.GlobDef)) :
    ∀ {memory relocated allocated : State},
      memory.Relocates blocks relocated →
        allocateGlobals environment memory definitions = some allocated →
          ∃ relocatedAllocated,
            allocateGlobals relocatedEnvironment relocated definitions =
                some relocatedAllocated ∧
              allocated.Relocates blocks relocatedAllocated := by
  induction definitions with
  | nil =>
      intro memory relocated allocated relocates allocating
      cases allocating
      exact ⟨relocated, rfl, relocates⟩
  | cons entry rest inductionHypothesis =>
      intro memory relocated allocated relocates allocating
      simp only [allocateGlobals] at allocating ⊢
      cases allocatingFirst : allocateGlobal environment memory entry with
      | none =>
          rw [allocatingFirst] at allocating
          cases allocating
      | some first =>
          rw [allocatingFirst] at allocating
          obtain ⟨relocatedFirst, relocatedAllocating, firstRelocates⟩ :=
            allocateGlobal_relocate symbols relocates allocatingFirst
          rw [relocatedAllocating]
          exact inductionHypothesis firstRelocates allocating

end Global

namespace Memory

variable {blocks : Block → Block} {memory relocated : State}

/-- A typed load through a pointer at a renumbered block is the relocated load. -/
theorem State.Relocates.loadPointer (relocates : memory.Relocates blocks relocated)
    (chunk : Clight.MemoryChunk) (block : Block) (offset : Offset) :
    relocated.loadPointer chunk (blocks block) offset =
      (memory.loadPointer chunk block offset).map (Value.relocate blocks) := by
  unfold State.loadPointer
  split
  · exact relocates.load chunk block _
  · rfl

/-- **A dereference at a renumbered block is the relocated dereference.** -/
theorem dereferenceLocation_relocate (relocates : memory.Relocates blocks relocated)
    (type : Clight.CType) (block : Block) (offset : Offset) (bitfield : Bitfield) :
    dereferenceLocation type relocated (blocks block) offset bitfield =
      (dereferenceLocation type memory block offset bitfield).map (Value.relocate blocks) := by
  unfold dereferenceLocation
  cases bitfield with
  | full =>
      dsimp only
      split
      · exact relocates.loadPointer _ _ _
      · rfl
      · rfl
      · rfl
  | bits size signedness position width =>
      dsimp only
      split
      · split
        · rw [relocates.loadPointer]
          cases memory.loadPointer (bitfieldCarrierChunk size) block offset with
          | none => rfl
          | some value => cases value <;> rfl
        · rfl
      · rfl

/-- A typed store through a pointer at a renumbered block of a relocated value is the relocated
store. -/
theorem State.Relocates.storePointer (relocates : memory.Relocates blocks relocated)
    {chunk : Clight.MemoryChunk} {block : Block} {offset : Offset} {value : Value}
    {stored : State} (storing : memory.storePointer chunk block offset value = some stored) :
    ∃ relocatedStored,
      relocated.storePointer chunk (blocks block) offset (value.relocate blocks) =
          some relocatedStored ∧
        stored.Relocates blocks relocatedStored := by
  unfold State.storePointer at storing ⊢
  split at storing
  · next fits =>
      simp only [fits, ↓reduceIte]
      exact relocates.store storing
  · cases storing

/-- **An assignment at a renumbered location of a relocated value is the relocated
assignment.** -/
theorem assignLocation_relocate (relocates : memory.Relocates blocks relocated)
    {composites : CompositeEnvironment} {type : Clight.CType} {block : Block} {offset : Offset}
    {bitfield : Bitfield} {value : Value} {assigned : State}
    (assigning : assignLocation composites type memory block offset bitfield value =
      some assigned) :
    ∃ relocatedAssigned,
      assignLocation composites type relocated (blocks block) offset bitfield
          (value.relocate blocks) = some relocatedAssigned ∧
        assigned.Relocates blocks relocatedAssigned := by
  unfold assignLocation at assigning ⊢
  cases bitfield with
  | full =>
      dsimp only at assigning ⊢
      split at assigning
      · exact relocates.storePointer assigning
      · cases value with
        | pointer sourceBlock sourceOffset =>
            dsimp only [Value.relocate] at assigning ⊢
            have disjoint : sameOrDisjoint (blocks block) (blocks sourceBlock) =
                sameOrDisjoint block sourceBlock := by
              funext destinationOffset sourceOffset size
              simp only [sameOrDisjoint, ne_eq, relocates.injective.eq_iff]
            rw [disjoint]
            split at assigning
            · next valid =>
                simp only [valid, ↓reduceIte]
                rw [relocates.loadBytes]
                cases loaded : memory.loadBytes sourceBlock _ _ with
                | none => rw [loaded] at assigning; cases assigning
                | some cells =>
                    rw [loaded] at assigning
                    exact relocates.storeBytes assigning
            · cases assigning
        | _ => cases assigning
      · cases assigning
      · cases assigning
  | bits size signedness position width =>
      dsimp only at assigning ⊢
      cases type <;> cases value <;> dsimp only [Value.relocate] at assigning ⊢ <;>
        (try cases assigning)
      split at assigning
      · next valid =>
          simp only [valid, ↓reduceIte]
          rw [relocates.loadPointer]
          cases loaded : memory.loadPointer (bitfieldCarrierChunk size) block offset with
          | none => rw [loaded] at assigning; cases assigning
          | some carrier =>
              rw [loaded] at assigning
              cases carrier with
              | int carrier => exact relocates.storePointer assigning
              | _ => cases assigning
      · cases assigning

end Memory

/-- The data under which a Clight evaluation in the model of `program` moves along the block
renumbering `blocks` and the renaming `names` of the local names into the model of `program'`: the
two programs have one composite environment, `program'` holds every symbol of `program` at its
renumbered block, under a name that `names` leaves alone, and the local variables, the temporaries
and the memory are renumbered by `blocks`, the variables and temporaries under their new names
(instance: `EvalRelocation.refl`). -/
structure EvalRelocation (blocks : Block → Block) (names : Clight.Renaming)
    (program program' : CheckedProgram)
    (locals relocatedLocals : ClightSemantics.LocalEnvironmentData Block)
    (temps relocatedTemps : Clight.Ident → Option Value) (memory relocated : Memory.State) :
    Prop where
  composites : program'.composites = program.composites
  symbols : ∀ identifier block,
    (Global.ofProgram program.input).findSymbol identifier = some block →
      (Global.ofProgram program'.input).findSymbol (names.to identifier) = some (blocks block)
  locals : ∀ identifier,
    relocatedLocals (names.to identifier) =
      (locals identifier).map fun binding => (blocks binding.1, binding.2)
  temps : ∀ identifier,
    relocatedTemps (names.to identifier) = (temps identifier).map (Value.relocate blocks)
  memory : memory.Relocates blocks relocated

/-- The identity renumbering and renaming relate every program, environment and memory to itself. -/
theorem EvalRelocation.refl (program : CheckedProgram)
    (locals : ClightSemantics.LocalEnvironmentData Block) (temps : Clight.Ident → Option Value)
    (memory : Memory.State) : EvalRelocation id .refl program program locals locals temps temps
      memory memory where
  composites := rfl
  symbols _ _ found := found
  locals identifier := by
    show locals identifier = _
    cases locals identifier <;> rfl
  temps identifier := by
    show temps identifier = _
    cases temps identifier <;> simp [Value.relocate_id]
  memory := Memory.State.Relocates.refl memory

open ClightSemantics in
/-- **A renamed Clight r-value evaluates under relocation to the relocated value**: in the model of
`program'`, with the renumbered environments and memory. -/
theorem EvalRelocation.expr {blocks : Block → Block} {names : Clight.Renaming}
    {program program' : CheckedProgram}
    {runtime runtime' : Runtime.Interface} {locals relocatedLocals : LocalEnvironmentData Block}
    {temps relocatedTemps : Clight.Ident → Option Value} {memory relocated : Memory.State}
    (relocation : EvalRelocation blocks names program program' locals relocatedLocals temps
      relocatedTemps memory relocated)
    {expression : Clight.Expr} {value : Value}
    (evaluation : EvalExpr (clightModel program runtime) locals temps memory expression value) :
    EvalExpr (clightModel program' runtime') relocatedLocals relocatedTemps relocated
      (expression.renameLocals names) (Value.relocate blocks value) := by
  change (clightModel program runtime).Value at value
  obtain ⟨input', composites', check'⟩ := program'
  obtain ⟨composites, symbols, localsMap, tempsMap, relocates⟩ := relocation
  subst composites
  induction evaluation using EvalExpr.rec
    (motive_2 := fun expression (block : (clightModel program runtime).Block)
      (offset : (clightModel program runtime).Offset)
      (bitfield : (clightModel program runtime).Bitfield) _ =>
      EvalLValue (clightModel ⟨input', program.composites, check'⟩ runtime') relocatedLocals
        relocatedTemps relocated (expression.renameLocals names) (blocks block) offset bitfield) with
  | constInt => exact .constInt
  | constFloat => exact .constFloat
  | constSingle => exact .constSingle
  | constLong => exact .constLong
  | temp found => exact .temp (by rw [tempsMap, found]; rfl)
  | addressOf _ location => exact .addressOf location
  | unary _ operation result =>
      refine .unary result ?_
      rw [Clight.Expr.typeOf_renameLocals]
      show Scalar.unary _ _ _ _ _ = _
      exact (Scalar.unary_relocate relocates _ _ _).trans (congrArg (Option.map _) operation)
  | binary _ _ operation left right =>
      refine .binary left right ?_
      rw [Clight.Expr.typeOf_renameLocals, Clight.Expr.typeOf_renameLocals]
      show Scalar.binary _ _ _ _ _ _ _ = _
      exact (Scalar.binary_relocate relocates _ _ _ _ _).trans (congrArg (Option.map _) operation)
  | cast _ operation result =>
      refine .cast result ?_
      rw [Clight.Expr.typeOf_renameLocals]
      show Scalar.cast _ _ _ _ _ = _
      exact (Scalar.cast_relocate relocates _ _ _).trans (congrArg (Option.map _) operation)
  | sizeOf => exact .sizeOf
  | alignOf => exact .alignOf
  | lvalue _ dereferencing location =>
      refine .lvalue location ?_
      rw [Clight.Expr.typeOf_renameLocals]
      show Memory.dereferenceLocation _ _ _ _ _ = _
      exact (Memory.dereferenceLocation_relocate relocates _ _ _ _).trans
        (congrArg (Option.map _) dereferencing)
  | «local» found => exact .local (by rw [localsMap, found]; rfl)
  | global absent found => exact .global (by rw [localsMap, absent]; rfl) (symbols _ _ found)
  | dereference _ pointer => exact .dereference pointer
  | structField _ type field pointer =>
      exact .structField pointer ((Clight.Expr.typeOf_renameLocals ..).trans type) field
  | unionField _ type field pointer =>
      exact .unionField pointer ((Clight.Expr.typeOf_renameLocals ..).trans type) field

open ClightSemantics in
/-- **A renamed Clight l-value evaluates under relocation to the renumbered location.** -/
theorem EvalRelocation.lvalue {blocks : Block → Block} {names : Clight.Renaming}
    {program program' : CheckedProgram}
    {runtime runtime' : Runtime.Interface} {locals relocatedLocals : LocalEnvironmentData Block}
    {temps relocatedTemps : Clight.Ident → Option Value} {memory relocated : Memory.State}
    (relocation : EvalRelocation blocks names program program' locals relocatedLocals temps
      relocatedTemps memory relocated)
    {expression : Clight.Expr} {block : Block} {offset : Offset} {bitfield : Bitfield}
    (evaluation : EvalLValue (clightModel program runtime) locals temps memory expression block
      offset bitfield) :
    EvalLValue (clightModel program' runtime') relocatedLocals relocatedTemps relocated
      (expression.renameLocals names) (blocks block) offset bitfield := by
  have pointers : ∀ {expression block offset},
      EvalExpr (clightModel program runtime) locals temps memory expression
          (Value.pointer block offset) →
        EvalExpr (clightModel program' runtime') relocatedLocals relocatedTemps relocated
          (expression.renameLocals names) (Value.pointer (blocks block) offset) := fun evaluation =>
    relocation.expr evaluation
  change (clightModel program runtime).Block at block
  change (clightModel program runtime).Offset at offset
  change (clightModel program runtime).Bitfield at bitfield
  obtain ⟨input', composites', check'⟩ := program'
  obtain ⟨composites, symbols, localsMap, _, _⟩ := relocation
  subst composites
  cases evaluation with
  | «local» found => exact .local (by rw [localsMap, found]; rfl)
  | global absent found => exact .global (by rw [localsMap, absent]; rfl) (symbols _ _ found)
  | dereference pointer => exact .dereference (pointers pointer)
  | structField pointer type field =>
      exact .structField (pointers pointer) ((Clight.Expr.typeOf_renameLocals ..).trans type) field
  | unionField pointer type field =>
      exact .unionField (pointers pointer) ((Clight.Expr.typeOf_renameLocals ..).trans type) field

open ClightSemantics in
/-- **Renamed call arguments evaluate under relocation to the relocated values.** -/
theorem EvalRelocation.exprList {blocks : Block → Block} {names : Clight.Renaming}
    {program program' : CheckedProgram}
    {runtime runtime' : Runtime.Interface} {locals relocatedLocals : LocalEnvironmentData Block}
    {temps relocatedTemps : Clight.Ident → Option Value} {memory relocated : Memory.State}
    (relocation : EvalRelocation blocks names program program' locals relocatedLocals temps
      relocatedTemps memory relocated)
    {expressions : List Clight.Expr} {types : List Clight.CType} {values : List Value}
    (evaluation : EvalExprList (clightModel program runtime) locals temps memory expressions types
      values) :
    EvalExprList (clightModel program' runtime') relocatedLocals relocatedTemps relocated
      (expressions.map (Clight.Expr.renameLocals names)) types (values.map (Value.relocate blocks)) := by
  change List (clightModel program runtime).Value at values
  induction evaluation with
  | nil => exact .nil
  | cons evaluated casting _ rest =>
      refine .cons (relocation.expr evaluated) ?_ rest
      have composites : (clightModel program' runtime').cast =
          (clightModel program runtime).cast := by
        show Scalar.cast (Memory.scalarContext program'.composites) =
          Scalar.cast (Memory.scalarContext program.composites)
        rw [relocation.composites]
      rw [composites, Clight.Expr.typeOf_renameLocals]
      exact (Scalar.cast_relocate relocation.memory _ _ _).trans
        (congrArg (Option.map _) casting)

open ClightSemantics

/-- Two frames of local variables and temporaries related by the block renumbering `blocks` and the
renaming `names`: each local variable is bound under its new name to the renumbered block with the
same type, and each temporary holds the relocated value under its new name (instance:
`FrameRelocation.refl`). -/
structure FrameRelocation (blocks : Block → Block) (names : Clight.Renaming)
    (locals relocatedLocals : LocalEnvironmentData Block)
    (temps relocatedTemps : Clight.Ident → Option Value) : Prop where
  locals : ∀ identifier,
    relocatedLocals (names.to identifier) =
      (locals identifier).map fun binding => (blocks binding.1, binding.2)
  temps : ∀ identifier,
    relocatedTemps (names.to identifier) = (temps identifier).map (Value.relocate blocks)

/-- The identity renumbering and renaming relate every frame to itself. -/
theorem FrameRelocation.refl (locals : LocalEnvironmentData Block)
    (temps : Clight.Ident → Option Value) :
    FrameRelocation id .refl locals locals temps temps where
  locals identifier := by
    show locals identifier = _
    cases locals identifier <;> rfl
  temps identifier := by
    show temps identifier = _
    cases temps identifier <;> simp [Value.relocate_id]

variable {blocks : Block → Block} {names : Clight.Renaming}
  {locals relocatedLocals : LocalEnvironmentData Block}
  {temps relocatedTemps : Clight.Ident → Option Value}

/-- The local variables of a relocated frame are those of the frame at the renumbered blocks, under
their new names. They are listed in the order of the new names. -/
theorem FrameRelocation.elements
    (frame : FrameRelocation blocks names locals relocatedLocals temps relocatedTemps) :
    relocatedLocals.elements.Perm
      (locals.elements.map fun entry =>
        (names.to entry.1, blocks entry.2.1, entry.2.2)) := by
  have distinct : ∀ {entries : List (Clight.Ident × Block × Clight.CType)},
      entries.Pairwise (fun left right => left.1.toNat < right.1.toNat) →
        entries.Pairwise fun left right => left.1 ≠ right.1 :=
    fun ordered => ordered.imp fun less same => absurd less (by rw [same]; exact Nat.lt_irrefl _)
  refine (List.perm_ext_iff_of_nodup
    ((distinct relocatedLocals.elementsOrdered).imp fun other same =>
      other (congrArg Prod.fst same))
    (List.pairwise_map.mpr ((distinct locals.elementsOrdered).imp fun other same =>
      other (names.to_inj.mp (congrArg Prod.fst same))))).mpr ?_
  rintro ⟨identifier, block, type⟩
  rw [relocatedLocals.elementsLookup, List.mem_map]
  have located := frame.locals (names.of identifier)
  rw [names.to_of] at located
  show relocatedLocals identifier = _ ↔ _
  rw [located]
  constructor
  · intro found
    obtain ⟨⟨originalBlock, originalType⟩, present, same⟩ := Option.map_eq_some_iff.mp found
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨(names.of identifier, originalBlock, originalType),
      (locals.elementsLookup _ _).mpr present, by rw [names.to_of]⟩
  · rintro ⟨⟨name, originalBlock, originalType⟩, member, same⟩
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    show (locals.lookup (names.of (names.to name))).map _ = _
    rw [names.of_to, (locals.elementsLookup _ _).mp member]
    rfl

/-- The local blocks freed at a return from a relocated frame are the renumbered blocks, in the order
of the new names. -/
theorem FrameRelocation.blocksOfLocals
    (frame : FrameRelocation blocks names locals relocatedLocals temps relocatedTemps)
    (composites : CompositeEnvironment) :
    (blocksOfLocals composites relocatedLocals).Perm
      ((blocksOfLocals composites locals).map fun range => (blocks range.1, range.2)) := by
  rw [Concrete.blocksOfLocals, Concrete.blocksOfLocals, List.map_map]
  refine (frame.elements.map _).trans (.of_eq ?_)
  rw [List.map_map]
  rfl

/-- Setting a temporary to a value, and its new name to the relocated value, keeps two frames
related. -/
theorem FrameRelocation.set
    (frame : FrameRelocation blocks names locals relocatedLocals temps relocatedTemps)
    (identifier : Clight.Ident) (value : Value) :
    FrameRelocation blocks names locals relocatedLocals
      (fun query => if query = identifier then some value else temps query)
      (fun query => if query = names.to identifier then some (value.relocate blocks)
        else relocatedTemps query) where
  locals := frame.locals
  temps query := by
    by_cases same : query = identifier
    · simp [same]
    · simp only [same, names.to_inj, ↓reduceIte]
      exact frame.temps query

/-- Two continuations related by the block renumbering `blocks`: the statements of the second are
those of the first with the local names renamed, for the frame that runs by the index, and for each
caller frame by a renaming of `renamings`. The caller frames are related. -/
inductive ContinuationRelocation (blocks : Block → Block) (renamings : Clight.Renaming → Prop)
    (program program' : CheckedProgram) (runtime : Runtime.Interface) :
    Clight.Renaming → Continuation (clightModel program runtime) →
      Continuation (clightModel program' runtime) → Prop where
  | stop (names : Clight.Renaming) :
      ContinuationRelocation blocks renamings program program' runtime names .stop .stop
  | sequence {names : Clight.Renaming} (next : Clight.Statement)
      {continuation relocatedContinuation}
      (rest : ContinuationRelocation blocks renamings program program' runtime names continuation
        relocatedContinuation) :
      ContinuationRelocation blocks renamings program program' runtime names
        (.sequence next continuation) (.sequence (next.renameLocals names) relocatedContinuation)
  | loopBody {names : Clight.Renaming} (body increment : Clight.Statement)
      {continuation relocatedContinuation}
      (rest : ContinuationRelocation blocks renamings program program' runtime names continuation
        relocatedContinuation) :
      ContinuationRelocation blocks renamings program program' runtime names
        (.loopBody body increment continuation)
        (.loopBody (body.renameLocals names) (increment.renameLocals names) relocatedContinuation)
  | loopIncrement {names : Clight.Renaming} (body increment : Clight.Statement)
      {continuation relocatedContinuation}
      (rest : ContinuationRelocation blocks renamings program program' runtime names continuation
        relocatedContinuation) :
      ContinuationRelocation blocks renamings program program' runtime names
        (.loopIncrement body increment continuation)
        (.loopIncrement (body.renameLocals names) (increment.renameLocals names) relocatedContinuation)
  | switch {names : Clight.Renaming} {continuation relocatedContinuation}
      (rest : ContinuationRelocation blocks renamings program program' runtime names continuation
        relocatedContinuation) :
      ContinuationRelocation blocks renamings program program' runtime names (.switch continuation)
        (.switch relocatedContinuation)
  | call (names : Clight.Renaming) {callerNames : Clight.Renaming}
      (allowed : renamings callerNames) (result : Option Clight.Ident) (function : Clight.Function)
      {locals relocatedLocals : LocalEnvironmentData Block}
      {temps relocatedTemps : Clight.Ident → Option Value} {continuation relocatedContinuation}
      (frame : FrameRelocation blocks callerNames locals relocatedLocals temps relocatedTemps)
      (rest : ContinuationRelocation blocks renamings program program' runtime callerNames
        continuation relocatedContinuation) :
      ContinuationRelocation blocks renamings program program' runtime names
        (.call result function locals temps continuation)
        (.call (result.map callerNames.to) (function.renameLocals callerNames) relocatedLocals
          relocatedTemps relocatedContinuation)

variable {renamings : Clight.Renaming → Prop} {program program' : CheckedProgram}
  {runtime : Runtime.Interface}

/-- Related continuations have related call continuations, under every renaming for the frame that
runs: a call continuation has only caller frames. -/
theorem ContinuationRelocation.callContinuation
    {continuation : Continuation (clightModel program runtime)}
    {relocatedContinuation : Continuation (clightModel program' runtime)}
    (related : ContinuationRelocation blocks renamings program program' runtime names continuation
      relocatedContinuation) (current : Clight.Renaming) :
    ContinuationRelocation blocks renamings program program' runtime current
      continuation.callContinuation relocatedContinuation.callContinuation := by
  induction related with
  | stop => exact .stop _
  | sequence _ _ inductionHypothesis => exact inductionHypothesis
  | loopBody _ _ _ inductionHypothesis => exact inductionHypothesis
  | loopIncrement _ _ _ inductionHypothesis => exact inductionHypothesis
  | switch _ inductionHypothesis => exact inductionHypothesis
  | call _ allowed result function frame rest => exact .call _ allowed result function frame rest

/-- A continuation related to a call continuation is a call continuation. -/
theorem ContinuationRelocation.isCall
    {continuation : Continuation (clightModel program runtime)}
    {relocatedContinuation : Continuation (clightModel program' runtime)}
    (related : ContinuationRelocation blocks renamings program program' runtime names continuation
      relocatedContinuation) (call : continuation.IsCall) : relocatedContinuation.IsCall := by
  cases related <;> first | exact trivial | exact call.elim

/-- The statement sequence of renamed `switch` cases is the renamed sequence. -/
theorem sequenceOfLabeledStatements_renameLocals (names : Clight.Renaming) :
    ∀ statements : Clight.LabeledStatements,
      sequenceOfLabeledStatements (statements.renameLocals names) =
        (sequenceOfLabeledStatements statements).renameLocals names
  | .nil => rfl
  | .cons _ statement tail =>
      congrArg (Clight.Statement.sequence (statement.renameLocals names))
        (sequenceOfLabeledStatements_renameLocals names tail)

/-- A `switch` selects from renamed cases the renamed cases. -/
theorem selectSwitch_renameLocals (names : Clight.Renaming) (value : Int)
    (statements : Clight.LabeledStatements) :
    selectSwitch value (statements.renameLocals names) =
      (selectSwitch value statements).renameLocals names := by
  have default : ∀ statements : Clight.LabeledStatements,
      selectSwitchDefault (statements.renameLocals names) =
        (selectSwitchDefault statements).renameLocals names := fun statements => by
    induction statements using Clight.LabeledStatements.rec (motive_1 := fun _ => True) with
    | nil => rfl
    | cons label _ tail _ inductionHypothesis =>
        cases label with
        | none => rfl
        | some => exact inductionHypothesis
    | _ => trivial
  have case : ∀ statements : Clight.LabeledStatements,
      selectSwitchCase value (statements.renameLocals names) =
        (selectSwitchCase value statements).map (Clight.LabeledStatements.renameLocals names) :=
    fun statements => by
      induction statements using Clight.LabeledStatements.rec (motive_1 := fun _ => True) with
      | nil => rfl
      | cons label _ tail _ inductionHypothesis =>
          cases label with
          | none => exact inductionHypothesis
          | some candidate =>
              show (if candidate = value then _ else _) =
                Option.map _ (if candidate = value then _ else _)
              by_cases same : candidate = value
              · simp only [same, ↓reduceIte]
                rfl
              · simp only [same, ↓reduceIte]
                exact inductionHypothesis
      | _ => trivial
  unfold selectSwitch
  rw [case]
  cases selectSwitchCase value statements with
  | none => exact default statements
  | some => rfl

/-- A label search in a renamed statement under related continuations finds the renamed statement
under related continuations. -/
def LabelRelocation (blocks : Block → Block) (renamings : Clight.Renaming → Prop)
    (program program' : CheckedProgram) (runtime : Runtime.Interface) (names : Clight.Renaming) :
    Option (Clight.Statement × Continuation (clightModel program runtime)) →
      Option (Clight.Statement × Continuation (clightModel program' runtime)) → Prop
  | none, none => True
  | some found, some relocatedFound => found.1.renameLocals names = relocatedFound.1 ∧
      ContinuationRelocation blocks renamings program program' runtime names found.2
        relocatedFound.2
  | _, _ => False

mutual

/-- **The search of a renamed label in a renamed statement under related continuations finds the
renamed statement under related continuations.** -/
theorem findLabel_relocate (label : Clight.Ident) :
    (statement : Clight.Statement) → {continuation : Continuation (clightModel program runtime)} →
      {relocatedContinuation : Continuation (clightModel program' runtime)} →
      ContinuationRelocation blocks renamings program program' runtime names continuation
        relocatedContinuation →
      LabelRelocation blocks renamings program program' runtime names
        (findLabel label statement continuation)
        (findLabel (names.to label) (statement.renameLocals names) relocatedContinuation)
  | .sequence first second, _, _, related => by
      rw [Clight.Statement.renameLocals, findLabel, findLabel]
      have firstFound := findLabel_relocate label first (.sequence second related)
      revert firstFound
      cases findLabel label first (Continuation.sequence second _) <;>
        cases findLabel (names.to label) (first.renameLocals names)
          (Continuation.sequence (second.renameLocals names) _) <;>
        intro firstFound
      · exact findLabel_relocate label second related
      · exact firstFound.elim
      · exact firstFound.elim
      · exact firstFound
  | .ifThenElse _ thenBranch elseBranch, _, _, related => by
      rw [Clight.Statement.renameLocals, findLabel, findLabel]
      have thenFound := findLabel_relocate label thenBranch related
      revert thenFound
      cases findLabel label thenBranch _ <;>
        cases findLabel (names.to label) (thenBranch.renameLocals names) _ <;>
        intro thenFound
      · exact findLabel_relocate label elseBranch related
      · exact thenFound.elim
      · exact thenFound.elim
      · exact thenFound
  | .loop body increment, _, _, related => by
      rw [Clight.Statement.renameLocals, findLabel, findLabel]
      have bodyFound := findLabel_relocate label body (.loopBody body increment related)
      revert bodyFound
      cases findLabel label body (Continuation.loopBody body increment _) <;>
        cases findLabel (names.to label) (body.renameLocals names)
          (Continuation.loopBody (body.renameLocals names) (increment.renameLocals names) _) <;>
        intro bodyFound
      · exact findLabel_relocate label increment (.loopIncrement body increment related)
      · exact bodyFound.elim
      · exact bodyFound.elim
      · exact bodyFound
  | .switch _ statements, _, _, related => by
      rw [Clight.Statement.renameLocals, findLabel, findLabel]
      exact findLabelInLabeled_relocate label statements (.switch related)
  | .label candidate body, _, _, related => by
      rw [Clight.Statement.renameLocals, findLabel, findLabel]
      by_cases same : candidate = label
      · simp only [same, ↓reduceIte]
        exact ⟨rfl, related⟩
      · simp only [same, names.to_inj, ↓reduceIte]
        exact findLabel_relocate label body related
  | .skip, _, _, _ => trivial
  | .assign _ _, _, _, _ => trivial
  | .setTemp _ _, _, _, _ => trivial
  | .call _ _ _, _, _, _ => trivial
  | .builtin _ _ _ _, _, _, _ => trivial
  | .break, _, _, _ => trivial
  | .continue, _, _, _ => trivial
  | .return _, _, _, _ => trivial
  | .goto _, _, _, _ => trivial

/-- `findLabel_relocate` for the alternatives of a `switch`. -/
theorem findLabelInLabeled_relocate (label : Clight.Ident) :
    (statements : Clight.LabeledStatements) →
      {continuation : Continuation (clightModel program runtime)} →
      {relocatedContinuation : Continuation (clightModel program' runtime)} →
      ContinuationRelocation blocks renamings program program' runtime names continuation
        relocatedContinuation →
      LabelRelocation blocks renamings program program' runtime names
        (findLabelInLabeled label statements continuation)
        (findLabelInLabeled (names.to label) (statements.renameLocals names) relocatedContinuation)
  | .nil, _, _, _ => trivial
  | .cons _ statement tail, _, _, related => by
      rw [Clight.LabeledStatements.renameLocals, findLabelInLabeled, findLabelInLabeled,
        sequenceOfLabeledStatements_renameLocals]
      have found := findLabel_relocate label statement
        (.sequence (sequenceOfLabeledStatements tail) related)
      revert found
      cases findLabel label statement
          (Continuation.sequence (sequenceOfLabeledStatements tail) _) <;>
        cases findLabel (names.to label) (statement.renameLocals names)
          (Continuation.sequence ((sequenceOfLabeledStatements tail).renameLocals names) _) <;>
        intro found
      · exact findLabelInLabeled_relocate label tail related
      · exact found.elim
      · exact found.elim
      · exact found

end

/-- A label found under related continuations is found, under a related continuation, in the
relocated search. -/
theorem LabelRelocation.of_some
    {found : Option (Clight.Statement × Continuation (clightModel program runtime))}
    {relocatedFound : Option (Clight.Statement × Continuation (clightModel program' runtime))}
    (related : LabelRelocation blocks renamings program program' runtime names found relocatedFound)
    {statement : Clight.Statement} {continuation : Continuation (clightModel program runtime)}
    (located : found = some (statement, continuation)) :
    ∃ relocatedContinuation,
      relocatedFound = some (statement.renameLocals names, relocatedContinuation) ∧
        ContinuationRelocation blocks renamings program program' runtime names continuation
          relocatedContinuation := by
  subst located
  cases relocatedFound with
  | none => exact related.elim
  | some relocatedFound =>
      obtain ⟨statement', continuation'⟩ := relocatedFound
      obtain ⟨same, rest⟩ := related
      dsimp only at same rest
      subst same
      exact ⟨continuation', rfl, rest⟩

/-- Setting an optional temporary to a value, and its new name to the relocated value, keeps two
frames related. -/
theorem FrameRelocation.setOptionalTemp
    (frame : FrameRelocation blocks names locals relocatedLocals temps relocatedTemps)
    (result : Option Clight.Ident) (value : Value) :
    FrameRelocation blocks names locals relocatedLocals
      (setOptionalTemp (model := clightModel program runtime) result value temps)
      (setOptionalTemp (model := clightModel program' runtime) (result.map names.to)
        (value.relocate blocks) relocatedTemps) := by
  cases result with
  | none => exact frame
  | some identifier => exact frame.set identifier value

/-- Two Clight states related by the block renumbering `blocks`: the same control point of a function
and of the function with its local names renamed by a member of `renamings`, related frames and
continuations, relocated values and relocated memories. -/
inductive StateRelocation (blocks : Block → Block) (renamings : Clight.Renaming → Prop)
    (program program' : CheckedProgram) (runtime : Runtime.Interface) :
    State (clightModel program runtime) → State (clightModel program' runtime) → Prop where
  | executing {names : Clight.Renaming} (allowed : renamings names) (function : Clight.Function)
      (statement : Clight.Statement) {continuation relocatedContinuation}
      {locals relocatedLocals : LocalEnvironmentData Block}
      {temps relocatedTemps : Clight.Ident → Option Value} {memory relocated : Memory.State}
      (frame : FrameRelocation blocks names locals relocatedLocals temps relocatedTemps)
      (rest : ContinuationRelocation blocks renamings program program' runtime names continuation
        relocatedContinuation)
      (relocates : memory.Relocates blocks relocated) :
      StateRelocation blocks renamings program program' runtime
        (.executing function statement continuation locals temps memory)
        (.executing (function.renameLocals names) (statement.renameLocals names) relocatedContinuation
          relocatedLocals relocatedTemps relocated)
  | calling {names : Clight.Renaming} (allowed : renamings names) (function : Clight.Fundef)
      (arguments : List Value) {continuation relocatedContinuation}
      {memory relocated : Memory.State}
      (rest : ContinuationRelocation blocks renamings program program' runtime names continuation
        relocatedContinuation)
      (relocates : memory.Relocates blocks relocated) :
      StateRelocation blocks renamings program program' runtime
        (.calling function arguments continuation memory)
        (.calling (function.renameLocals names) (arguments.map (Value.relocate blocks))
          relocatedContinuation relocated)
  | returning {names : Clight.Renaming} (value : Value) {continuation relocatedContinuation}
      {memory relocated : Memory.State}
      (rest : ContinuationRelocation blocks renamings program program' runtime names continuation
        relocatedContinuation)
      (relocates : memory.Relocates blocks relocated) :
      StateRelocation blocks renamings program program' runtime
        (.returning value continuation memory)
        (.returning (value.relocate blocks) relocatedContinuation relocated)

/-- The data under which a Clight step in the model of `program` with the function entry
`functionEntry` moves along the block renumbering `blocks` into the model of `program'` with
`functionEntry'`, over one runtime: the two programs have one composite environment; `program'`
holds every symbol of `program` at its renumbered block, and at the renumbered block of every
function of `program` this function with its local names renamed by a member of `renamings`. These
renamings leave the names of the definitions of `program` alone, and without `renamings` they are the
identity. The external calls of the runtime and the function entries succeed on relocated arguments
and memories, with relocated results (instance: `StepRelocation.refl`). -/
structure StepRelocation (blocks : Block → Block) (program program' : CheckedProgram)
    (runtime : Runtime.Interface) (functionEntry : FunctionEntry (clightModel program runtime))
    (functionEntry' : FunctionEntry (clightModel program' runtime))
    (renamings : Clight.Renaming → Prop := fun names => names = .refl) : Prop where
  composites : program'.composites = program.composites
  symbols : ∀ identifier block,
    (Global.ofProgram program.input).findSymbol identifier = some block →
      (Global.ofProgram program'.input).findSymbol identifier = some (blocks block)
  fixes : ∀ names, renamings names → names.Fixes program.input
  functions : ∀ block function,
    (Global.ofProgram program.input).findFunctionPointer block = some function →
      ∃ names, renamings names ∧
        (Global.ofProgram program'.input).findFunctionPointer (blocks block) =
          some (function.renameLocals names)
  externalCall : ∀ external arguments memory trace result memory' relocated,
    runtime.externalCall external arguments memory trace result memory' →
      memory.Relocates blocks relocated →
        ∃ relocated', runtime.externalCall external (arguments.map (Value.relocate blocks))
          relocated trace (result.relocate blocks) relocated' ∧ memory'.Relocates blocks relocated'
  functionEntry : ∀ names, renamings names →
    ∀ function arguments memory locals temps memory' relocated,
      functionEntry function arguments memory locals temps memory' →
        memory.Relocates blocks relocated →
          ∃ relocatedLocals relocatedTemps relocated',
            functionEntry' (function.renameLocals names) (arguments.map (Value.relocate blocks)) relocated
                relocatedLocals relocatedTemps relocated' ∧
              FrameRelocation blocks names locals relocatedLocals temps relocatedTemps ∧
              memory'.Relocates blocks relocated'

/-- Relocating values by the identity renumbering leaves them unchanged. -/
theorem Value.map_relocate_id (values : List Value) : values.map (Value.relocate id) = values := by
  induction values with
  | nil => rfl
  | cons value rest inductionHypothesis =>
      rw [List.map_cons, Value.relocate_id, inductionHypothesis]

/-- An external call of the runtime moves along the identity renumbering to itself. -/
theorem externalCall_relocate_id (runtime : Runtime.Interface) (external : Clight.ExternalFunction)
    (arguments : List Value) (memory : Memory.State) (trace : runtime.Trace) (result : Value)
    (memory' relocated : Memory.State)
    (calling : runtime.externalCall external arguments memory trace result memory')
    (relocates : memory.Relocates id relocated) :
    ∃ relocated', runtime.externalCall external (arguments.map (Value.relocate id)) relocated trace
      (result.relocate id) relocated' ∧ memory'.Relocates id relocated' := by
  obtain rfl := relocates.eq_of_id
  refine ⟨memory', ?_, Memory.State.Relocates.refl memory'⟩
  rw [Value.relocate_id, Value.map_relocate_id]
  exact calling

/-- The identity renumbering relates every program, runtime and function entry to itself. -/
theorem StepRelocation.refl (program : CheckedProgram) (runtime : Runtime.Interface)
    (functionEntry : FunctionEntry (clightModel program runtime)) :
    StepRelocation id program program runtime functionEntry functionEntry where
  composites := rfl
  symbols _ _ found := found
  fixes := by
    rintro _ rfl
    exact .refl _
  functions _ function found := ⟨.refl, rfl, by rw [function.renameLocals_refl]; exact found⟩
  externalCall := externalCall_relocate_id runtime
  functionEntry := by
    rintro _ rfl function arguments _ locals temps memory' _ entering relocates
    obtain rfl := relocates.eq_of_id
    refine ⟨locals, temps, memory', ?_, FrameRelocation.refl locals temps,
      Memory.State.Relocates.refl memory'⟩
    rw [function.renameLocals_refl]
    exact (congrArg (fun values => functionEntry function values _ locals temps memory')
      (Value.map_relocate_id arguments)).mpr entering

/-- The evaluation data of a related frame and memory under a step relocation. -/
theorem StepRelocation.evalRelocation
    {functionEntry : FunctionEntry (clightModel program runtime)}
    {functionEntry' : FunctionEntry (clightModel program' runtime)}
    (relocation : StepRelocation blocks program program' runtime functionEntry functionEntry'
      renamings) (allowed : renamings names)
    (frame : FrameRelocation blocks names locals relocatedLocals temps relocatedTemps)
    {memory relocated : Memory.State} (relocates : memory.Relocates blocks relocated) :
    EvalRelocation blocks names program program' locals relocatedLocals temps relocatedTemps memory
      relocated where
  composites := relocation.composites
  symbols identifier block found := by
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp
      (Global.ofDefinitions_findSymbol_some_implies_name_mem _ _ identifier block found)
    rw [relocation.fixes names allowed entry member]
    exact relocation.symbols _ _ found
  locals := frame.locals
  temps := frame.temps
  memory := relocates

/-- A relocated function pointer resolves to the same function with its local names renamed. -/
theorem StepRelocation.findFunction
    {functionEntry : FunctionEntry (clightModel program runtime)}
    {functionEntry' : FunctionEntry (clightModel program' runtime)}
    (relocation : StepRelocation blocks program program' runtime functionEntry functionEntry'
      renamings)
    {value : Value} {function : Clight.Fundef}
    (found : (Global.ofProgram program.input).findFunction value = some function) :
    ∃ names, renamings names ∧
      (Global.ofProgram program'.input).findFunction (value.relocate blocks) =
        some (function.renameLocals names) := by
  cases value with
  | pointer block offset =>
      unfold Global.Environment.findFunction at found ⊢
      dsimp only [Value.relocate]
      by_cases zero : offset = Offset.zero
      · simp only [zero, ↓reduceIte] at found ⊢
        exact relocation.functions _ _ found
      · simp only [zero, ↓reduceIte] at found
        cases found
  | _ => cases found

/-- The type of a renamed definition is the type of the definition. -/
@[simp]
theorem fundefType_renameLocals (names : Clight.Renaming) (function : Clight.Fundef) :
    fundefType (function.renameLocals names) = fundefType function := by
  cases function with
  | internal function =>
      show Clight.CType.function ((Clight.renameDeclarations names function.parameters).map Prod.snd)
        _ _ = _
      rw [Clight.renameDeclarations_types]
      rfl
  | external => rfl

/-- **A Clight step moves along a step relocation**: from a state related to the source, the model
of `program'` with `functionEntry'` takes a step with the same trace to a state related to the
target. -/
theorem StepRelocation.step
    {functionEntry : FunctionEntry (clightModel program runtime)}
    {functionEntry' : FunctionEntry (clightModel program' runtime)}
    (relocation : StepRelocation blocks program program' runtime functionEntry functionEntry'
      renamings)
    {state target : State (clightModel program runtime)}
    {relocatedState : State (clightModel program' runtime)}
    {trace : (clightModel program runtime).Trace}
    (related : StateRelocation blocks renamings program program' runtime state relocatedState)
    (step : Step (clightModel program runtime) functionEntry state trace target) :
    ∃ relocatedTarget, Step (clightModel program' runtime) functionEntry' relocatedState trace
        relocatedTarget ∧
      StateRelocation blocks renamings program program' runtime target relocatedTarget := by
  have composites := relocation.composites
  have cast : ∀ {memory relocated : Memory.State} {value converted : Value}
      {source target : Clight.CType}, memory.Relocates blocks relocated →
      (clightModel program runtime).cast value source target memory = some converted →
      (clightModel program' runtime).cast (value.relocate blocks) source target relocated =
        some (converted.relocate blocks) := fun relocates casting => by
    show Scalar.cast (Memory.scalarContext program'.composites) _ _ _ _ = _
    rw [composites]
    exact (Scalar.cast_relocate relocates _ _ _).trans (congrArg (Option.map _) casting)
  have free : ∀ {names : Clight.Renaming} {memory relocated freed : Memory.State}
      {locals relocatedLocals : LocalEnvironmentData Block}
      {temps relocatedTemps : Clight.Ident → Option Value},
      FrameRelocation blocks names locals relocatedLocals temps relocatedTemps →
      memory.Relocates blocks relocated →
      (clightModel program runtime).freeLocals
          ((clightModel program runtime).blocksOfLocals locals) memory freed →
      ∃ relocatedFreed, (clightModel program' runtime).freeLocals
          ((clightModel program' runtime).blocksOfLocals relocatedLocals) relocated
          relocatedFreed ∧ freed.Relocates blocks relocatedFreed :=
    fun frame relocates freeing => by
      obtain ⟨relocatedFreed, relocatedFreeing, freedRelocates⟩ := relocates.freeList freeing
      refine ⟨relocatedFreed, ?_, freedRelocates⟩
      show Memory.State.freeList _ (blocksOfLocals program'.composites _) = _
      rw [composites]
      exact Memory.State.freeList_perm (frame.blocksOfLocals program.composites).symm
        relocatedFreeing
  cases step with
  | assign hlvalue hrvalue hcast hassign =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          have evaluation := relocation.evalRelocation allowed frame relocates
          obtain ⟨assigned, assigning, assignedRelocates⟩ :=
            Memory.assignLocation_relocate relocates hassign
          refine ⟨_, .assign (evaluation.lvalue hlvalue) (evaluation.expr hrvalue)
            (by
              rw [Clight.Expr.typeOf_renameLocals, Clight.Expr.typeOf_renameLocals]
              exact cast relocates hcast) ?_,
            .executing allowed _ .skip frame rest assignedRelocates⟩
          show Memory.assignLocation program'.composites _ _ _ _ _ _ = _
          rw [composites, Clight.Expr.typeOf_renameLocals]
          exact assigning
  | setTemp heval =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          exact ⟨_, .setTemp ((relocation.evalRelocation allowed frame relocates).expr heval),
            .executing allowed _ .skip (frame.set _ _) rest relocates⟩
  | call hclassify hfunction harguments hfind htype =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          have evaluation := relocation.evalRelocation allowed frame relocates
          obtain ⟨names, called, found⟩ := relocation.findFunction hfind
          exact ⟨_, .call (by rw [Clight.Expr.typeOf_renameLocals]; exact hclassify)
            (evaluation.expr hfunction) (evaluation.exprList harguments) found
            ((fundefType_renameLocals names _).trans htype),
            .calling called _ _ (.call _ allowed _ _ frame rest) relocates⟩
  | builtin harguments hexternal =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          obtain ⟨relocated', calling, relocates'⟩ :=
            relocation.externalCall _ _ _ _ _ _ _ hexternal relocates
          exact ⟨_, .builtin
            ((relocation.evalRelocation allowed frame relocates).exprList harguments) calling,
            .executing allowed _ .skip (frame.setOptionalTemp _ _) rest relocates'⟩
  | sequence =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          exact ⟨_, .sequence, .executing allowed _ _ frame (.sequence _ rest) relocates⟩
  | skipSequence =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          cases rest with
          | sequence _ rest => exact ⟨_, .skipSequence, .executing allowed _ _ frame rest relocates⟩
  | continueSequence =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          cases rest with
          | sequence _ rest =>
              exact ⟨_, .continueSequence, .executing allowed _ .continue frame rest relocates⟩
  | breakSequence =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          cases rest with
          | sequence _ rest =>
              exact ⟨_, .breakSequence, .executing allowed _ .break frame rest relocates⟩
  | @ifThenElse _ _ _ _ _ decision _ thenBranch elseBranch _ heval hbool =>
      cases related with
      | @executing names allowed _ _ _ _ _ _ _ _ _ _ frame rest relocates =>
          have branch :
              (if decision = true then thenBranch.renameLocals names else elseBranch.renameLocals names) =
                (if decision = true then thenBranch else elseBranch).renameLocals names := by
            cases decision <;> rfl
          refine ⟨_, .ifThenElse (decision := decision)
            ((relocation.evalRelocation allowed frame relocates).expr heval) ?_, ?_⟩
          · show Scalar.boolValue (Memory.scalarContext program'.composites) _ _ _ = _
            rw [composites, Clight.Expr.typeOf_renameLocals]
            exact (Scalar.boolValue_relocate relocates _ _).trans hbool
          · rw [branch]
            exact .executing allowed _ _ frame rest relocates
  | loop =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          exact ⟨_, .loop, .executing allowed _ _ frame (.loopBody _ _ rest) relocates⟩
  | skipLoopBody =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          cases rest with
          | loopBody _ _ rest =>
              exact ⟨_, .skipLoopBody,
                .executing allowed _ _ frame (.loopIncrement _ _ rest) relocates⟩
  | continueLoopBody =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          cases rest with
          | loopBody _ _ rest =>
              exact ⟨_, .continueLoopBody,
                .executing allowed _ _ frame (.loopIncrement _ _ rest) relocates⟩
  | breakLoopBody =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          cases rest with
          | loopBody _ _ rest =>
              exact ⟨_, .breakLoopBody, .executing allowed _ .skip frame rest relocates⟩
  | skipLoopIncrement =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          cases rest with
          | loopIncrement _ _ rest =>
              exact ⟨_, .skipLoopIncrement,
                .executing allowed _ (.loop _ _) frame rest relocates⟩
  | breakLoopIncrement =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          cases rest with
          | loopIncrement _ _ rest =>
              exact ⟨_, .breakLoopIncrement, .executing allowed _ .skip frame rest relocates⟩
  | returnNone hfree =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          obtain ⟨relocatedFreed, freeing, freedRelocates⟩ := free frame relocates hfree
          exact ⟨_, .returnNone freeing,
            .returning _ (rest.callContinuation .refl) freedRelocates⟩
  | returnSome heval hcast hfree =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          obtain ⟨relocatedFreed, freeing, freedRelocates⟩ := free frame relocates hfree
          exact ⟨_, .returnSome ((relocation.evalRelocation allowed frame relocates).expr heval)
            (by rw [Clight.Expr.typeOf_renameLocals]; exact cast relocates hcast) freeing,
            .returning _ (rest.callContinuation .refl) freedRelocates⟩
  | skipCall hcall hfree =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          obtain ⟨relocatedFreed, freeing, freedRelocates⟩ := free frame relocates hfree
          exact ⟨_, .skipCall (rest.isCall hcall) freeing, .returning _ rest freedRelocates⟩
  | switch heval hargument =>
      cases related with
      | @executing names allowed _ _ _ _ _ _ _ _ _ _ frame rest relocates =>
          refine ⟨_, .switch ((relocation.evalRelocation allowed frame relocates).expr heval)
            (by
              rw [Clight.Expr.typeOf_renameLocals]
              exact (Scalar.switchArgument_relocate _ _).trans hargument), ?_⟩
          rw [selectSwitch_renameLocals, sequenceOfLabeledStatements_renameLocals]
          exact .executing allowed _ _ frame (.switch rest) relocates
  | skipSwitch =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          cases rest with
          | switch rest => exact ⟨_, .skipSwitch, .executing allowed _ .skip frame rest relocates⟩
  | breakSwitch =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          cases rest with
          | switch rest => exact ⟨_, .breakSwitch, .executing allowed _ .skip frame rest relocates⟩
  | continueSwitch =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          cases rest with
          | switch rest =>
              exact ⟨_, .continueSwitch, .executing allowed _ .continue frame rest relocates⟩
  | label =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          exact ⟨_, .label, .executing allowed _ _ frame rest relocates⟩
  | goto hfind =>
      cases related with
      | executing allowed _ _ frame rest relocates =>
          obtain ⟨relocatedContinuation, relocatedFound, related'⟩ :=
            (findLabel_relocate _ _ (rest.callContinuation _)).of_some hfind
          exact ⟨_, .goto relocatedFound, .executing allowed _ _ frame related' relocates⟩
  | internalFunction hentry =>
      cases related with
      | calling allowed _ _ rest relocates =>
          obtain ⟨relocatedLocals, relocatedTemps, relocated', entering, frame, relocates'⟩ :=
            relocation.functionEntry _ allowed _ _ _ _ _ _ _ hentry relocates
          exact ⟨_, .internalFunction entering, .executing allowed _ _ frame rest relocates'⟩
  | externalFunction hexternal =>
      cases related with
      | calling allowed _ _ rest relocates =>
          obtain ⟨relocated', calling, relocates'⟩ :=
            relocation.externalCall _ _ _ _ _ _ _ hexternal relocates
          exact ⟨_, .externalFunction calling, .returning _ rest relocates'⟩
  | returnState =>
      cases related with
      | returning _ rest relocates =>
          cases rest with
          | call _ allowed _ _ frame rest =>
              exact ⟨_, .returnState,
                .executing allowed _ .skip (frame.setOptionalTemp _ _) rest relocates⟩

/-- **A finite Clight execution moves along a step relocation**: from a state related to the
source, the model of `program'` with `functionEntry'` runs with the same traces to a state related
to the target. -/
theorem StepRelocation.steps
    {functionEntry : FunctionEntry (clightModel program runtime)}
    {functionEntry' : FunctionEntry (clightModel program' runtime)}
    (relocation : StepRelocation blocks program program' runtime functionEntry functionEntry'
      renamings)
    {state target : State (clightModel program runtime)}
    {relocatedState : State (clightModel program' runtime)}
    {traces : List (clightModel program runtime).Trace}
    (related : StateRelocation blocks renamings program program' runtime state relocatedState)
    (steps : Steps (clightModel program runtime) functionEntry state traces target) :
    ∃ relocatedTarget, Steps (clightModel program' runtime) functionEntry' relocatedState traces
        relocatedTarget ∧
      StateRelocation blocks renamings program program' runtime target relocatedTarget := by
  induction steps generalizing relocatedState with
  | refl => exact ⟨_, .refl _, related⟩
  | cons step _ inductionHypothesis =>
      obtain ⟨middle, relocatedStep, middleRelated⟩ := relocation.step related step
      obtain ⟨relocatedTarget, relocatedSteps, targetRelated⟩ := inductionHypothesis middleRelated
      exact ⟨relocatedTarget, .cons relocatedStep relocatedSteps, targetRelated⟩

/-- **A call that returns to the empty continuation moves along a step relocation that keeps every
block**: the function with its local names renamed by a member of `renamings` returns the same value
from the same arguments and memory, in the same final memory and with the same traces. -/
theorem StepRelocation.returning
    {functionEntry : FunctionEntry (clightModel program runtime)}
    {functionEntry' : FunctionEntry (clightModel program' runtime)}
    (relocation : StepRelocation id program program' runtime functionEntry functionEntry' renamings)
    (allowed : renamings names) {function : Clight.Fundef} {arguments : List Value}
    {memory finalMemory : Memory.State} {value : Value}
    {traces : List (clightModel program runtime).Trace}
    (run : Steps (clightModel program runtime) functionEntry
      (.calling function arguments .stop memory) traces (.returning value .stop finalMemory)) :
    Steps (clightModel program' runtime) functionEntry'
      (.calling (function.renameLocals names) arguments .stop memory) traces
      (.returning value .stop finalMemory) := by
  have related : StateRelocation id renamings program program' runtime
      (.calling function arguments .stop memory)
      (.calling (function.renameLocals names) arguments .stop memory) :=
    (congrArg (fun values : List Value =>
      StateRelocation id renamings program program' runtime
        (.calling function arguments .stop memory)
        (.calling (function.renameLocals names) values .stop memory))
      (Value.map_relocate_id arguments)).mp
      (.calling allowed function arguments (.stop names) (Memory.State.Relocates.refl memory))
  obtain ⟨target, steps, related⟩ := relocation.steps related run
  cases related with
  | returning value rest relocates =>
      cases rest
      obtain rfl := relocates.eq_of_id
      rw [Value.relocate_id] at steps
      exact steps

/-- The undefined temporaries of a renamed function are those of the function under their new names,
and every renumbering leaves them as they are. -/
theorem createUndefinedTemps_relocate (temporaries : List (Clight.Ident × Clight.CType))
    (identifier : Clight.Ident) :
    createUndefinedTemps (clightModel program' runtime)
        (Clight.renameDeclarations names temporaries) (names.to identifier) =
      (createUndefinedTemps (clightModel program runtime) temporaries identifier).map
        (Value.relocate blocks) := by
  induction temporaries with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
      obtain ⟨name, _⟩ := entry
      show (if names.to identifier = names.to name then some Value.undefined else
          createUndefinedTemps (clightModel program' runtime)
            (Clight.renameDeclarations names rest) (names.to identifier)) =
        (if identifier = name then some Value.undefined else
          createUndefinedTemps (clightModel program runtime) rest identifier).map _
      by_cases same : identifier = name
      · simp only [same, ↓reduceIte]
        rfl
      · simp only [same, names.to_inj, ↓reduceIte]
        exact inductionHypothesis

/-- **Storing the parameters of a renamed function moves along a relocation**: into the renumbered
blocks of the relocated memory, with the relocated values. -/
theorem bindParameters_relocate (composites : program'.composites = program.composites)
    {locals : LocalEnvironment (clightModel program runtime)}
    {relocatedLocals : LocalEnvironment (clightModel program' runtime)}
    (localsMap : ∀ identifier, relocatedLocals (names.to identifier) =
      (locals identifier).map fun binding => (blocks binding.1, binding.2)) :
    ∀ {memory : (clightModel program runtime).Memory} {relocated : Memory.State}
      {parameters : List (Clight.Ident × Clight.CType)}
      {values : List (clightModel program runtime).Value}
      {bound : (clightModel program runtime).Memory},
      memory.Relocates blocks relocated →
      BindParameters (clightModel program runtime) locals memory parameters values bound →
      ∃ relocatedBound,
        BindParameters (clightModel program' runtime) relocatedLocals relocated
            (Clight.renameDeclarations names parameters) (values.map (Value.relocate blocks))
            relocatedBound ∧
          bound.Relocates blocks relocatedBound := by
  intro memory relocated parameters values bound relocates binding
  induction binding generalizing relocated with
  | nil => exact ⟨relocated, .nil _, relocates⟩
  | cons memory identifier type parameters value values block assigned bound found assigning _
      inductionHypothesis =>
      obtain ⟨relocatedAssigned, relocatedAssigning, assignedRelocates⟩ :=
        Memory.assignLocation_relocate relocates assigning
      obtain ⟨relocatedBound, relocatedBinding, boundRelocates⟩ :=
        inductionHypothesis assignedRelocates
      refine ⟨relocatedBound, .cons _ _ _ _ _ _ (blocks block) relocatedAssigned _
        (by rw [localsMap, found]; rfl) ?_ relocatedBinding, boundRelocates⟩
      show Memory.assignLocation program'.composites _ _ _ _ _ _ = _
      rw [composites]
      exact relocatedAssigning

/-- **Allocating the local variables of a renamed function moves along a relocation**: at the
renumbered blocks of the relocated memory. -/
theorem allocateVariables_relocate (composites : program'.composites = program.composites) :
    ∀ {locals : LocalEnvironment (clightModel program runtime)}
      {relocatedLocals : LocalEnvironment (clightModel program' runtime)}
      {memory : (clightModel program runtime).Memory} {relocated : Memory.State}
      {variables : List (Clight.Ident × Clight.CType)}
      {allocatedLocals : LocalEnvironment (clightModel program runtime)}
      {allocated : (clightModel program runtime).Memory},
      (∀ identifier, relocatedLocals (names.to identifier) =
        (locals identifier).map fun binding => (blocks binding.1, binding.2)) →
      memory.Relocates blocks relocated →
      AllocateVariables (clightModel program runtime) (allocator program runtime) locals memory
        variables allocatedLocals allocated →
      ∃ relocatedAllocatedLocals relocatedAllocated,
        AllocateVariables (clightModel program' runtime) (allocator program' runtime)
            relocatedLocals relocated (Clight.renameDeclarations names variables)
            relocatedAllocatedLocals relocatedAllocated ∧
          (∀ identifier, relocatedAllocatedLocals (names.to identifier) =
            (allocatedLocals identifier).map fun binding => (blocks binding.1, binding.2)) ∧
          allocated.Relocates blocks relocatedAllocated := by
  intro locals relocatedLocals memory relocated variables allocatedLocals allocated localsMap
    relocates allocating
  induction allocating generalizing relocatedLocals relocated with
  | nil => exact ⟨relocatedLocals, relocated, .nil _ _, localsMap, relocates⟩
  | cons locals memory identifier type variables allocatedMemory allocated block allocatedLocals
      allocation _ inductionHypothesis =>
      have size : (clightModel program' runtime).sizeOf type =
          (clightModel program runtime).sizeOf type := by
        show sizeOf program'.composites type = sizeOf program.composites type
        rw [composites]
      obtain ⟨blockSame, allocatedRelocates⟩ :=
        relocates.allocate 0 ((clightModel program runtime).sizeOf type)
      have allocation' : memory.allocate 0 ((clightModel program runtime).sizeOf type) =
          (allocatedMemory, block) := allocation
      rw [allocation'] at blockSame allocatedRelocates
      dsimp only at blockSame allocatedRelocates
      obtain ⟨relocatedAllocatedLocals, relocatedAllocated, relocatedAllocating, allocatedMap,
          finalRelocates⟩ :=
        inductionHypothesis
          (relocatedLocals := relocatedLocals.set (names.to identifier) (blocks block, type))
          (fun query => by
            show (if names.to query = names.to identifier then some (blocks block, type) else
                relocatedLocals (names.to query)) =
              (if query = identifier then some (block, type) else locals query).map _
            by_cases same : query = identifier
            · simp only [same, ↓reduceIte]
              rfl
            · simp only [same, names.to_inj, ↓reduceIte]
              exact localsMap query)
          allocatedRelocates
      refine ⟨relocatedAllocatedLocals, relocatedAllocated, .cons _ _ _ _ _ _ _ _ _ ?_
        relocatedAllocating, allocatedMap, finalRelocates⟩
      show relocated.allocate 0 ((clightModel program' runtime).sizeOf type) = _
      rw [size]
      exact Prod.ext rfl blockSame

/-- **The function entry of `clightModel` moves along a relocation and a renaming of the local
names**: from relocated arguments and a relocated memory, the entry of the renamed function in the
model of a program with the same composite environment binds a related frame and ends in a relocated
memory. -/
theorem functionEntry1_relocate (composites : program'.composites = program.composites)
    (names : Clight.Renaming)
    {function : Clight.Function} {arguments : List Value} {memory relocated : Memory.State}
    {locals : LocalEnvironmentData Block} {temps : Clight.Ident → Option Value}
    {entered : Memory.State} (relocates : memory.Relocates blocks relocated)
    (entering : functionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments memory locals temps entered) :
    ∃ relocatedLocals relocatedTemps relocatedEntered,
      functionEntry1 (clightModel program' runtime) (allocator program' runtime)
          (function.renameLocals names) (arguments.map (Value.relocate blocks)) relocated relocatedLocals
          relocatedTemps relocatedEntered ∧
        FrameRelocation blocks names locals relocatedLocals temps relocatedTemps ∧
        entered.Relocates blocks relocatedEntered := by
  obtain ⟨allocatedMemory, namesNodup, allocation, parameters, temporaries⟩ := entering
  obtain ⟨relocatedLocals, relocatedAllocated, relocatedAllocation, localsMap,
      allocatedRelocates⟩ :=
    allocateVariables_relocate (names := names) composites
      (relocatedLocals := emptyLocalEnvironment _) (fun _ => rfl) relocates allocation
  obtain ⟨relocatedEntered, relocatedParameters, enteredRelocates⟩ :=
    bindParameters_relocate (names := names) composites localsMap allocatedRelocates parameters
  have joined : (function.renameLocals names).parameters ++ (function.renameLocals names).variables =
      Clight.renameDeclarations names (function.parameters ++ function.variables) :=
    Clight.renameDeclarations_append names _ _
  refine ⟨relocatedLocals, createUndefinedTemps _ (function.renameLocals names).temporaries,
    relocatedEntered, .intro relocatedAllocated ?_ (joined ▸ relocatedAllocation)
      relocatedParameters rfl, ⟨localsMap, fun identifier => ?_⟩, enteredRelocates⟩
  · rw [joined, Clight.renameDeclarations_names]
    exact List.pairwise_map.mpr (namesNodup.imp fun other same => other (names.to_inj.mp same))
  · rw [temporaries]
    exact createUndefinedTemps_relocate function.temporaries identifier

/-- **A step relocation between the function entries of `clightModel`, where the functions of
`program` have other local names in `program'`**: from the composite environment, the symbols and the
functions of `program` in `program'`, each with its local names renamed by a member of `renamings`,
and the external calls of the runtime on relocated arguments and memories. The renamings leave the
names of the definitions of `program` alone (`fixes`). -/
theorem StepRelocation.ofRenamed (composites : program'.composites = program.composites)
    (symbols : ∀ identifier block,
      (Global.ofProgram program.input).findSymbol identifier = some block →
        (Global.ofProgram program'.input).findSymbol identifier = some (blocks block))
    (fixes : ∀ names, renamings names → names.Fixes program.input)
    (functions : ∀ block function,
      (Global.ofProgram program.input).findFunctionPointer block = some function →
        ∃ names, renamings names ∧
          (Global.ofProgram program'.input).findFunctionPointer (blocks block) =
            some (function.renameLocals names))
    (externalCall : ∀ external arguments memory trace result memory' relocated,
      runtime.externalCall external arguments memory trace result memory' →
        memory.Relocates blocks relocated →
          ∃ relocated', runtime.externalCall external (arguments.map (Value.relocate blocks))
            relocated trace (result.relocate blocks) relocated' ∧
            memory'.Relocates blocks relocated') :
    StepRelocation blocks program program' runtime
      (functionEntry1 (clightModel program runtime) (allocator program runtime))
      (functionEntry1 (clightModel program' runtime) (allocator program' runtime)) renamings where
  composites := composites
  symbols := symbols
  fixes := fixes
  functions := functions
  externalCall := externalCall
  functionEntry names _ _ _ _ _ _ _ _ entering relocates :=
    functionEntry1_relocate composites names relocates entering

/-- **A step relocation between the function entries of `clightModel`**: from the composite
environment, the symbols and the functions of `program` in `program'`, and the external calls of
the runtime on relocated arguments and memories. `StepRelocation.ofRenamed` where no name
changes. -/
theorem StepRelocation.ofFunctionEntry1 (composites : program'.composites = program.composites)
    (symbols : ∀ identifier block,
      (Global.ofProgram program.input).findSymbol identifier = some block →
        (Global.ofProgram program'.input).findSymbol identifier = some (blocks block))
    (functions : ∀ block function,
      (Global.ofProgram program.input).findFunctionPointer block = some function →
        (Global.ofProgram program'.input).findFunctionPointer (blocks block) = some function)
    (externalCall : ∀ external arguments memory trace result memory' relocated,
      runtime.externalCall external arguments memory trace result memory' →
        memory.Relocates blocks relocated →
          ∃ relocated', runtime.externalCall external (arguments.map (Value.relocate blocks))
            relocated trace (result.relocate blocks) relocated' ∧
            memory'.Relocates blocks relocated') :
    StepRelocation blocks program program' runtime
      (functionEntry1 (clightModel program runtime) (allocator program runtime))
      (functionEntry1 (clightModel program' runtime) (allocator program' runtime)) :=
  .ofRenamed composites symbols (fun _ same => same ▸ .refl _)
    (fun block function found =>
      ⟨.refl, rfl, by rw [function.renameLocals_refl]; exact functions block function found⟩)
    externalCall

end CertiLean.CompCert.V318.Concrete
