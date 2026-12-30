/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Frame

/-!
# Once cells: the warm cells of extracted closed terms

Lean 4.37's compiler emits, for an extracted closed term `c` whose value it does not lay out as a
static object, a value slot and a once-cell,
`static lean_once_cell_t c_once = LEAN_ONCE_CELL_INITIALIZER; static T c;`, and an initializer
`static T _init_c(void)`. A read of `c` is `lean_obj_once(&c, &c_once, _init_c)`, which returns
`c` once the state of `c_once` is 1 (`lean.h`, lines 3821-3826) and calls `lean_obj_once_cold`
before. `lean_obj_once_cold` stores the initializer's result into `c`, marks it persistent and
then stores 1 into the state of `c_once`. This module states, for a table
of such cells, that a memory holds every cell filled (`OnceStatics.Warm`), and that the statement
survives the steps of a framed call.

* `OnceStatics`: the table, triples of the name of a closed term with the identifiers of its
  value slot and of its once-cell, and the source value stored for each name.
* `OnceStatics.slotChunk value`: the memory chunk at which the slot of a cell that holds `value`
  is read: the unsigned 8-, 16- and 32-bit words of the slots of `lean_uint8_once`,
  `lean_uint16_once` and `lean_uint32_once`, the floats of `lean_float32_once` and
  `lean_float_once`, and the 64-bit word of the other slots (`lean_obj_once`, `lean_uint64_once`,
  `lean_usize_once`; `OnceStatics.slotChunk_of_isObject`).
* `OnceStatics.Warm input statics reserved allocation memory`: for every entry, both identifiers
  name blocks of `Global.ofProgram input` that are in `reserved`, the cell block holds the 32-bit
  integer 1 at offset 0 (the `state` member of `lean_once_cell_t`), and the slot block holds,
  readable at offset 0 at the chunk of the stored source value of the name (`slotChunk`), a value
  related in `allocation` to that stored value (`EmbeddedValueRelation`).
* `OnceStatics.Warm.transport`: `Warm` passes to an allocation that extends `allocation` and to a
  memory that preserves the `reserved` blocks of `memory`, as every framed call step provides
  (`Memory.State.PreservesReservedBlocks`).
* `OnceStatics.warm_nil`: the empty table is warm in every memory.
* `OnceStatics.warm_singleton_of_stores`: the two stores that `lean_obj_once_cold` makes (the
  object word into the slot, then 1 into the state of the cell) leave the one-entry table warm,
  for a stored source object.

## The source read

`CertiLean.Runtime.WarmCellRead cells name arguments state state' result` is the source answer
for a read of a warm cell: the name has a stored value in `cells`, the read takes no arguments,
returns the stored value, which is persistent (`State.Persistent`), and leaves the state
unchanged. `WarmCellRead.closedConstantRead`: such a read is the `stored` case of
`ClosedConstantRead` for every initializer. `Primitives.withWarmCells primitives cells` answers
the calls of the names with a stored value by `WarmCellRead` and every other call by
`primitives.call`, as `Primitives.withGroundStatics` does for ground statics.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/--
`WarmCellRead cells name arguments state state' result` is the value of the reference
`lean_obj_once(&name, &name_once, _init_name)` of Lean 4.37 for an extracted closed term `name`
whose once-cell is filled: `cells name` is the stored value, which is persistent, the read takes
no arguments, the state is unchanged and the result is the stored value.
-/
inductive WarmCellRead (cells : Name → Option Value) :
    Name → List Value → State → State → Value → Prop where
  | read {name : Name} {value : Value} {state : State}
      (stored : cells name = some value)
      (persistent : state.Persistent value) :
      WarmCellRead cells name [] state state value

/-- A warm read is the `stored` case of `ClosedConstantRead`, for every initializer: the cell holds
the result before and after, and the state is unchanged. -/
theorem WarmCellRead.closedConstantRead {cells : Name → Option Value} {name : Name}
    {arguments : List Value} {state state' : State} {result : Value}
    (read : WarmCellRead cells name arguments state state' result)
    (init : State → State → Value → Prop) :
    cells name = some result ∧
      ClosedConstantRead init (some result) state (some result) state' result := by
  cases read with
  | read stored _ => exact ⟨stored, .stored _ _⟩

/--
The primitives `primitives` with the calls of the names that have a stored value in `cells`
answered by `WarmCellRead` and every other call by `primitives.call`.
-/
def Primitives.withWarmCells (primitives : Primitives) (cells : Name → Option Value) :
    Primitives :=
  { primitives with
    call := fun name arguments state state' result =>
      if (cells name).isSome then WarmCellRead cells name arguments state state' result
      else primitives.call name arguments state state' result }

/-- Under `withWarmCells`, the call of a name with a stored value is the warm read. -/
theorem Primitives.withWarmCells_call_stored {primitives : Primitives}
    {cells : Name → Option Value} {name : Name} {value : Value} (stored : cells name = some value) :
    (primitives.withWarmCells cells).call name = WarmCellRead cells name := by
  funext arguments state state' result
  simp [Primitives.withWarmCells, stored]

/-- Under `withWarmCells`, the call of a name without a stored value is that of `primitives`. -/
theorem Primitives.withWarmCells_call_other {primitives : Primitives}
    {cells : Name → Option Value} {name : Name} (other : cells name = none) :
    (primitives.withWarmCells cells).call name = primitives.call name := by
  funext arguments state state' result
  simp [Primitives.withWarmCells, other]

/-- The calls under `withWarmCells` grow with those of the primitives. -/
theorem Primitives.withWarmCells_mono {primitives wider : Primitives} (cells : Name → Option Value)
    {name : Name} {arguments : List Value} {state later : State} {result : Value}
    (le : primitives.call name arguments state later result →
      wider.call name arguments state later result)
    (call : (primitives.withWarmCells cells).call name arguments state later result) :
    (wider.withWarmCells cells).call name arguments state later result := by
  cases read : cells name with
  | some => rw [withWarmCells_call_stored read] at call ⊢ <;> assumption
  | none => rw [withWarmCells_call_other read] at call ⊢; exact le call

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- A table of once cells: the name of each extracted closed term with the identifiers of its
value slot and of its once-cell (`cells`), and the source value stored for each name
(`value`). -/
structure OnceStatics where
  cells : List (Name × Clight.Ident × Clight.Ident)
  value : Name → SourceValue

namespace OnceStatics

/-- The memory chunk at which the slot of a once cell that holds `value` is read: the unsigned
8-, 16- and 32-bit words of the `uint8_t`, `uint16_t` and `uint32_t` slots of `lean_uint8_once`,
`lean_uint16_once` and `lean_uint32_once` (`lean.h`, lines 3830-3853), the floats of the `float`
and `double` slots of `lean_float32_once` and `lean_float_once` (lines 3875-3889), and the 64-bit
word of the `lean_object *`, `uint64_t` and `size_t` slots of `lean_obj_once`, `lean_uint64_once`
and `lean_usize_once`. -/
def slotChunk : SourceValue → Clight.MemoryChunk
  | .scalar (.uint8 _) => .int8Unsigned
  | .scalar (.uint16 _) => .int16Unsigned
  | .scalar (.uint32 _) => .int32
  | .scalar (.floatBits _) => .float64
  | .scalar (.float32Bits _) => .float32
  | _ => .int64

/-- The slot of an object (a tagged scalar or a heap address) is read as a 64-bit word. -/
theorem slotChunk_of_isObject {value : SourceValue}
    (isObject : CertiLean.Runtime.Value.IsObject value) : slotChunk value = .int64 := by
  cases value with
  | tagged => rfl
  | heap => rfl
  | scalar => exact isObject.elim

/--
`statics` is warm in `memory`: for every entry `(name, slot, cell)`, both identifiers name blocks
of `Global.ofProgram input` that are in `reserved`, the cell block holds the 32-bit integer 1 at
offset 0, and the slot block holds, readable at offset 0 at the chunk of the stored source value
of `name` (`slotChunk`), a value related in `allocation` to that stored value.
-/
def Warm (input : Clight.ProgramInput) (statics : OnceStatics) (reserved : Block → Prop)
    (allocation : BlockAllocation) (memory : Memory.State) : Prop :=
  ∀ entry ∈ statics.cells, ∃ slot cell target,
    (Global.ofProgram input).findSymbol entry.2.1 = some slot ∧ reserved slot ∧
      (Global.ofProgram input).findSymbol entry.2.2 = some cell ∧ reserved cell ∧
      memory.load .int32 cell 0 = some (.int 1) ∧
      memory.load (slotChunk (statics.value entry.1)) slot 0 = some target ∧
      EmbeddedValueRelation allocation.embedding (statics.value entry.1) target

/-- `Warm` passes to an allocation that extends `allocation` and to a memory that preserves the
`reserved` blocks of `memory`. -/
theorem Warm.transport {input : Clight.ProgramInput} {statics : OnceStatics}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {memory laterMemory : Memory.State}
    (warm : statics.Warm input reserved allocation memory)
    (extends_ : allocation.Extends laterAllocation)
    (preserves : memory.PreservesReservedBlocks reserved laterMemory) :
    statics.Warm input reserved laterAllocation laterMemory := by
  intro entry member
  obtain ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, cellReserved, state, load,
    relation⟩ := warm entry member
  exact ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, cellReserved,
    by rw [← (preserves.agrees cell cellReserved).load .int32 0, state],
    by rw [← (preserves.agrees slot slotReserved).load _ 0, load],
    relation.transport extends_⟩

/-- The table with no entries is warm in every memory. -/
theorem warm_nil (input : Clight.ProgramInput) (value : Name → SourceValue)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State) :
    (OnceStatics.mk [] value).Warm input reserved allocation memory := by
  intro entry member
  cases member

/-- A word of an object (a tagged scalar or a heap address) reads back unchanged through a 64-bit
store and load. -/
theorem decode_encode_int64_of_object {blocks : SourceAddress → Block} {source : SourceValue}
    {target : Value} (relation : ValueRelation blocks source target)
    (isObject : CertiLean.Runtime.Value.IsObject source) :
    Memory.decode .int64 (Memory.encode .int64 target) = target :=
  Memory.decode_encode_of_canonical (type := .pointer .void {}) rfl
    (relation.canonicalFor_objectPointer isObject .void {})

/--
The two stores of `lean_obj_once_cold` leave a cell warm: if the identifiers `slotIdent` and
`cellIdent` name the distinct blocks `slot` and `cell` of `Global.ofProgram input`, both in
`reserved`, and `warmed` is obtained from `memory` by storing an object word `target` related in
`allocation` to the source object `value` into the slot and then the 32-bit integer 1 into the
state of the cell, the one-entry table of `(name, slotIdent, cellIdent)` with the stored value
`value` is warm in `warmed`.
-/
theorem warm_singleton_of_stores {input : Clight.ProgramInput} {reserved : Block → Prop}
    {allocation : BlockAllocation} {name : Name} {slotIdent cellIdent : Clight.Ident}
    {slot cell : Block} {value : SourceValue} {target : Value}
    {memory stored warmed : Memory.State}
    (slotSymbol : (Global.ofProgram input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram input).findSymbol cellIdent = some cell)
    (slotReserved : reserved slot) (cellReserved : reserved cell) (distinct : slot ≠ cell)
    (relation : EmbeddedValueRelation allocation.embedding value target)
    (isObject : CertiLean.Runtime.Value.IsObject value)
    (storeSlot : memory.store .int64 slot 0 target = some stored)
    (storeCell : stored.store .int32 cell 0 (.int 1) = some warmed) :
    (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm input reserved
      allocation warmed := by
  intro entry member
  simp only [List.mem_singleton] at member
  subst member
  refine ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, cellReserved, ?_, ?_,
    relation⟩
  · rw [Memory.State.load_store_same storeCell]
    rfl
  · rw [slotChunk_of_isObject isObject,
      ← (Memory.State.store_agreesAt_of_ne distinct storeCell).load .int64 0,
      Memory.State.load_store_same storeSlot,
      decode_encode_int64_of_object relation.representation isObject]

end OnceStatics

end CertiLean.CompCert.V318.Concrete.Runtime
