/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Concrete.Link
import CertiLean.Program.Ground.Represents
import CertiLean.Simulation.Concrete.Call.Frame
import CertiLean.Simulation.Concrete.Body.OnceRead

/-!
# Ground statics: the pointer globals of closed terms

Lean 4.35's compiler extracts the closed terms of a declaration `f` as declarations `f._closed_N`.
For a simple ground closed term the C file has a static pointer global `l_f___closed__N` that
points to a static object, and the body of `f` reads the global
(`x = ((lean_object*)(l_f___closed__N));`). This module states, for a table of such globals, that a
memory holds them where a call of `f` can read them (`GroundStatics.Placed`), and that the
statement survives the steps of a framed call. The framed simulation of a body that reads the
globals (`CalleeBodyReadyAt.framedLocatedRecursive`) takes `Placed` at its root.

* `GroundStatics`: the table, pairs of the name of a closed term and the identifier of its
  pointer global, and the source address that stands for the object of each name.
* `GroundStatics.Placed input statics reserved allocation memory`: for every entry, the
  identifier names a block of `Global.ofProgram input` that is in `reserved`, the address of the
  name is allocated in `allocation`, and the block holds, readable as a 64-bit word at offset 0,
  the pointer to offset 0 of the block that `allocation` maps the address to.
* `GroundStatics.Placed.mono`: `Placed` passes to a larger reserved set.
* `StaticValues`: a table of globals with a source value per name, a tagged scalar or a heap
  address; `StaticValues.Placed`: the global of each entry holds a word related to the value of
  its name (`BlockAllocation.ValueRelation`); `StaticValues.Placed.transport`: `Placed` passes to
  an allocation that extends `allocation` and to a memory that preserves the `reserved` blocks of
  `memory`, as every framed call step provides (`Memory.State.PreservesReservedBlocks`);
  `StaticValues.placed_nil`: the empty table is placed in every memory;
  `StaticValues.stored`: the stored values that `Primitives.withWarmCells` reads.
  `GroundStatics.placed_iff`: `GroundStatics.Placed` is `StaticValues.Placed` at the heap values
  of the addresses (`GroundStatics.values`).
* `GroundStatics.placed_identityAllocation`: if each pointer block holds a pointer to offset 0 of
  a valid block, given as a function of the name, the table is placed in `memory` by
  `BlockAllocation.identity memory`, which maps the source address `n` to the block `n + 1`,
  with the pointer blocks (`GroundStatics.PointerBlock`) as the reserved set. That world maps
  addresses to the pointer blocks too, so it does not avoid the reserved set.
* `GroundStatics.placed_avoidingAllocation`: if moreover no pointed-to block is a pointer block,
  the table is placed by `BlockAllocation.ofBlocks`, which maps the addresses only to the distinct
  pointed-to blocks, so the world avoids the pointer blocks (`BlockEmbedding.Avoids`), as the root
  of a framed simulation and `AllocationStateRelation` ask.
* `GroundStatics.placed_initialMemory`: in the initial memory of the program of a certificate,
  a table whose names are distinct and whose identifiers are pointer globals that hold the address
  of a global (`ToClight.pointerTarget?`, in the translation unit) whose identifier is that of no
  entry is placed, by `BlockAllocation.identity`, for some source address of each name, with the
  pointer blocks as the reserved set. `Program.Certificate.pointerTarget?_load` gives the blocks:
  the pointer global and its target are valid blocks of the initial memory
  (`Global.initialMemory_findSymbol_validBlock`), and the first holds the pointer to offset 0 of
  the second (`Program.Certificate.addressGlobal_load`).
* `GroundStatics.placed_avoids_initialMemory`: the same table is placed in the initial memory by
  a world at its frontier that avoids the pointer blocks, which are valid blocks of that memory.
  A pointed-to block is no pointer block: it is the block of a global whose identifier is that of
  no entry, and distinct identifiers have distinct blocks (`Global.ofProgram_symbolsDistinct`).
* `GroundStatics.initialSourceOf sourceNext objects`: the source state with no locals, the object
  `objects address` at every address below `sourceNext`, and the frontier `sourceNext`
  (`GroundStatics.initialSourceOf_heap`). `AllocationStateRelation.ofInitialObjects`: at the
  source frontier of a world that avoids the reserved blocks, it is related to every memory at the
  target frontier of the world in which the block of the address of each constructor object
  represents it (`EmbeddedConstructorBlockRelation`), when every object is valid.
* `GroundStatics.initialSource sourceNext text`: `initialSourceOf` with the uncounted ground string
  object `HeapObject.groundString (text address)` at every address below `sourceNext`
  (`GroundStatics.initialSource_heap`). `AllocationStateRelation.ofInitialSource`: it is related
  to every memory at the target frontier of the world, since it has no constructor object. With
  `placed_avoids_initialMemory` it is a source state related to the initial memory in which the
  object of every static of the table is uncounted, as `GroundStaticRead` asks.

## The source read

`GroundStatics.staticAddress statics` is the statics function of the table: the source address
of each name of the table, and no address for any other name.
`GroundStatics.withGroundStatics_read`: under `Primitives.withGroundStatics statics.staticAddress`,
the call of a name of the table with no arguments, at a state whose heap holds an uncounted
object at the address of the name, returns that address and leaves the state unchanged.
`Primitives.withWarmCells_call_eq` (`StaticValues.stored`) states the read for the claims.

## The guard

`Source.Model.prims_call_not_closedTermName`: the extern relation `Source.Model.prims.call` has no
step for a name whose last component starts with `_closed_` (`closedTermName`). So a source run
through the read of a closed term that is not a declaration of the program does not exist in the
closed models over `Source.Model.prims`, and a claim over those models says nothing about such a
run. The source answer for the read is `Primitives.withGroundStatics` (`GroundStaticRead`,
`Runtime.Literal`), the model of the claims of the ground route.
-/

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

/-- `name` is the name Lean 4.35's compiler gives a closed term it extracts from a declaration
(`f._closed_N`): its last component is a string that starts with `_closed_`. -/
def closedTermName : Name → Bool
  | .str _ component => "_closed_".toList.isPrefixOf component.toList
  | _ => false

/-- No name of the source primitives (`Source.primNames`) is a closed-term
name. -/
theorem primNames_not_closedTermName :
    ∀ name ∈ Source.primNames, closedTermName name = false := by
  decide +kernel

/-- `Source.Model.prims.call` has no step for a closed-term name (`closedTermName`): the name of
every step is in `Source.primNames` (`Prim.mem_primNames`). -/
theorem prims_call_not_closedTermName {name : Name} {arguments : List Value}
    {state finalState : State} {result : Value}
    (step : prims.call name arguments state finalState result) :
    closedTermName name = false :=
  primNames_not_closedTermName name (Prim.mem_primNames step)

end CertiLean.Source.Model

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A table of ground statics: the name of each closed term with the identifier of its pointer
global (`pointers`), and the source address that stands for the static object of each name
(`address`). -/
structure GroundStatics where
  pointers : List (Name × Clight.Ident)
  address : Name → SourceAddress

namespace GroundStatics

/-- `block` is the block of the pointer global of some entry of `statics` in
`Global.ofProgram input`. -/
def PointerBlock (input : Clight.ProgramInput) (statics : GroundStatics) (block : Block) : Prop :=
  ∃ entry ∈ statics.pointers, (Global.ofProgram input).findSymbol entry.2 = some block

/--
`statics` is placed in `memory`: for every entry `(name, identifier)`, the identifier names a block
of `Global.ofProgram input` that is in `reserved`, the address of `name` is allocated in
`allocation`, and the block holds, readable as a 64-bit word at offset 0, the pointer to offset 0
of the block that `allocation` maps the address of `name` to.
-/
def Placed (input : Clight.ProgramInput) (statics : GroundStatics) (reserved : Block → Prop)
    (allocation : BlockAllocation) (memory : Memory.State) : Prop :=
  ∀ entry ∈ statics.pointers, ∃ block,
    (Global.ofProgram input).findSymbol entry.2 = some block ∧ reserved block ∧
      statics.address entry.1 < allocation.sourceNext ∧
      memory.load .int64 block 0 =
        some (.pointer (allocation.embedding.toBlock (statics.address entry.1)) (Offset.ofInt 0))

/-- `Placed` passes to a larger reserved set. -/
theorem Placed.mono {input : Clight.ProgramInput} {statics : GroundStatics}
    {reserved larger : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (placed : statics.Placed input reserved allocation memory)
    (subset : ∀ block, reserved block → larger block) :
    statics.Placed input larger allocation memory := by
  intro entry member
  obtain ⟨block, symbol, reservedBlock, allocated, load⟩ := placed entry member
  exact ⟨block, symbol, subset block reservedBlock, allocated, load⟩

end GroundStatics

/--
A table of statics with a source value per name: pairs of the name of a declaration with no
parameter and the identifier of its `lean_object *` global (`pointers`), and the source value that
stands for the value of each name (`value`). The global of an ordinary declaration of the unit at
the IR type `tobject` holds what the module initializer stores, a boxed scalar (`lean_box n`) or a
heap pointer; `StaticValues.Placed` places either. `GroundStatics.values` is the table of a
`GroundStatics` with the heap values of its addresses.
-/
structure StaticValues where
  pointers : List (Name × Clight.Ident)
  value : Name → SourceValue

/-- The IR type of a scalar is no object type. -/
theorem _root_.CertiLean.Runtime.Scalar.isObjectType_impureType
    (scalar : CertiLean.Runtime.Scalar) :
    EmitC.Direct.isObjectType scalar.impureType = false := by
  cases scalar <;> rfl

/-- A value of an object type is an object value, a tagged scalar or a heap address. -/
theorem GeneratedValueType.isObject_of_isObjectType {value : SourceValue} {type : Expr}
    (typed : GeneratedValueType value type)
    (objectType : EmitC.Direct.isObjectType type = true) : value.IsObject := by
  cases typed with
  | tagged => trivial
  | heap => trivial
  | scalar scalar =>
      rw [CertiLean.Runtime.Scalar.isObjectType_impureType] at objectType
      cases objectType

namespace StaticValues

/--
`statics` is placed in `memory`: for every entry `(name, identifier)`, the identifier names a block
of `Global.ofProgram input` that is in `reserved`, the value of `name` is an object value, a tagged
scalar or a heap address (`Value.IsObject`), and the block holds, readable as a 64-bit word at
offset 0, a word that `allocation` relates to that value (`BlockAllocation.ValueRelation`): the
tagged word `2 n + 1` of a scalar `n` below `2 ^ 63`, or the pointer to offset 0 of the block that
`allocation` maps an allocated address to.
-/
def Placed (input : Clight.ProgramInput) (statics : StaticValues) (reserved : Block → Prop)
    (allocation : BlockAllocation) (memory : Memory.State) : Prop :=
  ∀ entry ∈ statics.pointers, ∃ block word,
    (Global.ofProgram input).findSymbol entry.2 = some block ∧ reserved block ∧
      (statics.value entry.1).IsObject ∧ memory.load .int64 block 0 = some word ∧
      allocation.ValueRelation (statics.value entry.1) word

/-- `Placed` passes to an allocation that extends `allocation` and to a memory that preserves the
`reserved` blocks of `memory`. -/
theorem Placed.transport {input : Clight.ProgramInput} {statics : StaticValues}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {memory laterMemory : Memory.State}
    (placed : statics.Placed input reserved allocation memory)
    (extends_ : allocation.Extends laterAllocation)
    (preserves : memory.PreservesReservedBlocks reserved laterMemory) :
    statics.Placed input reserved laterAllocation laterMemory := by
  intro entry member
  obtain ⟨block, word, symbol, reservedBlock, object, load, related⟩ := placed entry member
  refine ⟨block, word, symbol, reservedBlock, object, ?_, related.transport extends_⟩
  rw [← (preserves.agrees block reservedBlock).load .int64 0, load]

/--
`statics` is placed in `memory` at the signatures of the direct context `context`: for every entry
`(name, identifier)`, the identifier names a block of `Global.ofProgram input` that is in
`reserved`, the value of `name` has the IR type of the signature of every function `info` that
`context` gives `name` (`GeneratedValueType`: a tagged scalar or a heap address at an object type,
the scalar of an unboxed type at that type), and the block holds, readable at offset 0 at the
chunk of that value (`OnceStatics.slotChunk`: the 64-bit word of an object, the unsigned 8-, 16- or
32-bit word, the float or the 64-bit word of a scalar), a value that `allocation` relates to it
(`BlockAllocation.ValueRelation`). At an object signature it is `Placed`
(`StaticValues.Placed.placedAt`); at a scalar signature the global is the C scalar of the value.
-/
def PlacedAt (context : EmitC.Direct.Context) (input : Clight.ProgramInput)
    (statics : StaticValues) (reserved : Block → Prop) (allocation : BlockAllocation)
    (memory : Memory.State) : Prop :=
  ∀ entry ∈ statics.pointers, ∃ block word,
    (Global.ofProgram input).findSymbol entry.2 = some block ∧ reserved block ∧
      (∀ info, EmitC.Direct.requireFunction context entry.1 = .ok info →
        GeneratedValueType (statics.value entry.1) info.signature.type) ∧
      memory.load (OnceStatics.slotChunk (statics.value entry.1)) block 0 = some word ∧
      allocation.ValueRelation (statics.value entry.1) word

/-- A table placed with object values is placed at the signatures of a direct context that gives
each of its names only functions at an object type (`objects`). -/
theorem Placed.placedAt {context : EmitC.Direct.Context} {input : Clight.ProgramInput}
    {statics : StaticValues} {reserved : Block → Prop} {allocation : BlockAllocation}
    {memory : Memory.State} (placed : statics.Placed input reserved allocation memory)
    (objects :
      ∀ entry ∈ statics.pointers, ∀ info,
        EmitC.Direct.requireFunction context entry.1 = .ok info →
          EmitC.Direct.isObjectType info.signature.type = true) :
    statics.PlacedAt context input reserved allocation memory := fun entry member =>
  have ⟨block, word, symbol, reservedBlock, object, load, related⟩ := placed entry member
  ⟨block, word, symbol, reservedBlock,
    fun info required =>
      have emission :=
        EmitC.Direct.ofImpureType_of_isObjectType _ (objects entry member info required)
      match statics.value entry.1, object with
      | .tagged payload, _ => .tagged payload _ emission
      | .heap address, _ => .heap address _ emission
      | .scalar _, object => object.elim,
    (OnceStatics.slotChunk_of_isObject object).symm ▸ load, related⟩

/-- `PlacedAt` passes to an allocation that extends `allocation` and to a memory that preserves the
`reserved` blocks of `memory`. -/
theorem PlacedAt.transport {context : EmitC.Direct.Context} {input : Clight.ProgramInput}
    {statics : StaticValues}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {memory laterMemory : Memory.State}
    (placed : statics.PlacedAt context input reserved allocation memory)
    (extends_ : allocation.Extends laterAllocation)
    (preserves : memory.PreservesReservedBlocks reserved laterMemory) :
    statics.PlacedAt context input reserved laterAllocation laterMemory := by
  intro entry member
  obtain ⟨block, word, symbol, reservedBlock, typed, load, related⟩ := placed entry member
  refine ⟨block, word, symbol, reservedBlock, typed, ?_, related.transport extends_⟩
  rw [← (preserves.agrees block reservedBlock).load _ 0, load]

/-- The table with no entries is placed in every memory, at the signatures of every direct
context. -/
theorem placed_nil (input : Clight.ProgramInput) (value : Name → SourceValue)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    {context : EmitC.Direct.Context} :
    (StaticValues.mk [] value).PlacedAt context input reserved allocation memory := by
  intro entry member
  cases member

/-- The stored values of `statics`, the argument of `Primitives.withWarmCells`: the value of the
name of every entry, and none for the other names. -/
def stored (statics : StaticValues) (name : Name) : Option SourceValue :=
  if statics.pointers.any (·.1 == name) then some (statics.value name) else none

/-- The name of an entry has its stored value. -/
theorem stored_of_mem {statics : StaticValues} {name : Name} {identifier : Clight.Ident}
    (member : (name, identifier) ∈ statics.pointers) :
    statics.stored name = some (statics.value name) := by
  have found : statics.pointers.any (·.1 == name) = true :=
    List.any_eq_true.mpr ⟨_, member, beq_self_eq_true name⟩
  simp only [stored, found, ↓reduceIte]

/-- A name with a stored value is the name of an entry. -/
theorem exists_mem_of_stored {statics : StaticValues} {name : Name}
    (found : (statics.stored name).isSome = true) :
    ∃ identifier, (name, identifier) ∈ statics.pointers := by
  unfold stored at found
  split at found
  · rename_i any
    obtain ⟨⟨other, identifier⟩, member, same⟩ := List.any_eq_true.mp any
    have : other = name := beq_iff_eq.mp same
    subst this
    exact ⟨identifier, member⟩
  · cases found

end StaticValues

namespace GroundStatics

/-- The table of `statics` with the heap value `.heap (statics.address name)` of every name. -/
def values (statics : GroundStatics) : StaticValues :=
  ⟨statics.pointers, fun name => .heap (statics.address name)⟩

/-- `Placed` is `StaticValues.Placed` at the heap values of the addresses (`values`): a word
related to `.heap address` is the pointer to offset 0 of the block of the allocated `address`. -/
theorem placed_iff {input : Clight.ProgramInput} {statics : GroundStatics}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State} :
    statics.Placed input reserved allocation memory ↔
      statics.values.Placed input reserved allocation memory := by
  constructor
  · intro placed entry member
    obtain ⟨block, symbol, reservedBlock, allocated, load⟩ := placed entry member
    exact ⟨block, _, symbol, reservedBlock, trivial, load,
      EmbeddedValueRelation.heap_iff.mpr ⟨allocated, rfl⟩⟩
  · intro placed entry member
    obtain ⟨block, word, symbol, reservedBlock, -, load, related⟩ := placed entry member
    obtain ⟨allocated, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    exact ⟨block, symbol, reservedBlock, allocated, load⟩

end GroundStatics

/-- The allocation that maps the source address `n` to the block `n + 1`, for every `n` below
`memory.nextBlock.toNat - 1`: every valid block of `memory` is the image of one address. -/
def BlockAllocation.identity (memory : Memory.State) : BlockAllocation where
  sourceNext := memory.nextBlock.toNat - 1
  targetNext := memory.nextBlock
  embedding :=
    { toBlock := fun address => FrontendHelpers.positiveAdvance .one address
      maps_below := by
        intro address below
        change @LT.lt Nat _ address (memory.nextBlock.toNat - 1) at below
        rw [FrontendHelpers.positiveAdvance_toNat]
        simp only [Clight.Positive.toNat]
        omega
      injective_below := by
        intro left right _ _ equal
        have := congrArg Clight.Positive.toNat equal
        rw [FrontendHelpers.positiveAdvance_toNat, FrontendHelpers.positiveAdvance_toNat] at this
        simp only [Clight.Positive.toNat] at this
        show @Eq Nat left right
        omega }

/-- `BlockAllocation.identity memory` maps the address `block.toNat - 1` of a valid block to the
block, and the address is allocated. -/
theorem BlockAllocation.identity_toBlock {memory : Memory.State} {block : Block}
    (valid : memory.validBlock block) :
    block.toNat - 1 < (BlockAllocation.identity memory).sourceNext ∧
      (BlockAllocation.identity memory).embedding.toBlock (block.toNat - 1) = block := by
  have positive := Clight.Positive.toNat_pos block
  unfold Memory.State.validBlock at valid
  refine ⟨by simp only [BlockAllocation.identity]; omega, ?_⟩
  apply Clight.Positive.toNat_injective
  simp only [BlockAllocation.identity, FrontendHelpers.positiveAdvance_toNat,
    Clight.Positive.toNat]
  omega

namespace GroundStatics

/--
If the block of the pointer global of every entry `(name, identifier)` of `pointers` holds,
readable as a 64-bit word at offset 0, the pointer to offset 0 of the valid block `target name`,
then the table with the address `(target name).toNat - 1` for each name is placed in `memory` by
`BlockAllocation.identity memory`, with the pointer blocks as the reserved set.
-/
theorem placed_identityAllocation {input : Clight.ProgramInput} {memory : Memory.State}
    {pointers : List (Name × Clight.Ident)} (target : Name → Block)
    (loads : ∀ entry ∈ pointers, ∃ block,
      (Global.ofProgram input).findSymbol entry.2 = some block ∧
        memory.validBlock (target entry.1) ∧
        memory.load .int64 block 0 = some (.pointer (target entry.1) (Offset.ofInt 0))) :
    (GroundStatics.mk pointers fun name => (target name).toNat - 1).Placed input
      ((GroundStatics.mk pointers fun name => (target name).toNat - 1).PointerBlock input)
      (BlockAllocation.identity memory) memory := by
  intro entry member
  obtain ⟨block, symbol, valid, load⟩ := loads entry member
  obtain ⟨allocated, image⟩ := BlockAllocation.identity_toBlock valid
  exact ⟨block, symbol, ⟨entry, member, symbol⟩, allocated, by simpa only [image] using load⟩

end GroundStatics

/-- The allocation that maps the source address `n` to the `n`-th block of `blocks`, a list of
distinct valid blocks of `memory`, for every `n` below the length of `blocks`, at the frontier of
`memory`. -/
def BlockAllocation.ofBlocks (memory : Memory.State) (blocks : List Block)
    (valid : ∀ block ∈ blocks, memory.validBlock block) (distinct : blocks.Nodup) :
    BlockAllocation where
  sourceNext := blocks.length
  targetNext := memory.nextBlock
  embedding :=
    { toBlock := fun address => blocks[address]?.getD .one
      maps_below := by
        intro address below
        rw [List.getElem?_eq_getElem below, Option.getD_some]
        exact valid _ (List.getElem_mem below)
      injective_below := by
        intro left right leftBelow rightBelow equal
        rw [List.getElem?_eq_getElem leftBelow, List.getElem?_eq_getElem rightBelow,
          Option.getD_some, Option.getD_some] at equal
        exact distinct.eq_of_getElem_eq leftBelow rightBelow equal }

namespace GroundStatics

/--
If the block of the pointer global of every entry `(name, identifier)` of `pointers` holds,
readable as a 64-bit word at offset 0, the pointer to offset 0 of the valid block `target name`,
and no `target name` is the block of the pointer global of an entry, then for some source address
of each name the table is placed in `memory` by a world at the frontier of `memory` that avoids
the pointer blocks, with the pointer blocks as the reserved set: the world maps the addresses
to the distinct blocks `target name` (`BlockAllocation.ofBlocks`), and every source address below
its frontier is the address of a name of `pointers`.
-/
theorem placed_avoidingAllocation {input : Clight.ProgramInput} {memory : Memory.State}
    {pointers : List (Name × Clight.Ident)} (target : Name → Block)
    (loads : ∀ entry ∈ pointers, ∃ block,
      (Global.ofProgram input).findSymbol entry.2 = some block ∧
        memory.validBlock (target entry.1) ∧
        memory.load .int64 block 0 = some (.pointer (target entry.1) (Offset.ofInt 0)))
    (notPointer : ∀ entry ∈ pointers, ∀ other ∈ pointers,
      (Global.ofProgram input).findSymbol other.2 ≠ some (target entry.1)) :
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation),
      (GroundStatics.mk pointers address).Placed input
          ((GroundStatics.mk pointers address).PointerBlock input) allocation memory ∧
        allocation.embedding.Avoids ((GroundStatics.mk pointers address).PointerBlock input) ∧
        allocation.targetNext = memory.nextBlock ∧
        ∀ source, source < allocation.sourceNext →
          ∃ entry ∈ pointers, address entry.1 = source := by
  have deduplicated : ∀ list : List Block,
      ∃ distinct : List Block, distinct.Nodup ∧ ∀ block, block ∈ distinct ↔ block ∈ list := by
    intro list
    induction list with
    | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
    | cons head rest induction =>
        obtain ⟨distinct, nodup, members⟩ := induction
        by_cases present : head ∈ distinct
        · refine ⟨distinct, nodup, fun block => ?_⟩
          rw [List.mem_cons, members]
          constructor
          · exact Or.inr
          · rintro (rfl | member)
            · exact (members _).mp present
            · exact member
        · refine ⟨head :: distinct, List.nodup_cons.mpr ⟨present, nodup⟩, fun block => ?_⟩
          rw [List.mem_cons, List.mem_cons, members]
  obtain ⟨blocks, distinct, members⟩ := deduplicated (pointers.map fun entry => target entry.1)
  have origin : ∀ block ∈ blocks, ∃ entry ∈ pointers, target entry.1 = block :=
    fun block member => List.mem_map.mp ((members block).mp member)
  have valid : ∀ block ∈ blocks, memory.validBlock block := by
    intro block member
    obtain ⟨entry, entryMember, rfl⟩ := origin block member
    obtain ⟨_, _, valid, _⟩ := loads entry entryMember
    exact valid
  have listed : ∀ entry ∈ pointers, target entry.1 ∈ blocks := fun entry member =>
    (members _).mpr (List.mem_map_of_mem member)
  refine ⟨fun name => blocks.idxOf (target name),
    BlockAllocation.ofBlocks memory blocks valid distinct, ?_, ?_, rfl, ?_⟩
  · intro entry member
    obtain ⟨block, symbol, _, load⟩ := loads entry member
    have below := List.idxOf_lt_length_of_mem (listed entry member)
    refine ⟨block, symbol, ⟨entry, member, symbol⟩, below, ?_⟩
    change memory.load .int64 block 0 =
      some (.pointer (blocks[blocks.idxOf (target entry.1)]?.getD .one) (Offset.ofInt 0))
    rw [List.getElem?_eq_getElem below, Option.getD_some, List.getElem_idxOf below]
    exact load
  · intro address below pointerBlock
    obtain ⟨other, otherMember, symbol⟩ := pointerBlock
    change (Global.ofProgram input).findSymbol other.2 = some (blocks[address]?.getD .one)
      at symbol
    rw [List.getElem?_eq_getElem below, Option.getD_some] at symbol
    obtain ⟨entry, entryMember, image⟩ := origin _ (List.getElem_mem below)
    rw [← image] at symbol
    exact notPointer entry entryMember other otherMember symbol
  · intro source below
    obtain ⟨entry, entryMember, image⟩ := origin _ (List.getElem_mem below)
    refine ⟨entry, entryMember, ?_⟩
    change blocks.idxOf (target entry.1) = source
    rw [image]
    exact distinct.idxOf_getElem source below

end GroundStatics

namespace GroundStatics

/-- The static address of `name` in `statics`, the argument of `Primitives.withGroundStatics`:
`statics.address name` when `name` is the name of an entry, and `none` otherwise. -/
def staticAddress (statics : GroundStatics) (name : Name) : Option SourceAddress :=
  if statics.pointers.any (fun entry => entry.1 == name) then some (statics.address name) else none

/-- The name of an entry has its static address. -/
theorem staticAddress_of_mem {statics : GroundStatics} {name : Name} {identifier : Clight.Ident}
    (member : (name, identifier) ∈ statics.pointers) :
    statics.staticAddress name = some (statics.address name) := by
  have found : statics.pointers.any (fun entry => entry.1 == name) = true :=
    List.any_eq_true.mpr ⟨_, member, beq_self_eq_true name⟩
  simp only [staticAddress, found, ↓reduceIte]

/--
Under `Primitives.withGroundStatics statics.staticAddress`, for every primitives, the call of the
name of an entry of `statics` with no arguments, from a state whose heap holds an uncounted object
at the address of the name, returns that address and leaves the state unchanged.
-/
theorem withGroundStatics_read (primitives : CertiLean.Runtime.Primitives)
    {statics : GroundStatics} {name : Name} {identifier : Clight.Ident}
    (member : (name, identifier) ∈ statics.pointers) {state : CertiLean.Runtime.State}
    {object : CertiLean.Runtime.HeapObject}
    (lookup : state.heap (statics.address name) = some object)
    (uncounted : object.header.references = .uncounted) :
    (primitives.withGroundStatics statics.staticAddress).call name [] state state
      (.heap (statics.address name)) := by
  have static := staticAddress_of_mem member
  simp only [CertiLean.Runtime.Primitives.withGroundStatics, static, Option.isSome_some,
    ↓reduceIte]
  exact .read static lookup uncounted

end GroundStatics

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- A word that represents a ground value other than a boxed scalar is the pointer to offset 0 of
a valid block. -/
theorem GroundRepresents.pointer {memory : Memory.State} {environment : Environment}
    {word : Value} {value : ToClight.GroundValue}
    (represents : GroundRepresents memory environment word value)
    (notBoxed : ∀ scalar, value ≠ .boxed scalar) :
    ∃ target, memory.validBlock target ∧ word = .pointer target (Offset.ofInt 0) := by
  cases represents with
  | boxed scalar => exact (notBoxed scalar rfl).elim
  | string target _ valid _ _ => exact ⟨target, valid, rfl⟩
  | constructor target _ _ _ _ valid => exact ⟨target, valid, rfl⟩
  | array target _ _ valid => exact ⟨target, valid, rfl⟩
  | closure target _ _ _ _ _ valid => exact ⟨target, valid, rfl⟩
  | byteArray target _ _ valid => exact ⟨target, valid, rfl⟩

/-- In the initial memory of a program whose definitions have distinct names, the block of every
symbol of the global environment of the program is valid. -/
theorem initialMemory_findSymbol_validBlock {program : Clight.ProgramInput}
    {memory : Memory.State} {identifier : Clight.Ident} {block : Block}
    (namesNodup : (program.definitions.map Prod.fst).Nodup)
    (initialized : initialMemory program = some memory)
    (symbol : (ofProgram program).findSymbol identifier = some block) :
    memory.validBlock block := by
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp
    (ofDefinitions_findSymbol_some_implies_name_mem program.publicNames program.definitions
      identifier block symbol)
  obtain ⟨before, after, _, symbolOf, valid, preservation⟩ :=
    allocateGlobals_mem_allocateGlobal (ofProgram program) (empty program.publicNames)
      Memory.empty memory program.definitions entry.1 entry.2 rfl namesNodup member
      (by simpa only [initialMemory] using initialized)
  have same : (ofProgram program).findSymbol entry.1 = some before.nextBlock := by
    simpa only [ofProgram, ofDefinitions] using symbolOf
  rw [symbol] at same
  cases same
  exact preservation.validBlock valid

end CertiLean.CompCert.V318.Concrete.Global

namespace CertiLean.EmitC.ToClight

/-- The C name of the global whose address the pointer global `name` among the items `items`
holds: for a global of a pointer type whose initializer `constantWord` reads as the address of a
global, the name of that global. -/
def pointerTarget? (items : List Surface.ExternalItem) (name : String) : Option String :=
  match findGlobalDefinition? items name with
  | none => none
  | some definition =>
      match definition.type, definition.initializer with
      | .pointer _, some (.expression value) =>
          match constantWord objectSizeOf value with
          | some (.address target) => some target
          | _ => none
      | _, _ => none

end CertiLean.EmitC.ToClight

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

namespace GroundStatics

/--
The pointer global `name` whose target `pointerTarget?` reads from the items of the translation
unit of an LP64 complete-program certificate, and that target, have valid blocks in the initial
memory of its program: the C name `name` names a block of `Global.ofProgram certificate.program`
that is valid in that memory and holds, readable as a 64-bit word at offset 0, the pointer to
offset 0 of the block of the C name `target`, which is valid in that memory too.
-/
theorem _root_.CertiLean.EmitC.Program.Certificate.pointerTarget?_load
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Program.Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : Global.initialMemory certificate.program = some memory)
    {name target : String}
    (read : ToClight.pointerTarget? certificate.surfaceUnit.items name = some target) :
    ∃ block targetBlock,
      (Global.ofProgram certificate.program).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block ∧
      memory.validBlock block ∧
      (Global.ofProgram certificate.program).findSymbol
          (LP64ClightContext.sourceIdentifier target) = some targetBlock ∧
      memory.validBlock targetBlock ∧
      memory.load .int64 block 0 = some (.pointer targetBlock (Offset.ofInt 0)) := by
  unfold ToClight.pointerTarget? at read
  simp only [← ToClight.surfaceSizeOf_sourceIdentifier] at read
  cases found : ToClight.findGlobalDefinition? certificate.surfaceUnit.items name with
  | none => simp [found] at read
  | some definition =>
      obtain ⟨member, name_eq⟩ := ToClight.findGlobalDefinition?_eq_some found
      subst name_eq
      simp only [found] at read
      split at read
      · rename_i pointee value type_eq initializer_eq
        split at read
        · rename_i address word
          cases read
          obtain ⟨identifier, block, targetBlock, identifier_eq, symbol, valid, targetSymbol,
              load⟩ := certificate.addressGlobal_load initialized member type_eq initializer_eq word
          cases identifier_eq
          exact ⟨block, targetBlock, symbol, valid, targetSymbol,
            Global.initialMemory_findSymbol_validBlock
              (Program.assemble_definitionNamesNodup _ _ _ _ _ _ certificate.assemble_eq)
              initialized targetSymbol, load⟩
        · cases read
      · cases read

/--
The pointer globals of the ground statics of an LP64 complete-program certificate in the initial
memory of its program. For a list `pointers` of closed-term names with the identifiers of their
pointer globals, no two with the same name, where the identifier of each entry is the source
identifier of a C name whose pointer global holds the address of a global (`pointerTarget?`, in the
items of the certified translation unit) whose source identifier is the identifier of no entry,
there is a valid block for each name such that the block of the pointer global of each entry is
valid and holds, readable as a 64-bit word at offset 0, the pointer to offset 0 of the block of
its name, which is the block of the pointer global of no entry.
-/
theorem pointerTargets_initialMemory
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Program.Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : Global.initialMemory certificate.program = some memory)
    {pointers : List (Name × Clight.Ident)}
    (distinct : (pointers.map Prod.fst).Nodup)
    (reads : ∀ entry ∈ pointers, ∃ cName target,
      entry.2 = LP64ClightContext.sourceIdentifier cName ∧
        ToClight.pointerTarget? certificate.surfaceUnit.items cName = some target ∧
        ∀ other ∈ pointers, other.2 ≠ LP64ClightContext.sourceIdentifier target) :
    ∃ target : Name → Block, ∀ entry ∈ pointers, ∃ block,
      (Global.ofProgram certificate.program).findSymbol entry.2 = some block ∧
        memory.validBlock (target entry.1) ∧
        memory.load .int64 block 0 = some (.pointer (target entry.1) (Offset.ofInt 0)) ∧
        (∀ other ∈ pointers,
          (Global.ofProgram certificate.program).findSymbol other.2 ≠ some (target entry.1)) ∧
        memory.validBlock block := by
  have targetReads : ∀ entry ∈ pointers, ∃ cName target,
      entry.2 = LP64ClightContext.sourceIdentifier cName ∧
        ToClight.pointerTarget? certificate.surfaceUnit.items cName = some target :=
    fun entry member => (reads entry member).imp fun _ ⟨target, identifier_eq, read, _⟩ =>
      ⟨target, identifier_eq, read⟩
  obtain ⟨target, loads⟩ : ∃ target : Name → Block, ∀ entry ∈ pointers, ∃ block,
      (Global.ofProgram certificate.program).findSymbol entry.2 = some block ∧
        memory.validBlock (target entry.1) ∧
        memory.load .int64 block 0 = some (.pointer (target entry.1) (Offset.ofInt 0)) ∧
        memory.validBlock block := by
    clear reads
    induction pointers with
    | nil => exact ⟨fun _ => .one, fun _ member => nomatch member⟩
    | cons head rest induction =>
        rw [List.map_cons, List.nodup_cons] at distinct
        obtain ⟨target, restLoads⟩ :=
          induction distinct.2 fun entry member => targetReads entry (.tail _ member)
        obtain ⟨cName, address, identifier_eq, read⟩ := targetReads head (.head _)
        obtain ⟨block, headTarget, symbol, pointerValid, _, valid, load⟩ :=
          certificate.pointerTarget?_load initialized read
        refine ⟨fun name => if name = head.1 then headTarget else target name, ?_⟩
        intro entry member
        cases member with
        | head =>
            exact ⟨block, by rw [identifier_eq]; exact symbol, by simpa using valid,
              by simpa using load, pointerValid⟩
        | tail _ member =>
            have other : entry.1 ≠ head.1 := fun same =>
              distinct.1 (same ▸ List.mem_map_of_mem member)
            simpa only [other, ↓reduceIte] using restLoads entry member
  refine ⟨target, fun entry member => ?_⟩
  obtain ⟨block, symbol, valid, load, pointerValid⟩ := loads entry member
  obtain ⟨cName, address, identifier_eq, read, outside⟩ := reads entry member
  obtain ⟨pointerBlock, targetBlock, pointerSymbol, _, targetSymbol, _, pointerLoad⟩ :=
    certificate.pointerTarget?_load initialized read
  rw [← identifier_eq, symbol] at pointerSymbol
  cases pointerSymbol
  rw [load] at pointerLoad
  cases pointerLoad
  refine ⟨block, symbol, valid, load, fun other otherMember otherSymbol => ?_, pointerValid⟩
  exact outside other otherMember
    ((Global.ofProgram_symbolsDistinct _).injective _ _ _ otherSymbol targetSymbol)

/--
The ground statics of an LP64 complete-program certificate are placed in the initial memory of its
program. For a list `pointers` of closed-term names with the identifiers of their pointer globals,
no two with the same name, where the identifier of each entry is the source identifier of a C name
whose pointer global holds the address of a global (`pointerTarget?`, in the items of the
certified translation unit) whose source identifier is the identifier of no entry, there is a
source address for each name such that the table is placed in the initial memory by
`BlockAllocation.identity`, with the pointer blocks of the table as the reserved set.
-/
theorem placed_initialMemory
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Program.Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : Global.initialMemory certificate.program = some memory)
    {pointers : List (Name × Clight.Ident)}
    (distinct : (pointers.map Prod.fst).Nodup)
    (reads : ∀ entry ∈ pointers, ∃ cName target,
      entry.2 = LP64ClightContext.sourceIdentifier cName ∧
        ToClight.pointerTarget? certificate.surfaceUnit.items cName = some target ∧
        ∀ other ∈ pointers, other.2 ≠ LP64ClightContext.sourceIdentifier target) :
    ∃ address : Name → SourceAddress,
      (GroundStatics.mk pointers address).Placed certificate.program
        ((GroundStatics.mk pointers address).PointerBlock certificate.program)
        (BlockAllocation.identity memory) memory := by
  obtain ⟨target, loads⟩ := pointerTargets_initialMemory certificate initialized distinct reads
  exact ⟨_, placed_identityAllocation target fun entry member =>
    (loads entry member).imp fun _ ⟨symbol, valid, load, _⟩ => ⟨symbol, valid, load⟩⟩

/--
The ground statics of an LP64 complete-program certificate are placed in the initial memory of its
program by a world that avoids their valid pointer blocks. For a list `pointers` as in
`placed_initialMemory`, there are a source address for each name and a world at the frontier of
the initial memory that avoids the pointer blocks of the table, such that the table is placed in
the initial memory in that world, with the pointer blocks as the reserved set, every pointer
block is a valid block of the initial memory, and every source address below the frontier of the
world is the address of a name of `pointers`.
-/
theorem placed_avoids_initialMemory
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Program.Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : Global.initialMemory certificate.program = some memory)
    {pointers : List (Name × Clight.Ident)}
    (distinct : (pointers.map Prod.fst).Nodup)
    (reads : ∀ entry ∈ pointers, ∃ cName target,
      entry.2 = LP64ClightContext.sourceIdentifier cName ∧
        ToClight.pointerTarget? certificate.surfaceUnit.items cName = some target ∧
        ∀ other ∈ pointers, other.2 ≠ LP64ClightContext.sourceIdentifier target) :
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation),
      (GroundStatics.mk pointers address).Placed certificate.program
          ((GroundStatics.mk pointers address).PointerBlock certificate.program) allocation
          memory ∧
        (∀ block, (GroundStatics.mk pointers address).PointerBlock certificate.program block →
          memory.validBlock block) ∧
        allocation.embedding.Avoids
          ((GroundStatics.mk pointers address).PointerBlock certificate.program) ∧
        allocation.targetNext = memory.nextBlock ∧
        ∀ source, source < allocation.sourceNext →
          ∃ entry ∈ pointers, address entry.1 = source := by
  obtain ⟨target, loads⟩ := pointerTargets_initialMemory certificate initialized distinct reads
  obtain ⟨address, allocation, placed, avoids, frontier, onto⟩ :=
    placed_avoidingAllocation target (fun entry member =>
      (loads entry member).imp fun _ ⟨symbol, valid, load, _⟩ => ⟨symbol, valid, load⟩)
      fun entry member => (loads entry member).elim fun _ ⟨_, _, _, outside, _⟩ => outside
  refine ⟨address, allocation, placed, ?_, avoids, frontier, onto⟩
  rintro block ⟨entry, member, symbol⟩
  obtain ⟨pointerBlock, pointerSymbol, _, _, _, valid⟩ := loads entry member
  rw [symbol] at pointerSymbol
  cases pointerSymbol
  exact valid

/-- The source state of the static objects `objects` below the source frontier `sourceNext`: no
locals, the object `objects address` at every source address below `sourceNext` and no object at
any other address, and the frontier `sourceNext`. -/
def initialSourceOf (sourceNext : SourceAddress)
    (objects : SourceAddress → CertiLean.Runtime.HeapObject) : CertiLean.Runtime.State where
  locals := fun _ => none
  heap := fun address => if address < sourceNext then some (objects address) else none
  next := sourceNext

/-- `initialSourceOf sourceNext objects` holds `objects address` at every address below
`sourceNext`. -/
theorem initialSourceOf_heap {sourceNext : SourceAddress}
    {objects : SourceAddress → CertiLean.Runtime.HeapObject} {address : SourceAddress}
    (below : address < sourceNext) :
    (initialSourceOf sourceNext objects).heap address = some (objects address) := by
  simp only [initialSourceOf, below, ↓reduceIte]

/-- The source state of the ground statics below the source frontier `sourceNext`: no locals, the
uncounted ground string object `HeapObject.groundString (text address)` at every source address
below `sourceNext` and no object at any other address, and the frontier `sourceNext`. -/
def initialSource (sourceNext : SourceAddress) (text : SourceAddress → String) :
    CertiLean.Runtime.State :=
  initialSourceOf sourceNext fun address =>
    CertiLean.Runtime.HeapObject.groundString (text address)

/-- `initialSource sourceNext text` holds the ground string object of `text address` at every
address below `sourceNext`. -/
theorem initialSource_heap {sourceNext : SourceAddress} {text : SourceAddress → String}
    {address : SourceAddress} (below : address < sourceNext) :
    (initialSource sourceNext text).heap address =
      some (CertiLean.Runtime.HeapObject.groundString (text address)) :=
  initialSourceOf_heap below

end GroundStatics

/-- **The source state of static objects is related to a memory that represents them.** The
source state `GroundStatics.initialSourceOf` at the source frontier of a world that avoids the
reserved blocks and whose target frontier is that of `memory` is in `AllocationStateRelation` with
the world and `memory` when every object below the frontier is valid in the 64-bit runtime and
the block of the address of every constructor object represents it in the world
(`EmbeddedConstructorBlockRelation`). -/
theorem AllocationStateRelation.ofInitialObjects
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State}
    (avoids : allocation.embedding.Avoids reserved)
    (frontier : allocation.targetNext = memory.nextBlock)
    {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (valid : ∀ address, address < allocation.sourceNext →
      (objects address).Valid CertiLean.RuntimeLimits.lean64)
    (constructors : ∀ address, address < allocation.sourceNext →
      ∀ objectFields usizeFields scalarBytes,
        (objects address).payload = .constructor objectFields usizeFields scalarBytes →
        EmbeddedConstructorBlockRelation ids allocation.embedding (objects address).header
          objectFields usizeFields scalarBytes memory (allocation.embedding address)) :
    AllocationStateRelation ids reserved allocation
      (GroundStatics.initialSourceOf allocation.sourceNext objects) memory where
  sourceNext_eq := rfl
  targetNext_eq := frontier.symm
  sourceWellFormed :=
    { heapBelowNext := by
        intro address object lookup
        by_cases below : address < allocation.sourceNext
        · exact below
        · simp only [GroundStatics.initialSourceOf, below, ↓reduceIte, reduceCtorEq] at lookup
      validObjects := by
        intro address object lookup
        by_cases below : address < allocation.sourceNext
        · rw [GroundStatics.initialSourceOf_heap below] at lookup
          cases lookup
          exact valid address below
        · simp only [GroundStatics.initialSourceOf, below, ↓reduceIte, reduceCtorEq] at lookup }
  avoidsReserved := avoids
  constructors := by
    intro address object objectFields usizeFields scalarBytes lookup payload
    by_cases below : address < allocation.sourceNext
    · rw [GroundStatics.initialSourceOf_heap below] at lookup
      cases lookup
      exact constructors address below objectFields usizeFields scalarBytes payload
    · simp only [GroundStatics.initialSourceOf, below, ↓reduceIte, reduceCtorEq] at lookup

/-- The source state `GroundStatics.initialSource` at the source frontier of a world, for every
choice of texts, is related to every memory at the target frontier of the world in the world, for
every set `reserved` of blocks that the world avoids: its heap lies below its frontier, its objects
are valid, and it has no constructor object. -/
theorem AllocationStateRelation.ofInitialSource
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State}
    (avoids : allocation.embedding.Avoids reserved)
    (frontier : allocation.targetNext = memory.nextBlock) (text : SourceAddress → String) :
    AllocationStateRelation ids reserved allocation
      (GroundStatics.initialSource allocation.sourceNext text) memory :=
  ofInitialObjects avoids frontier
    (fun _ _ => CertiLean.Runtime.HeapObject.groundString_valid _)
    fun _ _ _ _ _ payload => by cases payload

end CertiLean.CompCert.V318.Concrete.Runtime
