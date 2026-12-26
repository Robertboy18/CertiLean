/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Warm.Initial
import CertiLean.EndToEnd.Closing.Ground.ValueWorld
import CertiLean.EndToEnd.Closing.Once.Cold
import CertiLean.EndToEnd.Contract.HeaderWarmShapedInitial

/-!
# The warm module route with ground statics and once cells, at the initial memory

`Closing.WarmModuleCallRefinesAt.valueInitialRuns` (Closing/Warm/Initial.lean) discharges the
premise `Closing.TablesWarm` of the warm module route at the world of the initial memory whose
objects are the string and constructor objects of the ground statics, when the module reads no
once cell. This file does the same for a module that reads once cells too: the cells are cold at
the initial memory (`OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck`), and storing the
value of each cell into its slot and the state 1 into its cell makes them warm
(`OnceStatics.warm_of_coldStores`) and leaves every other block unchanged. The statics stay placed
and the world stays related to its source state across those stores, since the pointer globals
of the statics and the globals of their objects are no slot or cell global of the table: the
kernel's check `Closing.Input.cellsApartCheck` compares the identifiers, and distinct identifiers
name distinct blocks (`Global.ofProgram_symbolsDistinct`). The reserved blocks are the pointer
blocks of the statics and the slot and cell blocks of the table (`groundCellReserved`).

The source state has the objects of the statics and no other object, so a cell whose value is a
heap address has no world here: the premise `targets` asks for a word of the value of each cell
in every world, which a tagged scalar has (`OnceStatics.readBack_of_isObject`,
`cellTarget_of_tagged`), and so does every scalar (`cellTarget_of_scalar`).

* `groundCellValue`: the value of a name, the heap value of its address for a static and the
  value of its cell otherwise.
* `groundCellReserved`: the pointer blocks of the statics and the slot and cell blocks of the
  cells.
* `Closing.Input.cellsApartCheck`, `Closing.Input.of_cellsApartCheck`: the kernel's check that no
  cell has the name of a static and that no slot or cell identifier is the identifier of a pointer
  global of a static or of the global it points to, and its soundness.
* `cellTarget_of_scalar`, `cellTarget_of_tagged`, `cellTargets_of_words`: a scalar, and a tagged
  scalar below the small-number bound, has a word in every world that reads back at its slot
  chunk; the premise `targets` at a table of cells whose values are such words
  (`cellTargets_of_scalar` at a table of scalar cells).
* `Closing.Input.cellStores`, `Closing.Input.cellsInitialWorld`: the world of the initial memory
  with the values of the cells stored, where the cells are warm, the statics stay placed, the world
  stays related to its source state and every reserved block is valid.
* `WarmModuleCellInitialRuns`: the run from the world of the initial memory with the values of
  the cells stored.
* `WarmModuleCallRefinesAt.cellInitialRuns`: the kernel's checks of the statics and the cells and
  the claim at `Closing.TablesWarm` give `WarmModuleCellInitialRuns`.
* `CellsInitialized`: for each cell, an initializer defined in the program whose call returns
  the value of the cell (`OnceInitRefines`).
* `WarmModuleClosedCellRuns`: `WarmModuleCellInitialRuns` with `CellsInitialized`.

## Scope

Every program, every runtime interface, every module, every table of ground statics, every table
of once cells whose values have words in every world, and every body: the theorems are not about
one example. They state a call from one world, not the startup of the whole program: no theorem
here identifies the memory with the cells stored with a run of the program's initializers.
`WarmModuleClosedCellRuns` relates the stored values to the initializers only through their calls
(`OnceInitRefines`), each of which returns the value stored in its cell.
-/

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The value of the name `name` at the table of statics `pointers` with the source addresses
`address` and the values of once cells `cellValue`: the heap value of its address for a name of
`pointers`, and the value of its cell otherwise. -/
def groundCellValue (pointers : List (Name × Clight.Ident)) (address : Name → SourceAddress)
    (cellValue : Name → SourceValue) (name : Name) : SourceValue :=
  if pointers.any (·.1 == name) then .heap (address name) else cellValue name

/-- The name of an entry of the table of statics has the heap value of its address. -/
theorem groundCellValue_of_mem {pointers : List (Name × Clight.Ident)}
    {address : Name → SourceAddress} {cellValue : Name → SourceValue}
    {entry : Name × Clight.Ident} (member : entry ∈ pointers) :
    groundCellValue pointers address cellValue entry.1 = .heap (address entry.1) := by
  have found : pointers.any (·.1 == entry.1) = true :=
    List.any_eq_true.mpr ⟨entry, member, beq_self_eq_true _⟩
  simp only [groundCellValue, found, ite_true]

/-- A name of no entry of the table of statics has the value of its cell. -/
theorem groundCellValue_of_apart {pointers : List (Name × Clight.Ident)}
    {address : Name → SourceAddress} {cellValue : Name → SourceValue} {name : Name}
    (apart : ∀ entry ∈ pointers, entry.1 ≠ name) :
    groundCellValue pointers address cellValue name = cellValue name := by
  have missing : pointers.any (·.1 == name) = false := by
    rw [List.any_eq_false]
    intro entry member same
    exact apart entry member (beq_iff_eq.mp same)
  simp [groundCellValue, missing]

/-- The pointer blocks of the table of statics `pointers` at the addresses `address` and the
slot and cell blocks of the table of once cells `cells`, in `Global.ofProgram input`. -/
def groundCellReserved (input : Clight.ProgramInput) (pointers : List (Name × Clight.Ident))
    (address : Name → SourceAddress) (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (block : Block) : Prop :=
  (GroundStatics.mk pointers address).PointerBlock input block ∨
    OnceStatics.CellBlock input (cells.map fun entry => (entry.1, entry.2.2)) block

namespace Input

/-- The kernel's check that the table of once cells `cells` is apart from the ground statics
`names` (each name with the C name of its pointer global): no cell has the name of a static, and
neither the slot nor the cell identifier of a cell is the LP64 identifier of the pointer global
of a static or of the global that pointer global points to (`ToClight.pointerTarget?`). -/
noncomputable def cellsApartCheck (input : Input) (names : List (Name × String))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Bool :=
  cells.all fun entry => names.all fun static =>
    decide (static.1 ≠ entry.1) &&
      [entry.2.2.1, entry.2.2.2].all fun identifier =>
        decide (identifier ≠ LP64ClightContext.sourceIdentifier static.2) &&
          match ToClight.pointerTarget? input.programCertificate.surfaceUnit.items static.2 with
          | some target => decide (identifier ≠ LP64ClightContext.sourceIdentifier target)
          | none => true

/-- `cellsApartCheck` is sound: for every cell and every static, the names differ, and the slot
and the cell identifier of the cell are neither the identifier of the pointer global of the static
nor that of the global it points to. -/
theorem of_cellsApartCheck {input : Input} {names : List (Name × String)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (checked : input.cellsApartCheck names cells = true) :
    ∀ entry ∈ cells, ∀ static ∈ names, static.1 ≠ entry.1 ∧
      ∀ identifier, (identifier = entry.2.2.1 ∨ identifier = entry.2.2.2) →
        identifier ≠ LP64ClightContext.sourceIdentifier static.2 ∧
          ∀ target, ToClight.pointerTarget? input.programCertificate.surfaceUnit.items static.2 =
              some target →
            identifier ≠ LP64ClightContext.sourceIdentifier target := by
  intro entry member static staticMember
  have holds := List.all_eq_true.mp (List.all_eq_true.mp checked entry member) static staticMember
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
    Bool.and_true] at holds
  obtain ⟨name, ⟨slotPointer, slotTarget⟩, cellPointer, cellTarget⟩ := holds
  refine ⟨name, fun identifier listed => ?_⟩
  rcases listed with rfl | rfl
  · refine ⟨slotPointer, fun target pointer => ?_⟩
    simp only [pointer, decide_eq_true_eq] at slotTarget
    exact slotTarget
  · refine ⟨cellPointer, fun target pointer => ?_⟩
    simp only [pointer, decide_eq_true_eq] at cellTarget
    exact cellTarget

end Input

/-- A scalar has a word in every world, the word of its case of `ValueRelation`, and the word
reads back at the slot chunk of the scalar: the access mode of the Clight type of the scalar's
type is that chunk (`GeneratedValueType.accessMode_slotChunk`) and the word is canonical for that
type (`GeneratedValueType.canonicalFor`). -/
theorem cellTarget_of_scalar (scalar : CertiLean.Runtime.Scalar) (allocation : BlockAllocation) :
    ∃ target, EmbeddedValueRelation allocation.embedding (.scalar scalar) target ∧
      Memory.decode (OnceStatics.slotChunk (.scalar scalar))
        (Memory.encode (OnceStatics.slotChunk (.scalar scalar)) target) = target := by
  have typed := GeneratedValueType.scalar scalar
  obtain ⟨target, related⟩ :
      ∃ target, EmbeddedValueRelation allocation.embedding (.scalar scalar) target := by
    cases scalar with
    | uint8 value => exact ⟨_, ⟨.uint8 value, trivial⟩⟩
    | uint16 value => exact ⟨_, ⟨.uint16 value, trivial⟩⟩
    | uint32 value => exact ⟨_, ⟨.uint32 value, trivial⟩⟩
    | uint64 value => exact ⟨_, ⟨.uint64 value, trivial⟩⟩
    | usize value => exact ⟨_, ⟨.usize value, trivial⟩⟩
    | floatBits bits => exact ⟨_, ⟨.floatBits bits, trivial⟩⟩
    | float32Bits bits => exact ⟨_, ⟨.float32Bits bits, trivial⟩⟩
  obtain ⟨surface, surfaceEmission⟩ :
      ∃ surface, Direct.ofImpureType scalar.impureType = .ok surface := by
    cases scalar <;> exact ⟨_, rfl⟩
  obtain ⟨valueType, slotLowering⟩ :
      ∃ valueType, ToClight.ofType LP64ClightContext.context surface = .ok valueType := by
    cases scalar <;> cases Except.ok.inj (surfaceEmission.symm.trans rfl) <;>
      simp [ToClight.ofType, ToClight.sizeType, ToClight.intType, LP64ClightContext.context,
        Surface.TargetModel.lp64, Pure.pure, Except.pure]
  exact ⟨target, related, Memory.decode_encode_of_canonical
    (typed.accessMode_slotChunk surfaceEmission slotLowering)
    (typed.canonicalFor surfaceEmission slotLowering related.representation)⟩

/-- A tagged scalar `lean_box(payload)` below the small-number bound of the 64-bit runtime has a
word in every world, the tagged word of its case of `ValueRelation`, and the word reads back at
the slot chunk of an object (`OnceStatics.readBack_of_isObject`). -/
theorem cellTarget_of_tagged {payload : Nat}
    (fits : payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (allocation : BlockAllocation) :
    ∃ target, EmbeddedValueRelation allocation.embedding (.tagged payload) target ∧
      Memory.decode (OnceStatics.slotChunk (.tagged payload))
        (Memory.encode (OnceStatics.slotChunk (.tagged payload)) target) = target :=
  ⟨_, ⟨.tagged payload fits, trivial⟩,
    OnceStatics.readBack_of_isObject (allocation := allocation) ⟨.tagged payload fits, trivial⟩
      trivial⟩

/-- The premise `targets` of `WarmModuleCallRefinesAt.cellInitialRuns` at every table of once
cells whose values are scalars (`cellTarget_of_scalar`) or tagged scalars below the small-number
bound of the 64-bit runtime (`cellTarget_of_tagged`). -/
theorem cellTargets_of_words {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {cellValue : Name → SourceValue}
    (words : ∀ entry ∈ cells, (∃ scalar, cellValue entry.1 = .scalar scalar) ∨
      ∃ payload, cellValue entry.1 = .tagged payload ∧
        payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64) :
    ∀ entry ∈ cells, ∀ allocation : BlockAllocation, ∃ target,
      EmbeddedValueRelation allocation.embedding (cellValue entry.1) target ∧
        Memory.decode (OnceStatics.slotChunk (cellValue entry.1))
          (Memory.encode (OnceStatics.slotChunk (cellValue entry.1)) target) = target := by
  intro entry member allocation
  rcases words entry member with ⟨scalar, isScalar⟩ | ⟨payload, isTagged, fits⟩
  · rw [isScalar]
    exact cellTarget_of_scalar scalar allocation
  · rw [isTagged]
    exact cellTarget_of_tagged fits allocation

/-- The premise `targets` of `WarmModuleCallRefinesAt.cellInitialRuns` at every table of once
cells whose values are scalars: `cellTargets_of_words`. -/
theorem cellTargets_of_scalar {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {cellValue : Name → SourceValue}
    (scalars : ∀ entry ∈ cells, ∃ scalar, cellValue entry.1 = .scalar scalar) :
    ∀ entry ∈ cells, ∀ allocation : BlockAllocation, ∃ target,
      EmbeddedValueRelation allocation.embedding (cellValue entry.1) target ∧
        Memory.decode (OnceStatics.slotChunk (cellValue entry.1))
          (Memory.encode (OnceStatics.slotChunk (cellValue entry.1)) target) = target :=
  cellTargets_of_words fun entry member => .inl (scalars entry member)

/--
The initial memory of the program with the values of the once cells stored, and a run `runs` from
there: `program` has an initial memory `memory`; for some source addresses `address` of the names
of `pointers`, world `allocation` and objects `objects` the facts of the world of the initial
memory with these objects hold (`GroundValueInitialWorld`); and some memory `warmMemory` with the
frontier of `memory`, which agrees with it at every block that is no slot or cell block of the
table (`OnceStatics.CellBlock`) and where the table of cells with the values `cellValue` is warm
(`OnceStatics.Warm`), meets `runs` at the stored values of both tables (`groundCellValue`), the
pointer blocks of the statics and the slot and cell blocks of the cells as the reserved set
(`groundCellReserved`), the world `allocation`, the source state `GroundStatics.initialSourceOf`
of the objects and `warmMemory`: no premise about the caller world is left.
-/
def CellInitialRunsWith (program : CheckedProgram) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (strings : List (Name × String))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (cellValue : Name → SourceValue)
    (runs : (Name → SourceValue) → (Block → Prop) → BlockAllocation → CertiLean.Runtime.State →
      Memory.State → Prop) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects ∧
        ∃ warmMemory : Memory.State, warmMemory.nextBlock = memory.nextBlock ∧
          (∀ block, ¬ OnceStatics.CellBlock program.input
              (cells.map fun entry => (entry.1, entry.2.2)) block →
            memory.AgreesAt warmMemory block) ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2))
              (groundCellValue pointers address cellValue)).Warm program.input
            (groundCellReserved program.input pointers address cells) allocation warmMemory ∧
          runs (groundCellValue pointers address cellValue)
            (groundCellReserved program.input pointers address cells) allocation
            (GroundStatics.initialSourceOf allocation.sourceNext objects) warmMemory

/-- The run of a member of a module of the warm module route that reads ground statics and once
cells, at the initial memory of the program with the values of the cells stored
(`CellInitialRunsWith`): the Clight function `function` runs the body `code` of `declaration` over
the stored values of both tables (`tablesStored`) with the closed calls of the module `P`, in the
runtime interface `runtime` (`WarmModuleCallRefinesFrom`). -/
def WarmModuleCellInitialRuns (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (declarations : List (Decl .impure)) (pointers : List (Name × Clight.Ident))
    (strings : List (Name × String)) (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (cellValue : Name → SourceValue) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CellInitialRunsWith program declarations pointers strings cells cellValue
    fun stored reserved allocation state memory =>
      WarmModuleCallRefinesFrom program runtime (tablesStored pointers cells stored) reserved
        allocation memory state P function declaration code

/-- **The world of the initial memory, with its once cells cold.** For the table `pointers` of the
names `names` with their LP64 Clight identifiers that passes the kernel's checks
`Closing.Input.groundReadCheck` and `Closing.Input.groundValueCheck` (the world of
`Closing.Input.groundValueInitialWorld`), and a table of once cells `cells` that passes
`OnceStatics.cellsDefinedCheck` at chunks `chunk` and is apart from the statics (`apartChecked`): at
the world of the initial memory, no block of an object of the world is a slot or cell block of the
table (`OnceStatics.CellBlock`), every slot and cell block is a valid block of the memory, and no
pointer block of the statics is one. For all values `cellValue`, every cell has its own value
(`groundCellValue`), and when the chunks are at least as wide as the slot chunks of the values, the
table is cold (`OnceStatics.ColdOrWarm` with no filled cell) at the pointer blocks of the statics
and the slot and cell blocks (`groundCellReserved`). For every certify input and both tables. -/
theorem Input.coldCellWorld {input : Input} {pointers : List (Name × Clight.Ident)}
    {names : List (Name × String)}
    (table : pointers =
      names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (checked : input.groundValueCheck names strings = true)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {chunk : Name → Clight.MemoryChunk}
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      (cells.map fun entry => (entry.1, entry.2.2)) chunk = true)
    (apartChecked : input.cellsApartCheck names cells = true) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
        (objects : SourceAddress → CertiLean.Runtime.HeapObject),
        GroundValueInitialWorld input.program input.recording.internalized.declarations.toList
            pointers strings memory address allocation objects ∧
          (∀ source, source < allocation.sourceNext →
            ¬ OnceStatics.CellBlock input.program.input
              (cells.map fun entry => (entry.1, entry.2.2)) (allocation.embedding source)) ∧
          (∀ block, OnceStatics.CellBlock input.program.input
              (cells.map fun entry => (entry.1, entry.2.2)) block → memory.validBlock block) ∧
          (∀ block, (GroundStatics.mk pointers address).PointerBlock input.program.input block →
            ¬ OnceStatics.CellBlock input.program.input
              (cells.map fun entry => (entry.1, entry.2.2)) block) ∧
          ∀ cellValue : Name → SourceValue,
            (∀ entry ∈ cells, groundCellValue pointers address cellValue entry.1 =
              cellValue entry.1) ∧
            ((∀ entry ∈ cells,
              Memory.chunkSize (OnceStatics.slotChunk (cellValue entry.1)) ≤
                Memory.chunkSize (chunk entry.1)) →
              (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2))
                (groundCellValue pointers address cellValue)).ColdOrWarm input.program.input
                (fun _ => none)
                (groundCellReserved input.program.input pointers address cells) allocation
                memory) := by
  subst table
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ :=
    Input.groundValueInitialWorld (input := input) rfl read checked
  have apart := Input.of_cellsApartCheck apartChecked
  have symbols := Global.ofProgram_symbolsDistinct input.program.input
  -- The block of an identifier that is no slot or cell identifier of the table is no cell block.
  have notCellOf : ∀ {identifier : Clight.Ident} {block : Block},
      (Global.ofProgram input.program.input).findSymbol identifier = some block →
      (∀ entry ∈ cells, identifier ≠ entry.2.2.1 ∧ identifier ≠ entry.2.2.2) →
      ¬ OnceStatics.CellBlock input.program.input
        (cells.map fun entry => (entry.1, entry.2.2)) block := by
    intro identifier block symbol differs ⟨cellEntry, cellMember, found⟩
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp cellMember
    rcases found with found | found
    · exact (differs entry member).1 (symbols.injective _ _ _ symbol found)
    · exact (differs entry member).2 (symbols.injective _ _ _ symbol found)
  -- The pointer blocks of the statics are no cell blocks.
  have pointerNotCell : ∀ block, (GroundStatics.mk (names.map fun entry =>
        (entry.1, LP64ClightContext.sourceIdentifier entry.2)) address).PointerBlock
        input.program.input block →
      ¬ OnceStatics.CellBlock input.program.input
        (cells.map fun entry => (entry.1, entry.2.2)) block := by
    intro block ⟨static, staticMember, symbol⟩
    refine notCellOf symbol fun entry member => ?_
    obtain ⟨named, namedMember, rfl⟩ := List.mem_map.mp staticMember
    have differs := (apart entry member named namedMember).2
    exact ⟨fun same => (differs _ (Or.inl rfl)).1 same.symm,
      fun same => (differs _ (Or.inr rfl)).1 same.symm⟩
  -- The blocks of the objects of the world are the globals the pointer globals point to, so they
  -- are no cell blocks.
  have pointerTargets := Input.findSymbol_pointerTarget (input := input) initialized world.1
    (Input.of_groundReadCheck read).2
  have objectNotCell : ∀ source, source < allocation.sourceNext →
      ¬ OnceStatics.CellBlock input.program.input
        (cells.map fun entry => (entry.1, entry.2.2)) (allocation.embedding source) := by
    intro source below
    obtain ⟨static, staticMember, rfl⟩ := world.2.2.2.2.2.2 source below
    obtain ⟨named, namedMember, rfl⟩ := List.mem_map.mp staticMember
    obtain ⟨target, pointer, symbol⟩ := pointerTargets named namedMember
    refine notCellOf symbol fun entry member => ?_
    have differs := (apart entry member named namedMember).2
    exact ⟨fun same => ((differs _ (Or.inl rfl)).2 target pointer) same.symm,
      fun same => ((differs _ (Or.inr rfl)).2 target pointer) same.symm⟩
  refine ⟨memory, initialized, address, allocation, objects, world, objectNotCell,
    fun block ⟨_, _, found⟩ => ?_, pointerNotCell, fun cellValue => ?_⟩
  · rcases found with found | found <;>
      exact Global.initialMemory_findSymbol_validBlock
        input.programCertificate.definitionNamesNodup initialized found
  -- A cell has no name of a static, so it has its own value.
  have cellValueEq : ∀ entry ∈ cells,
      groundCellValue (names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
        address cellValue entry.1 = cellValue entry.1 := by
    intro entry member
    apply groundCellValue_of_apart
    intro static staticMember
    obtain ⟨named, namedMember, rfl⟩ := List.mem_map.mp staticMember
    exact (apart entry member named namedMember).1
  refine ⟨cellValueEq, fun fits => ?_⟩
  have allCold := (input.onceInitialWorld initialized).2
    (statics := ⟨cells.map fun entry => (entry.1, entry.2.2), groundCellValue
      (names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2)) address
      cellValue⟩) allocation
    (fun entry member => by
      obtain ⟨cell, cellMember, rfl⟩ := List.mem_map.mp member
      dsimp only
      rw [cellValueEq cell cellMember]
      exact fits cell cellMember)
    cellsChecked
  intro entry member
  obtain ⟨slot, cell, slotSymbol, -, cellSymbol, -, rest⟩ := allCold entry member
  exact ⟨slot, cell, slotSymbol, Or.inr ⟨entry, member, Or.inl slotSymbol⟩, cellSymbol,
    Or.inr ⟨entry, member, Or.inr cellSymbol⟩, rest⟩

/-- **The once cells stored at the world of the initial memory.** For the table `pointers` of the
names `names` with their LP64 Clight identifiers that passes the kernel's checks
`Closing.Input.groundReadCheck` and `Closing.Input.groundValueCheck` (the world of
`Closing.Input.groundValueInitialWorld`), and a table of once cells `cells` that passes
`OnceStatics.cellsDefinedCheck` at chunks `chunk` at least as wide as the slot chunks of the
values `cellValue` (`fits`), whose slot and cell identifiers are pairwise distinct (`distinct`)
and apart from the statics (`apartChecked`), and whose values have words in every world that read
back at their slot chunk (`targets`): at the world of the initial memory, every cell has its own
value (`groundCellValue`), no block of an object of the world is a slot or cell block of the
table (`OnceStatics.CellBlock`), every slot and cell block is a valid block of the memory, and the
stores of the values of the cells into their slots and of the state 1 into their cells give a
memory with the same frontier, which agrees with the initial memory at every other block and where,
at the pointer blocks of the statics and the slot and cell blocks (`groundCellReserved`), the
table of cells is warm and the statics with the values of the cells stay placed. For every certify
input and both tables. -/
theorem Input.cellStores {input : Input} {pointers : List (Name × Clight.Ident)}
    {names : List (Name × String)}
    (table : pointers =
      names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (checked : input.groundValueCheck names strings = true)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {cellValue : Name → SourceValue}
    {chunk : Name → Clight.MemoryChunk}
    (fits : ∀ entry ∈ cells,
      Memory.chunkSize (OnceStatics.slotChunk (cellValue entry.1)) ≤
        Memory.chunkSize (chunk entry.1))
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      (cells.map fun entry => (entry.1, entry.2.2)) chunk = true)
    (distinct : ((cells.map fun entry => (entry.1, entry.2.2)).flatMap
      fun entry => [entry.2.1, entry.2.2]).Nodup)
    (apartChecked : input.cellsApartCheck names cells = true)
    (targets : ∀ entry ∈ cells, ∀ allocation : BlockAllocation, ∃ target,
      EmbeddedValueRelation allocation.embedding (cellValue entry.1) target ∧
        Memory.decode (OnceStatics.slotChunk (cellValue entry.1))
          (Memory.encode (OnceStatics.slotChunk (cellValue entry.1)) target) = target) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
        (objects : SourceAddress → CertiLean.Runtime.HeapObject),
        GroundValueInitialWorld input.program input.recording.internalized.declarations.toList
            pointers strings memory address allocation objects ∧
          (∀ entry ∈ cells, groundCellValue pointers address cellValue entry.1 =
            cellValue entry.1) ∧
          (∀ source, source < allocation.sourceNext →
            ¬ OnceStatics.CellBlock input.program.input
              (cells.map fun entry => (entry.1, entry.2.2)) (allocation.embedding source)) ∧
          (∀ block, OnceStatics.CellBlock input.program.input
              (cells.map fun entry => (entry.1, entry.2.2)) block → memory.validBlock block) ∧
          ∃ warmMemory : Memory.State, warmMemory.nextBlock = memory.nextBlock ∧
            (∀ block, ¬ OnceStatics.CellBlock input.program.input
                (cells.map fun entry => (entry.1, entry.2.2)) block →
              memory.AgreesAt warmMemory block) ∧
            (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2))
                (groundCellValue pointers address cellValue)).Warm input.program.input
              (groundCellReserved input.program.input pointers address cells) allocation
              warmMemory ∧
            (StaticValues.mk pointers (groundCellValue pointers address cellValue)).Placed
              input.program.input (groundCellReserved input.program.input pointers address cells)
              allocation warmMemory := by
  obtain ⟨memory, initialized, address, allocation, objects, world, objectNotCell, cellsValid,
    pointerNotCell, values⟩ := Input.coldCellWorld table read checked cellsChecked apartChecked
  obtain ⟨cellValueEq, cold⟩ := values cellValue
  replace cold := cold fits
  subst table
  -- Storing the values of the cells makes them warm.
  obtain ⟨warmMemory, warm, warmNext, agrees⟩ := OnceStatics.warm_of_coldStores cold distinct
    fun entry member => by
      obtain ⟨cell, cellMember, rfl⟩ := List.mem_map.mp member
      dsimp only
      rw [cellValueEq cell cellMember]
      exact targets cell cellMember allocation
  -- The statics stay placed.
  have groundPlaced : (GroundStatics.mk (names.map fun entry =>
      (entry.1, LP64ClightContext.sourceIdentifier entry.2)) address).Placed input.program.input
      (groundCellReserved input.program.input
        (names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2)) address
        cells) allocation warmMemory := by
    intro entry member
    obtain ⟨block, symbol, pointerBlock, allocated, load⟩ := world.1 entry member
    exact ⟨block, symbol, Or.inl pointerBlock, allocated,
      ((agrees block (pointerNotCell block pointerBlock)).load .int64 0).symm.trans load⟩
  have placed : (StaticValues.mk (names.map fun entry =>
      (entry.1, LP64ClightContext.sourceIdentifier entry.2))
      (groundCellValue
        (names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
        address cellValue)).Placed input.program.input
      (groundCellReserved input.program.input
        (names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2)) address
        cells) allocation warmMemory := by
    intro entry member
    have holds := GroundStatics.placed_iff.mp groundPlaced entry member
    dsimp only
    rw [groundCellValue_of_mem member]
    exact holds
  exact ⟨memory, initialized, address, allocation, objects, world, cellValueEq, objectNotCell,
    cellsValid, warmMemory, warmNext, agrees, warm, placed⟩

/-- **The once cells stored at the world of the initial memory, with the world related.** Under
the premises of `Input.cellStores`: at the world of the initial memory, every cell has its own value
(`groundCellValue`), and the stores of the values of the cells into their slots and of the state 1
into their cells give a memory with the same frontier, which agrees with the initial memory at every
block that is no slot or cell block of the table, where the table of cells is warm and the statics
with the values of the cells stay placed, where the world stays related to the initial source state
of its objects at the reserved blocks `groundCellReserved` (the world avoids the slot and cell
blocks), and where every reserved block is valid. The world of the initial memory of both the warm
and the contract module routes with once cells. For every certify input and both tables. -/
theorem Input.cellsInitialWorld {input : Input} {pointers : List (Name × Clight.Ident)}
    {names : List (Name × String)}
    (table : pointers =
      names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (checked : input.groundValueCheck names strings = true)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {cellValue : Name → SourceValue}
    {chunk : Name → Clight.MemoryChunk}
    (fits : ∀ entry ∈ cells,
      Memory.chunkSize (OnceStatics.slotChunk (cellValue entry.1)) ≤
        Memory.chunkSize (chunk entry.1))
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      (cells.map fun entry => (entry.1, entry.2.2)) chunk = true)
    (distinct : ((cells.map fun entry => (entry.1, entry.2.2)).flatMap
      fun entry => [entry.2.1, entry.2.2]).Nodup)
    (apartChecked : input.cellsApartCheck names cells = true)
    (targets : ∀ entry ∈ cells, ∀ allocation : BlockAllocation, ∃ target,
      EmbeddedValueRelation allocation.embedding (cellValue entry.1) target ∧
        Memory.decode (OnceStatics.slotChunk (cellValue entry.1))
          (Memory.encode (OnceStatics.slotChunk (cellValue entry.1)) target) = target) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
        (objects : SourceAddress → CertiLean.Runtime.HeapObject),
        GroundValueInitialWorld input.program input.recording.internalized.declarations.toList
            pointers strings memory address allocation objects ∧
          (∀ entry ∈ cells, groundCellValue pointers address cellValue entry.1 =
            cellValue entry.1) ∧
          ∃ warmMemory : Memory.State, warmMemory.nextBlock = memory.nextBlock ∧
            (∀ block, ¬ OnceStatics.CellBlock input.program.input
                (cells.map fun entry => (entry.1, entry.2.2)) block →
              memory.AgreesAt warmMemory block) ∧
            (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2))
                (groundCellValue pointers address cellValue)).Warm input.program.input
              (groundCellReserved input.program.input pointers address cells) allocation
              warmMemory ∧
            (StaticValues.mk pointers (groundCellValue pointers address cellValue)).Placed
              input.program.input (groundCellReserved input.program.input pointers address cells)
              allocation warmMemory ∧
            AllocationStateRelation dispatcherIds
              (groundCellReserved input.program.input pointers address cells) allocation
              (GroundStatics.initialSourceOf allocation.sourceNext objects) warmMemory ∧
            ∀ block, groundCellReserved input.program.input pointers address cells block →
              warmMemory.validBlock block := by
  subst table
  obtain ⟨memory, initialized, address, allocation, objects, world, cellValueEq, objectNotCell,
    cellsValid, warmMemory, warmNext, agrees, warm, placed⟩ :=
    Input.cellStores rfl read checked fits cellsChecked distinct apartChecked targets
  -- The world stays related to its source state, and avoids the slot and cell blocks.
  have relation := world.2.2.2.2.1
  refine ⟨memory, initialized, address, allocation, objects, world, cellValueEq, warmMemory,
    warmNext, agrees, warm, placed,
    ⟨relation.sourceNext_eq, warmNext.trans relation.targetNext_eq, relation.sourceWellFormed,
      fun source below reservedBlock =>
        reservedBlock.elim (relation.avoidsReserved source below) (objectNotCell source below),
      relation.constructors.ofAgreesAt (fun _ _ lookup => relation.heapAddressBelow lookup)
        warmNext (fun source below => agrees _ (objectNotCell source below))⟩, ?_⟩
  -- Every reserved block is valid.
  intro block reservedBlock
  have initialValid : memory.validBlock block :=
    reservedBlock.elim (world.2.1 block) (cellsValid block)
  unfold Memory.State.validBlock at initialValid ⊢
  rw [warmNext]
  exact initialValid

/-- **The warm module route with ground statics and once cells, at the initial memory with the
values of the cells stored.** For the table `pointers` of the names `names` with their LP64
Clight identifiers that passes the kernel's checks `Closing.Input.groundReadCheck` and
`Closing.Input.groundValueCheck` (the world of `Closing.Input.groundValueInitialWorld`), members
whose direct contexts give each name of the table only functions at an object type
(`objectsChecked`), a table of once cells `cells` that passes `OnceStatics.cellsDefinedCheck` at
chunks `chunk` at least as wide as the slot chunks of the values `cellValue` (`fits`), whose slot
and cell identifiers are pairwise distinct (`distinct`) and apart from the statics
(`apartChecked`), whose values have words in every world that read back at their slot chunk
(`targets`) and the types of the cells (`typed`), and a claim `WarmModuleCallRefinesAt` at
`TablesWarm` at every map of values of the types of the cells, `WarmModuleCellInitialRuns` holds:
at the world of the initial memory, the stores of the values of the cells make them warm, the
statics stay placed at the signatures of every member, the world stays related to its source state
and avoids the slot and cell blocks, and every reserved block is valid. -/
theorem WarmModuleCallRefinesAt.cellInitialRuns {input : Input}
    {runtime : Concrete.Runtime.Interface} {pointers : List (Name × Clight.Ident)}
    {names : List (Name × String)}
    (table : pointers =
      names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (checked : input.groundValueCheck names strings = true)
    {members : List Input} (objectsChecked : Input.tableObjectsCheck members pointers = true)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {cellValue : Name → SourceValue}
    {chunk : Name → Clight.MemoryChunk}
    (fits : ∀ entry ∈ cells,
      Memory.chunkSize (OnceStatics.slotChunk (cellValue entry.1)) ≤
        Memory.chunkSize (chunk entry.1))
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      (cells.map fun entry => (entry.1, entry.2.2)) chunk = true)
    (distinct : ((cells.map fun entry => (entry.1, entry.2.2)).flatMap
      fun entry => [entry.2.1, entry.2.2]).Nodup)
    (apartChecked : input.cellsApartCheck names cells = true)
    (targets : ∀ entry ∈ cells, ∀ allocation : BlockAllocation, ∃ target,
      EmbeddedValueRelation allocation.embedding (cellValue entry.1) target ∧
        Memory.decode (OnceStatics.slotChunk (cellValue entry.1))
          (Memory.encode (OnceStatics.slotChunk (cellValue entry.1)) target) = target)
    (typed : ∀ entry ∈ cells, GeneratedValueType (cellValue entry.1) entry.2.1)
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) →
      WarmModuleCallRefinesAt (TablesWarm members input.program.input pointers cells value)
        input.program runtime dispatcherIds (tablesStored pointers cells value) P function
        declaration code) :
    WarmModuleCellInitialRuns input.program runtime
      input.recording.internalized.declarations.toList pointers strings cells cellValue P function
      declaration code := by
  obtain ⟨memory, initialized, address, allocation, objects, world, cellValueEq, warmMemory,
    warmNext, agrees, warm, placed, warmRelation, valid⟩ :=
    Input.cellsInitialWorld table read checked fits cellsChecked distinct apartChecked targets
  refine ⟨memory, initialized, address, allocation, objects, world, warmMemory, warmNext, agrees,
    warm, ?_⟩
  intro arguments entryState result bodyState typedArguments bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  exact refines _ (fun entry member => by rw [cellValueEq entry member]; exact typed entry member)
    arguments _ entryState result bodyState typedArguments bound execution _ allocation warmMemory
    argumentValues caller callerLocals callerTemps continuation temporary warmRelation
    ⟨fun member memberIn => placed.placedAt (Input.of_tableObjectsCheck objectsChecked member
      memberIn), warm⟩ valid related casted

/-- The initializers of the once cells `cells` return their values `cellValue`: for each cell
`(c, _, _, _)`, the identifier `init` of `c` in `inits`, a function `initFunction` defined at
`init` in the program, and `OnceInitRefines program initFunction (cellValue c)` (no parameter,
and each call from every source state returns `cellValue c` and keeps the state). -/
def CellsInitialized (program : CheckedProgram)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (inits : List (Name × Clight.Ident)) (cellValue : Name → SourceValue) : Prop :=
  ∀ entry ∈ cells, ∃ init initFunction, inits.lookup entry.1 = some init ∧
    (init, .function (.internal initFunction)) ∈ program.input.definitions ∧
    OnceInitRefines program initFunction (cellValue entry.1)

/-- The run of `WarmModuleCellInitialRuns` from the world of the initial memory with the values
`cellValue` of the once cells `cells` stored, together with the initializers `inits` of the cells,
which return those values (`CellsInitialized`). So the value stored in each cell is the value its
initializer returns. -/
def WarmModuleClosedCellRuns (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (declarations : List (Decl .impure)) (pointers : List (Name × Clight.Ident))
    (strings : List (Name × String)) (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (inits : List (Name × Clight.Ident)) (cellValue : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  WarmModuleCellInitialRuns program runtime declarations pointers strings cells cellValue P
      function declaration code ∧
    CellsInitialized program cells inits cellValue

end CertiLean.EndToEnd.Closing
