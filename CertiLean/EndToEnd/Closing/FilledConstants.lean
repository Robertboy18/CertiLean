/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Route.Constants
public import CertiLean.EndToEnd.Closing.Static.ByteArea
public import CertiLean.EndToEnd.Closing.Static.Filled

/-!
# The counted route after direct assignments and once publication

`AfterCells.FromTie.filledConstantRuns` starts in the initial memory of the program. The reader
inherits its ordinary counted claim after the two sequences of initializers. Both sequences are
conditional on source runs. This describes their calls, stores and marks, without claiming that
program startup or a particular first access reaches this memory.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- Direct constants first, then once cells. The reader starts with both tables and the same
values as in the source runs. The reader need only handle the given framed ghost at
the final world. In particular, a reader valid at every framed ghost suffices. -/
theorem AfterCells.FromTie.filledConstants {after : AfterCells} {need : RouteConfig}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {declarations : List (Decl .impure)}
    {inits pointers : List (Name × Clight.Ident)} {members : List Closing.Input}
    {constants cells : List CellUnit} {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {start middle final : CertiLean.Runtime.State} {memory : Memory.State}
    {value : Name → SourceValue}
    {ghost : MpzGhost} (framed : ghost.Framed)
    (runs : ∀ ⦃world : BlockAllocation⦄ ⦃filled : Memory.State⦄,
      world.digits = allocation.digits →
      (∀ cell ∈ own, GeneratedValueType (value cell.1) cell.2.1) →
      TieHeld projectionIds reserved 0 (RouteTie need noCode (RouteStrings program)
        ghost.headed allocation) world final filled →
      (∀ block, reserved block → filled.validBlock block) →
      after value reserved world final filled)
    (all : need.MarksAll)
    (direct : InitializersRun value constants start middle)
    (once : InitializersRun value cells middle final)
    (ready : ConstantsReady (WithCounts 0 (RouteTie need noCode (RouteStrings program)
      ghost.headed allocation)) program runtime projectionIds declarations inits members pointers
      constants)
    (cellReady : CellsReady (WithCounts 0 (RouteTie need noCode (RouteStrings program)
      ghost.headed allocation)) program runtime projectionIds declarations inits members
        (pointers ++ constants.map CellUnit.pointer) [] cells)
    (unique : ((pointers ++ constants.map CellUnit.pointer).map Prod.snd).Nodup)
    (types : ∀ unit ∈ constants, ∀ member ∈ members, ∀ info,
      Direct.requireFunction member.directContext unit.cell.1 = .ok info →
        info.signature.type = unit.cell.2.1)
    (distinct : ((cells.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2]).Nodup)
    (apart : ∀ static ∈ pointers ++ constants.map CellUnit.pointer, ∀ unit ∈ cells,
      static.2 ≠ unit.cell.2.2.1 ∧ static.2 ≠ unit.cell.2.2.2)
    (globals : ∀ identifier block, (Global.ofProgram program.input).findSymbol identifier =
      some block → memory.validBlock block)
    (old : ∀ address, address < allocation.sourceNext → start.Persistent (.heap address))
    (held : TieHeld projectionIds reserved 0
      (RouteTie need noCode (RouteStrings program) ghost.headed allocation) allocation start memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : ∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
      program.input reserved allocation memory)
    (slots : ConstantSlots program.input reserved constants value memory)
    (cold : ∀ unit ∈ cells, GeneratedValueType (value unit.cell.1) unit.cell.2.1 →
      (cellTable [unit.cell] value).ColdOrWarm program.input (fun _ => none) reserved allocation
        memory)
    (within : own ⊆ cells.map (·.cell)) :
    ∃ (stored : Memory.State) (world : BlockAllocation) (filled : Memory.State),
      world.digits = allocation.digits ∧
      ConstantsCalled program runtime inits value (constants.map CellUnit.pointer) memory stored ∧
      InitializersCalled program runtime inits value (cells.map (·.cell)) stored filled ∧
      (∀ codes, ClosureCallerReady projectionIds codes world final filled reserved) ∧
      Closing.TablesWarm members program.input (pointers ++ constants.map CellUnit.pointer)
        (cells.map (·.cell)) value reserved world filled ∧
      after value reserved world final filled := by
  have below : ∀ identifier block, (Global.ofProgram program.input).findSymbol identifier =
      some block → block.toNat < allocation.targetNext.toNat := by
    rw [← held.relation.targetNext_eq]
    exact globals
  obtain ⟨later, stored, extension, assigned, next, stillValid, placed, persistent, kept⟩ :=
    direct.constants framed all ready below unique types (.refl _) old held valid placed slots
  have stillCold : ∀ unit ∈ cells, GeneratedValueType (value unit.cell.1) unit.cell.2.1 →
      (cellTable [unit.cell] value).ColdOrWarm program.input (fun _ => none) reserved later
        stored := by
    intro unit member typed
    refine ConstantSlots.keepCells (cold unit member typed) extension kept ?_
    intro other mem cell inside
    have := List.mem_singleton.mp inside
    subst cell
    exact apart other.pointer (List.mem_append_right _ (List.mem_map_of_mem mem)) unit member
  obtain ⟨world, filled, -, called, tied, valid, statics, warm, -, typed⟩ :=
    once.called_after framed all cellReady below distinct apart nofun extension persistent next
      stillValid placed (.nil rfl) stillCold
  have tied := tied.withDigits allocation.digits
  exact ⟨stored, world.withDigits allocation.digits, filled, rfl, assigned, called,
    tied.caller all.2.2.1, ⟨statics, warm.warm⟩,
    runs rfl (fun cell mem => typed cell (within mem)) tied valid⟩

/-- The direct slots of constants are reserved in addition to the statics and the once cells. -/
def constantReserved (input : Clight.ProgramInput) (pointers : List (Name × Clight.Ident))
    (address : Name → SourceAddress) (constants cells : List CellUnit) (block : Block) : Prop :=
  Closing.groundCellReserved input pointers address (cells.map (·.cell)) block ∨
    ∃ unit ∈ constants, (Global.ofProgram input).findSymbol unit.pointer.2 = some block

/-- Check the width and permissions of each slot and the IR types of all its uses. -/
noncomputable def constantCheck (input : Closing.Input) (members : List Closing.Input)
    (constants : List CellUnit) : Bool :=
  constants.all fun unit =>
    (match input.evaluation.lowered.definitions.lookup unit.pointer.2 with
    | some (.variable v) =>
      decide (Global.initDataListSize v.initializers =
        Int.ofNat (Memory.chunkSize (OnceStatics.typeChunk unit.cell.2.1))) &&
        !v.readonly && !v.volatile
    | _ => false) &&
    members.all fun member =>
      match Direct.requireFunction member.directContext unit.cell.1 with
      | .ok info =>
        match info.signature.type, unit.cell.2.1 with
        | .const a [], .const b [] => decide (a = b)
        | _, _ => false
      | .error _ => true

/-- From the definitions and signatures checked by the kernel, each result has the width of
its global and the type required by its readers. -/
theorem of_constantCheck {input : Closing.Input} {members : List Closing.Input}
    {constants : List CellUnit} {memory : Memory.State}
    (initialized : Global.initialMemory input.program.input = some memory)
    (checked : constantCheck input members constants = true) :
    (∀ unit ∈ constants, ∀ member ∈ members, ∀ info,
      Direct.requireFunction member.directContext unit.cell.1 = .ok info →
        info.signature.type = unit.cell.2.1) ∧
    ∀ pointers address cells value, ConstantSlots input.program.input
      (constantReserved input.program.input pointers address constants cells)
      constants value memory := by
  have both := List.all_eq_true.mp checked
  simp only [Bool.and_eq_true] at both
  constructor
  · intro unit listed member inside info found
    have h := List.all_eq_true.mp
      (both unit listed).2 member inside
    rw [found] at h
    dsimp only at h
    split at h
    · rename_i a b left right
      rw [left, right, of_decide_eq_true h]
    · contradiction
  · intro pointers address cells value unit listed typed
    have h := (both unit listed).1
    split at h
    · rename_i v found
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨size, readonly⟩, volatile⟩ := h
      obtain ⟨block, symbol, -, access⟩ := Global.initialMemory_validAccess_writable _ memory
        unit.pointer.2 v (OnceStatics.typeChunk unit.cell.2.1) size (by simp [Memory.aligned])
        readonly volatile input.programCertificate.definitionNamesNodup
        (input.lowered_mem found (.inl (Global.isFinal_of_initDataListSize
          (by rw [size]; cases OnceStatics.typeChunk unit.cell.2.1 <;> decide))))
        initialized
      exact ⟨block, symbol, .inr ⟨unit, listed, symbol⟩, typed.slotChunk_eq.symm ▸ access⟩
    · contradiction

/-- The two sequences of source runs and their consequences at a specified starting world. The last
world has the table of digits of the first one. -/
def ConstantRunsAt (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (constants cells : List CellUnit)
    (inits : List (Name × Clight.Ident)) (address : Name → SourceAddress)
    (allocation : BlockAllocation) (start : CertiLean.Runtime.State) (memory : Memory.State)
    (after : AfterCells) : Prop :=
  let ghost := (MpzGhost.withMalloc allocation start.heap).headed
  let reserved := constantReserved program.input pointers address constants cells
  let runtime := base ghost
  ∀ (value : Name → SourceValue) (middle final : CertiLean.Runtime.State),
    (∀ static ∈ pointers, value static.1 = .heap (address static.1)) →
    InitializersRun value constants start middle →
    InitializersRun value cells middle final →
    ∃ (stored : Memory.State) (world : BlockAllocation) (filled : Memory.State),
      world.digits = allocation.digits ∧
      ConstantsCalled program runtime inits value (constants.map CellUnit.pointer) memory stored ∧
      InitializersCalled program runtime inits value (cells.map (·.cell)) stored filled ∧
      (∀ codes, ClosureCallerReady projectionIds codes world final filled reserved) ∧
      Closing.TablesWarm members program.input (pointers ++ constants.map CellUnit.pointer)
        (cells.map (·.cell)) value reserved world filled ∧
      after value reserved world final filled
/-- A reader from the initial memory, conditional on source runs of the direct initializers
and then of the once initializers. The same values are used throughout both sequences. -/
def FilledConstantRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (declarations : List (Decl .impure))
    (strings : List (Name × String)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (constants cells : List CellUnit)
    (inits : List (Name × Clight.Ident)) (ownMembers : List Closing.Input)
    (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  (ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ constants.map CellUnit.pointer ∧
    own ⊆ cells.map (·.cell)) ∧
    ∀ digits : DigitTable, ∃ (memory : Memory.State) (address : Name → SourceAddress)
      (allocation : BlockAllocation) (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      allocation.digits = digits ∧
      Global.initialMemory program.input = some memory ∧
      GroundValueInitialWorld program declarations pointers strings memory address allocation
        objects ∧
      let start := GroundStatics.initialSourceOf allocation.sourceNext objects
      ConstantRunsAt base program projectionIds members pointers constants cells inits address
        allocation start memory after

/-- Ground pointers already have the source values used to run the initializers. -/
theorem GroundStatics.placedValues {pointers : List (Name × Clight.Ident)}
    {address : Name → SourceAddress} {value : Name → SourceValue}
    {input : Clight.ProgramInput} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State}
    (placed : (GroundStatics.mk pointers address).Placed input reserved allocation memory)
    (sameStatics : ∀ static ∈ pointers, value static.1 = .heap (address static.1)) :
    (StaticValues.mk pointers value).Placed input reserved allocation memory := by
  intro static member
  obtain ⟨block, symbol, inside, allocated, load⟩ := placed static member
  refine ⟨block, _, symbol, inside, ?_, load, ?_⟩ <;> dsimp only <;>
    rw [sameStatics static member]
  · trivial
  · exact EmbeddedValueRelation.heap_iff.mpr ⟨allocated, rfl⟩

/-- A starting world with the statics placed and both kinds of slot reserved suffices for
the reader. This works for either representation of the static objects. -/
theorem AfterCells.FromTie.constantsAt {after : AfterCells} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {pointers : List (Name × Clight.Ident)}
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {constants cells : List CellUnit}
    (constantsChecked : constantCheck input members constants = true)
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((cells.map (·.cell)).map fun entry => (entry.1, entry.2.2))
      (OnceStatics.cellChunk (cells.map (·.cell))) = true)
    (distinctNames : (((constants ++ cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ constants.map CellUnit.pointer).map Prod.snd) ++
      ((cells.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}
    (ready : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      ConstantsReady (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry entryHeap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry entryHeap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers
        constants ∧
      CellsReady (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry entryHeap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry entryHeap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members
        (pointers ++ constants.map CellUnit.pointer) [] cells)
    {memory : Memory.State} {allocation : BlockAllocation} {address : Name → SourceAddress}
    {start : CertiLean.Runtime.State}
    (initialized : Global.initialMemory input.program.input = some memory)
    (old : ∀ source, source < allocation.sourceNext → start.Persistent (.heap source))
    (held : TieHeld projectionIds
      (constantReserved input.program.input pointers address constants cells) 0
      (RouteTie need noCode (RouteStrings input.program)
        (MpzGhost.withMalloc allocation start.heap).headed allocation) allocation start memory)
    (valid : ∀ block, constantReserved input.program.input pointers address constants cells block →
      memory.validBlock block)
    (placed : (GroundStatics.mk pointers address).Placed input.program.input
      (constantReserved input.program.input pointers address constants cells) allocation memory)
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : own ⊆ cells.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own) :
    ConstantRunsAt base input.program projectionIds members pointers constants cells inits address
      allocation start memory after := by
  have globals : ∀ id block, (Global.ofProgram input.program.input).findSymbol id = some block →
      memory.validBlock block := fun _ _ symbol => Global.initialMemory_findSymbol_validBlock
        input.programCertificate.definitionNamesNodup initialized symbol
  let reserved := constantReserved input.program.input pointers address constants cells
  obtain ⟨types, slots⟩ := of_constantCheck initialized constantsChecked
  unfold ConstantRunsAt
  dsimp only
  intro value middle final sameStatics direct once
  have valuesPlaced := GroundStatics.placedValues placed sameStatics
  obtain ⟨constantsReady, cellsReady⟩ := ready allocation start.heap
  obtain ⟨unique, distinct, separate⟩ := List.nodup_append.mp apart
  refine AfterCells.FromTie.filledConstants (own := own)
    (MpzGhost.ofDigits_framed allocation.digits.number) ?_ all direct once
    constantsReady cellsReady unique types distinct ?_ globals
    old held
    valid (fun member listed => valuesPlaced.placedAt
      (Closing.Input.of_tableObjectsCheck objectsChecked member listed))
    (slots _ _ _ _) ?_ within
  · intro world filled same typed tied valid
    refine runs (entry := allocation) typed ?_ valid
    rw [same]
    exact tied
  · intro static listed unit member
    have h := separate _ (List.mem_map_of_mem listed)
    exact ⟨h _ (List.mem_flatMap.mpr ⟨unit.cell, List.mem_map_of_mem member, List.mem_cons_self⟩),
      h _ (List.mem_flatMap.mpr ⟨unit.cell, List.mem_map_of_mem member,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
  · rw [List.map_append, List.map_append, List.nodup_append] at distinctNames
    have distinctNames := distinctNames.2.1
    intro unit member typed
    exact (Closing.Input.coldUnit initialized cellsChecked distinctNames allocation pointers
      address value unit member typed).mono fun _ => .inl

/-- Kernel checks of the static objects, direct slots and cold cells supply the starting world
of the mixed run. The source runs are the only remaining initializer hypothesis. -/
theorem AfterCells.FromTie.filledConstantRuns {after : AfterCells} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {pointers : List (Name × Clight.Ident)}
    {names : List (Name × String)}
    (table : pointers =
      names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (checked : input.groundValueCheck names strings = true) {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {constants cells : List CellUnit}
    (constantsChecked : constantCheck input members constants = true)
    (directApart : input.cellsApartCheck names (constants.map (·.cell)) = true)
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((cells.map (·.cell)).map fun entry => (entry.1, entry.2.2))
      (OnceStatics.cellChunk (cells.map (·.cell))) = true)
    (apartChecked : input.cellsApartCheck names (cells.map (·.cell)) = true)
    (distinctNames : (((constants ++ cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ constants.map CellUnit.pointer).map Prod.snd) ++
      ((cells.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}
    (ready : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      ConstantsReady (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry entryHeap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry entryHeap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers
        constants ∧
      CellsReady (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry entryHeap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry entryHeap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members
        (pointers ++ constants.map CellUnit.pointer) [] cells)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ constants.map CellUnit.pointer ∧
      own ⊆ cells.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own) :
    FilledConstantRuns base input.program projectionIds
      input.recording.internalized.declarations.toList strings members pointers constants cells inits
      ownMembers ownPointers own after := by
  obtain ⟨memory, initialized, address, allocation, objects, world, objectNotCell, cellsValid, -,
    -⟩ := Closing.Input.coldCellWorld table read checked cellsChecked apartChecked
  have globals : ∀ id block, (Global.ofProgram input.program.input).findSymbol id = some block →
      memory.validBlock block := fun _ _ symbol => Global.initialMemory_findSymbol_validBlock
        input.programCertificate.definitionNamesNodup initialized symbol
  let reserved := constantReserved input.program.input pointers address constants cells
  let start := GroundStatics.initialSourceOf allocation.sourceNext objects
  have started : StaticStart input.program reserved allocation start memory := by
    refine ⟨_, _, _, _, _, initialized, world, ?_, rfl⟩
    rintro block ((pointer | cell) | ⟨unit, member, symbol⟩)
    · exact .inl pointer
    · exact .inr ⟨cellsValid block cell, fun source below equal =>
        objectNotCell source below (equal ▸ cell)⟩
    refine .inr ⟨globals _ _ symbol, ?_⟩
    intro source below equal
    obtain ⟨static, staticMember, rfl⟩ := world.2.2.2.2.2.2 source below
    have targets := Closing.Input.findSymbol_pointerTarget (input := input) initialized
      (table ▸ world.1) (Closing.Input.of_groundReadCheck read).2
    obtain ⟨named, namedMember, eq⟩ := List.mem_map.mp (table ▸ staticMember)
    subst static
    obtain ⟨target, pointer, found⟩ := targets named namedMember
    have differs := (Closing.Input.of_cellsApartCheck directApart unit.cell
      (List.mem_map_of_mem member) named namedMember).2 _ (.inl rfl)
    exact differs.2 target pointer ((Global.ofProgram_symbolsDistinct input.program.input).injective
      _ _ _ symbol (equal ▸ found))
  refine ⟨within, fun digits => ?_⟩
  -- The same start at the table `digits`.
  have world := world.withDigits digits
  have started := started.withDigits digits
  obtain ⟨callerReady, valid⟩ := started.ready (code := noCode) projectionIds
  exact ⟨memory, address, allocation.withDigits digits, objects, rfl, initialized, world,
    runs.constantsAt objectsChecked constantsChecked cellsChecked distinctNames apart all ready
      initialized (fun _ below => world.persistent_below below)
      ⟨callerReady.1, callerReady.2.1,
        ClosureStaticReached.routeTie (.start started) fun _ => started.scalarHeapReady⟩
      valid (world.1.mono fun _ inside => .inl (.inl inside)) within.2.2⟩

/-- The direct and once runs with the static objects of a plan, including arrays and
constructors with scalar fields, at every table of digits. -/
def StaticConstantRuns (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (items : List Surface.ExternalItem)
    (plan : StaticPlan) (names : List (Name × String)) (members : List Closing.Input)
    (constants cells : List CellUnit) (inits : List (Name × Clight.Ident))
    (ownMembers : List Closing.Input) (ownPointers : List (Name × Clight.Ident))
    (own : List (Name × Expr × Clight.Ident × Clight.Ident)) (after : AfterCells) : Prop :=
  let statics := plan.statics items names
  (ownMembers ⊆ members ∧ ownPointers ⊆ statics.pointers ++ constants.map CellUnit.pointer ∧
    own ⊆ cells.map (·.cell)) ∧
    ∀ digits : DigitTable, ∃ (memory : Memory.State) (allocation : BlockAllocation),
      allocation.digits = digits ∧
      plan.Start program.input items noCode
        (constantReserved program.input statics.pointers statics.address constants cells)
        allocation plan.state memory ∧
      ConstantRunsAt base program projectionIds members statics.pointers constants cells inits
        statics.address allocation plan.state memory after

/-- Reserve the direct slots and the flags and slots of the once cells outside
the static heap, in a world with the table of digits `digits`. The same world supports every
dependency order of these stores. -/
theorem Closing.Input.constantStartAt (digits : DigitTable) (need : RouteConfig) {codes : Name → Value}
    (projectionIds : ProjectionHeaderClight.Identifiers) {input : Closing.Input}
    {plan : StaticPlan} {names : List (Name × String)} {constants cells : List CellUnit}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (coded : plan.CodesAt (Global.ofProgram input.program.input) codes)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (apartChecked : plan.apartCheck input.programCertificate.surfaceUnit.items names
      ((constants ++ cells).map (·.cell)) = true) :
    let statics := plan.statics input.programCertificate.surfaceUnit.items names
    let reserved := constantReserved input.program.input statics.pointers statics.address constants cells
    ∃ memory allocation, allocation.digits = digits ∧
      plan.Start input.program.input input.programCertificate.surfaceUnit.items codes
        reserved allocation plan.state memory ∧
      (∀ source, source < allocation.sourceNext → plan.state.Persistent (.heap source)) ∧
      TieHeld projectionIds reserved 0 (RouteTie need codes (RouteStrings input.program)
        (MpzGhost.withMalloc allocation plan.state.heap).headed allocation) allocation plan.state memory ∧
      (∀ block, reserved block → memory.validBlock block) ∧
      statics.Placed input.program.input reserved allocation memory := by
  let statics := plan.statics input.programCertificate.surfaceUnit.items names
  let reserved := constantReserved input.program.input statics.pointers statics.address constants cells
  obtain ⟨memory, initialized, first, world⟩ := input.staticWorld sound
  obtain ⟨allocation, same, world⟩ : ∃ allocation : BlockAllocation, allocation.digits = digits ∧
      StaticWorld input.program.input input.programCertificate.surfaceUnit.items codes plan
        allocation memory :=
    ⟨first.withDigits digits, rfl, (world codes coded).withDigits digits⟩
  obtain ⟨placed, pointerBlocks⟩ := input.staticWorld_placed initialized world reads
  have globals : ∀ id block, (Global.ofProgram input.program.input).findSymbol id = some block →
      memory.validBlock block := fun _ _ symbol => Global.initialMemory_findSymbol_validBlock
        input.programCertificate.definitionNamesNodup initialized symbol
  have outside : ∀ block, reserved block → memory.validBlock block ∧
      ∀ source, source < allocation.sourceNext → allocation.embedding source ≠ block := by
    rintro block ((pointer | ⟨entry, member, symbol⟩) | ⟨unit, member, symbol⟩)
    · exact pointerBlocks block pointer
    · refine ⟨symbol.elim (globals _ _) (globals _ _),
        world.notCellAt sound apartChecked ⟨entry, ?_, symbol⟩⟩
      rw [List.map_append, List.map_append]
      exact List.mem_append_right _ member
    · exact ⟨globals _ _ symbol, world.notCellAt sound apartChecked
        ⟨(unit.cell.1, unit.cell.2.2),
          List.mem_map_of_mem (List.mem_map_of_mem (List.mem_append_left _ member)), .inl symbol⟩⟩
  have caller := world.closureCallerReady (ids := projectionIds) (reserved := reserved)
    fun source below inside => (outside _ inside).2 source below rfl
  exact ⟨memory, allocation, same, ⟨initialized, world, outside, rfl⟩,
    (fun _ below => world.persistent below),
    ⟨caller.1, caller.2.1, world.writerTie (input := input) initialized _ _ _⟩,
    (fun block inside => (outside block inside).1), placed.mono fun _ inside => .inl (.inl inside)⟩

/-- A plan without closures starts the same stores at the empty code map. -/
theorem Closing.Input.constantStart (digits : DigitTable) (need : RouteConfig)
    (projectionIds : ProjectionHeaderClight.Identifiers) {input : Closing.Input}
    {plan : StaticPlan} {names : List (Name × String)} {constants cells : List CellUnit}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (free : plan.closureFree = true)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (apartChecked : plan.apartCheck input.programCertificate.surfaceUnit.items names
      ((constants ++ cells).map (·.cell)) = true) :
    let statics := plan.statics input.programCertificate.surfaceUnit.items names
    let reserved := constantReserved input.program.input statics.pointers statics.address constants cells
    ∃ memory allocation, allocation.digits = digits ∧
      plan.Start input.program.input input.programCertificate.surfaceUnit.items noCode
        reserved allocation plan.state memory ∧
      (∀ source, source < allocation.sourceNext → plan.state.Persistent (.heap source)) ∧
      TieHeld projectionIds reserved 0 (RouteTie need noCode (RouteStrings input.program)
        (MpzGhost.withMalloc allocation plan.state.heap).headed allocation) allocation plan.state memory ∧
      (∀ block, reserved block → memory.validBlock block) ∧
      statics.Placed input.program.input reserved allocation memory :=
  input.constantStartAt digits need projectionIds sound (plan.codesAt_of_closureFree free _ _)
    reads apartChecked

/-- A checked closure-free plan supplies the initial world for both kinds of initializer. -/
theorem AfterCells.FromTie.staticConstantRuns {after : AfterCells} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {input : Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {plan : StaticPlan}
    {names : List (Name × String)}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (free : plan.closureFree = true)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    {pointers : List (Name × Clight.Ident)}
    (table : pointers = (plan.statics input.programCertificate.surfaceUnit.items names).pointers)
    {members : List Closing.Input}
    (objectsChecked : Closing.Input.tableObjectsCheck members pointers = true)
    {constants cells : List CellUnit}
    (constantsChecked : constantCheck input members constants = true)
    (apartChecked : plan.apartCheck input.programCertificate.surfaceUnit.items names
      ((constants ++ cells).map (·.cell)) = true)
    (cellsChecked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      ((cells.map (·.cell)).map fun entry => (entry.1, entry.2.2))
      (OnceStatics.cellChunk (cells.map (·.cell))) = true)
    (distinctNames : (((constants ++ cells).map (·.cell)).map (·.1)).Nodup)
    (apart : (((pointers ++ constants.map CellUnit.pointer).map Prod.snd) ++
      ((cells.map (·.cell)).flatMap fun cell => [cell.2.2.1, cell.2.2.2])).Nodup)
    (all : need.MarksAll) {inits : List (Name × Clight.Ident)}
    (ready : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      ConstantsReady (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry entryHeap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry entryHeap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members pointers
        constants ∧
      CellsReady (WithCounts 0 (RouteTie need noCode (RouteStrings input.program)
          (MpzGhost.withMalloc entry entryHeap).headed entry)) input.program
        (base (MpzGhost.withMalloc entry entryHeap).headed)
        projectionIds input.recording.internalized.declarations.toList inits members
        (pointers ++ constants.map CellUnit.pointer) [] cells)
    {ownMembers : List Closing.Input} {ownPointers : List (Name × Clight.Ident)}
    {own : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (within : ownMembers ⊆ members ∧ ownPointers ⊆ pointers ++ constants.map CellUnit.pointer ∧
      own ⊆ cells.map (·.cell))
    (runs : after.FromTie need input.program projectionIds own) :
    StaticConstantRuns base input.program projectionIds input.programCertificate.surfaceUnit.items
      plan names members constants cells inits ownMembers ownPointers own after := by
  subst pointers
  refine ⟨within, fun digits => ?_⟩
  obtain ⟨memory, allocation, same, start, old, held, valid, placed⟩ :=
    input.constantStart digits need projectionIds (constants := constants) (cells := cells)
      sound free reads apartChecked
  exact ⟨memory, allocation, same, start,
    runs.constantsAt objectsChecked constantsChecked cellsChecked distinctNames apart all ready
      start.1 old held valid placed within.2.2⟩

end CertiLean.EndToEnd
