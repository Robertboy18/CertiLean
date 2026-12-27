/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Route.Cells

/-!
# Direct assignments in module initialization order

`InitializersRun.constants` places the results in the table of readable globals. Every dependency
is a static or a result placed earlier. For a linked program the earlier results may include those
of imported modules. Only the slot identifier of a direct initializer is used.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

variable {input : Clight.ProgramInput} {projectionIds : ProjectionHeaderClight.Identifiers}
  {reserved : Block → Prop} {room : Nat} {need : RouteConfig} {code : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State}
  {memory : Memory.State}

/-- Only the slot of a direct constant is used. It has no once state. -/
abbrev CellUnit.pointer (unit : CellUnit) := (unit.cell.1, unit.cell.2.2.1)

/-- Each assignment may also read the once cells filled before this sequence began.
The pointer table grows as direct results are stored. -/
def AssignmentsReady (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (declarations : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    List (Name × Clight.Ident) → List CellUnit → Prop
  | _, [] => True
  | pointers, unit :: rest =>
      CellReady good program runtime projectionIds declarations inits members pointers filled unit ∧
      AssignmentsReady good program runtime projectionIds declarations inits members filled
        (pointers ++ [unit.pointer]) rest

/-- Direct initializers may read the statics and the results of earlier assignments, including
those of imported modules. The list is in execution order. -/
def ConstantsReady (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (declarations : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input) :
    List (Name × Clight.Ident) → List CellUnit → Prop :=
  AssignmentsReady good program runtime projectionIds declarations inits members []

/-- Calls of nullary initializers followed by their direct stores and object marks. -/
inductive ConstantsCalled (program : CheckedProgram) (runtime : Runtime.Interface)
    (inits : List (Name × Clight.Ident)) (value : Name → SourceValue) :
    List (Name × Clight.Ident) → Memory.State → Memory.State → Prop
  | nil {memory : Memory.State} : ConstantsCalled program runtime inits value [] memory memory
  | cons {cell : Name × Clight.Ident}
      {later : List (Name × Clight.Ident)} {init : Clight.Ident}
      {function : Clight.Function} {target : Value} {slot : Block}
      {memory middle last final : Memory.State}
      {traces : List (clightModel program runtime).Trace}
      (named : (cell.1, init) ∈ inits)
      (defined : (init, .function (.internal function)) ∈ program.input.definitions)
      (returns : ClightSemantics.Steps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.calling (.internal function) []
          (.call (some .one) function (ClightSemantics.emptyLocalEnvironment _)
            (ClightSemantics.emptyTempEnvironment _) .stop) memory)
        traces
        (.executing function .skip .stop (ClightSemantics.emptyLocalEnvironment _)
          ((ClightSemantics.emptyTempEnvironment _).set .one target) middle))
      (slotSymbol : (Global.ofProgram program.input).findSymbol cell.2 = some slot)
      (stores : ConstantStores program.input (value cell.1) target slot middle last)
      (rest : ConstantsCalled program runtime inits value later last final) :
      ConstantsCalled program runtime inits value (cell :: later) memory final

/-- Each direct slot can hold a value of the declared type. Other slots may be in any state. -/
def ConstantSlots (input : Clight.ProgramInput) (reserved : Block → Prop)
    (units : List CellUnit) (value : Name → SourceValue) (memory : Memory.State) : Prop :=
  ∀ unit ∈ units, GeneratedValueType (value unit.cell.1) unit.cell.2.1 →
    ∃ slot, (Global.ofProgram input).findSymbol unit.pointer.2 = some slot ∧ reserved slot ∧
      memory.validAccess (OnceStatics.slotChunk (value unit.cell.1)) slot 0 .writable = true


/-- Transport a table of cold or warm cells across writes to separate direct slots.
The reserved blocks of each cell are characterized by their global symbols. -/
theorem ConstantSlots.keepCells {program : Clight.ProgramInput} {later : BlockAllocation}
    {stored : Memory.State} {units : List CellUnit}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {contents : Name → Option SourceValue}
    (warm : (cellTable cells value).ColdOrWarm program contents reserved allocation memory)
    (grown : allocation.Extends later)
    (frame : memory.PreservesReservedBlocks (fun block => reserved block ∧ ∀ unit ∈ units,
        (Global.ofProgram program).findSymbol unit.pointer.2 ≠ some block) stored)
    (apart : ∀ unit ∈ units, ∀ cell ∈ cells,
      unit.pointer.2 ≠ cell.2.2.1 ∧ unit.pointer.2 ≠ cell.2.2.2) :
    (cellTable cells value).ColdOrWarm program contents reserved later stored := by
  refine warm.transport_of_agrees grown ?_
  intro named listed slot state slotSymbol stateSymbol
  obtain ⟨slot', state', slotSymbol', slotReserved, stateSymbol', stateReserved, -⟩ :=
    warm named listed
  obtain rfl := Option.some.inj (slotSymbol.symm.trans slotSymbol')
  obtain rfl := Option.some.inj (stateSymbol.symm.trans stateSymbol')
  obtain ⟨cell, member, rfl⟩ := List.mem_map.mp listed
  have injective := (Global.ofProgram_symbolsDistinct program).injective
  exact ⟨frame.agrees slot ⟨slotReserved, fun unit h same =>
    (apart unit h cell member).1 (injective _ _ _ same slotSymbol)⟩,
    frame.agrees state ⟨stateReserved, fun unit h same =>
    (apart unit h cell member).2 (injective _ _ _ same stateSymbol)⟩⟩

/-- Direct calls at one code map. Each initializer sees every pointer published
before it and the same prefix of once cells. -/
def AssignmentStages (need : RouteConfig) (codes : Name → Value) (strings : Prop)
    (ghost : MpzGhost) (entry start : BlockAllocation) (program : CheckedProgram)
    (runtime : Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue) :
    List (Name × Clight.Ident) → List CellUnit → CertiLean.Runtime.State → CertiLean.Runtime.State → Prop
  | _, [], s, t => s = t
  | pointers, u :: rest, s, t =>
      ∃ mid,
        CellStages need codes strings ghost entry start program runtime ids inits members
          pointers value filled [u] s mid ∧
        AssignmentStages need codes strings ghost entry start program runtime ids inits
          members filled value (pointers ++ [u.pointer]) rest mid t

/-- Execute the direct calls, placing each result while preserving other reserved blocks. -/
theorem AssignmentStages.run (framed : ghost.Framed) {program : CheckedProgram}
    {runtime : Runtime.Interface} {codes : Name → Value}
    {inits : List (Name × Clight.Ident)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)} {units : List CellUnit}
    {value : Name → SourceValue} {start : BlockAllocation} {final : CertiLean.Runtime.State}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (runs : AssignmentStages need codes strings ghost entry start program runtime projectionIds
      inits members filled value pointers units state final)
    (distinct : ((pointers ++ units.map CellUnit.pointer).map Prod.snd).Nodup)
    (types : ∀ unit ∈ units, ∀ member ∈ members, ∀ info,
      Direct.requireFunction member.directContext unit.cell.1 = .ok info →
        info.signature.type = unit.cell.2.1)
    (extension : start.Extends allocation)
    (old : ∀ address, address < start.sourceNext → state.Persistent (.heap address))
    (held : TieHeld projectionIds reserved 0 (RouteTie need codes strings ghost.headed entry)
      allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : ∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
      program.input reserved allocation memory)
    (warm : (cellTable filled value).ColdOrWarm program.input (fun n => some (value n))
      reserved allocation memory)
    (typed : ∀ cell ∈ filled, GeneratedValueType (value cell.1) cell.2.1)
    (apart : ∀ unit ∈ units, ∀ cell ∈ filled,
      unit.pointer.2 ≠ cell.2.2.1 ∧ unit.pointer.2 ≠ cell.2.2.2)
    (slots : ConstantSlots program.input reserved units value memory) :
    ∃ later last, allocation.Extends later ∧
      ConstantsCalled program runtime inits value (units.map CellUnit.pointer) memory last ∧
      TieHeld projectionIds reserved 0 (RouteTie need codes strings ghost.headed entry) later final
        last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      (∀ member ∈ members, (StaticValues.mk (pointers ++ units.map CellUnit.pointer) value).PlacedAt
        member.directContext program.input reserved later last) ∧
      (∀ address, address < start.sourceNext → final.Persistent (.heap address)) ∧
      memory.PreservesReservedBlocks (fun block => reserved block ∧ ∀ unit ∈ units,
        (Global.ofProgram program.input).findSymbol unit.pointer.2 ≠ some block) last := by
  induction units generalizing state pointers allocation memory with
  | nil =>
      have eq : state = final := runs
      subst final
      refine ⟨allocation, memory, .refl _, .nil, held, valid, ?_, old, .refl _ _⟩
      simpa using placed
  | cons unit later ih =>
      obtain ⟨marked, first, ready⟩ := runs
      obtain ⟨returned, marked', mark, invoke, lastEq⟩ := first
      have eq : marked' = marked := lastEq
      subst marked'
      have injective := (Global.ofProgram_symbolsDistinct program.input).injective
      have tables : Closing.TablesWarm members program.input pointers filled value reserved allocation
          memory := ⟨placed, warm.warm⟩
      obtain ⟨init, function, target, middle, world, traces, named, defined, returns, grown, kept,
        initial, related, resultTyped, canMark, stays⟩ :=
        invoke extension old held valid tables typed
      obtain ⟨slot, symbol, inside, writable⟩ := slots unit List.mem_cons_self resultTyped
      obtain ⟨last, after, stores, load, outside⟩ :=
        RouteTie.assignConstant framed (value := value unit.cell.1) initial
          inside (((kept.agrees slot inside).validAccess _ _ _).symm.trans writable) related
          canMark mark
      have frame := (kept.mono fun block (h : reserved block ∧ block ≠ slot) => h.1).trans outside
      have away : ∀ pointer ∈ pointers ++ later.map CellUnit.pointer, ∀ block,
          (Global.ofProgram program.input).findSymbol pointer.2 = some block → block ≠ slot := by
        intro pointer member block found same
        subst block
        have eq := injective _ _ _ found symbol
        rw [List.map_cons, List.map_append, List.map_cons, List.nodup_append] at distinct
        rcases List.mem_append.mp member with h | h
        · exact distinct.2.2 _ (List.mem_map_of_mem h) _ List.mem_cons_self eq
        · exact (List.nodup_cons.mp distinct.2.1).1 (eq ▸ List.mem_map_of_mem h)
      have nextPlaced : ∀ member ∈ members,
          (StaticValues.mk (pointers ++ [unit.pointer]) value).PlacedAt member.directContext
            program.input reserved world last := by
        intro member listed pointer mem
        rcases List.mem_append.mp mem with h | h
        · exact (placed member listed).transport_of_agrees grown
            (fun p hp b sym res => frame.agrees b ⟨res, away p (List.mem_append_left _ hp) b sym⟩)
            pointer h
        · obtain rfl := List.mem_singleton.mp h
          refine ⟨slot, target, symbol, inside, ?_, load, related⟩
          intro info found
          rw [types unit List.mem_cons_self member listed info found]
          exact resultTyped
      obtain ⟨finalWorld, finalMemory, grows, called, finalHeld, finalValid, finalPlaced, finalOld,
          finalKept⟩ :=
        ih ready (by rw [List.append_assoc]; exact distinct)
          (fun other member => types other (List.mem_cons_of_mem _ member))
          (extension.trans grown) (fun address below => mark.preserves_persistent (stays address below))
          after (fun block res => Nat.lt_of_lt_of_le (valid block res) frame.frontierMonotone)
          nextPlaced (ConstantSlots.keepCells (units := [unit]) warm grown
            (frame.mono fun block inside => ⟨inside.1, fun same =>
              inside.2 unit List.mem_cons_self (same ▸ symbol)⟩) (by
                intro u hu
                have := List.mem_singleton.mp hu
                subst u
                exact apart unit List.mem_cons_self))
          (fun other member => apart other (List.mem_cons_of_mem _ member)) (by
            intro other mem typed
            obtain ⟨block, found, res, access⟩ :=
              slots other (List.mem_cons_of_mem _ mem) typed
            have ne := away other.pointer (List.mem_append_right _ (List.mem_map_of_mem mem))
              block found
            exact ⟨block, found, res, ((frame.agrees block ⟨res, ne⟩).validAccess _ _ _).symm.trans
              access⟩)
      refine ⟨finalWorld, finalMemory, grown.trans grows,
        .cons named defined returns symbol stores called, finalHeld, finalValid,
        by rw [List.append_assoc] at finalPlaced; exact finalPlaced, finalOld,
        (frame.mono fun block h => ⟨h.1, fun eq => h.2 unit List.mem_cons_self (eq ▸ symbol)⟩).trans
          (finalKept.mono fun _ h => ⟨h.1, fun other mem =>
            h.2 other (List.mem_cons_of_mem _ mem)⟩)⟩

/-- In every program, a sequence of source runs of direct initializers gives calls, stores and
marks after the cells in the prefix. Every earlier result stays placed and every other reserved block is unchanged. -/
theorem InitializersRun.assignments (framed : ghost.Framed) {program : CheckedProgram}
    {runtime : Runtime.Interface} {declarations : List (Decl .impure)}
    {inits : List (Name × Clight.Ident)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)} {units : List CellUnit}
    {value : Name → SourceValue} {start : BlockAllocation} {final : CertiLean.Runtime.State}
    (all : need.MarksAll) (runs : InitializersRun value units state final)
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready : AssignmentsReady (WithCounts 0 (RouteTie need noCode strings ghost.headed entry)) program
      runtime projectionIds declarations inits members filled pointers units)
    (globals : ∀ identifier block, (Global.ofProgram program.input).findSymbol identifier =
      some block → block.toNat < start.targetNext.toNat)
    (distinct : ((pointers ++ units.map CellUnit.pointer).map Prod.snd).Nodup)
    (types : ∀ unit ∈ units, ∀ member ∈ members, ∀ info,
      Direct.requireFunction member.directContext unit.cell.1 = .ok info →
        info.signature.type = unit.cell.2.1)
    (extension : start.Extends allocation)
    (old : ∀ address, address < start.sourceNext → state.Persistent (.heap address))
    (held : TieHeld projectionIds reserved 0 (RouteTie need noCode strings ghost.headed entry)
      allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : ∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
      program.input reserved allocation memory)
    (warm : (cellTable filled value).ColdOrWarm program.input (fun n => some (value n))
      reserved allocation memory)
    (typed : ∀ cell ∈ filled, GeneratedValueType (value cell.1) cell.2.1)
    (apart : ∀ unit ∈ units, ∀ cell ∈ filled,
      unit.pointer.2 ≠ cell.2.2.1 ∧ unit.pointer.2 ≠ cell.2.2.2)
    (slots : ConstantSlots program.input reserved units value memory) :
    ∃ later last, allocation.Extends later ∧
      ConstantsCalled program runtime inits value (units.map CellUnit.pointer) memory last ∧
      TieHeld projectionIds reserved 0 (RouteTie need noCode strings ghost.headed entry) later final
        last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      (∀ member ∈ members, (StaticValues.mk (pointers ++ units.map CellUnit.pointer) value).PlacedAt
        member.directContext program.input reserved later last) ∧
      (∀ address, address < start.sourceNext → final.Persistent (.heap address)) ∧
      memory.PreservesReservedBlocks (fun block => reserved block ∧ ∀ unit ∈ units,
        (Global.ofProgram program.input).findSymbol unit.pointer.2 ≠ some block) last := by
  have stages : AssignmentStages need noCode strings ghost entry start program runtime projectionIds
      inits members filled value pointers units state final := by
    clear distinct types extension old held valid placed warm typed apart slots
    induction runs generalizing pointers with
    | nil => exact rfl
    | @cons unit later s returned marked _ source mark _ ih =>
      obtain ⟨first, rest⟩ := ready
      have one : InitializersRun value [unit] s marked := .cons source mark .nil
      exact ⟨marked, one.stages all (declarations := declarations) ⟨first, trivial⟩ globals,
        ih rest⟩
  exact stages.run framed distinct types extension old held valid placed warm typed apart slots

/-- In every program, a sequence of source runs of direct initializers gives calls, stores and
marks in memory. Every earlier result stays placed and every other reserved block is unchanged. -/
theorem InitializersRun.constants (framed : ghost.Framed) {program : CheckedProgram}
    {runtime : Runtime.Interface} {declarations : List (Decl .impure)}
    {inits : List (Name × Clight.Ident)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)} {units : List CellUnit}
    {value : Name → SourceValue} {start : BlockAllocation} {final : CertiLean.Runtime.State}
    (all : need.MarksAll) (runs : InitializersRun value units state final)
    (ready : ConstantsReady (WithCounts 0 (RouteTie need noCode strings ghost.headed entry)) program
      runtime projectionIds declarations inits members pointers units)
    (globals : ∀ identifier block, (Global.ofProgram program.input).findSymbol identifier =
      some block → block.toNat < start.targetNext.toNat)
    (distinct : ((pointers ++ units.map CellUnit.pointer).map Prod.snd).Nodup)
    (types : ∀ unit ∈ units, ∀ member ∈ members, ∀ info,
      Direct.requireFunction member.directContext unit.cell.1 = .ok info →
        info.signature.type = unit.cell.2.1)
    (extension : start.Extends allocation)
    (old : ∀ address, address < start.sourceNext → state.Persistent (.heap address))
    (held : TieHeld projectionIds reserved 0 (RouteTie need noCode strings ghost.headed entry)
      allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : ∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
      program.input reserved allocation memory)
    (slots : ConstantSlots program.input reserved units value memory) :
    ∃ later last, allocation.Extends later ∧
      ConstantsCalled program runtime inits value (units.map CellUnit.pointer) memory last ∧
      TieHeld projectionIds reserved 0 (RouteTie need noCode strings ghost.headed entry) later final
        last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      (∀ member ∈ members, (StaticValues.mk (pointers ++ units.map CellUnit.pointer) value).PlacedAt
        member.directContext program.input reserved later last) ∧
      (∀ address, address < start.sourceNext → final.Persistent (.heap address)) ∧
      memory.PreservesReservedBlocks (fun block => reserved block ∧ ∀ unit ∈ units,
        (Global.ofProgram program.input).findSymbol unit.pointer.2 ≠ some block) last := by
  exact runs.assignments (filled := []) framed all ready globals distinct types extension old
    held valid placed (.nil rfl) nofun (fun _ _ => nofun) slots

end CertiLean.CompCert.V318.Concrete.Runtime
