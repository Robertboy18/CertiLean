/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.OnceInitReads

/-!
# The once read whose initializer reads once cells

The scalar once read `x = once(&c, &c_once, _init_c);` at the runtime of depth `depth + 1`
(`onceColdDispatcherAt`), whose initializer `_init_c` reads the once cells of a table `inner` at
depth `depth` (`OnceInitReadsRefines`): the cold path runs `_init_c` from a world in which the
cells of `inner` are cold or warm, and the run may write those cells, so the read keeps the
reserved blocks other than its own slot and cell and the slots and cells of `inner`.

* `OnceStatics.ColdOrWarm.apart`: a block outside the reserved blocks is neither the slot nor the
  cell of an entry of a cold or warm table.
* `OnceStatics.ColdOrWarm.restrict`: a table cold or warm at a larger set of reserved blocks is
  cold or warm at every smaller set at which it is cold or warm in some world.
* `OnceStatics.ColdOrWarm.append`: the table of the entries of two cold or warm tables is cold or
  warm.
* `OnceStatics.ColdOrWarm.cons_warm` and `OnceStatics.OutsideCells.of_cons`: the table of a read
  followed by the cells of `inner`, the table of an initializer that reads that cell, is cold or
  warm after the read, and its outside blocks are those that the read keeps.
* `OnceInitReadsRefines.callReturn`: the call of the Clight1 scalar once read on a cold cell
  whose initializer meets `OnceInitReadsRefines`, from a world in which the cells of `inner` are
  cold or warm and the slot and the cell of the read lie apart from them: it returns the word of
  the value, keeps the reserved blocks other than the slot, the cell and the cells of `inner`,
  leaves the cell warm and unlocked, and leaves the cells of `inner` cold or warm again
  (`clight1ScalarOnceCold_callReturn_of_run`).
* `LocatedRecursiveWith.onceInitReadLet`: the step lemma of that read at `LocatedRecursiveWith`
  (`LocatedRecursiveWith.onceColdReadLet_of_cold` with the cold call above), from a root frame at
  which both the table of the read and `inner` are cold or warm, with the continuation at a root
  frame `kept` apart from the slot and the cell of the read and from the cells of `inner`.
* `Closing.Input.ScalarColdRead.locatedWith`: a chain of such reads at the head of a body
  (`ScalarColdRead.located` at depth `depth + 1`), the initializer of each read reading its own
  cells `inner read`, all these cells distinct (`ScalarColdRead.ApartWith`), with the
  continuation at the blocks that the reads keep (`ScalarColdRead.keptBlocksWith`).

`OnceInitRunsWith.callReturn`, `LocatedRecursiveWith.onceInitRunsReadLet` and
`ScalarColdRead.locatedRunsWith` are the same steps from `OnceInitRunsWith`, the initializer
premise with a chosen final fact: the cold call ends in a world that meets it, and the read step
and the chain use none (`OnceInitRunsWith.mono`); the lemmas above are their instances.

With `inner` empty, `OnceInitReadsRefines.of_initRefines` gives the initializer premise of
depth 0 from the refinement `OnceInitRefines` of an initializer that reads no once cell, and every
table without entries is cold or warm (`OnceStatics.ColdOrWarm.nil`).
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open OnceColdRuntimeLayer

/-- A table without entries is cold or warm at every world. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.nil
    {input : Clight.ProgramInput} {statics : OnceStatics}
    {cells : Name → Option CertiLean.Runtime.Value} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State} (empty : statics.cells = []) :
    statics.ColdOrWarm input cells reserved allocation memory := by
  intro entry member
  rw [empty] at member
  cases member

/-- A block outside `reserved` is neither the slot nor the cell of an entry of a table that is
cold or warm at `reserved`. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.apart
    {input : Clight.ProgramInput} {statics : OnceStatics}
    {cells : Name → Option CertiLean.Runtime.Value} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State} {block : Block}
    (related : statics.ColdOrWarm input cells reserved allocation memory)
    (outside : ¬ reserved block) :
    ∀ entry ∈ statics.cells, (Global.ofProgram input).findSymbol entry.2.1 ≠ some block ∧
      (Global.ofProgram input).findSymbol entry.2.2 ≠ some block := by
  intro entry member
  obtain ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, -⟩ := related entry member
  exact ⟨fun symbol => outside (Option.some.inj (slotSymbol.symm.trans symbol) ▸ slotReserved),
    fun symbol => outside (Option.some.inj (cellSymbol.symm.trans symbol) ▸ cellReserved)⟩

/-- A table that is cold or warm at `larger` is cold or warm at every `smaller` at which it is cold
or warm in some world: the slots and the cells of its entries are the same blocks. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.restrict
    {input : Clight.ProgramInput} {statics : OnceStatics}
    {cells cells' : Name → Option CertiLean.Runtime.Value} {larger smaller : Block → Prop}
    {allocation allocation' : BlockAllocation} {memory memory' : Memory.State}
    (related : statics.ColdOrWarm input cells larger allocation memory)
    (reference : statics.ColdOrWarm input cells' smaller allocation' memory') :
    statics.ColdOrWarm input cells smaller allocation memory := by
  intro entry member
  obtain ⟨slot, cell, slotSymbol, -, cellSymbol, -, rest⟩ := related entry member
  obtain ⟨slot', cell', slotSymbol', slotReserved, cellSymbol', cellReserved, -⟩ :=
    reference entry member
  obtain rfl := Option.some.inj (slotSymbol.symm.trans slotSymbol')
  obtain rfl := Option.some.inj (cellSymbol.symm.trans cellSymbol')
  exact ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, rest⟩

/-- A table whose entries are those of `first` followed by those of `second`, with the stored
values and the source cells of each at their names, is cold or warm when `first` and `second`
are. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.append
    {input : Clight.ProgramInput} {statics first second : OnceStatics}
    {cells firstCells secondCells : Name → Option CertiLean.Runtime.Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (entries : statics.cells = first.cells ++ second.cells)
    (firstValue : ∀ entry ∈ first.cells, statics.value entry.1 = first.value entry.1)
    (secondValue : ∀ entry ∈ second.cells, statics.value entry.1 = second.value entry.1)
    (firstCellsAt : ∀ entry ∈ first.cells, cells entry.1 = firstCells entry.1)
    (secondCellsAt : ∀ entry ∈ second.cells, cells entry.1 = secondCells entry.1)
    (firstRelated : first.ColdOrWarm input firstCells reserved allocation memory)
    (secondRelated : second.ColdOrWarm input secondCells reserved allocation memory) :
    statics.ColdOrWarm input cells reserved allocation memory := by
  intro entry member
  rw [entries, List.mem_append] at member
  rcases member with member | member
  · obtain ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked, rest⟩ :=
      firstRelated entry member
    refine ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked, ?_⟩
    rw [firstValue entry member, firstCellsAt entry member]
    exact rest
  · obtain ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked, rest⟩ :=
      secondRelated entry member
    refine ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked, ?_⟩
    rw [secondValue entry member, secondCellsAt entry member]
    exact rest

/-- The table of a once read `(name, slotIdent, cellIdent)` followed by the entries of `inner`, with
the stored value `value` at `name`, is cold or warm against the source cells of `inner` updated
with `value` at `name` when the one-entry table of the read is warm with its cell unlocked and
`inner` is cold or warm: the end of the run of an initializer that reads that cell. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.cons_warm
    {input : Clight.ProgramInput} {table inner : OnceStatics} {name : Name}
    {slotIdent cellIdent : Clight.Ident} {value : CertiLean.Runtime.Value}
    {cells : Name → Option CertiLean.Runtime.Value} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State} {cell : Block}
    (entries : table.cells = (name, slotIdent, cellIdent) :: inner.cells)
    (stored : table.value name = value)
    (innerValues : ∀ entry ∈ inner.cells, table.value entry.1 = inner.value entry.1)
    (fresh : ∀ entry ∈ inner.cells, entry.1 ≠ name)
    (warm : (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm input reserved
      allocation memory)
    (cellSymbol : (Global.ofProgram input).findSymbol cellIdent = some cell)
    (unlocked : OnceCellUnlocked memory cell)
    (innerRelated : inner.ColdOrWarm input cells reserved allocation memory) :
    table.ColdOrWarm input (fun other => if other = name then some value else cells other)
      reserved allocation memory :=
  OnceStatics.ColdOrWarm.append (first := ⟨[(name, slotIdent, cellIdent)], fun _ => value⟩)
    (firstCells := fun _ => some value) (by rw [entries]; rfl)
    (fun entry member => by
      obtain rfl : entry = (name, slotIdent, cellIdent) := List.mem_singleton.mp member
      exact stored)
    innerValues
    (fun entry member => by
      obtain rfl : entry = (name, slotIdent, cellIdent) := List.mem_singleton.mp member
      simp)
    (fun entry member => ite_eq_right (fresh entry member))
    (warm.coldOrWarm fun entry member found symbol => by
      obtain rfl : entry = (name, slotIdent, cellIdent) := List.mem_singleton.mp member
      obtain rfl := Option.some.inj (symbol.symm.trans cellSymbol)
      exact unlocked)
    innerRelated

/-- A block outside the cells of the table of a once read `(name, slotIdent, cellIdent)` followed
by the entries of `inner` is outside the cells of `inner` and is neither the slot nor the cell of
the read. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.OutsideCells.of_cons
    {input : Clight.ProgramInput} {table inner : OnceStatics} {name : Name}
    {slotIdent cellIdent : Clight.Ident} {reserved : Block → Prop} {slot cell block : Block}
    (entries : table.cells = (name, slotIdent, cellIdent) :: inner.cells)
    (slotSymbol : (Global.ofProgram input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram input).findSymbol cellIdent = some cell)
    (outside : table.OutsideCells input reserved block) :
    inner.OutsideCells input reserved block ∧ block ≠ slot ∧ block ≠ cell := by
  obtain ⟨isReserved, apart⟩ := outside
  rw [entries] at apart
  refine ⟨⟨isReserved, fun entry member => apart entry (.tail _ member)⟩, fun same => ?_,
    fun same => ?_⟩
  · subst same
    exact (apart _ (.head _)).1 slotSymbol
  · subst same
    exact (apart _ (.head _)).2 cellSymbol

/--
**The cold call of a scalar once read whose initializer reads once cells, with a final fact.**
The statement of `OnceInitReadsRefines.callReturn` from `OnceInitRunsWith program depth inner
after initFunction value`: the call of the once read ends in a world that meets `after` at
`reserved`, when `after` passes from the reserved blocks of the initializer's call (`reserved`
and the blocks of the frame of the once read) down to `reserved` (`afterRestrict`) and to every
memory that agrees at the slots and cells of `inner` (`afterAgrees`).
-/
theorem OnceInitRunsWith.callReturn {program : CheckedProgram} {depth : Nat}
    {inner : OnceStatics} {after : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {innerCells : Name → Option CertiLean.Runtime.Value}
    {ids : OnceHeaderClight.Identifiers} {initFunction : Clight.Function}
    {state : CertiLean.Runtime.State} {value : SourceValue} {type : Expr}
    {surface : Surface.CType} {valueType : Clight.CType} {coldName : String}
    {external : Clight.ExternalFunction} {initBlock : Block}
    {name : Name} {slotIdent cellIdent : Clight.Ident} {slot cell : Block}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (reads : OnceInitRunsWith program depth inner after initFunction value)
    (afterRestrict : ∀ larger finalAllocation finalMemory,
      (∀ block, reserved block → larger block) → after larger finalAllocation finalMemory →
        after reserved finalAllocation finalMemory)
    (afterAgrees : ∀ finalAllocation finalMemory laterMemory,
      after reserved finalAllocation finalMemory →
      (∀ entry ∈ inner.cells, ∀ slot cell,
        (Global.ofProgram program.input).findSymbol entry.2.1 = some slot →
        (Global.ofProgram program.input).findSymbol entry.2.2 = some cell →
        finalMemory.AgreesAt laterMemory slot ∧ finalMemory.AgreesAt laterMemory cell) →
      after reserved finalAllocation laterMemory)
    (innerRelated : inner.ColdOrWarm program.input innerCells reserved allocation memory)
    (innerFilled : ∀ name v, innerCells name = some v → v = inner.value name)
    (slotOutside : inner.OutsideCells program.input reserved slot)
    (cellOutside : inner.OutsideCells program.input reserved cell)
    (initSilent : InitSilent program (onceColdDispatcherAt program depth) initFunction)
    (initFound :
      (clightModel program (onceColdDispatcherAt program depth)).findFunction
          (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (valueTyped : GeneratedValueType value type)
    (surfaceEmission : Direct.ofImpureType type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (path : (coldName, OnceStatics.slotChunk value) ∈ scalarColdPaths)
    (named : NamedExternal LP64ClightContext.context coldName external)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (coldMember :
      (ids.onceCold, .function (.external external
        (OnceHeaderClight.typedParameterTypes ids valueType) valueType
        Clight.defaultCallingConvention)) ∈ program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (slotSymbol : (Global.ofProgram program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program.input).findSymbol cellIdent = some cell)
    (distinct : slot ≠ cell)
    (relation : AllocationStateRelation dispatcherIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (unlocked : OnceCellUnlocked memory cell)
    (cold : memory.load .int32 cell 0 = some (.int 0))
    (slotWritable : memory.validAccess (OnceStatics.slotChunk value) slot 0 .writable = true)
    (cellWritable : memory.validAccess .int32 cell 0 .writable = true) :
    ∃ target finalAllocation finalMemory,
      allocation.Extends finalAllocation ∧ finalAllocation.ValueRelation value target ∧
      memory.PreservesReservedBlocks
        (fun block => inner.OutsideCells program.input reserved block ∧ block ≠ slot ∧
          block ≠ cell) finalMemory ∧
      (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm program.input
        reserved finalAllocation finalMemory ∧
      OnceCellUnlocked finalMemory cell ∧
      AllocationStateRelation dispatcherIds reserved finalAllocation state finalMemory ∧
      after reserved finalAllocation finalMemory ∧
      ∃ traces, ∀ (caller : Clight.Function) (result : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment
          (clightModel program (onceColdDispatcherAt program (depth + 1))))
        (callerTemps : ClightSemantics.TempEnvironment
          (clightModel program (onceColdDispatcherAt program (depth + 1))))
        (continuation : ClightSemantics.Continuation
          (clightModel program (onceColdDispatcherAt program (depth + 1)))),
        ClightSemantics.Steps
          (clightModel program (onceColdDispatcherAt program (depth + 1)))
          (Clight1FunctionEntry program (onceColdDispatcherAt program (depth + 1)))
          (.calling (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))
            [.pointer slot Offset.zero, .pointer cell Offset.zero,
              .pointer initBlock Offset.zero]
            (.call (some result) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set result target) finalMemory) := by
  obtain ⟨target, finalAllocation, finalMemory, extension, related, outside, warm, unlocked,
      finalRelation, ⟨initialized, final, afterFrame⟩, steps⟩ :=
    clight1ScalarOnceCold_callReturn_of_run (kept := inner.OutsideCells program.input reserved)
      (after := fun memory allocation => after reserved allocation memory)
      (fun locals temps bodyAllocation bodyMemory locked bodyExtension preservation fresh
          bodyRelation bodyValid acquire =>
        let ⟨target, initialized, finalAllocation, traces, steps, extension, frame, related,
            valueRelated, final⟩ :=
          reads.initRun bodyRelation bodyValid
            ((innerRelated.transport bodyExtension
              (preservation.preservesReservedBlocks reservedValid)).mono
                fun _ member => Or.inl member)
            innerFilled (Or.inl cellOutside.1) ⟨Or.inl cellOutside.1, cellOutside.2⟩ _ _ locals
            temps locked acquire
        ⟨target, initialized, finalAllocation, traces, steps, extension,
          frame.mono fun _ member => member.elim
            (fun outside => ⟨Or.inl outside.1, outside.2⟩)
            (fun isLocal => ⟨Or.inr isLocal, innerRelated.apart fun isReserved =>
              Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (reservedValid _ isReserved) (fresh isLocal))⟩),
          related, valueRelated,
          afterRestrict _ _ _ (fun _ member => Or.inl member) final⟩)
      (fun _ outside => outside.1) slotOutside cellOutside initSilent initFound valueTyped
      surfaceEmission slotLowering path named namesNodup coldMember separated coldSeparated
      stateOffset slotSymbol cellSymbol distinct relation reservedValid unlocked cold slotWritable
      cellWritable
  refine ⟨target, finalAllocation, finalMemory, extension, related, outside, warm, unlocked,
    finalRelation, afterAgrees _ _ _ final
      fun entry member innerSlot innerCell innerSlotSymbol innerCellSymbol => ?_,
    _, steps⟩
  have inside : ∀ {block}, (Global.ofProgram program.input).findSymbol entry.2.1 = some block ∨
      (Global.ofProgram program.input).findSymbol entry.2.2 = some block →
      reserved block ∧ block ≠ slot ∧ block ≠ cell := fun {block} symbol =>
    ⟨Classical.byContradiction fun outsideReserved =>
        symbol.elim (innerRelated.apart outsideReserved entry member).1
          (innerRelated.apart outsideReserved entry member).2,
      fun same => symbol.elim (fun found => (slotOutside.2 entry member).1 (same ▸ found))
        (fun found => (slotOutside.2 entry member).2 (same ▸ found)),
      fun same => symbol.elim (fun found => (cellOutside.2 entry member).1 (same ▸ found))
        (fun found => (cellOutside.2 entry member).2 (same ▸ found))⟩
  exact ⟨afterFrame.agrees innerSlot (inside (.inl innerSlotSymbol)),
    afterFrame.agrees innerCell (inside (.inr innerCellSymbol))⟩

/--
**The cold call of a scalar once read whose initializer reads once cells.** The statement of
`clight1ScalarOnceCold_callReturn` at the runtime `onceColdDispatcherAt program depth` and the
identifiers `dispatcherIds`, with, in place of the refinement of the initializer at every world,
`OnceInitReadsRefines program depth inner initFunction value`: its run from every world in which
the cells of `inner` are cold or warm against source cells holding their stored values. When the
cells of `inner` are cold or warm at `reserved` in `allocation` and `memory` and the slot and the
cell of the read lie apart from them (`OnceStatics.OutsideCells`), the call of the once read
returns the word of `value`, keeps every block of `inner.OutsideCells` other than the slot and
the cell, leaves the one-entry table of the read warm and its cell unlocked, and leaves the
cells of `inner` cold or warm against source cells holding their stored values.
-/
theorem OnceInitReadsRefines.callReturn {program : CheckedProgram} {depth : Nat}
    {inner : OnceStatics} {innerCells : Name → Option CertiLean.Runtime.Value}
    {ids : OnceHeaderClight.Identifiers} {initFunction : Clight.Function}
    {state : CertiLean.Runtime.State} {value : SourceValue} {type : Expr}
    {surface : Surface.CType} {valueType : Clight.CType} {coldName : String}
    {external : Clight.ExternalFunction} {initBlock : Block}
    {name : Name} {slotIdent cellIdent : Clight.Ident} {slot cell : Block}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (reads : OnceInitReadsRefines program depth inner initFunction value)
    (innerRelated : inner.ColdOrWarm program.input innerCells reserved allocation memory)
    (innerFilled : ∀ name v, innerCells name = some v → v = inner.value name)
    (slotOutside : inner.OutsideCells program.input reserved slot)
    (cellOutside : inner.OutsideCells program.input reserved cell)
    (initSilent : InitSilent program (onceColdDispatcherAt program depth) initFunction)
    (initFound :
      (clightModel program (onceColdDispatcherAt program depth)).findFunction
          (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (valueTyped : GeneratedValueType value type)
    (surfaceEmission : Direct.ofImpureType type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (path : (coldName, OnceStatics.slotChunk value) ∈ scalarColdPaths)
    (named : NamedExternal LP64ClightContext.context coldName external)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (coldMember :
      (ids.onceCold, .function (.external external
        (OnceHeaderClight.typedParameterTypes ids valueType) valueType
        Clight.defaultCallingConvention)) ∈ program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (slotSymbol : (Global.ofProgram program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program.input).findSymbol cellIdent = some cell)
    (distinct : slot ≠ cell)
    (relation : AllocationStateRelation dispatcherIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (unlocked : OnceCellUnlocked memory cell)
    (cold : memory.load .int32 cell 0 = some (.int 0))
    (slotWritable : memory.validAccess (OnceStatics.slotChunk value) slot 0 .writable = true)
    (cellWritable : memory.validAccess .int32 cell 0 .writable = true) :
    ∃ target finalAllocation finalMemory,
      allocation.Extends finalAllocation ∧ finalAllocation.ValueRelation value target ∧
      memory.PreservesReservedBlocks
        (fun block => inner.OutsideCells program.input reserved block ∧ block ≠ slot ∧
          block ≠ cell) finalMemory ∧
      (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm program.input
        reserved finalAllocation finalMemory ∧
      OnceCellUnlocked finalMemory cell ∧
      AllocationStateRelation dispatcherIds reserved finalAllocation state finalMemory ∧
      (∃ finalCells, inner.ColdOrWarm program.input finalCells reserved finalAllocation
          finalMemory ∧
        ∀ name v, finalCells name = some v → v = inner.value name) ∧
      ∃ traces, ∀ (caller : Clight.Function) (result : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment
          (clightModel program (onceColdDispatcherAt program (depth + 1))))
        (callerTemps : ClightSemantics.TempEnvironment
          (clightModel program (onceColdDispatcherAt program (depth + 1))))
        (continuation : ClightSemantics.Continuation
          (clightModel program (onceColdDispatcherAt program (depth + 1)))),
        ClightSemantics.Steps
          (clightModel program (onceColdDispatcherAt program (depth + 1)))
          (Clight1FunctionEntry program (onceColdDispatcherAt program (depth + 1)))
          (.calling (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))
            [.pointer slot Offset.zero, .pointer cell Offset.zero,
              .pointer initBlock Offset.zero]
            (.call (some result) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set result target) finalMemory) :=
  reads.runsWith.callReturn
    (fun _ _ _ _ ⟨finalCells, finalCold, finalFilled⟩ =>
      ⟨finalCells, finalCold.restrict innerRelated, finalFilled⟩)
    (fun _ _ _ ⟨finalCells, finalCold, finalFilled⟩ agrees =>
      ⟨finalCells, finalCold.transport_of_agrees (BlockAllocation.Extends.refl _) agrees,
        finalFilled⟩)
    innerRelated innerFilled slotOutside cellOutside initSilent initFound valueTyped
    surfaceEmission slotLowering path named namesNodup coldMember separated coldSeparated
    stateOffset slotSymbol cellSymbol distinct relation reservedValid unlocked cold slotWritable
    cellWritable

/--
**The scalar once read of a cold or warm cell whose initializer runs from cold or warm cells.**
`LocatedRecursiveWith.onceColdReadLet` at `base := onceColdDispatcherAt program depth` and
`dispatcherIds`, as `LocatedRecursiveWith.onceInitReadLet`, from `OnceInitRunsWith program depth
inner (fun _ _ _ => True) initFunction value` in place of `OnceInitReadsRefines`: the read step
uses no fact on the cells of `inner` after the run of the initializer (every `OnceInitRunsWith`
gives this one by `OnceInitRunsWith.mono`). The premises on `inner` are those of
`LocatedRecursiveWith.onceInitReadLet`.
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceInitRunsReadLet
    {program : CheckedProgram} {depth : Nat}
    {invariant : Option (Runtime.State → Prop)}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (onceColdDispatcherAt program (depth + 1)))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (onceColdDispatcherAt program (depth + 1)))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (onceColdDispatcherAt program (depth + 1))) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {reserved kept : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {onceName coldName : String}
    {surface : Surface.CType}
    {valueType : Clight.CType}
    {ids : OnceHeaderClight.Identifiers}
    {slot cell init : Clight.Ident}
    {value : SourceValue}
    {external : Clight.ExternalFunction}
    {initBlock : Block} {initFunction : Clight.Function}
    {statics inner : OnceStatics} {cells innerCells : Name → Option SourceValue}
    (valueShape : declaration.value = .fap name #[])
    (valueTyped : GeneratedValueType value declaration.type)
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (readName : Direct.closedTermReadName declaration.type = some onceName)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .closedTerm)
    (parameters : info.signature.params = #[])
    (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
    (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
    (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
    (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
    (initResolution : LP64ClightContext.context.identifier info.initName = some init)
    (notLocal :
      ∀ identifier ∈ [ids.once, slot, cell, init],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (onceMember :
      (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
        program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (path : (coldName, OnceStatics.slotChunk value) ∈ scalarColdPaths)
    (named : NamedExternal LP64ClightContext.context coldName external)
    (coldMember :
      (ids.onceCold, .function (.external external
        (OnceHeaderClight.typedParameterTypes ids valueType) valueType
        Clight.defaultCallingConvention)) ∈ program.input.definitions)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (initSymbol : (Global.ofProgram program.input).findSymbol init = some initBlock)
    (initFound :
      (clightModel program (onceColdDispatcherAt program depth)).findFunction
          (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (initReads : OnceInitRunsWith program depth inner (fun _ _ _ => True) initFunction value)
    (initSilent : InitSilent program (onceColdDispatcherAt program depth) initFunction)
    (cellsRelated : statics.ColdOrWarm program.input cells reserved rootAllocation rootMemory)
    (member : (name, slot, cell) ∈ statics.cells)
    (stored : statics.value name = value)
    (filled : ∀ filledValue, cells name = some filledValue → filledValue = value)
    (innerRelated : inner.ColdOrWarm program.input innerCells reserved rootAllocation rootMemory)
    (innerFilled : ∀ name v, innerCells name = some v → v = inner.value name)
    (slotApart :
      ∀ block, (Global.ofProgram program.input).findSymbol slot = some block →
        ∀ entry ∈ inner.cells, (Global.ofProgram program.input).findSymbol entry.2.1 ≠ some block ∧
          (Global.ofProgram program.input).findSymbol entry.2.2 ≠ some block)
    (cellApart :
      ∀ block, (Global.ofProgram program.input).findSymbol cell = some block →
        ∀ entry ∈ inner.cells, (Global.ofProgram program.input).findSymbol entry.2.1 ≠ some block ∧
          (Global.ofProgram program.input).findSymbol entry.2.2 ≠ some block)
    (keptReserved : ∀ block, kept block → reserved block)
    (keptApart :
      ∀ block, kept block →
        ∀ entry ∈ inner.cells, (Global.ofProgram program.input).findSymbol entry.2.1 ≠ some block ∧
          (Global.ofProgram program.input).findSymbol entry.2.2 ≠ some block)
    (keptOutside :
      ∀ block, kept block →
        (Global.ofProgram program.input).findSymbol slot ≠ some block ∧
          (Global.ofProgram program.input).findSymbol cell ≠ some block)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = value)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨kept, rootMemory, returnType⟩) invariant program
        (onceColdDispatcherAt program (depth + 1)) primitives dispatcherIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program
      (onceColdDispatcherAt program (depth + 1)) primitives dispatcherIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  LocatedRecursiveWith.onceColdReadLet_of_cold valueShape valueTyped surfaceEmission slotLowering readName notCurrent
    infoRequired callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
    cellResolution initResolution notLocal namesNodup onceMember separated stateOffset initSymbol
    (fun _ _ _ slotBlock cellBlock extension preserved notReserved slotSymbol slotReserved
        cellSymbol cellReserved distinct relation valid unlocked cellLoad slotWritable
        cellWritable =>
      let ⟨target, laterAllocation, callMemory, laterExtension, related, outside, _, _,
          stateRelation, _, traces, steps⟩ :=
        initReads.callReturn (name := name) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
          (reserved := fun block => LocalBlock targetLocals block ∨ reserved block)
          ((innerRelated.transport extension preserved).mono fun _ member => Or.inr member)
          innerFilled ⟨Or.inr slotReserved, slotApart slotBlock slotSymbol⟩
          ⟨Or.inr cellReserved, cellApart cellBlock cellSymbol⟩ initSilent initFound valueTyped
          surfaceEmission slotLowering path named namesNodup coldMember separated coldSeparated
          stateOffset slotSymbol cellSymbol distinct relation valid unlocked cellLoad slotWritable
          cellWritable
      ⟨target, laterAllocation, callMemory, laterExtension, related,
        outside.mono fun block member => member.elim
          (fun isLocal => ⟨⟨Or.inl isLocal, innerRelated.apart (notReserved isLocal)⟩,
            fun equal => notReserved isLocal (equal ▸ slotReserved),
            fun equal => notReserved isLocal (equal ▸ cellReserved)⟩)
          (fun isKept => ⟨⟨Or.inr (keptReserved block isKept), keptApart block isKept⟩,
            fun equal => (keptOutside block isKept).1 (equal ▸ slotSymbol),
            fun equal => (keptOutside block isKept).2 (equal ▸ cellSymbol)⟩),
        stateRelation, traces, fun temps result continuation =>
          steps lowered.function result targetLocals temps continuation⟩)
    cellsRelated member stored filled keptReserved reads preserves nextRecursive

/--
**The scalar once read of a cold or warm cell whose initializer reads once cells.** The step
lemma `LocatedRecursiveWith.onceColdReadLet` at `base := onceColdDispatcherAt program depth`
(the read runs at the runtime of depth `depth + 1`) and `dispatcherIds`, with, in place of the
refinement of the initializer at every source state, `OnceInitReadsRefines program depth inner
initFunction value`, under these premises on the table `inner` of the cells that the initializer
reads: `inner` is cold or warm at the root frame `⟨reserved, rootMemory, returnType⟩` against
source cells holding its stored values, and the slot and the cell of the read and every block of
`kept` lie apart from the slots and cells of `inner` (a cold read runs the initializer, which may
write them).
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceInitReadLet
    {program : CheckedProgram} {depth : Nat}
    {invariant : Option (Runtime.State → Prop)}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (onceColdDispatcherAt program (depth + 1)))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (onceColdDispatcherAt program (depth + 1)))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (onceColdDispatcherAt program (depth + 1))) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {reserved kept : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {onceName coldName : String}
    {surface : Surface.CType}
    {valueType : Clight.CType}
    {ids : OnceHeaderClight.Identifiers}
    {slot cell init : Clight.Ident}
    {value : SourceValue}
    {external : Clight.ExternalFunction}
    {initBlock : Block} {initFunction : Clight.Function}
    {statics inner : OnceStatics} {cells innerCells : Name → Option SourceValue}
    (valueShape : declaration.value = .fap name #[])
    (valueTyped : GeneratedValueType value declaration.type)
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (readName : Direct.closedTermReadName declaration.type = some onceName)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .closedTerm)
    (parameters : info.signature.params = #[])
    (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
    (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
    (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
    (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
    (initResolution : LP64ClightContext.context.identifier info.initName = some init)
    (notLocal :
      ∀ identifier ∈ [ids.once, slot, cell, init],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (onceMember :
      (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
        program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (path : (coldName, OnceStatics.slotChunk value) ∈ scalarColdPaths)
    (named : NamedExternal LP64ClightContext.context coldName external)
    (coldMember :
      (ids.onceCold, .function (.external external
        (OnceHeaderClight.typedParameterTypes ids valueType) valueType
        Clight.defaultCallingConvention)) ∈ program.input.definitions)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (initSymbol : (Global.ofProgram program.input).findSymbol init = some initBlock)
    (initFound :
      (clightModel program (onceColdDispatcherAt program depth)).findFunction
          (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (initReads : OnceInitReadsRefines program depth inner initFunction value)
    (initSilent : InitSilent program (onceColdDispatcherAt program depth) initFunction)
    (cellsRelated : statics.ColdOrWarm program.input cells reserved rootAllocation rootMemory)
    (member : (name, slot, cell) ∈ statics.cells)
    (stored : statics.value name = value)
    (filled : ∀ filledValue, cells name = some filledValue → filledValue = value)
    (innerRelated : inner.ColdOrWarm program.input innerCells reserved rootAllocation rootMemory)
    (innerFilled : ∀ name v, innerCells name = some v → v = inner.value name)
    (slotApart :
      ∀ block, (Global.ofProgram program.input).findSymbol slot = some block →
        ∀ entry ∈ inner.cells, (Global.ofProgram program.input).findSymbol entry.2.1 ≠ some block ∧
          (Global.ofProgram program.input).findSymbol entry.2.2 ≠ some block)
    (cellApart :
      ∀ block, (Global.ofProgram program.input).findSymbol cell = some block →
        ∀ entry ∈ inner.cells, (Global.ofProgram program.input).findSymbol entry.2.1 ≠ some block ∧
          (Global.ofProgram program.input).findSymbol entry.2.2 ≠ some block)
    (keptReserved : ∀ block, kept block → reserved block)
    (keptApart :
      ∀ block, kept block →
        ∀ entry ∈ inner.cells, (Global.ofProgram program.input).findSymbol entry.2.1 ≠ some block ∧
          (Global.ofProgram program.input).findSymbol entry.2.2 ≠ some block)
    (keptOutside :
      ∀ block, kept block →
        (Global.ofProgram program.input).findSymbol slot ≠ some block ∧
          (Global.ofProgram program.input).findSymbol cell ≠ some block)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = value)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨kept, rootMemory, returnType⟩) invariant program
        (onceColdDispatcherAt program (depth + 1)) primitives dispatcherIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program
      (onceColdDispatcherAt program (depth + 1)) primitives dispatcherIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  LocatedRecursiveWith.onceInitRunsReadLet
    valueShape valueTyped surfaceEmission slotLowering readName notCurrent infoRequired callMode
    referenceMode parameters onceResolution cellIdentifiers slotResolution cellResolution
    initResolution notLocal namesNodup onceMember separated stateOffset path named coldMember
    coldSeparated initSymbol initFound (initReads.runsWith.mono fun _ _ _ _ => trivial) initSilent
    cellsRelated member stored filled innerRelated innerFilled slotApart cellApart keptReserved
    keptApart keptOutside reads preserves nextRecursive

/-- Every trace of the runtime of depth `depth` is the empty one: the cold layers keep the traces
of `dispatcher program`, which are `Unit`. So every initializer is silent at every depth
(`InitSilent.of_trace_eq`). -/
theorem onceColdDispatcherAt_trace (program : CheckedProgram) :
    ∀ (depth : Nat) (trace : (onceColdDispatcherAt program depth).Trace),
      trace = (onceColdDispatcherAt program depth).emptyTrace
  | 0, _ => rfl
  | depth + 1, trace => onceColdDispatcherAt_trace program depth trace

namespace Closing.Input

variable {input : Input}

namespace ScalarColdRead

/-- Two entries `(name, slot, cell)` of once tables of distinct cells: neither the slot nor the
cell of `first` is the slot or the cell of `second`. -/
abbrev EntriesApart (first second : Name × Clight.Ident × Clight.Ident) : Prop :=
  first.2.1 ≠ second.2.1 ∧ first.2.1 ≠ second.2.2 ∧ first.2.2 ≠ second.2.1 ∧
    first.2.2 ≠ second.2.2

/-- Entries of distinct cells in the other order. -/
theorem EntriesApart.symm {first second : Name × Clight.Ident × Clight.Ident}
    (apart : EntriesApart first second) : EntriesApart second first :=
  ⟨apart.1.symm, apart.2.2.1.symm, apart.2.1.symm, apart.2.2.2.symm⟩

/-- Entries of distinct cells name distinct blocks in `Global.ofProgram program`: the block of the
slot or of the cell of `second` is neither the block of the slot nor that of the cell of `first`
(`Global.ofProgram_symbolsDistinct`). -/
theorem EntriesApart.blocks {program : Clight.ProgramInput}
    {first second : Name × Clight.Ident × Clight.Ident} (apart : EntriesApart first second)
    {block : Block}
    (symbol : (Global.ofProgram program).findSymbol second.2.1 = some block ∨
      (Global.ofProgram program).findSymbol second.2.2 = some block) :
    (Global.ofProgram program).findSymbol first.2.1 ≠ some block ∧
      (Global.ofProgram program).findSymbol first.2.2 ≠ some block := by
  have distinct := Global.ofProgram_symbolsDistinct program
  obtain ⟨slotSlot, slotCell, cellSlot, cellCell⟩ := apart
  rcases symbol with symbol | symbol
  · exact ⟨fun found => slotSlot (distinct.injective _ _ _ found symbol),
      fun found => cellSlot (distinct.injective _ _ _ found symbol)⟩
  · exact ⟨fun found => slotCell (distinct.injective _ _ _ found symbol),
      fun found => cellCell (distinct.injective _ _ _ found symbol)⟩

/-- Two reads `first` and `second`, in this order, whose initializers read the cells `inner first`
and `inner second`: the cell of `first` and the cells of `inner first` are distinct from the cell
of `second` and the cells of `inner second`. -/
abbrev ApartWith (inner : ScalarColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (first second : ScalarColdRead input) : Prop :=
  EntriesApart first.entry second.entry ∧
    (∀ later ∈ inner second, EntriesApart first.entry later) ∧
    ∀ earlier ∈ inner first,
      EntriesApart earlier second.entry ∧ ∀ later ∈ inner second, EntriesApart earlier later

/-- The blocks of `reserved` that the reads `reads` keep when the initializer of each read reads
the cells `inner read`: one read after the other, the blocks other than its slot and its cell
(`ScalarColdRead.outside`) and the slots and the cells of `inner read`, which the run of the
initializer of a cold cell may write. -/
def keptBlocksWith (inner : ScalarColdRead input → List (Name × Clight.Ident × Clight.Ident)) :
    List (ScalarColdRead input) → (Block → Prop) → Block → Prop
  | [], reserved => reserved
  | read :: reads, reserved =>
      keptBlocksWith inner reads fun block =>
        read.outside reserved block ∧ ∀ entry ∈ inner read,
          (Global.ofProgram input.program.input).findSymbol entry.2.1 ≠ some block ∧
            (Global.ofProgram input.program.input).findSymbol entry.2.2 ≠ some block

/-- The blocks `OnceStatics.OutsideCells` of the table of the reads `reads` followed by the cells
that their initializers read are kept by the reads (`keptBlocksWith`). -/
theorem keptBlocksWith_of_outsideCells
    {inner : ScalarColdRead input → List (Name × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue} {block : Block} :
    ∀ {reads : List (ScalarColdRead input)} {reserved : Block → Prop},
      (OnceStatics.mk (reads.map entry ++ reads.flatMap inner) value).OutsideCells
          input.program.input reserved block →
        keptBlocksWith inner reads reserved block
  | [], _, outside => outside.1
  | read :: reads, _, outside =>
      keptBlocksWith_of_outsideCells (value := value) (reads := reads)
        ⟨⟨⟨outside.1, outside.2 read.entry
            (List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self))⟩,
            fun entry member => outside.2 entry (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨read, List.mem_cons_self, member⟩))⟩,
          fun entry member => by
            rcases List.mem_append.mp member with member | member
            · obtain ⟨second, secondMember, rfl⟩ := List.mem_map.mp member
              exact outside.2 _ (List.mem_append_left _
                (List.mem_map_of_mem (List.mem_cons_of_mem _ secondMember)))
            · obtain ⟨second, secondMember, laterMember⟩ := List.mem_flatMap.mp member
              exact outside.2 _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨second, List.mem_cons_of_mem _ secondMember, laterMember⟩))⟩

/--
**A chain of scalar once reads whose initializers run from cold or warm cells.** The statement
of `locatedWith` with the initializer of each read meeting `OnceInitRunsWith` at no final fact in
place of `OnceInitReadsRefines`. Each read is `LocatedRecursiveWith.onceInitRunsReadLet`.
-/
theorem locatedRunsWith {depth : Nat}
    {statics : OnceStatics} {cells : Name → Option SourceValue}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel input.program (onceColdDispatcherAt input.program (depth + 1)))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel input.program (onceColdDispatcherAt input.program (depth + 1)))}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (CertiLean.Runtime.model
        ((Source.Model.prims.withWarmCells statics.stored).closeCalls [input.declaration]))}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [input.declaration])) →
        ClightSemantics.State
          (clightModel input.program (onceColdDispatcherAt input.program (depth + 1))) →
          Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {rootMemory : Memory.State} {returnType : Expr} {next : Code .impure}
    (inner : ScalarColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (loweredFunction : lowered.function = input.function)
    (filled : ∀ name value, cells name = some value → value = statics.value name) :
    ∀ (reads : List (ScalarColdRead input)) (reserved : Block → Prop),
      (∀ read ∈ reads, read.entry ∈ statics.cells) →
      (∀ read ∈ reads, GeneratedValueType (statics.value read.name) read.declaration.type) →
      (∀ read ∈ reads,
        OnceInitRunsWith input.program depth ⟨inner read, statics.value⟩ (fun _ _ _ => True)
          read.initFunction (statics.value read.name)) →
      (∀ read ∈ reads, ∀ entry ∈ inner read, EntriesApart read.entry entry) →
      reads.Pairwise (ApartWith inner) →
      (OnceStatics.mk (reads.map entry ++ reads.flatMap inner) statics.value).ColdOrWarm
        input.program.input cells reserved rootAllocation rootMemory →
      LocatedRecursiveWith (some ⟨keptBlocksWith inner reads reserved, rootMemory, returnType⟩)
        none input.program (onceColdDispatcherAt input.program (depth + 1))
        ((Source.Model.prims.withWarmCells statics.stored).closeCalls [input.declaration])
        dispatcherIds input.directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail
        root →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none
        input.program (onceColdDispatcherAt input.program (depth + 1))
        ((Source.Model.prims.withWarmCells statics.stored).closeCalls [input.declaration])
        dispatcherIds input.directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation (chain reads next)
        clightTail root := by
  intro reads
  induction reads with
  | nil =>
      intro _ _ _ _ _ _ _ nextRecursive
      exact nextRecursive
  | cons read reads restLocated =>
      intro reserved members valueTyped initReads ownApart apart related nextRecursive
      have head : read ∈ read :: reads := List.mem_cons_self
      obtain ⟨apartHead, apartRest⟩ := List.pairwise_cons.mp apart
      have facts := of_onceReadCheck read.checked
      obtain ⟨info, required, callMode, referenceMode, parameters, slotResolution,
        cellResolution, initResolution⟩ := facts.info
      have namesNodup : (input.program.input.definitions.map Prod.fst).Nodup :=
        input.programCertificate.definitionNamesNodup
      obtain ⟨_, named, coldMember⟩ := input.scalarOnceColdMember read.kind read.slotLowering
      have coldSeparated :
          (lp64OnceIds read.kind.onceName read.kind.onceColdName).onceCold ∉
            [(lp64OnceIds read.kind.onceName read.kind.onceColdName).slotParameter,
              (lp64OnceIds read.kind.onceName read.kind.onceColdName).cellParameter,
              (lp64OnceIds read.kind.onceName read.kind.onceColdName).initParameter] := by
        show LP64ClightContext.sourceIdentifier read.kind.onceColdName ∉
          [LP64ClightContext.sourceIdentifier "loc", LP64ClightContext.sourceIdentifier "tok",
            LP64ClightContext.sourceIdentifier "init"]
        generalize read.kind = kind
        cases kind <;> decide +kernel
      let initTarget :=
        (Laws.globalEnvironment input.program (onceColdDispatcherAt input.program depth)
          rootMemory).resolveFunctionMemberWithoutLocals namesNodup
          (input.lowered_function_mem read.initDefined)
      have widen : ∀ later ∈ reads.map entry ++ reads.flatMap inner,
          later ∈ (read :: reads).map entry ++ (read :: reads).flatMap inner := by
        intro later member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨second, secondMember, rfl⟩ := List.mem_map.mp member
          exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _ secondMember))
        · obtain ⟨second, secondMember, laterMember⟩ := List.mem_flatMap.mp member
          exact List.mem_append_right _
            (List.mem_flatMap.mpr ⟨second, List.mem_cons_of_mem _ secondMember, laterMember⟩)
      have far : ∀ later ∈ reads.map entry ++ reads.flatMap inner,
          EntriesApart read.entry later ∧ ∀ earlier ∈ inner read, EntriesApart earlier later := by
        intro later member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨second, secondMember, rfl⟩ := List.mem_map.mp member
          obtain ⟨entries, -, earlierApart⟩ := apartHead second secondMember
          exact ⟨entries, fun earlier earlierMember => (earlierApart earlier earlierMember).1⟩
        · obtain ⟨second, secondMember, laterMember⟩ := List.mem_flatMap.mp member
          obtain ⟨-, laterApart, earlierApart⟩ := apartHead second secondMember
          exact ⟨laterApart later laterMember,
            fun earlier earlierMember => (earlierApart earlier earlierMember).2 later laterMember⟩
      have restRelated :
          (OnceStatics.mk (reads.map entry ++ reads.flatMap inner) statics.value).ColdOrWarm
            input.program.input cells
            (fun block => read.outside reserved block ∧ ∀ entry ∈ inner read,
              (Global.ofProgram input.program.input).findSymbol entry.2.1 ≠ some block ∧
                (Global.ofProgram input.program.input).findSymbol entry.2.2 ≠ some block)
            rootAllocation rootMemory := by
        intro later member
        obtain ⟨slotBlock, cellBlock, slotSymbol, slotReserved, cellSymbol, cellReserved,
          rest⟩ := related later (widen later member)
        obtain ⟨headApart, innerApart⟩ := far later member
        exact ⟨slotBlock, cellBlock, slotSymbol,
          ⟨⟨slotReserved, headApart.blocks (.inl slotSymbol)⟩,
            fun earlier earlierMember => (innerApart earlier earlierMember).blocks
              (.inl slotSymbol)⟩,
          cellSymbol,
          ⟨⟨cellReserved, headApart.blocks (.inr cellSymbol)⟩,
            fun earlier earlierMember => (innerApart earlier earlierMember).blocks
              (.inr cellSymbol)⟩,
          rest⟩
      simp only [chain]
      exact LocatedRecursiveWith.onceInitRunsReadLet
        (ids := lp64OnceIds read.kind.onceName read.kind.onceColdName)
        (statics := OnceStatics.mk ((read :: reads).map entry ++ (read :: reads).flatMap inner)
          statics.value)
        (inner := ⟨inner read, statics.value⟩) (cells := cells) (innerCells := cells)
        facts.valueShape (valueTyped read head) read.surfaceEmission read.slotLowering
        facts.readName facts.notCurrent required callMode referenceMode parameters rfl rfl
        slotResolution cellResolution initResolution (loweredFunction ▸ facts.notLocal)
        namesNodup (input.lowered_function_mem read.onceDefined)
        (lp64OnceIds_separated read.kind.onceName read.kind.onceColdName)
        (lp64OnceIds_stateOffset read.kind.onceName read.kind.onceColdName input.inlineClosure)
        ((valueTyped read head).mem_scalarColdPaths read.surfaceEmission) named coldMember
        coldSeparated initTarget.symbol initTarget.findFunction (initReads read head)
        (OnceColdRuntimeLayer.InitSilent.of_trace_eq (onceColdDispatcherAt_trace _ depth))
        related (List.mem_append_left _ (List.mem_map_of_mem head)) rfl
        (fun filledValue filledCell => filled read.name filledValue filledCell)
        (fun entry member => related entry (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨read, head, member⟩)))
        filled
        (fun _ symbol entry member => (ownApart read head entry member).symm.blocks (.inl symbol))
        (fun _ symbol entry member => (ownApart read head entry member).symm.blocks (.inr symbol))
        (fun _ kept => kept.1.1) (fun _ kept => kept.2) (fun _ kept => kept.1.2)
        (fun call => by
          rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
          · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
              (OnceStatics.stored_of_mem (members read head)) prim
          · rw [List.mem_singleton] at dMember
            subst dMember
            exact absurd named.symm facts.notOwn)
        trivial
        (restLocated _
          (fun other member => members other (List.mem_cons_of_mem _ member))
          (fun other member => valueTyped other (List.mem_cons_of_mem _ member))
          (fun other member => initReads other (List.mem_cons_of_mem _ member))
          (fun other member => ownApart other (List.mem_cons_of_mem _ member))
          apartRest restRelated nextRecursive)

/--
**A chain of scalar once reads of distinct cells, cold or warm, whose initializers read once
cells.** `ScalarColdRead.located` at the runtime of depth `depth + 1`
(`onceColdDispatcherAt input.program (depth + 1)`), with the initializer of each read `read`
reading the cells `inner read` at depth `depth` (`OnceInitReadsRefines`) in place of an
initializer that reads no once cell: a recursive simulation of `next` at the root frame
`⟨keptBlocksWith inner reads reserved, rootMemory, returnType⟩` extends to `chain reads next` at
the root frame `⟨reserved, rootMemory, returnType⟩` when the table of the reads followed by the
cells of their initializers is cold or warm at `reserved`, the cell of each read is distinct from
the cells that its initializer reads, and the cells of two reads and of their initializers are
distinct (`ApartWith`). Each read is `LocatedRecursiveWith.onceInitReadLet`.
-/
theorem locatedWith {depth : Nat}
    {statics : OnceStatics} {cells : Name → Option SourceValue}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel input.program (onceColdDispatcherAt input.program (depth + 1)))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel input.program (onceColdDispatcherAt input.program (depth + 1)))}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (CertiLean.Runtime.model
        ((Source.Model.prims.withWarmCells statics.stored).closeCalls [input.declaration]))}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [input.declaration])) →
        ClightSemantics.State
          (clightModel input.program (onceColdDispatcherAt input.program (depth + 1))) →
          Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {rootMemory : Memory.State} {returnType : Expr} {next : Code .impure}
    (inner : ScalarColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (loweredFunction : lowered.function = input.function)
    (filled : ∀ name value, cells name = some value → value = statics.value name) :
    ∀ (reads : List (ScalarColdRead input)) (reserved : Block → Prop),
      (∀ read ∈ reads, read.entry ∈ statics.cells) →
      (∀ read ∈ reads, GeneratedValueType (statics.value read.name) read.declaration.type) →
      (∀ read ∈ reads,
        OnceInitReadsRefines input.program depth ⟨inner read, statics.value⟩ read.initFunction
          (statics.value read.name)) →
      (∀ read ∈ reads, ∀ entry ∈ inner read, EntriesApart read.entry entry) →
      reads.Pairwise (ApartWith inner) →
      (OnceStatics.mk (reads.map entry ++ reads.flatMap inner) statics.value).ColdOrWarm
        input.program.input cells reserved rootAllocation rootMemory →
      LocatedRecursiveWith (some ⟨keptBlocksWith inner reads reserved, rootMemory, returnType⟩)
        none input.program (onceColdDispatcherAt input.program (depth + 1))
        ((Source.Model.prims.withWarmCells statics.stored).closeCalls [input.declaration])
        dispatcherIds input.directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail
        root →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none
        input.program (onceColdDispatcherAt input.program (depth + 1))
        ((Source.Model.prims.withWarmCells statics.stored).closeCalls [input.declaration])
        dispatcherIds input.directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation (chain reads next)
        clightTail root :=
  fun reads reserved members valueTyped initReads =>
    locatedRunsWith inner loweredFunction filled reads reserved members valueTyped
      fun read member => (initReads read member).runsWith.mono fun _ _ _ _ => trivial

end ScalarColdRead

end Closing.Input

/--
`OnceColdCallRefines` at the runtime of depth `depth` (`onceColdDispatcherAt program depth`), with
the source model over the stored values of `statics` (the cells that the body reads) and the
caller worlds and the kept blocks over a table `table` (the cells of `statics` and those that the
initializers of the cold cells read): every terminating run of `code` gives, for every caller world
in which `table` is cold or warm against source cells holding its stored values, a run of the call
of `function` back to the caller frame that keeps `table.OutsideCells program.input reserved`.
At depth 1 with `table := statics` it is `OnceColdCallRefines` (`onceColdCallRefinesAt_one`).
-/
def OnceColdCallRefinesAt (program : CheckedProgram) (depth : Nat) (statics table : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (cells : Name → Option CertiLean.Runtime.Value) (argumentValues : List Value)
      (caller : Clight.Function)
      (callerLocals :
        ClightSemantics.LocalEnvironment (clightModel program (onceColdDispatcherAt program depth)))
      (callerTemps :
        ClightSemantics.TempEnvironment (clightModel program (onceColdDispatcherAt program depth)))
      (continuation :
        ClightSemantics.Continuation (clightModel program (onceColdDispatcherAt program depth)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      table.ColdOrWarm program.input cells reserved allocation memory →
      (∀ name value, cells name = some value → value = table.value name) →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (onceColdDispatcherAt program depth) memory
        (function.parameters.map Prod.snd) argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (onceColdDispatcherAt program depth))
          (Clight1FunctionEntry program (onceColdDispatcherAt program depth))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks (table.OutsideCells program.input reserved)
          finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/-- At depth 1, over one table, `OnceColdCallRefinesAt` is `OnceColdCallRefines`. -/
theorem onceColdCallRefinesAt_one {program : CheckedProgram} {statics : OnceStatics}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure} :
    OnceColdCallRefinesAt program 1 statics statics function declaration code =
      OnceColdCallRefines program statics function declaration code := rfl

namespace Closing.Input

variable {input : Input}

/--
**The body of a declaration that starts with scalar once reads whose initializers run from cold or
warm cells refines under its closed calls (claim level 1 at the runtime of depth `depth + 1`).**
The statement of `CalleeEntryReady.onceInitReadsCallRefines` with the initializer of each read
meeting `OnceInitRunsWith` at depth `depth` with no final fact in place of
`OnceInitReadsRefines`: `CalleeEntryReady.onceReadsCallRun` with
`ScalarColdRead.locatedRunsWith`.
-/
theorem CalleeEntryReady.onceInitRunsCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {depth : Nat}
    {reads : List (ScalarColdRead input)} {next : Code .impure}
    (inner : ScalarColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (shape : input.code = ScalarColdRead.chain reads next)
    (apart : reads.Pairwise (ScalarColdRead.ApartWith inner))
    (ownApart : ∀ read ∈ reads, ∀ entry ∈ inner read, ScalarColdRead.EntriesApart read.entry entry)
    (unlinked : (reads.all fun read => (links.lookup read.name).isNone) = true)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        (onceColdDispatcherAt input.program (depth + 1))
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcherAt input.program (depth + 1))) next)
    (value : Name → SourceValue)
    (valueTyped : ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type)
    (initReads :
      ∀ read ∈ reads,
        OnceInitRunsWith input.program depth ⟨inner read, value⟩ (fun _ _ _ => True)
          read.initFunction (value read.name)) :
    OnceColdCallRefinesAt input.program (depth + 1) ⟨reads.map ScalarColdRead.entry, value⟩
      ⟨reads.map ScalarColdRead.entry ++ reads.flatMap inner, value⟩ input.function
      input.declaration input.code :=
  ready.onceReadsCallRun body links linked shape unlinked bodyReady value
    (runtime := onceColdDispatcherAt input.program (depth + 1))
    (table := ⟨reads.map ScalarColdRead.entry ++ reads.flatMap inner, value⟩)
    (keptOf := ScalarColdRead.keptBlocksWith inner reads)
    (fun _ _ outsideCells => ScalarColdRead.keptBlocksWith_of_outsideCells outsideCells)
    fun loweredFunction filled coldOrWarm nextRecursive =>
      ScalarColdRead.locatedRunsWith (statics := ⟨reads.map ScalarColdRead.entry, value⟩)
        inner loweredFunction filled reads _
        (fun _ member => List.mem_map_of_mem member) valueTyped initReads ownApart apart
        coldOrWarm nextRecursive

/--
**The body of a declaration that starts with scalar once reads of distinct cells, whose
initializers read once cells, refines under its closed calls from cold or warm cells (claim level
1 at the runtime of depth `depth + 1`).** `CalleeEntryReady.onceColdReadsCallRefines` at
`onceColdDispatcherAt input.program (depth + 1)`, with the initializer of each read `read`
reading the cells `inner read` at depth `depth` (`OnceInitReadsRefines`) in place of
`OnceInitRefines`: the cells of the reads and of their initializers are pairwise distinct
(`ScalarColdRead.ApartWith`, and each read apart from the cells of its own initializer), and the
function refines the body over the stored values of the reads from every caller world in which the
table of the reads followed by the cells of their initializers is cold or warm
(`OnceColdCallRefinesAt`): `CalleeEntryReady.onceReadsCallRun` with `ScalarColdRead.locatedWith`.
-/
theorem CalleeEntryReady.onceInitReadsCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {depth : Nat}
    {reads : List (ScalarColdRead input)} {next : Code .impure}
    (inner : ScalarColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (shape : input.code = ScalarColdRead.chain reads next)
    (apart : reads.Pairwise (ScalarColdRead.ApartWith inner))
    (ownApart : ∀ read ∈ reads, ∀ entry ∈ inner read, ScalarColdRead.EntriesApart read.entry entry)
    (unlinked : (reads.all fun read => (links.lookup read.name).isNone) = true)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        (onceColdDispatcherAt input.program (depth + 1))
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcherAt input.program (depth + 1))) next)
    (value : Name → SourceValue)
    (valueTyped : ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type)
    (initReads :
      ∀ read ∈ reads,
        OnceInitReadsRefines input.program depth ⟨inner read, value⟩ read.initFunction
          (value read.name)) :
    OnceColdCallRefinesAt input.program (depth + 1) ⟨reads.map ScalarColdRead.entry, value⟩
      ⟨reads.map ScalarColdRead.entry ++ reads.flatMap inner, value⟩ input.function
      input.declaration input.code :=
  ready.onceInitRunsCallRefines body links linked inner shape apart ownApart unlinked bodyReady
    value valueTyped fun read member => (initReads read member).runsWith.mono fun _ _ _ _ => trivial

end Closing.Input

end CertiLean.EndToEnd
