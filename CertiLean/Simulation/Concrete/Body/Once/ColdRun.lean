/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Once.Cold

/-!
# The cold path of an object once read from one run of its initializer

`Call.cold_warm_of_callRun` and `clight1OnceCold_callReturn` take the refinement of the
initializer `_init_c` at every world (`ClightCallRun`), which keeps every reserved block. An
initializer that reads once cells itself writes the slots and cells of those cells, so it keeps
only the reserved blocks other than them. This module states the cold path of
`lean_obj_once_cold` from one run of the initializer that keeps a set `kept` of blocks (the slot
and the cell of the read among them) and establishes a fact `after` at its final memory and
world, for every program, cell and initializer:

* `Call.cold_warm_of_run`: the cold transition of the contract (`Call`) from such a run, after
  which the one-entry table of the cell is warm;
* `clight1OnceCold_callReturn_of_run`: the call of the Clight1 `lean_obj_once(&c, &c_once,
  _init_c)` from such a run inside the read; its final memory keeps the blocks of `kept` other
  than the slot and the cell, and keeps from the end of the run the reserved blocks other than the
  slot and the cell, so `after` passes to it at every block that it reads there.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

namespace OnceColdRuntimeLayer

/--
**The cold call of an object once read from one run of its initializer.** The statement of
`Call.cold_warm_of_callRun` with, in place of the refinement `initRefines` of the initializer at
every world, its run `initRun` from the memory `locked` after the store of 1 into the lock word,
which keeps the blocks of `kept` (the slot and the cell among them) and relates `finalState` to
its final memory at `reserved`; the run of `init` then keeps the blocks of `kept`, and the fact
`after` that `initRun` gives holds of `initialized` and `finalAllocation`.
-/
theorem Call.cold_warm_of_run {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {initFunction : Clight.Function}
    {finalState : CertiLean.Runtime.State} {value : SourceValue}
    {external : Clight.ExternalFunction} {init : Value}
    {name : Name} {slotIdent cellIdent : Clight.Ident} {slot cell : Block}
    {reserved kept : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {after : Memory.State → BlockAllocation → Prop}
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program base))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program base))
    (initRun : ∀ locked, memory.store .int32 cell 4 (.int 1) = some locked →
      ∃ target initialized finalAllocation traces,
        ClightSemantics.Steps (clightModel program base) (Clight1FunctionEntry program base)
          (.calling (.internal initFunction) []
            (.call (some temporary) caller callerLocals callerTemps .stop) locked)
          traces
          (.executing caller .skip .stop callerLocals (callerTemps.set temporary target)
            initialized) ∧
        allocation.Extends finalAllocation ∧
        locked.PreservesReservedBlocks kept initialized ∧
        AllocationStateRelation projectionIds reserved finalAllocation finalState initialized ∧
        finalAllocation.ValueRelation value target ∧ after initialized finalAllocation)
    (slotKept : kept slot) (cellKept : kept cell)
    (initSilent : InitSilent program base initFunction)
    (initFound : (clightModel program base).findFunction init = some (.internal initFunction))
    (isObject : CertiLean.Runtime.Value.IsObject value)
    (named : NamedExternal LP64ClightContext.context "lean_obj_once_cold" external)
    (slotSymbol : (Global.ofProgram program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program.input).findSymbol cellIdent = some cell)
    (slotReserved : reserved slot) (cellReserved : reserved cell) (distinct : slot ≠ cell)
    (unlocked : OnceCellUnlocked memory cell)
    (cold : memory.load .int32 cell 0 = some (.int 0))
    (slotWritable : memory.validAccess .int64 slot 0 .writable = true)
    (cellWritable : memory.validAccess .int32 cell 0 .writable = true) :
    ∃ locked initialized target finalAllocation stored,
      memory.store .int32 cell 4 (.int 1) = some locked ∧
      InitRun program base init locked initialized target ∧
      locked.PreservesReservedBlocks kept initialized ∧
      allocation.Extends finalAllocation ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState initialized ∧
      finalAllocation.ValueRelation value target ∧
      initialized.store .int64 slot 0 target = some stored ∧
      after initialized finalAllocation ∧
      ∀ marked, MarkPersistentMemoryRun program.input [target] stored [] marked →
        ∃ published final,
          marked.store .int32 cell 0 (.int 1) = some published ∧
          published.store .int32 cell 4 (.int 0) = some final ∧
          Call base program.input (InitRun program base) external
            [.pointer slot Offset.zero, .pointer cell Offset.zero, init] memory base.emptyTrace
            target final ∧
          (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm program.input
            reserved finalAllocation final := by
  obtain ⟨locked, acquire⟩ :=
    memory.store_exists_of_validAccess .int32 cell 4 (.int 1) unlocked.2
  obtain ⟨target, initialized, finalAllocation, traces, steps, extension, frame, final,
      related, afterHolds⟩ := initRun locked acquire
  have run : InitRun program base init locked initialized target :=
    ⟨initFunction, caller, temporary, callerLocals, callerTemps, .stop, traces, initFound,
      steps, initSilent caller temporary callerLocals callerTemps locked traces _ steps⟩
  have stateZero : locked.load .int32 cell 0 = some (.int 0) := by
    rw [Memory.State.load_store_other_same_block (readChunk := .int32) (readOffset := 0) acquire
      (by decide)]
    exact cold
  have slotWritable' : initialized.validAccess .int64 slot 0 .writable = true :=
    ((frame.agrees slot slotKept).validAccess .int64 0 .writable).symm.trans
      (((Memory.State.store_agreesAt_of_ne distinct acquire).validAccess .int64 0
        .writable).symm.trans slotWritable)
  obtain ⟨stored, storeSlot⟩ :=
    initialized.store_exists_of_validAccess .int64 slot 0 target slotWritable'
  refine ⟨locked, initialized, target, finalAllocation, stored, acquire, run, frame, extension,
    final, related, storeSlot, afterHolds, fun marked mark => ?_⟩
  have cellAgreement : locked.AgreesAt marked cell :=
    (frame.agrees cell cellKept).trans
      ((Memory.State.store_agreesAt_of_ne (Ne.symm distinct) storeSlot).trans
        (mark.markPersistentMemory.agreesAt cellSymbol))
  have cellWritable' : marked.validAccess .int32 cell 0 .writable = true := by
    rw [← cellAgreement.validAccess .int32 0 .writable, Memory.State.validAccess_store acquire]
    exact cellWritable
  obtain ⟨published, storeState⟩ :=
    marked.store_exists_of_validAccess .int32 cell 0 (.int 1) cellWritable'
  have lockWritable : published.validAccess .int32 cell 4 .writable = true := by
    rw [Memory.State.validAccess_store storeState, ← cellAgreement.validAccess .int32 4 .writable,
      Memory.State.validAccess_store acquire]
    exact unlocked.2
  obtain ⟨released, release⟩ :=
    published.store_exists_of_validAccess .int32 cell 4 (.int 0) lockWritable
  have slotLoad : released.load .int64 slot 0 = some target := by
    rw [← (Memory.State.store_agreesAt_of_ne distinct release).load .int64 0,
      ← (Memory.State.store_agreesAt_of_ne distinct storeState).load .int64 0,
      ← (mark.markPersistentMemory.agreesAt slotSymbol).load .int64 0,
      Memory.State.load_store_same storeSlot,
      OnceStatics.decode_encode_int64_of_object related.representation isObject]
    rfl
  exact ⟨published, released, storeState, release,
    .cold named unlocked acquire stateZero run storeSlot mark storeState release slotLoad,
    (OnceStatics.warm_of_cold slotSymbol cellSymbol slotReserved cellReserved distinct related
      isObject storeSlot mark.markPersistentMemory storeState release slotLoad).1⟩

/--
**The cold read through an object once read from one run of its initializer inside the read.**
The statement of `clight1OnceCold_callReturn` with, in place of the refinement `initRefines` of
the initializer at every world, its run `initRun` from every world of the body of the once read
(locals `locals` fresh at the entry, the relation at the reserved blocks and those locals) after
the store of 1 into the lock word, which keeps the blocks of `kept` (reserved, the slot and the
cell among them) and the locals, and establishes the fact `after` at its final memory and world.
When every block of a global symbol is reserved and `value` reaches only constructors in the heap
of `finalState`, for every source state `sourceMarked` that `MarkPersistent value` reaches from
`finalState`, the final memory keeps the blocks of `kept` other than the slot and the cell and
keeps the reserved blocks other than the slot and the cell from the final memory `initialized` of
the run, at which `after` holds. An initializer that reads once cells itself has such a run from
the worlds in which its cells are cold or warm, keeping the reserved blocks other than those
cells, and leaves its cells cold or warm again (the fact `after`).
-/
theorem clight1OnceCold_callReturn_of_run {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ids : OnceHeaderClight.Identifiers}
    {initFunction : Clight.Function}
    {state finalState : CertiLean.Runtime.State} {value : SourceValue}
    {external : Clight.ExternalFunction} {initBlock : Block}
    {name : Name} {slotIdent cellIdent : Clight.Ident} {slot cell : Block}
    {reserved kept : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {after : Memory.State → BlockAllocation → Prop}
    (initRun :
      ∀ (locals : ClightSemantics.LocalEnvironment (clightModel program base))
        (temps : ClightSemantics.TempEnvironment (clightModel program base))
        (bodyAllocation : BlockAllocation) (bodyMemory locked : Memory.State),
        allocation.Extends bodyAllocation → memory.PreservesExistingBlocks bodyMemory →
        (∀ {block}, LocalBlock locals block → memory.nextBlock.toNat ≤ block.toNat) →
        AllocationStateRelation projectionIds
          (fun block => reserved block ∨ LocalBlock locals block) bodyAllocation state
          bodyMemory →
        (∀ block, (reserved block ∨ LocalBlock locals block) → bodyMemory.validBlock block) →
        bodyMemory.store .int32 cell 4 (.int 1) = some locked →
        ∃ target initialized finalAllocation traces,
          ClightSemantics.Steps (clightModel program base) (Clight1FunctionEntry program base)
            (.calling (.internal initFunction) []
              (.call (some ids.callTemporary) (OnceHeaderClight.clight1Function ids)
                locals temps .stop) locked)
            traces
            (.executing (OnceHeaderClight.clight1Function ids) .skip .stop locals
              (temps.set ids.callTemporary target) initialized) ∧
          bodyAllocation.Extends finalAllocation ∧
          locked.PreservesReservedBlocks (fun block => kept block ∨ LocalBlock locals block)
            initialized ∧
          AllocationStateRelation projectionIds
            (fun block => reserved block ∨ LocalBlock locals block) finalAllocation finalState
            initialized ∧
          finalAllocation.ValueRelation value target ∧ after initialized finalAllocation)
    (keptReserved : ∀ block, kept block → reserved block)
    (slotKept : kept slot) (cellKept : kept cell)
    (initSilent : InitSilent program base initFunction)
    (initFound :
      (clightModel program base).findFunction (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (isObject : CertiLean.Runtime.Value.IsObject value)
    (named : NamedExternal LP64ClightContext.context "lean_obj_once_cold" external)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (coldMember :
      (ids.onceCold, .function (.external external (OnceHeaderClight.parameterTypes ids)
        (OnceHeaderClight.objectPointerType ids) Clight.defaultCallingConvention)) ∈
        program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (slotSymbol : (Global.ofProgram program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program.input).findSymbol cellIdent = some cell)
    (distinct : slot ≠ cell)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (unlocked : OnceCellUnlocked memory cell)
    (cold : memory.load .int32 cell 0 = some (.int 0))
    (slotWritable : memory.validAccess .int64 slot 0 .writable = true)
    (cellWritable : memory.validAccess .int32 cell 0 .writable = true) :
    ∃ target finalAllocation stored,
      allocation.Extends finalAllocation ∧ finalAllocation.ValueRelation value target ∧
      ((∀ identifier block,
          (Global.ofProgram program.input).findSymbol identifier = some block →
            reserved block) →
        ConstructorReach finalState.heap value →
        ∀ sourceMarked, CertiLean.Runtime.MarkPersistent value finalState sourceMarked →
          ∃ marked, MarkPersistentMemoryRun program.input [target] stored [] marked) ∧
      ∀ marked, MarkPersistentMemoryRun program.input [target] stored [] marked →
        ∃ finalMemory,
          (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm program.input
            reserved finalAllocation finalMemory ∧
          OnceCellUnlocked finalMemory cell ∧
          ((∀ identifier block,
              (Global.ofProgram program.input).findSymbol identifier = some block →
                reserved block) →
            ConstructorReach finalState.heap value →
            ∀ sourceMarked, CertiLean.Runtime.MarkPersistent value finalState sourceMarked →
              AllocationStateRelation projectionIds reserved finalAllocation sourceMarked
                finalMemory ∧
              memory.PreservesReservedBlocks
                (fun block => kept block ∧ block ≠ slot ∧ block ≠ cell) finalMemory ∧
              ∃ initialized, after initialized finalAllocation ∧
                initialized.PreservesReservedBlocks
                  (fun block => reserved block ∧ block ≠ slot ∧ block ≠ cell) finalMemory) ∧
          ∀ (caller : Clight.Function) (result : Clight.Ident)
            (callerLocals : ClightSemantics.LocalEnvironment
              (clightModel program (extend base program.input (InitRun program base))))
            (callerTemps : ClightSemantics.TempEnvironment
              (clightModel program (extend base program.input (InitRun program base))))
            (continuation : ClightSemantics.Continuation
              (clightModel program (extend base program.input (InitRun program base)))),
            ClightSemantics.Steps
              (clightModel program (extend base program.input (InitRun program base)))
              (Clight1FunctionEntry program (extend base program.input (InitRun program base)))
              (.calling (.internal (OnceHeaderClight.clight1Function ids))
                [.pointer slot Offset.zero, .pointer cell Offset.zero,
                  .pointer initBlock Offset.zero]
                (.call (some result) caller callerLocals callerTemps continuation) memory)
              [base.emptyTrace, base.emptyTrace, base.emptyTrace, base.emptyTrace,
                base.emptyTrace, base.emptyTrace, base.emptyTrace, base.emptyTrace,
                base.emptyTrace, base.emptyTrace, base.emptyTrace]
              (.executing caller .skip continuation callerLocals
                (callerTemps.set result target) finalMemory) := by
  have slotReserved := keptReserved slot slotKept
  have cellReserved := keptReserved cell cellKept
  obtain ⟨locals, temps, bodyMemory, bodyAllocation, entry, preservation, bodyExtension,
      localRelation, localValid⟩ :=
    clight1TypedOnce_entry (runtime := extend base program.input (InitRun program base))
      (valueType := OnceHeaderClight.objectPointerType ids) (slot := slot) (cell := cell)
      (initBlock := initBlock) separated relation reservedValid
  have bodyInvariant := Memory.functionEntry_localAllocationInvariant program _ entry
  have blocksInjective : locals.BlocksInjective :=
    Memory.functionEntry_localBlocksInjective program _ entry
  have cellValid := reservedValid cell cellReserved
  have bodyCold : bodyMemory.load .int32 cell 0 = some (.int 0) := by
    rw [← (preservation.agrees cell cellValid).load .int32 0]
    exact cold
  have bodySlotWritable : bodyMemory.validAccess .int64 slot 0 .writable = true := by
    rw [← (preservation.agrees slot (reservedValid slot slotReserved)).validAccess]
    exact slotWritable
  have bodyCellWritable : bodyMemory.validAccess .int32 cell 0 .writable = true := by
    rw [← (preservation.agrees cell cellValid).validAccess]
    exact cellWritable
  obtain ⟨locked, initialized, target, finalAllocation, stored, acquire, -, frame, extension,
      stateRelation, related, storeSlot, afterInit, filled⟩ :=
    Call.cold_warm_of_run (base := base) (name := name) (external := external) (after := after)
      (kept := fun block => kept block ∨ LocalBlock locals block)
      (OnceHeaderClight.clight1Function ids) ids.callTemporary locals temps
      (fun locked acquire =>
        initRun locals temps bodyAllocation bodyMemory locked bodyExtension preservation
          (functionEntry1_frame entry).2 localRelation localValid acquire)
      (Or.inl slotKept) (Or.inl cellKept) initSilent initFound isObject named slotSymbol
      cellSymbol (Or.inl slotReserved) (Or.inl cellReserved) distinct
      (unlocked.ofAgreesAt (preservation.agrees cell cellValid)) bodyCold bodySlotWritable
      bodyCellWritable
  refine ⟨target, finalAllocation, stored, bodyExtension.trans extension, related,
    fun globalsReserved reach sourceMarked sourceMark =>
      (stateRelation.coldWalk related
        (fun identifier block symbol => Or.inl (globalsReserved identifier block symbol))
        (Or.inl slotReserved) reach storeSlot sourceMark).imp fun _ found => found.1,
    fun marked mark => ?_⟩
  obtain ⟨published, final, storeState, release, call, warm⟩ := filled marked mark
  have calledInvariant : Memory.LocalAllocationInvariant program.composites locals final :=
    localAllocationInvariant_of_store
      (localAllocationInvariant_of_store
        (mark.markPersistentMemory.localAllocationInvariant
          (localAllocationInvariant_of_store
            ((localAllocationInvariant_of_store bodyInvariant acquire).ofPreservesReservedBlocks
              frame (fun lookup => Or.inr ⟨_, _, lookup⟩))
            storeSlot))
        storeState)
      release
  obtain ⟨finalMemory, freedEquation⟩ := calledInvariant.freeLocalsExists blocksInjective
  have freedFrame : final.PreservesReservedBlocks reserved finalMemory :=
    (Memory.State.PreservesReservedBlocks.refl reserved final).freeList
      (fun range member owned =>
        Memory.functionEntry_blocksOfLocalsFresh program _ entry range member
          (reservedValid _ owned))
      freedEquation
  refine ⟨finalMemory,
    (warm.restrict_singleton slotSymbol cellSymbol slotReserved cellReserved).transport
      (BlockAllocation.Extends.refl _) freedFrame,
    (OnceCellUnlocked.of_store_zero release).ofAgreesAt (freedFrame.agrees cell cellReserved),
    fun globalsReserved reach sourceMarked sourceMark => ?_,
    fun caller result callerLocals callerTemps continuation =>
      clight1TypedOnceCold_steps namesNodup coldMember coldSeparated stateOffset entry bodyCold
        (call_extend call)
        (related.canonicalFor_objectPointer isObject (.struct ids.objectComposite Clight.noAttr)
          Clight.noAttr)
        freedEquation caller result callerLocals callerTemps continuation⟩
  have freed :=
    ((stateRelation.coldStores related
      (fun identifier block symbol => Or.inl (globalsReserved identifier block symbol))
      (Or.inl slotReserved) (Or.inl cellReserved) reach storeSlot mark storeState
      sourceMark).storeReserved (Or.inl cellReserved) release).freeListReserved
      (fun range member => Or.inr (localBlock_of_mem_blocksOfLocals member)) freedEquation
  obtain ⟨walked, walk, -, -, markFrame⟩ :=
    stateRelation.coldWalk related
      (fun identifier block symbol => Or.inl (globalsReserved identifier block symbol))
      (Or.inl slotReserved) reach storeSlot sourceMark
  obtain rfl := mark.deterministic walk
  exact ⟨{ freed with
    avoidsReserved := fun address below member =>
      freed.avoidsReserved address below (Or.inl member) },
    ((((((preservation.preservesReservedBlocks fun block member =>
      reservedValid block (keptReserved block member.1)).trans
      (Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl) acquire)).trans
      (frame.mono fun _ member => Or.inl member.1)).trans
      (Memory.State.PreservesReservedBlocks.store (fun member => member.2.1 rfl) storeSlot)).trans
      (markFrame.mono fun block member => Or.inl (keptReserved block member.1))).trans
      ((Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl)
        storeState).trans
        (Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl) release))).trans
      (freedFrame.mono fun block member => keptReserved block member.1),
    initialized, afterInit,
    ((((Memory.State.PreservesReservedBlocks.store (fun member => member.2.1 rfl) storeSlot).trans
      (markFrame.mono fun _ member => Or.inl member.1)).trans
      (Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl) storeState)).trans
      (Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl) release)).trans
      (freedFrame.mono fun _ member => member.1)⟩

end OnceColdRuntimeLayer

end CertiLean.CompCert.V318.Concrete.Runtime
