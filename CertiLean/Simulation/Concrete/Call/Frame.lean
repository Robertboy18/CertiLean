/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Reads

/-!
# The memory frame of an internal call

An internal call may write any heap block the caller can see (counts, `set`, `free`), so the
caller cannot ask that its memory keep every block. It asks only for the blocks it reserves for
itself, its local blocks: `Memory.State.PreservesReservedBlocks reserved earlier later` says that
the allocation frontier grows and every `reserved` block keeps its contents and permissions.

* `Memory.State.PreservesExistingBlocks.preservesReservedBlocks`: preserving every valid block
  preserves the reserved blocks when they are valid.
* `Memory.State.PreservesReservedBlocks.refl`, `.trans` and `.mono`: preservation holds of a
  memory and itself, composes, and passes to smaller sets of blocks.
* `Memory.State.PreservesReservedBlocks.assignLocation` and `.freeList`: an assignment to, or a
  free of, blocks outside the reserved ones keeps them.
* `Memory.LocalAllocationInvariant.ofPreservesReservedBlocks`,
  `AllocationCapturedLocalRead.transportReserved` and
  `ScopedCapturedReadBoundary.transportReserved`: the local-allocation invariant and the
  captured local reads of a frame survive a later memory that preserves the frame's local
  blocks; the reads by `AllocationCapturedLocalRead.transportOfAgreesAt`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The memory `later` keeps the allocation frontier of `earlier` and the contents and
permissions of every `reserved` block. -/
structure State.PreservesReservedBlocks
    (reserved : Block → Prop) (earlier later : State) : Prop where
  frontierMonotone : earlier.nextBlock.toNat ≤ later.nextBlock.toNat
  agrees : ∀ block, reserved block → earlier.AgreesAt later block

/-- A memory that preserves every valid block preserves every valid `reserved` block. -/
theorem State.PreservesExistingBlocks.preservesReservedBlocks
    {reserved : Block → Prop} {earlier later : State}
    (preservation : earlier.PreservesExistingBlocks later)
    (valid : ∀ block, reserved block → earlier.validBlock block) :
    earlier.PreservesReservedBlocks reserved later where
  frontierMonotone := preservation.frontierMonotone
  agrees block member := preservation.agrees block (valid block member)

/-- Every memory preserves its own blocks. -/
theorem State.PreservesReservedBlocks.refl (reserved : Block → Prop) (memory : State) :
    memory.PreservesReservedBlocks reserved memory where
  frontierMonotone := Nat.le_refl _
  agrees block _ := State.AgreesAt.refl memory block

/-- Preservation of the `reserved` blocks composes. -/
theorem State.PreservesReservedBlocks.trans
    {reserved : Block → Prop} {first second third : State}
    (firstSecond : first.PreservesReservedBlocks reserved second)
    (secondThird : second.PreservesReservedBlocks reserved third) :
    first.PreservesReservedBlocks reserved third where
  frontierMonotone := Nat.le_trans firstSecond.frontierMonotone secondThird.frontierMonotone
  agrees block member := (firstSecond.agrees block member).trans (secondThird.agrees block member)

/-- A memory that preserves the `reserved` blocks preserves every smaller set of blocks. -/
theorem State.PreservesReservedBlocks.mono
    {reserved smaller : Block → Prop} {earlier later : State}
    (frame : earlier.PreservesReservedBlocks reserved later)
    (subset : ∀ block, smaller block → reserved block) :
    earlier.PreservesReservedBlocks smaller later where
  frontierMonotone := frame.frontierMonotone
  agrees block member := frame.agrees block (subset block member)

/-- An assignment to a block outside `reserved` keeps the `reserved` blocks. -/
theorem State.PreservesReservedBlocks.assignLocation
    {composites : CompositeEnvironment} {reserved : Block → Prop}
    {earlier memory assignedMemory : State} {type : Clight.CType} {assignedBlock : Block}
    {offset : Offset} {bitfield : Bitfield} {value : Value}
    (frame : earlier.PreservesReservedBlocks reserved memory)
    (unreserved : ¬ reserved assignedBlock)
    (assignment :
      assignLocation composites type memory assignedBlock offset bitfield value =
        some assignedMemory) :
    earlier.PreservesReservedBlocks reserved assignedMemory where
  frontierMonotone := by
    rw [nextBlock_assignLocation assignment]
    exact frame.frontierMonotone
  agrees block member :=
    (frame.agrees block member).trans
      (assignLocation_agreesAt_of_ne
        (fun equal : block = assignedBlock => unreserved (equal ▸ member)) assignment)

/-- Freeing ranges whose blocks lie outside `reserved` keeps the `reserved` blocks. -/
theorem State.PreservesReservedBlocks.freeList
    {reserved : Block → Prop} {earlier memory freed : State}
    {ranges : List (Block × Int × Int)}
    (frame : earlier.PreservesReservedBlocks reserved memory)
    (unreserved : ∀ range ∈ ranges, ¬ reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    earlier.PreservesReservedBlocks reserved freed where
  frontierMonotone := by
    rw [memory.nextBlock_freeList freedEquation]
    exact frame.frontierMonotone
  agrees block member :=
    (frame.agrees block member).trans
      (memory.freeList_agreesAt_of_blocks_ne
        (fun range rangeMember (equal : block = range.1) =>
          unreserved range rangeMember (equal ▸ member))
        freedEquation)

/-- A block valid in the earlier memory is valid in the later one. -/
theorem State.PreservesReservedBlocks.validBlock
    {reserved : Block → Prop} {earlier later : State}
    (frame : earlier.PreservesReservedBlocks reserved later)
    {block : Block} (valid : earlier.validBlock block) :
    later.validBlock block := by
  have frontier := frame.frontierMonotone
  unfold State.validBlock at valid ⊢
  omega

/-- The local-allocation invariant of `locals` survives a later memory that preserves a set of
blocks containing every block of `locals`. -/
theorem LocalAllocationInvariant.ofPreservesReservedBlocks
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {reserved : Block → Prop}
    {memory later : State}
    (invariant : LocalAllocationInvariant composites locals memory)
    (frame : memory.PreservesReservedBlocks reserved later)
    (localsReserved :
      ∀ {identifier block type}, locals identifier = some (block, type) → reserved block) :
    LocalAllocationInvariant composites locals later where
  blockValid lookup := frame.validBlock (invariant.blockValid lookup)
  rangeFreeable := by
    intro identifier block type lookup
    rw [← (frame.agrees block (localsReserved lookup)).rangePermission
      .current 0 (sizeOf composites type) .freeable]
    exact invariant.rangeFreeable lookup
  scalarWritable := by
    intro identifier block type chunk lookup accessEquation
    rw [← (frame.agrees block (localsReserved lookup)).validAccess chunk 0 .writable]
    exact invariant.scalarWritable lookup accessEquation
  arrayElementWritable := by
    intro identifier block elementType length attributes chunk index
      lookup accessEquation inside indexFit
    rw [← (frame.agrees block (localsReserved lookup)).validAccess
      chunk (sizeOf composites elementType * Int.ofNat index) .writable]
    exact invariant.arrayElementWritable lookup accessEquation inside indexFit

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- A captured read of a generated local survives a later world and a later memory that
preserves a set of blocks containing every block of the local frame `targetLocals`. -/
noncomputable def AllocationCapturedLocalRead.transportReserved
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {earlier laterAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {earlierMemory laterMemory : Memory.State}
    {argumentId : Lean.FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
        initialTemps earlier earlierMemory argumentId sourceValue)
    (extension : earlier.Extends laterAllocation)
    (frame : earlierMemory.PreservesReservedBlocks reserved laterMemory)
    (localsReserved :
      ∀ {identifier block type}, targetLocals identifier = some (block, type) →
        reserved block) :
    AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
      finalTemps laterAllocation laterMemory argumentId sourceValue :=
  read.transportOfAgreesAt extension fun lookup => frame.agrees _ (localsReserved lookup)

/-- The captured local reads of one lexical scope survive a later world and a later memory that
preserves a set of blocks containing every block of the local frame `targetLocals`. -/
noncomputable def ScopedCapturedReadBoundary.transportReserved
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {earlier laterAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {earlierMemory laterMemory : Memory.State}
    {sourceState : Runtime.State}
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope loweringState
        targetLocals initialTemps earlier earlierMemory sourceState)
    (extension : earlier.Extends laterAllocation)
    (frame : earlierMemory.PreservesReservedBlocks reserved laterMemory)
    (localsReserved :
      ∀ {identifier block type}, targetLocals identifier = some (block, type) →
        reserved block) :
    ScopedCapturedReadBoundary program runtime directContext scope loweringState
      targetLocals finalTemps laterAllocation laterMemory sourceState where
  capture inScope sourceRead :=
    (reads.capture inScope sourceRead).transportReserved extension frame localsReserved

end CertiLean.CompCert.V318.Concrete.Runtime
