/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.CallSite

/-!
# Frame memories that own blocks

`FrameMemory` (`Runtime.Header.Inline.CallSite`) asks the memory of a frame to preserve every
block of the memory before the entry. A frame that writes into a block it was handed, or frees
it, keeps that preservation only outside the blocks it owns. This module states the preservation
outside a set `owned` of blocks and the frame memory that owns `owned`.

* `Memory.State.PreservesBlocksOutside owned earlier later`: the frontier does not move back, and
  every block valid in `earlier` and outside `owned` agrees in `later`; it composes (`trans`),
  follows from `PreservesExistingBlocks` (`PreservesExistingBlocks.outside`), gives it back when
  `owned` has no valid block (`preservesExistingBlocks`), and survives a store, an assignment and
  a `free` of a block that is fresh or owned and the free of fresh locals.
* `GlobalRead program runtime x t u`: the global `x` read at the type `t` is `u` in every memory
  (a function designator, such as the code pointer `(void*)f` of a `lean_alloc_closure`).
* `OwnedFrameMemory program runtime locals owned initialMemory memory var`: `FrameMemory` with
  the preservation outside `owned` and no local block in `owned` (`FrameMemory.toOwned`), whose
  reader may also read globals that no local shadows (`withGlobals`), with the reads of its
  variables (`evalVar`, `preserved`) and its assignments (`assignBy`, with the reader after an
  assignment `reads_assignBy`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A later memory preserves every block of an earlier memory outside the set `owned`: the
allocation frontier does not move back, and every block valid in `earlier` and not in `owned`
agrees in `later`. At the empty set it is `PreservesExistingBlocks`. -/
structure State.PreservesBlocksOutside (owned : Block → Prop) (earlier later : State) : Prop where
  frontierMonotone : earlier.nextBlock.toNat ≤ later.nextBlock.toNat
  agrees : ∀ block, earlier.validBlock block → ¬ owned block → earlier.AgreesAt later block

/-- Preservation of every existing block is preservation outside every set. -/
theorem State.PreservesExistingBlocks.outside {earlier later : State}
    (preservation : earlier.PreservesExistingBlocks later) (owned : Block → Prop) :
    earlier.PreservesBlocksOutside owned later :=
  ⟨preservation.frontierMonotone, fun block valid _ => preservation.agrees block valid⟩

namespace State.PreservesBlocksOutside

variable {owned : Block → Prop}

/-- Every memory preserves its own blocks outside every set. -/
theorem refl (owned : Block → Prop) (memory : State) :
    memory.PreservesBlocksOutside owned memory :=
  ⟨Nat.le_refl _, fun block _ _ => State.AgreesAt.refl memory block⟩

/-- A block valid in the earlier memory is valid in the later one. -/
theorem validBlock {earlier later : State}
    (preservation : earlier.PreservesBlocksOutside owned later) {block : Block}
    (valid : earlier.validBlock block) : later.validBlock block := by
  have frontier := preservation.frontierMonotone
  unfold State.validBlock at valid ⊢
  omega

/-- Preservation outside a set composes. -/
theorem trans {first second third : State}
    (firstSecond : first.PreservesBlocksOutside owned second)
    (secondThird : second.PreservesBlocksOutside owned third) :
    first.PreservesBlocksOutside owned third where
  frontierMonotone := Nat.le_trans firstSecond.frontierMonotone secondThird.frontierMonotone
  agrees block valid outside :=
    (firstSecond.agrees block valid outside).trans
      (secondThird.agrees block (firstSecond.validBlock valid) outside)

/-- Preservation outside `owned` is preservation outside every set that contains the valid blocks
of `owned`. -/
theorem mono {owned' : Block → Prop} {earlier later : State}
    (preservation : earlier.PreservesBlocksOutside owned later)
    (sub : ∀ block, earlier.validBlock block → owned block → owned' block) :
    earlier.PreservesBlocksOutside owned' later where
  frontierMonotone := preservation.frontierMonotone
  agrees block valid outside :=
    preservation.agrees block valid fun inside => outside (sub block valid inside)

/-- When no block valid in the earlier memory is in `owned`, preservation outside `owned` is
preservation of every existing block. -/
theorem preservesExistingBlocks {earlier later : State}
    (preservation : earlier.PreservesBlocksOutside owned later)
    (none : ∀ block, earlier.validBlock block → ¬ owned block) :
    earlier.PreservesExistingBlocks later where
  frontierMonotone := preservation.frontierMonotone
  agrees block valid := preservation.agrees block valid (none block valid)

/-- A step from `memory` to `later` that keeps the frontier and changes only the block `changed`,
fresh for the earlier memory or owned, keeps the preservation outside `owned`. -/
theorem ofAgreesAtOther {earlier memory later : State} {changed : Block}
    (preservation : earlier.PreservesBlocksOutside owned memory)
    (exempt : ¬ earlier.validBlock changed ∨ owned changed)
    (frontier : memory.nextBlock.toNat ≤ later.nextBlock.toNat)
    (agrees : ∀ block, block ≠ changed → memory.AgreesAt later block) :
    earlier.PreservesBlocksOutside owned later where
  frontierMonotone := Nat.le_trans preservation.frontierMonotone frontier
  agrees block valid outside := by
    refine (preservation.agrees block valid outside).trans (agrees block ?_)
    intro equal
    subst equal
    rcases exempt with fresh | inside
    · exact fresh valid
    · exact outside inside

/-- A typed store into a block that is fresh for the earlier memory or owned keeps the
preservation outside `owned`. -/
theorem store {earlier memory stored : State} {chunk : Clight.MemoryChunk} {storedBlock : Block}
    {offset : Int} {value : Value}
    (preservation : earlier.PreservesBlocksOutside owned memory)
    (exempt : ¬ earlier.validBlock storedBlock ∨ owned storedBlock)
    (storedEquation : memory.store chunk storedBlock offset value = some stored) :
    earlier.PreservesBlocksOutside owned stored :=
  preservation.ofAgreesAtOther exempt
    (by rw [State.nextBlock_store storedEquation]; exact Nat.le_refl _)
    fun _ different => State.store_agreesAt_of_ne different storedEquation

/-- A Clight assignment into a block that is fresh for the earlier memory or owned keeps the
preservation outside `owned`. -/
theorem assignLocation {composites : CompositeEnvironment} {earlier memory assignedMemory : State}
    {type : Clight.CType} {assignedBlock : Block} {offset : Offset} {bitfield : Bitfield}
    {value : Value}
    (preservation : earlier.PreservesBlocksOutside owned memory)
    (exempt : ¬ earlier.validBlock assignedBlock ∨ owned assignedBlock)
    (assignment :
      Memory.assignLocation composites type memory assignedBlock offset bitfield value =
        some assignedMemory) :
    earlier.PreservesBlocksOutside owned assignedMemory :=
  preservation.ofAgreesAtOther exempt
    (by rw [nextBlock_assignLocation assignment]; exact Nat.le_refl _)
    fun _ different => assignLocation_agreesAt_of_ne different assignment

/-- The `free` of a `malloc` block (`State.mallocFree`) that is fresh for the earlier memory or
owned keeps the preservation outside `owned`. -/
theorem mallocFree {earlier memory freed : State} {freedBlock : Block}
    (preservation : earlier.PreservesBlocksOutside owned memory)
    (exempt : ¬ earlier.validBlock freedBlock ∨ owned freedBlock)
    (freeing : memory.mallocFree freedBlock = some freed) :
    earlier.PreservesBlocksOutside owned freed :=
  preservation.ofAgreesAtOther exempt
    (by rw [State.nextBlock_mallocFree freeing]; exact Nat.le_refl _)
    fun _ different => State.mallocFree_agreesAt_of_ne different freeing

/-- Freeing a list of blocks fresh for the earlier memory keeps the preservation outside
`owned`. -/
theorem freeList {earlier memory freed : State} {ranges : List (Block × Int × Int)}
    (preservation : earlier.PreservesBlocksOutside owned memory)
    (rangesFresh : ∀ range ∈ ranges, ¬ earlier.validBlock range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    earlier.PreservesBlocksOutside owned freed where
  frontierMonotone := by
    rw [memory.nextBlock_freeList freedEquation]
    exact preservation.frontierMonotone
  agrees block valid outside := by
    have different : ∀ range ∈ ranges, block ≠ range.1 := by
      intro range member equal
      subst equal
      exact rangesFresh range member valid
    exact (preservation.agrees block valid outside).trans
      (memory.freeList_agreesAt_of_blocks_ne different freedEquation)

end State.PreservesBlocksOutside

/-- Preserving every block outside a set that holds no local block transfers the local-allocation
invariant to the later memory. -/
theorem LocalAllocationInvariant.ofPreservesBlocksOutside {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {owned : Block → Prop}
    {memory later : State} (invariant : LocalAllocationInvariant composites locals memory)
    (preservation : memory.PreservesBlocksOutside owned later)
    (localsOutside : ∀ {identifier block type},
      locals identifier = some (block, type) → ¬ owned block) :
    LocalAllocationInvariant composites locals later where
  blockValid := by
    intro identifier block type lookup
    exact preservation.validBlock (invariant.blockValid lookup)
  rangeFreeable := by
    intro identifier block type lookup
    rw [← (preservation.agrees block (invariant.blockValid lookup)
      (localsOutside lookup)).rangePermission .current 0 (sizeOf composites type) .freeable]
    exact invariant.rangeFreeable lookup
  scalarWritable := by
    intro identifier block type chunk lookup accessEquation
    rw [← (preservation.agrees block (invariant.blockValid lookup)
      (localsOutside lookup)).validAccess chunk 0 .writable]
    exact invariant.scalarWritable lookup accessEquation
  arrayElementWritable := by
    intro identifier block elementType length attributes chunk index lookup accessEquation inside
      indexFit
    rw [← (preservation.agrees block (invariant.blockValid lookup)
      (localsOutside lookup)).validAccess chunk (sizeOf composites elementType * Int.ofNat index)
      .writable]
    exact invariant.arrayElementWritable lookup accessEquation inside indexFit

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- The global `x` of `clightModel program runtime` read at the type `t` is `u` in every memory:
`x` is a symbol of the global environment whose block, read at `t`, gives `u` whatever the memory
holds, as a function designator does (read at a function type, the pointer to its block). -/
def GlobalRead (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (x : Clight.Ident) (t : Clight.CType) (u : (clightModel program runtime).Value) : Prop :=
  ∃ block, (clightModel program runtime).findSymbol x = some block ∧
    ∀ memory, (clightModel program runtime).dereference t memory block
      (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield u

/-- The memory `memory` of a frame of `clightModel program runtime` with the locals `locals`,
entered from `initialMemory`, that owns the blocks of `owned`: the locals are allocated in it, no
local block is in `owned`, it preserves the blocks of `initialMemory` outside `owned`, and every
value `u` that `var` reads at `x` and `t` is held by the local `x` of type `t` (`FrameMemory`
with the preservation outside `owned`) or, when `x` is no local, is the global `x` read at `t`
(`GlobalRead`). -/
structure OwnedFrameMemory (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (locals : LocalEnvironment (clightModel program runtime)) (owned : Concrete.Block → Prop)
    (initialMemory memory : Memory.State)
    (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) : Prop where
  allocated : Memory.LocalAllocationInvariant program.composites locals memory
  localsOutside : ∀ {x block t}, locals x = some (block, t) → ¬ owned block
  preserves : initialMemory.PreservesBlocksOutside owned memory
  reads : ∀ {x t u}, var x t = some u → (∃ block, locals x = some (block, t) ∧
    (clightModel program runtime).dereference t memory block
      (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield u) ∨
    locals x = none ∧ GlobalRead program runtime x t u

/-- A frame memory whose locals are outside `owned` owns `owned`. -/
theorem FrameMemory.toOwned {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {locals : LocalEnvironment (clightModel program runtime)} {initialMemory memory : Memory.State}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    (frame : FrameMemory program runtime locals initialMemory memory var)
    (owned : Concrete.Block → Prop)
    (localsOutside : ∀ {x block t}, locals x = some (block, t) → ¬ owned block) :
    OwnedFrameMemory program runtime locals owned initialMemory memory var where
  allocated := frame.allocated
  localsOutside := localsOutside
  preserves := frame.preserves.outside owned
  reads h := .inl (frame.reads h)

/-- **The reader after an assignment, at a comparison of types.** Let `typeBEq` hold only of equal
types, and the local `x` of `locals` have the block `block` and the by-value type `t`, and no
other local have the block `block` (`distinct`). When every value that `var` reads in `memory` is
held by its local, every value that the reader with `v` at `x` and every type `s` with
`typeBEq t s`, nothing at `x` and another type, and `var` at another variable reads in the memory
`assigned` of the assignment of `v` casted to `t` to `x` is held by its local (the reads of
`FrameMemory.assignBy`, there with the blocks of the Clight1 entry). -/
theorem reads_assignBy {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {locals : LocalEnvironment (clightModel program runtime)} {memory assigned : Memory.State}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {typeBEq : Clight.CType → Clight.CType → Bool}
    (sound : ∀ {t s : Clight.CType}, typeBEq t s = true → t = s)
    {x : Clight.Ident} {t : Clight.CType} {block : (clightModel program runtime).Block}
    {v : (clightModel program runtime).Value} (lookup : locals x = some (block, t))
    (distinct : ∀ {y s other}, locals y = some (other, s) → y ≠ x → block ≠ other)
    (byValue : ByValueType t) (casted : CastedValue (clightModel program runtime) t v)
    (assignment : (clightModel program runtime).assign t memory block
      (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v
      assigned)
    (reads : ∀ {y s u}, var y s = some u → ∃ other, locals y = some (other, s) ∧
      (clightModel program runtime).dereference s memory other
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield u) :
    ∀ {y s u}, (if y = x then (if typeBEq t s then some v else none) else var y s) = some u →
      ∃ other, locals y = some (other, s) ∧
        (clightModel program runtime).dereference s assigned other
          (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield
          u := by
  intro y s u h
  by_cases hy : y = x
  · subst hy
    cases hts : typeBEq t s with
    | false => simp [hts] at h
    | true =>
      cases sound hts
      simp [hts] at h
      subst h
      exact ⟨block, lookup,
        (byValueAssignment program runtime).byValueReadback byValue casted assignment⟩
  · obtain ⟨other, lookup', dereference⟩ := reads (by simpa [hy] using h)
    exact ⟨other, lookup', (assignmentSeparation program runtime).preservesOtherDereference
      (distinct lookup' hy) assignment dereference⟩

namespace OwnedFrameMemory

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
  {initialMemory memory : Memory.State}
  {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}

/-- A frame memory for `var` is a frame memory for every reader that reads what `var` reads or a
global that no local shadows (`GlobalRead`). -/
theorem withGlobals (frame : OwnedFrameMemory program runtime locals owned initialMemory memory var)
    {var' : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    (reads : ∀ {x t u}, var' x t = some u →
      var x t = some u ∨ locals x = none ∧ GlobalRead program runtime x t u) :
    OwnedFrameMemory program runtime locals owned initialMemory memory var' where
  allocated := frame.allocated
  localsOutside := frame.localsOutside
  preserves := frame.preserves
  reads h := (reads h).elim frame.reads .inr

/-- A value that `var` reads is the value of the variable in `EvalExpr`. -/
theorem evalVar (frame : OwnedFrameMemory program runtime locals owned initialMemory memory var) :
    ∀ temps x t u, var x t = some u →
      EvalExpr (clightModel program runtime) locals temps memory (.variable x t) u := by
  intro temps x t u h
  rcases frame.reads h with ⟨block, lookup, dereference⟩ | ⟨absent, block, symbol, dereference⟩
  · exact .lvalue (.local lookup) dereference
  · exact .lvalue (.global absent symbol) (dereference memory)

/-- A later memory that preserves the blocks of a frame memory outside `owned` is a frame memory
with the same reader (for example after a call that mutates or frees an owned block). -/
theorem preserved (frame : OwnedFrameMemory program runtime locals owned initialMemory memory var)
    {later : Memory.State} (preservation : memory.PreservesBlocksOutside owned later) :
    OwnedFrameMemory program runtime locals owned initialMemory later var where
  allocated := frame.allocated.ofPreservesBlocksOutside preservation frame.localsOutside
  localsOutside := frame.localsOutside
  preserves := frame.preserves.trans preservation
  reads := by
    intro x t u h
    rcases frame.reads h with ⟨block, lookup, dereference⟩ | global
    · have same := (preservation.agrees block (frame.allocated.blockValid lookup)
        (frame.localsOutside lookup)).dereferenceLocation t
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield
      refine .inl ⟨block, lookup, ?_⟩
      show Memory.dereferenceLocation t later block _ _ = some u
      rw [← same]
      exact dereference
    · exact .inr global

/-- **Assignment of a variable, at a comparison of types** (`FrameMemory.assignBy` for a frame
memory that owns `owned`): the local blocks are fresh for the entry memory, so its blocks outside
`owned` are preserved, and distinct locals have distinct blocks. -/
theorem assignBy {typeBEq : Clight.CType → Clight.CType → Bool}
    (sound : ∀ {t s : Clight.CType}, typeBEq t s = true → t = s)
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {entryTemps : TempEnvironment (clightModel program runtime)} {bodyMemory : Memory.State}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals entryTemps bodyMemory)
    (frame : OwnedFrameMemory program runtime locals owned initialMemory memory var)
    {x : Clight.Ident} {t : Clight.CType} {block : (clightModel program runtime).Block}
    {v : (clightModel program runtime).Value}
    (lookup : locals x = some (block, t)) (byValue : ByValueType t)
    (casted : CastedValue (clightModel program runtime) t v) {assigned : Memory.State}
    (assignment : (clightModel program runtime).assign t memory block
      (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v
      assigned) :
    OwnedFrameMemory program runtime locals owned initialMemory assigned
      (fun y s => if y = x then (if typeBEq t s then some v else none) else var y s) where
  allocated :=
    Memory.LocalAllocationInvariant.assign (runtime := runtime) frame.allocated assignment
  localsOutside := frame.localsOutside
  preserves := frame.preserves.assignLocation
    (.inl fun valid => functionEntryPreexistingBlockDistinctFromLocals program runtime entry valid
      lookup rfl) assignment
  reads := by
    intro y s u h
    have distinct : ∀ {y s other}, locals y = some (other, s) → y ≠ x → block ≠ other :=
      fun lookup' hy equal =>
        hy ((functionEntryLocalBlocksInjective program runtime) entry lookup' lookup equal.symm)
    by_cases hy : y = x
    · subst hy
      exact .inl (reads_assignBy (var := fun _ _ => none) sound lookup distinct byValue casted
        assignment (fun h => by cases h) (by simpa using h))
    · rcases frame.reads (by simpa [hy] using h) with ⟨other, lookup', dereference⟩ | global
      · exact .inl ⟨other, lookup', (assignmentSeparation program runtime).preservesOtherDereference
          (distinct lookup' hy) assignment dereference⟩
      · exact .inr global

end OwnedFrameMemory

end CertiLean.Runtime.Header.Inline
