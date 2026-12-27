/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (cfrontend/Clight.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Lemmas
public import CertiLean.CompCert.V318.Concrete.Model
public import CertiLean.CompCert.V318.Semantics.Step

/-!
# Concrete local allocation and cleanup

Clight function entry on the concrete model: allocation of automatic variables gives
writable storage to every by-value local and array element, local blocks lie beyond
the entry frontier and are pairwise distinct, and return frees exactly the
`blocks_of_env` list.
-/

@[expose] public section

/-!
## Concrete local-allocation invariant

This module proves that CompCert-shaped local allocation establishes writable
storage for every by-value scalar local and every representable in-bounds
element of an automatic array.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
The concrete information retained while recursively allocating Clight local
variables.
-/
structure LocalAllocationInvariant
    (composites : CompositeEnvironment)
    (locals : ClightSemantics.LocalEnvironmentData Block)
    (memory : State) : Prop where
  blockValid :
    ∀ {identifier block type},
      locals identifier = some (block, type) →
      memory.validBlock block
  rangeFreeable :
    ∀ {identifier block type},
      locals identifier = some (block, type) →
      memory.rangePermission .current block
          0 (sizeOf composites type) .freeable =
        true
  scalarWritable :
    ∀ {identifier block type chunk},
      locals identifier = some (block, type) →
      accessMode type = .byValue chunk →
      memory.validAccess chunk block 0 .writable = true
  arrayElementWritable :
    ∀ {identifier block elementType length attributes chunk index},
      locals identifier =
        some
          (block,
            .array elementType (Int.ofNat length) attributes) →
      accessMode elementType = .byValue chunk →
      index < length →
      index < 2 ^ 31 →
      memory.validAccess chunk block
          (sizeOf composites elementType * Int.ofNat index)
          .writable =
        true

/--
Allocating one local and installing its binding preserves the invariant and
establishes writable storage for the new binding.
-/
theorem LocalAllocationInvariant.allocateSet
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory : State}
    (invariant :
      LocalAllocationInvariant program.composites locals memory)
    (identifier : Clight.Ident)
    (type : Clight.CType) :
    LocalAllocationInvariant program.composites
      (ClightSemantics.LocalEnvironment.set locals identifier
        ((memory.allocate 0 (sizeOf program.composites type)).2, type))
      (memory.allocate 0 (sizeOf program.composites type)).1 where
  blockValid := by
    intro query block queryType lookup
    by_cases same : query = identifier
    · subst query
      simp only [ClightSemantics.LocalEnvironment.set_self] at lookup
      rcases lookup with ⟨rfl, rfl⟩
      exact
        memory.allocate_validBlock_new 0
          (sizeOf program.composites type)
    · rw [ClightSemantics.LocalEnvironment.set_of_ne
          locals identifier query _ same] at lookup
      exact
        memory.allocate_validBlock_of_valid 0
          (sizeOf program.composites type) block
          (invariant.blockValid lookup)
  rangeFreeable := by
    intro query block queryType lookup
    by_cases same : query = identifier
    · subst query
      simp only [ClightSemantics.LocalEnvironment.set_self] at lookup
      rcases lookup with ⟨rfl, rfl⟩
      exact
        memory.allocate_rangePermission 0
          (sizeOf program.composites type) .freeable
    · rw [ClightSemantics.LocalEnvironment.set_of_ne
          locals identifier query _ same] at lookup
      have valid := invariant.blockValid lookup
      have agreement :=
        memory.allocate_agreesAt_of_ne 0
          (sizeOf program.composites type) block
          (memory.validBlock_ne_nextBlock block valid)
      rw [← agreement.rangePermission]
      exact invariant.rangeFreeable lookup
  scalarWritable := by
    intro query block queryType chunk lookup accessEquation
    by_cases same : query = identifier
    · subst query
      simp only [ClightSemantics.LocalEnvironment.set_self] at lookup
      rcases lookup with ⟨rfl, rfl⟩
      apply
        memory.allocate_validAccess 0
          (sizeOf program.composites type) chunk 0 .writable
      · decide
      · rw [chunkSize_eq_sizeOf_of_accessMode
          program.composites accessEquation]
        omega
      · cases chunk <;> decide
    · rw [ClightSemantics.LocalEnvironment.set_of_ne
          locals identifier query _ same] at lookup
      have valid := invariant.blockValid lookup
      rw [memory.allocate_validAccess_of_ne 0
        (sizeOf program.composites type) block
        (memory.validBlock_ne_nextBlock block valid)]
      exact invariant.scalarWritable lookup accessEquation
  arrayElementWritable := by
    intro query block elementType length attributes chunk index
      lookup accessEquation inside indexFit
    by_cases same : query = identifier
    · subst query
      simp only [ClightSemantics.LocalEnvironment.set_self] at lookup
      rcases lookup with ⟨rfl, rfl⟩
      apply
        memory.allocate_validAccess 0
          (sizeOf program.composites
            (.array elementType (Int.ofNat length) attributes))
          chunk
          (sizeOf program.composites elementType * Int.ofNat index)
          .writable
      · exact
          Int.mul_nonneg
            (Int.le_of_lt
              (sizeOf_positive_of_accessMode
                program.composites accessEquation))
            (Int.natCast_nonneg index)
      · have indexSuccLe :
            index + 1 ≤ length := by
          omega
        have castIndexSuccLe :
            (Int.ofNat (index + 1) : Int) ≤
              Int.ofNat length :=
          Int.ofNat_le.mpr indexSuccLe
        have scaledLe :
            sizeOf program.composites elementType *
                Int.ofNat (index + 1) ≤
              sizeOf program.composites elementType *
                Int.ofNat length :=
          Int.mul_le_mul_of_nonneg_left castIndexSuccLe
            (Int.le_of_lt
              (sizeOf_positive_of_accessMode
                program.composites accessEquation))
        rw [chunkSize_eq_sizeOf_of_accessMode
          program.composites accessEquation]
        simpa [sizeOf, Int.mul_add] using scaledLe
      · exact
          (by
            simpa [aligned] using
              Int.emod_eq_zero_of_dvd
                (chunkAlignment_dvd_scaled_size
                  program.composites accessEquation index))
    · rw [ClightSemantics.LocalEnvironment.set_of_ne
          locals identifier query _ same] at lookup
      have valid := invariant.blockValid lookup
      rw [memory.allocate_validAccess_of_ne 0
        (sizeOf program.composites type) block
        (memory.validBlock_ne_nextBlock block valid)]
      exact
        invariant.arrayElementWritable lookup accessEquation
          inside indexFit

/--
One successful Clight assignment preserves the complete local-allocation
invariant, including full-block freeability.
-/
theorem LocalAllocationInvariant.assign
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory assignedMemory : State}
    {assignedType : Clight.CType}
    {assignedBlock : Block}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (invariant :
      LocalAllocationInvariant program.composites locals memory)
    (assignment :
      Memory.assign program.composites assignedType memory
        assignedBlock assignedOffset assignedBitfield assignedValue
        assignedMemory) :
    LocalAllocationInvariant program.composites
      locals assignedMemory where
  blockValid := by
    intro identifier block type lookup
    have before := invariant.blockValid lookup
    have frontier :=
      nextBlock_assignLocation assignment
    simpa only [State.validBlock, frontier] using before
  rangeFreeable := by
    intro identifier block type lookup
    rw [rangePermission_assignLocation assignment]
    exact invariant.rangeFreeable lookup
  scalarWritable := by
    intro identifier block type chunk lookup accessEquation
    rw [validAccess_assignLocation assignment]
    exact invariant.scalarWritable lookup accessEquation
  arrayElementWritable := by
    intro identifier block elementType length attributes chunk index
      lookup accessEquation inside indexFit
    rw [validAccess_assignLocation assignment]
    exact
      invariant.arrayElementWritable lookup accessEquation
        inside indexFit

/--
Preserving every currently valid block transfers the complete local-allocation
invariant to the later memory.
-/
theorem LocalAllocationInvariant.ofPreservesExistingBlocks
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory later : State}
    (invariant :
      LocalAllocationInvariant composites locals memory)
    (preservation :
      memory.PreservesExistingBlocks later) :
    LocalAllocationInvariant composites locals later where
  blockValid := by
    intro identifier block type lookup
    exact
      preservation.validBlock
        (invariant.blockValid lookup)
  rangeFreeable := by
    intro identifier block type lookup
    have valid := invariant.blockValid lookup
    rw [← preservation.rangePermission
      valid .current 0 (sizeOf composites type) .freeable]
    exact invariant.rangeFreeable lookup
  scalarWritable := by
    intro identifier block type chunk lookup accessEquation
    have valid := invariant.blockValid lookup
    rw [← (preservation.agrees block valid).validAccess
      chunk 0 .writable]
    exact invariant.scalarWritable lookup accessEquation
  arrayElementWritable := by
    intro identifier block elementType length attributes chunk index
      lookup accessEquation inside indexFit
    have valid := invariant.blockValid lookup
    rw [← (preservation.agrees block valid).validAccess
      chunk
      (sizeOf composites elementType * Int.ofNat index)
      .writable]
    exact
      invariant.arrayElementWritable lookup accessEquation
        inside indexFit

/--
A property of the local environment and the memory that the allocation of one more local
(`allocate 0 (sizeOf program.composites type)`, bound to its identifier) preserves holds after
the recursive `alloc_variables` relation when it holds before.
-/
theorem preserved_of_allocateVariables
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {property :
      ClightSemantics.LocalEnvironment (clightModel program runtime) → State → Prop}
    (step :
      ∀ (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (memory : State) (identifier : Clight.Ident) (type : Clight.CType),
        property locals memory →
        property
          (locals.set identifier
            ((memory.allocate 0 (sizeOf program.composites type)).2, type))
          (memory.allocate 0 (sizeOf program.composites type)).1)
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialMemory finalMemory : State}
    {variables : List (Clight.Ident × Clight.CType)}
    (allocation :
      ClightSemantics.AllocateVariables
        (clightModel program runtime)
        (allocator program runtime)
        initialLocals initialMemory variables
        finalLocals finalMemory)
    (initial : property initialLocals initialMemory) :
    property finalLocals finalMemory := by
  induction allocation with
  | nil =>
      exact initial
  | cons locals memory identifier type variables
      allocatedMemory finalMemory block finalLocals
      allocate tail inductionHypothesis =>
      change
        memory.allocate 0 (sizeOf program.composites type) =
          (allocatedMemory, block) at allocate
      have allocatedMemoryEquation :
          allocatedMemory =
            (memory.allocate 0
              (sizeOf program.composites type)).1 := by
        simpa using congrArg Prod.fst allocate.symm
      have blockEquation :
          block =
            (memory.allocate 0
              (sizeOf program.composites type)).2 := by
        simpa using congrArg Prod.snd allocate.symm
      subst allocatedMemory
      subst block
      exact
        inductionHypothesis
          (step locals memory identifier type initial)

/--
The allocation invariant is preserved through the exact recursive
`alloc_variables` relation (`preserved_of_allocateVariables`).
-/
theorem LocalAllocationInvariant.ofAllocateVariables
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialMemory finalMemory : State}
    {variables : List (Clight.Ident × Clight.CType)}
    (allocation :
      ClightSemantics.AllocateVariables
        (clightModel program runtime)
        (allocator program runtime)
        initialLocals initialMemory variables
        finalLocals finalMemory)
    (initial :
      LocalAllocationInvariant program.composites
        initialLocals initialMemory) :
    LocalAllocationInvariant program.composites
      finalLocals finalMemory :=
  preserved_of_allocateVariables program runtime
    (property := LocalAllocationInvariant program.composites)
    (fun _ _ identifier type invariant => invariant.allocateSet identifier type)
    allocation initial

/--
Parameter binding preserves every part of the local-allocation invariant.
-/
theorem LocalAllocationInvariant.ofBindParameters
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialMemory finalMemory : State}
    {parameters : List (Clight.Ident × Clight.CType)}
    {values : List Value}
    (binding :
      ClightSemantics.BindParameters
        (clightModel program runtime) locals initialMemory
        parameters values finalMemory)
    (initial :
      LocalAllocationInvariant program.composites
        locals initialMemory) :
    LocalAllocationInvariant program.composites
      locals finalMemory := by
  apply
    binding.preservesMemoryInvariantWithLookup
      (fun memory =>
        LocalAllocationInvariant
          program.composites locals memory)
  · intro memory assignedMemory identifier type block value _ assignment invariant
    exact invariant.assign assignment
  · exact initial

/-- Convert the allocation invariant to the model-facing store interface. -/
theorem LocalAllocationInvariant.toStoresAvailable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory : State}
    (invariant :
      LocalAllocationInvariant program.composites locals memory) :
    ClightSemantics.ByValueLocalStoreAvailable
      (clightModel program runtime) locals memory where
  scalar := by
    intro identifier block type value byValue lookup
    obtain ⟨chunk, accessEquation⟩ :=
      accessMode_of_byValueType byValue
    have writable :=
      invariant.scalarWritable lookup accessEquation
    obtain ⟨stored, storedEquation⟩ :=
      memory.store_exists_of_validAccess
        chunk block 0 value writable
    refine ⟨stored, ?_⟩
    change
      assignLocation program.composites type memory block
          Offset.zero .full value =
        some stored
    simp only [assignLocation, accessEquation]
    rw [State.storePointer_eq memory chunk block _ value]
    simpa [Offset.zero] using storedEquation
  arrayElement := by
    intro identifier block elementType length attributes index value
      byValue lookup inside indexFit
    obtain ⟨chunk, accessEquation⟩ :=
      accessMode_of_byValueType byValue
    have writable :=
      invariant.arrayElementWritable lookup accessEquation
        inside indexFit
    obtain ⟨stored, storedEquation⟩ :=
      memory.store_exists_of_validAccess
        chunk block
        (sizeOf program.composites elementType * Int.ofNat index)
        value writable
    refine ⟨stored, ?_⟩
    change
      assignLocation program.composites elementType memory block
          (Offset.add Offset.zero
            (Offset.ofInt
              (sizeOf program.composites elementType *
                Int.ofNat index)))
          .full value =
        some stored
    simp only [assignLocation, accessEquation]
    rw [State.storePointer_eq memory chunk block _ value,
      automaticArrayElementOffset_toInt
        program.composites accessEquation index indexFit]
    exact storedEquation

/--
One successful concrete by-value assignment preserves writable storage for
every allocated scalar and automatic-array element.
-/
theorem assign_preserves_storesAvailable
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory assignedMemory : State}
    {assignedType : Clight.CType}
    {assignedBlock : Block}
    {assignedOffset : Offset}
    {assignedValue : Value}
    (assignedByValue :
      ClightSemantics.ByValueType assignedType)
    (available :
      ClightSemantics.ByValueLocalStoreAvailable
        (clightModel program runtime) locals memory)
    (assignment :
      Memory.assign program.composites assignedType memory
        assignedBlock assignedOffset .full assignedValue
        assignedMemory) :
    ClightSemantics.ByValueLocalStoreAvailable
      (clightModel program runtime) locals assignedMemory := by
  obtain ⟨assignedChunk, assignedAccess⟩ :=
    accessMode_of_byValueType assignedByValue
  constructor
  · intro identifier block type value trackedByValue lookup
    obtain ⟨trackedChunk, trackedAccess⟩ :=
      accessMode_of_byValueType trackedByValue
    exact
      assign_available_preserved assignedAccess trackedAccess assignment
        (available.scalar trackedByValue lookup)
  · intro identifier block elementType length attributes index value
      trackedByValue lookup inside indexFit
    obtain ⟨trackedChunk, trackedAccess⟩ :=
      accessMode_of_byValueType trackedByValue
    exact
      assign_available_preserved assignedAccess trackedAccess assignment
        (available.arrayElement trackedByValue lookup inside indexFit)

/--
Concrete allocation from the empty environment establishes the complete
scalar-and-array store-availability invariant.
-/
theorem allocateVariables_storesAvailable
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {finalLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialMemory finalMemory : State}
    {variables : List (Clight.Ident × Clight.CType)}
    (allocation :
      ClightSemantics.AllocateVariables
        (clightModel program runtime)
        (allocator program runtime)
        (ClightSemantics.emptyLocalEnvironment
          (clightModel program runtime))
        initialMemory variables finalLocals finalMemory) :
    ClightSemantics.ByValueLocalStoreAvailable
      (clightModel program runtime) finalLocals finalMemory := by
  apply LocalAllocationInvariant.toStoresAvailable
  apply
    LocalAllocationInvariant.ofAllocateVariables
      program runtime allocation
  constructor
  · intro identifier block type lookup
    simp [ClightSemantics.emptyLocalEnvironment] at lookup
  · intro identifier block type lookup
    simp [ClightSemantics.emptyLocalEnvironment] at lookup
  · intro identifier block type chunk lookup accessEquation
    simp [ClightSemantics.emptyLocalEnvironment] at lookup
  · intro identifier block elementType length attributes chunk index
      lookup accessEquation inside indexFit
    simp [ClightSemantics.emptyLocalEnvironment] at lookup

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Concrete local-block allocation properties

This module tracks block identity through the exact recursive Clight local
allocator. Every installed local block remains valid, lies at or beyond the
entry allocation frontier, and is distinct from the block of every other
local identifier.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
Block-identity facts retained while recursively allocating Clight locals.
-/
structure LocalBlockInvariant
    (origin : State)
    (locals : ClightSemantics.LocalEnvironmentData Block)
    (memory : State) : Prop where
  frontierMonotone :
    origin.nextBlock.toNat ≤ memory.nextBlock.toNat
  blockValid :
    ∀ {identifier block type},
      locals identifier = some (block, type) →
      memory.validBlock block
  blockFresh :
    ∀ {identifier block type},
      locals identifier = some (block, type) →
      origin.nextBlock.toNat ≤ block.toNat
  blocksInjective :
    ∀ {left right : Clight.Ident}
      {leftBlock rightBlock : Block}
      {leftType rightType : Clight.CType},
      locals left = some (leftBlock, leftType) →
      locals right = some (rightBlock, rightType) →
      leftBlock = rightBlock →
      left = right

/-- One fresh allocation and environment update preserve block identity. -/
theorem LocalBlockInvariant.allocateSet
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {origin memory : State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (invariant : LocalBlockInvariant origin locals memory)
    (identifier : Clight.Ident)
    (type : Clight.CType) :
    LocalBlockInvariant origin
      (locals.set identifier
        ((memory.allocate 0
          (sizeOf program.composites type)).2, type))
      (memory.allocate 0
        (sizeOf program.composites type)).1 where
  frontierMonotone := by
    have frontier := invariant.frontierMonotone
    simp only [State.allocate,
      FrontendHelpers.positiveSucc_toNat]
    omega
  blockValid := by
    intro query block queryType lookup
    by_cases same : query = identifier
    · subst query
      simp only [ClightSemantics.LocalEnvironment.set_self] at lookup
      rcases lookup with ⟨rfl, rfl⟩
      exact
        memory.allocate_validBlock_new 0
          (sizeOf program.composites type)
    · rw [ClightSemantics.LocalEnvironment.set_of_ne
          locals identifier query _ same] at lookup
      exact
        memory.allocate_validBlock_of_valid 0
          (sizeOf program.composites type) block
          (invariant.blockValid lookup)
  blockFresh := by
    intro query block queryType lookup
    by_cases same : query = identifier
    · subst query
      simp only [ClightSemantics.LocalEnvironment.set_self] at lookup
      rcases lookup with ⟨rfl, rfl⟩
      simpa only [allocate_block] using
        invariant.frontierMonotone
    · rw [ClightSemantics.LocalEnvironment.set_of_ne
          locals identifier query _ same] at lookup
      exact invariant.blockFresh lookup
  blocksInjective := by
    intro left right leftBlock rightBlock leftType rightType
      leftLookup rightLookup equalBlocks
    by_cases leftNew : left = identifier
    · subst left
      simp only [ClightSemantics.LocalEnvironment.set_self] at leftLookup
      rcases leftLookup with ⟨rfl, rfl⟩
      by_cases rightNew : right = identifier
      · exact rightNew.symm
      · rw [ClightSemantics.LocalEnvironment.set_of_ne
            locals identifier right _ rightNew] at rightLookup
        have rightValid :=
          invariant.blockValid rightLookup
        exfalso
        exact
          (memory.validBlock_ne_nextBlock rightBlock rightValid)
            equalBlocks.symm
    · rw [ClightSemantics.LocalEnvironment.set_of_ne
          locals identifier left _ leftNew] at leftLookup
      by_cases rightNew : right = identifier
      · subst right
        simp only [ClightSemantics.LocalEnvironment.set_self] at rightLookup
        rcases rightLookup with ⟨rfl, rfl⟩
        have leftValid :=
          invariant.blockValid leftLookup
        exfalso
        exact
          (memory.validBlock_ne_nextBlock leftBlock leftValid)
            equalBlocks
      · rw [ClightSemantics.LocalEnvironment.set_of_ne
            locals identifier right _ rightNew] at rightLookup
        exact
          invariant.blocksInjective
            leftLookup rightLookup equalBlocks

/--
The block invariant is preserved through exact recursive local allocation
(`preserved_of_allocateVariables`).
-/
theorem LocalBlockInvariant.ofAllocateVariables
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {origin initialMemory finalMemory : State}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {variables : List (Clight.Ident × Clight.CType)}
    (allocation :
      ClightSemantics.AllocateVariables
        (clightModel program runtime)
        (allocator program runtime)
        initialLocals initialMemory variables
        finalLocals finalMemory)
    (initial :
      LocalBlockInvariant origin initialLocals initialMemory) :
    LocalBlockInvariant origin finalLocals finalMemory :=
  preserved_of_allocateVariables program runtime
    (property := LocalBlockInvariant origin)
    (fun _ _ identifier type invariant => invariant.allocateSet identifier type)
    allocation initial

/-- The empty entry environment satisfies the initial block invariant. -/
theorem LocalBlockInvariant.empty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : State) :
    LocalBlockInvariant memory
      (ClightSemantics.emptyLocalEnvironment
        (clightModel program runtime))
      memory where
  frontierMonotone := Nat.le_refl _
  blockValid := by
    intro identifier block type lookup
    simp [ClightSemantics.emptyLocalEnvironment] at lookup
  blockFresh := by
    intro identifier block type lookup
    simp [ClightSemantics.emptyLocalEnvironment] at lookup
  blocksInjective := by
    intro left right leftBlock rightBlock leftType rightType
      leftLookup rightLookup equalBlocks
    simp [ClightSemantics.emptyLocalEnvironment] at leftLookup

/-- Exact local allocation produces an injective local-block environment. -/
theorem allocateVariables_blocksInjective
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {initialMemory finalMemory : State}
    {finalLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {variables : List (Clight.Ident × Clight.CType)}
    (allocation :
      ClightSemantics.AllocateVariables
        (clightModel program runtime)
        (allocator program runtime)
        (ClightSemantics.emptyLocalEnvironment
          (clightModel program runtime))
        initialMemory variables finalLocals finalMemory) :
    finalLocals.BlocksInjective :=
  (LocalBlockInvariant.ofAllocateVariables
    program runtime allocation
    (LocalBlockInvariant.empty program runtime initialMemory)).blocksInjective

/--
Every local block allocated during entry differs from every block already
valid in the entry memory.
-/
theorem allocateVariables_preexistingBlockDistinct
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {initialMemory finalMemory : State}
    {finalLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {variables : List (Clight.Ident × Clight.CType)}
    {existingBlock localBlock : Block}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    (allocation :
      ClightSemantics.AllocateVariables
        (clightModel program runtime)
        (allocator program runtime)
        (ClightSemantics.emptyLocalEnvironment
          (clightModel program runtime))
        initialMemory variables finalLocals finalMemory)
    (existingValid : initialMemory.validBlock existingBlock)
    (lookup :
      finalLocals identifier = some (localBlock, type)) :
    localBlock ≠ existingBlock := by
  have invariant :=
    LocalBlockInvariant.ofAllocateVariables
      program runtime allocation
      (LocalBlockInvariant.empty program runtime initialMemory)
  have localFresh :=
    invariant.blockFresh lookup
  change
    existingBlock.toNat < initialMemory.nextBlock.toNat at existingValid
  intro equal
  subst localBlock
  omega

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Concrete Clight local cleanup

This module lifts concrete allocation, parameter binding, and free-list facts
to complete pre-`SimplLocals` Clight function entry and return. Every local
block is freeable, the exact `blocks_of_env` list has no repeated block, and
freeing that list preserves every block that existed before function entry.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Exact `blocks_of_env` enumerates every injective local block once. -/
theorem blocksOfLocals_blocksNodup
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (blocksInjective : locals.BlocksInjective) :
    ((blocksOfLocals program.composites locals).map
      fun range => range.1).Nodup := by
  have rangesEquation :
      (blocksOfLocals program.composites locals).map
          (fun range => range.1) =
        locals.elements.map (fun entry => entry.2.1) := by
    simp only [blocksOfLocals, List.map_map]
    congr 1
  rw [rangesEquation]
  exact locals.elementBlocksNodup blocksInjective

/-- Every range in exact `blocks_of_env` is freeable under the invariant. -/
theorem LocalAllocationInvariant.blocksOfLocalsRangePermissions
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory : State}
    (invariant :
      LocalAllocationInvariant composites locals memory) :
    ∀ range ∈ blocksOfLocals composites locals,
      memory.rangePermission .current range.1
          range.2.1 range.2.2 .freeable =
        true := by
  intro range member
  simp only [blocksOfLocals] at member
  obtain ⟨entry, entryMember, rangeEqual⟩ :=
    List.mem_map.mp member
  subst range
  have lookup :
      locals entry.1 = some entry.2 :=
    (locals.elementsLookup entry.1 entry.2).mp entryMember
  exact invariant.rangeFreeable lookup

/-- The exact local block list can be freed under the allocation invariant. -/
theorem LocalAllocationInvariant.freeLocalsExists
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory : State}
    (invariant :
      LocalAllocationInvariant program.composites locals memory)
    (blocksInjective : locals.BlocksInjective) :
    ∃ freed,
      memory.freeList
          (blocksOfLocals program.composites locals) =
        some freed := by
  apply
    memory.freeList_exists_of_rangePermissions
      (blocksOfLocals program.composites locals)
  · exact
      blocksOfLocals_blocksNodup
        program runtime locals blocksInjective
  · exact invariant.blocksOfLocalsRangePermissions

/--
Concrete local allocation preserves every block valid before allocation.
-/
theorem State.PreservesExistingBlocks.ofAllocateVariables
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialMemory finalMemory : State}
    {variables : List (Clight.Ident × Clight.CType)}
    (allocation :
      ClightSemantics.AllocateVariables
        (clightModel program runtime)
        (allocator program runtime)
        initialLocals initialMemory variables
        finalLocals finalMemory) :
    initialMemory.PreservesExistingBlocks finalMemory :=
  preserved_of_allocateVariables program runtime
    (property := fun _ memory => initialMemory.PreservesExistingBlocks memory)
    (fun _ _ _ type preserved => preserved.allocate 0 (sizeOf program.composites type))
    allocation (State.PreservesExistingBlocks.refl _)

/--
Parameter binding to blocks fresh relative to an origin memory preserves all
blocks valid in that origin.
-/
theorem State.PreservesExistingBlocks.ofBindParameters
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {origin memory finalMemory : State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {parameters : List (Clight.Ident × Clight.CType)}
    {values : List Value}
    (binding :
      ClightSemantics.BindParameters
        (clightModel program runtime) locals memory
        parameters values finalMemory)
    (localsFresh :
      ∀ {identifier block type},
        locals identifier = some (block, type) →
        ¬ origin.validBlock block)
    (initial :
      origin.PreservesExistingBlocks memory) :
    origin.PreservesExistingBlocks finalMemory := by
  apply
    binding.preservesMemoryInvariantWithLookup
      (fun current =>
        origin.PreservesExistingBlocks current)
  · intro current assignedMemory identifier type block value
      lookup assignment preservation
    exact
      preservation.assignLocation
        (localsFresh lookup) assignment
  · exact initial

section FunctionEntryLocalAllocationInvariant

variable
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory finalMemory : State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}

include program runtime function arguments initialMemory finalMemory locals temps

/-- Exact concrete `function_entry1` establishes the full local invariant. -/
theorem functionEntry_localAllocationInvariant
    (entry :
      ClightSemantics.FunctionEntry1
        (clightModel program runtime)
        (allocator program runtime)
        function arguments initialMemory
        locals temps finalMemory) :
    LocalAllocationInvariant program.composites
      locals finalMemory := by
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      apply
        LocalAllocationInvariant.ofBindParameters
          program runtime parameters
      apply
        LocalAllocationInvariant.ofAllocateVariables
          program runtime allocation
      exact
        {
          blockValid := by
            intro identifier block type lookup
            simp [ClightSemantics.emptyLocalEnvironment] at lookup
          rangeFreeable := by
            intro identifier block type lookup
            simp [ClightSemantics.emptyLocalEnvironment] at lookup
          scalarWritable := by
            intro identifier block type chunk lookup accessEquation
            simp [ClightSemantics.emptyLocalEnvironment] at lookup
          arrayElementWritable := by
            intro identifier block elementType length attributes chunk index
              lookup accessEquation inside indexFit
            simp [ClightSemantics.emptyLocalEnvironment] at lookup
        }

/--
Exact concrete `function_entry1` allocates a distinct block for every local
identifier.
-/
theorem functionEntry_localBlocksInjective
    (entry :
      ClightSemantics.FunctionEntry1
        (clightModel program runtime)
        (allocator program runtime)
        function arguments initialMemory
        locals temps finalMemory) :
    locals.BlocksInjective := by
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      exact
        allocateVariables_blocksInjective
          program runtime allocation

/--
Every range in exact `blocks_of_env` belongs to a block that was fresh at
function entry.
-/
theorem functionEntry_blocksOfLocalsFresh
    (entry :
      ClightSemantics.FunctionEntry1
        (clightModel program runtime)
        (allocator program runtime)
        function arguments initialMemory
        locals temps finalMemory) :
    ∀ range ∈ blocksOfLocals program.composites locals,
      ¬ initialMemory.validBlock range.1 := by
  intro range member valid
  simp only [blocksOfLocals] at member
  obtain ⟨binding, bindingMember, rangeEquation⟩ :=
    List.mem_map.mp member
  subst range
  have lookup :
      locals binding.1 = some binding.2 :=
    (locals.elementsLookup binding.1 binding.2).mp bindingMember
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      exact
        (allocateVariables_preexistingBlockDistinct
          program runtime allocation valid lookup) rfl

/--
Exact concrete `function_entry1` preserves every block valid in its incoming
memory.
-/
theorem functionEntry_preservesExistingBlocks
    (entry :
      ClightSemantics.FunctionEntry1
        (clightModel program runtime)
        (allocator program runtime)
        function arguments initialMemory
        locals temps finalMemory) :
    initialMemory.PreservesExistingBlocks finalMemory := by
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      have afterAllocation :=
        State.PreservesExistingBlocks.ofAllocateVariables
          program runtime allocation
      apply
        State.PreservesExistingBlocks.ofBindParameters
          program runtime parameters
      · intro identifier block type lookup valid
        exact
          (allocateVariables_preexistingBlockDistinct
            program runtime allocation valid lookup) rfl
      · exact afterAllocation

end FunctionEntryLocalAllocationInvariant

/--
Whenever the local allocation invariant holds at `laterMemory`, exact Clight
local cleanup exists from `laterMemory`, and it preserves every block valid in
any memory `start` that has the entry memory's allocation frontier and whose
valid blocks `laterMemory` preserves.
-/
theorem functionEntry_freeLocalsOfInvariant
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory bodyMemory laterMemory start : State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      ClightSemantics.FunctionEntry1
        (clightModel program runtime)
        (allocator program runtime)
        function arguments initialMemory
        locals temps bodyMemory)
    (invariant :
      LocalAllocationInvariant program.composites locals laterMemory)
    (startNext : start.nextBlock = initialMemory.nextBlock)
    (startPreservation : start.PreservesExistingBlocks laterMemory) :
    ∃ finalMemory,
      (clightModel program runtime).freeLocals
          ((clightModel program runtime).blocksOfLocals locals)
          laterMemory finalMemory ∧
      start.PreservesExistingBlocks finalMemory := by
  obtain ⟨finalMemory, freedEquation⟩ :=
    invariant.freeLocalsExists
      (functionEntry_localBlocksInjective program runtime entry)
  refine ⟨finalMemory, freedEquation, startPreservation.freeList ?_ freedEquation⟩
  intro range member valid
  apply functionEntry_blocksOfLocalsFresh program runtime entry range member
  unfold State.validBlock at valid ⊢
  rw [startNext] at valid
  exact valid

/--
After any body execution that preserves the entry memory's valid blocks,
exact Clight local cleanup exists and preserves every block that was valid
before function entry.
-/
theorem functionEntry_freeLocalsAfterPreservation
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory bodyMemory laterMemory : State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      ClightSemantics.FunctionEntry1
        (clightModel program runtime)
        (allocator program runtime)
        function arguments initialMemory
        locals temps bodyMemory)
    (bodyPreservation :
      bodyMemory.PreservesExistingBlocks laterMemory) :
    ∃ finalMemory,
      (clightModel program runtime).freeLocals
          ((clightModel program runtime).blocksOfLocals locals)
          laterMemory finalMemory ∧
      initialMemory.PreservesExistingBlocks finalMemory :=
  functionEntry_freeLocalsOfInvariant program runtime entry
    ((functionEntry_localAllocationInvariant program runtime entry).ofPreservesExistingBlocks
      bodyPreservation)
    rfl ((functionEntry_preservesExistingBlocks program runtime entry).trans bodyPreservation)

/--
The no-call special case: returning directly from a Clight1 helper always has
an exact cleanup memory and preserves the original caller memory.
-/
theorem functionEntry_freeLocals
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory bodyMemory : State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      ClightSemantics.FunctionEntry1
        (clightModel program runtime)
        (allocator program runtime)
        function arguments initialMemory
        locals temps bodyMemory) :
    ∃ finalMemory,
      (clightModel program runtime).freeLocals
          ((clightModel program runtime).blocksOfLocals locals)
          bodyMemory finalMemory ∧
      initialMemory.PreservesExistingBlocks finalMemory :=
  functionEntry_freeLocalsAfterPreservation
    program runtime entry
    (State.PreservesExistingBlocks.refl bodyMemory)

end CertiLean.CompCert.V318.Concrete.Memory
