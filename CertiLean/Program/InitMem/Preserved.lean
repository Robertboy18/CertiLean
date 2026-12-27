/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.InitMem.Readback

/-!
# Preserved initial memory of the generated program

The part of the concrete CompCert `init_mem` facts of `CertiLean.Program.InitMem` that holds
after the initial memory: `ProgramMemoryBaseline` relates the current memory to the initial
memory of a program whose global blocks it preserves, and carries the readback of the generated
strings to it; a writable `_Bool` global initialized to `0` holds `0` and stays writable in every
such memory (`ProgramMemoryBaseline.load_bool_zero`, `ProgramMemoryBaseline.validAccess_writable`);
and `ProgramLocalFrameBaseline` adds that every automatic local of the current frame was
allocated after the global blocks, so allocations and assignments to generated locals preserve
the baseline.
-/

@[expose] public section

/-!
## Preserved complete-program initial memory

Generated global blocks are allocated before Clight function execution.
Function entry, local stores, runtime calls, and local cleanup may change the
current memory while preserving those pre-existing blocks. This module
packages that relationship and transports exact generated-string readback to
the current memory.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory
open CertiLean.EmitC

/--
The current memory descends from successful initialization of one exact
program while preserving every block allocated by that initialization.
-/
structure ProgramMemoryBaseline
    (program : Clight.ProgramInput)
    (currentMemory : State) : Type where
  initialMemory : State
  initialized :
    Global.initialMemory program = some initialMemory
  preservation :
    initialMemory.PreservesExistingBlocks currentMemory

/-- Successful initial memory is its own preserved program baseline. -/
def ProgramMemoryBaseline.atInitial
    {program : Clight.ProgramInput}
    {memory : State}
    (initialized :
      Global.initialMemory program = some memory) :
    ProgramMemoryBaseline program memory where
  initialMemory := memory
  initialized := initialized
  preservation := State.PreservesExistingBlocks.refl memory

/--
Every exact generated string in the program resolves to a valid current block
whose immutable NUL-terminated bytes are still readable.
-/
theorem ProgramMemoryBaseline.generatedStringReadback
    {program : Clight.ProgramInput}
    {currentMemory : State}
    (baseline :
      ProgramMemoryBaseline program currentMemory)
    (context : ToClight.Context)
    (identifier : Clight.Ident)
    (value : String)
    (namesNodup :
      (program.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal context identifier value ∈
        program.definitions) :
    ∃ block,
      (ofProgram program).findSymbol identifier = some block ∧
      currentMemory.validBlock block ∧
      GeneratedStringReadback currentMemory block value := by
  rcases baseline with ⟨initialMemory, initialized, preservation⟩
  let initialEvidence :=
    initialMemory_generatedStringReadback
      program context initialMemory identifier value
      namesNodup member initialized
  let block := Classical.choose initialEvidence
  have blockProperties := Classical.choose_spec initialEvidence
  exact
    ⟨block, blockProperties.1,
      preservation.validBlock blockProperties.2.1,
      BytesReadback.ofPreservesExistingBlocks
        blockProperties.2.2 blockProperties.2.1 preservation⟩

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Zero-initialized writable `_Bool` globals

A generated module initializer reads its `_Bool` flag global, initialized to
`0`, to decide whether it already ran, and then writes `1` into it. Static
initialization leaves that byte `0` and writable, and every transition that
preserves the initialized program's blocks keeps both facts.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory

/--
Initializing a global variable that is neither volatile nor read-only and
whose initializer list is the single byte `0` leaves its fresh block with a
writable `_Bool` cell at offset `0` that loads `0`.
-/
theorem allocateGlobal_load_bool_zero
    (environment : Environment)
    (memory allocated : State)
    (identifier : Clight.Ident)
    (globalVariable : Clight.GlobVar Clight.CType)
    (initializers_eq : globalVariable.initializers = [.int8 0])
    (readonly_eq : globalVariable.readonly = false)
    (volatile_eq : globalVariable.volatile = false)
    (allocatedEquation :
      allocateGlobal environment memory
          (identifier, .variable globalVariable) =
        some allocated) :
    allocated.load .bool memory.nextBlock 0 = some (.int 0) ∧
      allocated.validAccess .bool memory.nextBlock 0 .writable = true := by
  have permission_eq :
      globalPermission globalVariable = .writable := by
    simp only [globalPermission, readonly_eq, volatile_eq]
    rfl
  have listSize :
      initDataListSize [Clight.InitData.int8 0] = 1 := rfl
  simp [allocateGlobal, initializers_eq, listSize, storeInitDataList,
    storeInitData, permission_eq] at allocatedEquation
  cases zeroedEquation :
      storeZeros (memory.allocate 0 1).1 memory.nextBlock 0 1 with
  | none =>
      simp [zeroedEquation] at allocatedEquation
  | some zeroed =>
      cases storedEquation :
          zeroed.store .int8Unsigned memory.nextBlock 0 (.int 0) with
      | none =>
          simp [zeroedEquation, storedEquation] at allocatedEquation
      | some stored =>
          have finalEquation :
              stored.dropPermission memory.nextBlock 0 1 .writable =
                some allocated := by
            simpa [zeroedEquation, storedEquation] using allocatedEquation
          have storedContents :
              stored.contents memory.nextBlock =
                setCells (encode .int8Unsigned (.int 0)) 0
                  (zeroed.contents memory.nextBlock) := by
            simp only [State.store] at storedEquation
            split at storedEquation
            · simp only [Option.some.injEq] at storedEquation
              subst stored
              simp only [updateBlock_same]
            · contradiction
          have cells :
              getCells (allocated.contents memory.nextBlock) 0 1 =
                encode .int8Unsigned (.int 0) := by
            rw [dropPermission_contents finalEquation, storedContents]
            exact getCells_setCells _ 0 (zeroed.contents memory.nextBlock)
          have access :
              ∀ requested : Permission,
                Permission.implies .writable requested = true →
                  allocated.validAccess .bool memory.nextBlock 0
                      requested =
                    true := by
            intro requested implies
            simp only [State.validAccess, Bool.and_eq_true]
            exact
              ⟨dropPermission_rangePermission finalEquation
                (by decide) implies, by decide⟩
          refine ⟨?_, access .writable (by decide)⟩
          show
            (if allocated.validAccess .bool memory.nextBlock 0 .readable then
                some
                  (decode .bool
                    (getCells (allocated.contents memory.nextBlock) 0 1))
              else none) =
              some (.int 0)
          rw [ite_eq_left (access .readable (by decide)), cells]
          rfl

/--
In a uniquely named definition list, successful initialization runs the
initializer of each member `(identifier, definition)` from a memory whose
next block is the symbol that the folded environment assigns to
`identifier`; that block is valid afterwards, and the remaining initializers
preserve every block of the resulting memory.
-/
theorem allocateGlobals_mem_allocateGlobal
    (allocationEnvironment lookupEnvironment : Environment)
    (memory allocated : State)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (identifier : Clight.Ident)
    (definition : Clight.GlobDef)
    (frontier :
      memory.nextBlock = lookupEnvironment.nextBlock)
    (namesNodup :
      (definitions.map Prod.fst).Nodup)
    (member :
      (identifier, definition) ∈ definitions)
    (allocatedEquation :
      allocateGlobals allocationEnvironment memory definitions =
        some allocated) :
    ∃ before after,
      allocateGlobal allocationEnvironment before
          (identifier, definition) =
        some after ∧
      (definitions.foldl Environment.add lookupEnvironment).findSymbol
          identifier =
        some before.nextBlock ∧
      after.validBlock before.nextBlock ∧
      after.PreservesExistingBlocks allocated := by
  induction definitions generalizing lookupEnvironment memory with
  | nil =>
      simp at member
  | cons entry rest inductionHypothesis =>
      have nodupParts :
          entry.1 ∉ rest.map Prod.fst ∧
            (rest.map Prod.fst).Nodup := by
        simpa using namesNodup
      simp only [List.mem_cons] at member
      simp only [allocateGlobals] at allocatedEquation
      cases firstEquation :
          allocateGlobal allocationEnvironment memory entry with
      | none =>
          rw [firstEquation] at allocatedEquation
          contradiction
      | some first =>
          rw [firstEquation] at allocatedEquation
          rcases member with head | tail
          · subst head
            refine
              ⟨memory, first, firstEquation, ?_, ?_,
                allocateGlobals_preservesExistingBlocks
                  allocatedEquation⟩
            · rw [List.foldl_cons,
                foldl_findSymbol_of_name_not_mem _ rest identifier
                  nodupParts.1,
                add_findSymbol_self lookupEnvironment
                  (identifier, definition),
                ← frontier]
            · unfold State.validBlock
              rw [nextBlock_allocateGlobal firstEquation,
                FrontendHelpers.positiveSucc_toNat]
              omega
          · have nextFrontier :
                first.nextBlock =
                  (lookupEnvironment.add entry).nextBlock := by
              rw [nextBlock_allocateGlobal firstEquation,
                add_nextBlock, frontier]
            simpa only [List.foldl_cons] using
              inductionHypothesis
                (lookupEnvironment := lookupEnvironment.add entry)
                (memory := first)
                nextFrontier nodupParts.2 tail allocatedEquation

/--
In a successfully initialized program with uniquely named definitions, a
global variable that is neither volatile nor read-only and whose initializer
list is the single byte `0` resolves to a valid block whose `_Bool` cell at
offset `0` is writable and loads `0`.
-/
theorem initialMemory_load_bool_zero
    (program : Clight.ProgramInput)
    (memory : State)
    (identifier : Clight.Ident)
    (globalVariable : Clight.GlobVar Clight.CType)
    (initializers_eq : globalVariable.initializers = [.int8 0])
    (readonly_eq : globalVariable.readonly = false)
    (volatile_eq : globalVariable.volatile = false)
    (namesNodup :
      (program.definitions.map Prod.fst).Nodup)
    (member :
      (identifier, .variable globalVariable) ∈ program.definitions)
    (memoryEquation :
      initialMemory program = some memory) :
    ∃ block,
      (ofProgram program).findSymbol identifier = some block ∧
      memory.validBlock block ∧
      memory.load .bool block 0 = some (.int 0) ∧
      memory.validAccess .bool block 0 .writable = true := by
  obtain ⟨before, after, allocation, symbol, valid, preservation⟩ :=
    allocateGlobals_mem_allocateGlobal
      (ofProgram program) (empty program.publicNames)
      Memory.empty memory program.definitions identifier
      (.variable globalVariable) rfl namesNodup member
      (by simpa only [initialMemory] using memoryEquation)
  have cell :=
    allocateGlobal_load_bool_zero (ofProgram program) before after
      identifier globalVariable initializers_eq readonly_eq volatile_eq
      allocation
  have agreement := preservation.agrees before.nextBlock valid
  exact
    ⟨before.nextBlock,
      by simpa only [ofProgram, ofDefinitions] using symbol,
      preservation.validBlock valid,
      (agreement.load .bool 0).symm.trans cell.1,
      (agreement.validAccess .bool 0 .writable).symm.trans cell.2⟩

/--
Every memory that preserves the blocks of an initialized program with
uniquely named definitions keeps each global variable that is neither
volatile nor read-only and is initialized to the single byte `0` at a valid
block whose `_Bool` cell at offset `0` is writable and loads `0`.
-/
theorem ProgramMemoryBaseline.load_bool_zero
    {program : Clight.ProgramInput}
    {currentMemory : State}
    (baseline :
      ProgramMemoryBaseline program currentMemory)
    (identifier : Clight.Ident)
    (globalVariable : Clight.GlobVar Clight.CType)
    (initializers_eq : globalVariable.initializers = [.int8 0])
    (readonly_eq : globalVariable.readonly = false)
    (volatile_eq : globalVariable.volatile = false)
    (namesNodup :
      (program.definitions.map Prod.fst).Nodup)
    (member :
      (identifier, .variable globalVariable) ∈ program.definitions) :
    ∃ block,
      (ofProgram program).findSymbol identifier = some block ∧
      currentMemory.validBlock block ∧
      currentMemory.load .bool block 0 = some (.int 0) ∧
      currentMemory.validAccess .bool block 0 .writable = true := by
  obtain ⟨block, symbol, valid, load, writable⟩ :=
    initialMemory_load_bool_zero program baseline.initialMemory identifier
      globalVariable initializers_eq readonly_eq volatile_eq namesNodup
      member baseline.initialized
  have agreement := baseline.preservation.agrees block valid
  exact
    ⟨block, symbol, baseline.preservation.validBlock valid,
      (agreement.load .bool 0).symm.trans load,
      (agreement.validAccess .bool 0 .writable).symm.trans writable⟩

/--
Allocating a global variable that is neither volatile nor read-only leaves
its fresh block writable for every chunk aligned at offset `0` whose size is
the size of the variable's initializer list.
-/
theorem allocateGlobal_validAccess_writable
    (environment : Environment)
    (memory allocated : State)
    (identifier : Clight.Ident)
    (globalVariable : Clight.GlobVar Clight.CType)
    (chunk : Clight.MemoryChunk)
    (size_eq :
      initDataListSize globalVariable.initializers =
        Int.ofNat (chunkSize chunk))
    (aligned_zero : aligned chunk 0 = true)
    (readonly_eq : globalVariable.readonly = false)
    (volatile_eq : globalVariable.volatile = false)
    (allocatedEquation :
      allocateGlobal environment memory
          (identifier, .variable globalVariable) =
        some allocated) :
    allocated.validAccess chunk memory.nextBlock 0 .writable = true := by
  have permission_eq :
      globalPermission globalVariable = .writable := by
    simp only [globalPermission, readonly_eq, volatile_eq]
    rfl
  simp [allocateGlobal, permission_eq] at allocatedEquation
  cases zeroedEquation :
      storeZeros
        (memory.allocate 0 (initDataListSize globalVariable.initializers)).1
        memory.nextBlock 0 (initDataListSize globalVariable.initializers) with
  | none =>
      simp [zeroedEquation] at allocatedEquation
  | some zeroed =>
      cases initializedEquation :
          storeInitDataList environment memory.nextBlock zeroed 0
            globalVariable.initializers with
      | none =>
          simp [zeroedEquation, initializedEquation] at allocatedEquation
      | some initialized =>
          have finalEquation :
              initialized.dropPermission memory.nextBlock 0
                  (initDataListSize globalVariable.initializers) .writable =
                some allocated := by
            simpa [zeroedEquation, initializedEquation] using
              allocatedEquation
          simp only [State.validAccess, Bool.and_eq_true]
          refine ⟨?_, aligned_zero⟩
          rw [Int.zero_add, ← size_eq]
          exact
            dropPermission_rangePermission finalEquation
              (by rw [size_eq]; exact Int.natCast_nonneg _) (by decide)

/--
In a successfully initialized program with uniquely named definitions, a
global variable that is neither volatile nor read-only resolves to a valid
block that is writable for every chunk aligned at offset `0` whose size is
the size of the variable's initializer list.
-/
theorem initialMemory_validAccess_writable
    (program : Clight.ProgramInput)
    (memory : State)
    (identifier : Clight.Ident)
    (globalVariable : Clight.GlobVar Clight.CType)
    (chunk : Clight.MemoryChunk)
    (size_eq :
      initDataListSize globalVariable.initializers =
        Int.ofNat (chunkSize chunk))
    (aligned_zero : aligned chunk 0 = true)
    (readonly_eq : globalVariable.readonly = false)
    (volatile_eq : globalVariable.volatile = false)
    (namesNodup :
      (program.definitions.map Prod.fst).Nodup)
    (member :
      (identifier, .variable globalVariable) ∈ program.definitions)
    (memoryEquation :
      initialMemory program = some memory) :
    ∃ block,
      (ofProgram program).findSymbol identifier = some block ∧
      memory.validBlock block ∧
      memory.validAccess chunk block 0 .writable = true := by
  obtain ⟨before, after, allocation, symbol, valid, preservation⟩ :=
    allocateGlobals_mem_allocateGlobal
      (ofProgram program) (empty program.publicNames)
      Memory.empty memory program.definitions identifier
      (.variable globalVariable) rfl namesNodup member
      (by simpa only [initialMemory] using memoryEquation)
  have access :=
    allocateGlobal_validAccess_writable (ofProgram program) before after
      identifier globalVariable chunk size_eq aligned_zero readonly_eq
      volatile_eq allocation
  have agreement := preservation.agrees before.nextBlock valid
  exact
    ⟨before.nextBlock,
      by simpa only [ofProgram, ofDefinitions] using symbol,
      preservation.validBlock valid,
      (agreement.validAccess chunk 0 .writable).symm.trans access⟩

/--
Every memory that preserves the blocks of an initialized program with
uniquely named definitions keeps each global variable that is neither
volatile nor read-only at a valid block that is writable for every chunk
aligned at offset `0` whose size is the size of the variable's initializer
list.
-/
theorem ProgramMemoryBaseline.validAccess_writable
    {program : Clight.ProgramInput}
    {currentMemory : State}
    (baseline :
      ProgramMemoryBaseline program currentMemory)
    (identifier : Clight.Ident)
    (globalVariable : Clight.GlobVar Clight.CType)
    (chunk : Clight.MemoryChunk)
    (size_eq :
      initDataListSize globalVariable.initializers =
        Int.ofNat (chunkSize chunk))
    (aligned_zero : aligned chunk 0 = true)
    (readonly_eq : globalVariable.readonly = false)
    (volatile_eq : globalVariable.volatile = false)
    (namesNodup :
      (program.definitions.map Prod.fst).Nodup)
    (member :
      (identifier, .variable globalVariable) ∈ program.definitions) :
    ∃ block,
      (ofProgram program).findSymbol identifier = some block ∧
      currentMemory.validBlock block ∧
      currentMemory.validAccess chunk block 0 .writable = true := by
  obtain ⟨block, symbol, valid, writable⟩ :=
    initialMemory_validAccess_writable program baseline.initialMemory
      identifier globalVariable chunk size_eq aligned_zero readonly_eq
      volatile_eq namesNodup member baseline.initialized
  have agreement := baseline.preservation.agrees block valid
  exact
    ⟨block, symbol, baseline.preservation.validBlock valid,
      (agreement.validAccess chunk 0 .writable).symm.trans writable⟩

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Complete-program memory beneath one local frame

Generated global blocks predate every automatic local allocated on Clight
function entry. This module records both facts together so runtime allocation
and assignments to generated locals can preserve exact global initialization
data throughout recursive function execution.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
The current memory preserves an initialized complete program, and every block
in the generated function's local environment was allocated after that
initialized memory.
-/
structure ProgramLocalFrameBaseline
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (currentMemory : Memory.State) : Type where
  initialMemory : Memory.State
  initialized :
    Global.initialMemory program.input = some initialMemory
  preservation :
    initialMemory.PreservesExistingBlocks currentMemory
  localFresh :
    ∀ {identifier block type},
      locals identifier = some (block, type) →
      ¬ initialMemory.validBlock block

namespace ProgramLocalFrameBaseline

/-- Forget local-frame separation and retain the program-memory baseline. -/
def toProgramMemoryBaseline
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {currentMemory : Memory.State}
    (baseline :
      ProgramLocalFrameBaseline program runtime locals currentMemory) :
    ProgramMemoryBaseline program.input currentMemory where
  initialMemory := baseline.initialMemory
  initialized := baseline.initialized
  preservation := baseline.preservation

/-- Preserve the frame baseline through target activity on fresh blocks. -/
def preserve
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {earlier later : Memory.State}
    (baseline :
      ProgramLocalFrameBaseline program runtime locals earlier)
    (preservation :
      earlier.PreservesExistingBlocks later) :
    ProgramLocalFrameBaseline program runtime locals later where
  initialMemory := baseline.initialMemory
  initialized := baseline.initialized
  preservation := baseline.preservation.trans preservation
  localFresh := baseline.localFresh

/--
Assigning to one generated local preserves the initialized complete-program
memory below the local frame.
-/
def assignLocal
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory assignedMemory : Memory.State}
    (baseline :
      ProgramLocalFrameBaseline program runtime locals memory)
    {identifier : Clight.Ident}
    {block : Block}
    {type assignedType : Clight.CType}
    {offset : Offset}
    {bitfield : Bitfield}
    {value : Value}
    (lookup :
      locals identifier = some (block, type))
    (assignment :
      Memory.assign program.composites assignedType memory block offset
        bitfield value assignedMemory) :
    ProgramLocalFrameBaseline program runtime locals assignedMemory where
  initialMemory := baseline.initialMemory
  initialized := baseline.initialized
  preservation :=
    baseline.preservation.assignLocation
      (baseline.localFresh lookup) assignment
  localFresh := baseline.localFresh

end ProgramLocalFrameBaseline

end CertiLean.CompCert.V318.Concrete.Global
