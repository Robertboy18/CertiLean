/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.InitMem
public import CertiLean.Runtime.Header.Main

/-!
# Initial memory of generated string and byte globals

The first part of the concrete CompCert `init_mem` facts of `CertiLean.Program.InitMem`:
generated string initializers are aligned at every offset and contain no address, so every
generated string global is ready for initialization (`stringGlobalList_initializersReady`); and a
byte global (`ByteGlobal`: a non-volatile global initialized by byte initializers only, such as the
generated C strings and the ground string objects) reads back as its bytes in the initial memory
(`BytesReadback`, `initialMemory_bytesReadback`, `initialMemory_generatedStringReadback`) and in
every memory that preserves its block (`BytesReadback.ofPreservesExistingBlocks`).
`Program.InitMem.Lowering` and `Program.InitMem.Preserved` build on these facts.
-/

@[expose] public section

/-!
## Initial-memory readiness of generated string globals

Lean-generated string globals contain only byte initializers followed by one
terminating zero byte. Their alignment and address-resolution obligations are
therefore unconditional.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Generated string bytes satisfy CompCert's alignment condition at any offset. -/
theorem stringInitializers_aligned
    (value : String)
    (offset : Int) :
    InitDataListAligned offset
      (ToClight.stringInitializers value) := by
  unfold ToClight.stringInitializers
  generalize value.toUTF8.data.toList = bytes
  induction bytes generalizing offset with
  | nil =>
      simp [InitDataListAligned, initDataAlignment]
  | cons byte bytes inductionHypothesis =>
      simp only [List.map_cons, List.cons_append, InitDataListAligned]
      constructor
      · simp [initDataAlignment]
      · simpa [initDataSize] using
          inductionHypothesis (offset := offset + 1)

/-- Generated string bytes contain no static address initializers. -/
theorem stringInitializers_addressesResolved
    (environment : Environment)
    (value : String) :
    InitDataAddressesResolved environment
      (ToClight.stringInitializers value) := by
  intro identifier pointerOffset member
  simp [ToClight.stringInitializers] at member

/-- One exact generated string global is initializer-ready in every environment. -/
theorem stringGlobal_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (identifier : Clight.Ident)
    (value : String) :
    DefinitionInitializersReady environment
      (ToClight.stringGlobal context identifier value) := by
  constructor
  · exact stringInitializers_aligned value 0
  · exact stringInitializers_addressesResolved environment value

/-- Any ordered list constructed from exact generated string globals is ready. -/
theorem stringGlobalList_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (entries : List (String × Clight.Ident)) :
    DefinitionsInitializersReady environment
      (entries.map fun (value, identifier) =>
        ToClight.stringGlobal context identifier value) := by
  intro entry member
  obtain ⟨source, sourceMember, entry_eq⟩ :=
    List.mem_map.mp member
  obtain ⟨value, identifier⟩ := source
  subst entry
  exact
    stringGlobal_initializersReady
      environment context identifier value

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Readback of byte globals

A byte global (`ByteGlobal`) is a non-volatile global variable initialized by
byte initializers only: the generated C strings, immutable arrays of the UTF-8
bytes of the source string followed by one zero byte, and the ground string
objects. This section connects those initializer lists to the concrete
CompCert memory cells produced by global initialization (`BytesReadback`).
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory
open CertiLean.EmitC

/-- UTF-8 payload and terminating zero stored for one generated C string. -/
def generatedStringBytes
    (value : String) :
    List UInt8 :=
  value.toUTF8.data.toList ++ [0]

/-- The homogeneous `int8` initializer list corresponding to concrete bytes. -/
def byteInitializers
    (bytes : List UInt8) :
    List Clight.InitData :=
  bytes.map fun byte =>
    .int8 (UInt32.ofNat byte.toNat)

/-- The bytes `bytes` are readable from offset 0 of `block`. -/
def BytesReadback
    (memory : State)
    (block : Block)
    (bytes : List UInt8) : Prop :=
  memory.loadBytes block 0 (Int.ofNat bytes.length) = some (injectBytes bytes)

/-- Byte-range readback expected at a generated C string block. -/
def GeneratedStringReadback
    (memory : State)
    (block : Block)
    (value : String) : Prop :=
  BytesReadback memory block (generatedStringBytes value)

/--
`definition` is a non-volatile global variable whose initializers are the byte initializers of
`bytes`.
-/
def ByteGlobal
    (definition : Clight.Ident × Clight.GlobDef)
    (bytes : List UInt8) : Prop :=
  ∃ globalVariable, definition.2 = .variable globalVariable ∧
    globalVariable.initializers = byteInitializers bytes ∧
    globalVariable.volatile = false

/-- A byte global with at least one byte is a definition, not a declaration. -/
theorem ByteGlobal.isFinal {own : Clight.Function → Bool}
    {definition : Clight.Ident × Clight.GlobDef} {bytes : List UInt8}
    (byteGlobal : ByteGlobal definition bytes) (nonempty : bytes ≠ []) :
    definition.2.isFinal own = true := by
  obtain ⟨globalVariable, definition_eq, initializers_eq, -⟩ := byteGlobal
  rw [definition_eq]
  unfold Clight.GlobDef.isFinal
  rw [initializers_eq]
  cases bytes with
  | nil => exact absurd rfl nonempty
  | cons => rfl

/-- The initializer size of `byteInitializers bytes` is the number of bytes. -/
@[simp]
theorem byteInitializers_size
    (bytes : List UInt8) :
    initDataListSize (byteInitializers bytes) =
      Int.ofNat bytes.length := by
  induction bytes with
  | nil =>
      rfl
  | cons byte bytes inductionHypothesis =>
      change
        1 + initDataListSize (byteInitializers bytes) =
          Int.ofNat (bytes.length + 1)
      rw [inductionHypothesis]
      simpa only [Int.ofNat_eq_natCast, Int.natCast_add,
        Int.natCast_one] using
        (Int.add_comm 1 (Int.ofNat bytes.length))

/-- The initializers of a generated C string are the byte initializers of its UTF-8 bytes followed by a zero byte
(`generatedStringBytes`). -/
theorem stringInitializers_eq_byteInitializers
    (value : String) :
    ToClight.stringInitializers value =
      byteInitializers (generatedStringBytes value) := by
  simp [ToClight.stringInitializers, byteInitializers,
    generatedStringBytes, List.map_append]

/-- A generated string global is a byte global of the bytes of its string. -/
theorem stringGlobal_byteGlobal
    (context : ToClight.Context)
    (identifier : Clight.Ident)
    (value : String) :
    ByteGlobal (ToClight.stringGlobal context identifier value)
      (generatedStringBytes value) :=
  ⟨ToClight.stringGlobalDefinition context value, rfl,
    stringInitializers_eq_byteInitializers value, rfl⟩

/-- Encoding the integer value of a byte at the unsigned `int8` chunk gives that byte as one memory byte. -/
@[simp]
theorem encode_int8_of_uint8
    (byte : UInt8) :
    encode .int8Unsigned
        (.int (UInt32.ofNat byte.toNat)) =
      [.byte byte] := by
  simp [encode, injectBytes, bytesOfNat]

/--
Storing a homogeneous list of byte initializers produces the corresponding
exact memory cells in the initialized block.
-/
theorem storeInitDataList_byteInitializers_contents
    {environment : Environment}
    {memory stored : State}
    {block : Block}
    {offset : Int}
    {bytes : List UInt8}
    (storedEquation :
      storeInitDataList environment block memory offset
          (byteInitializers bytes) =
        some stored) :
    stored.contents block =
      setCells (injectBytes bytes) offset
        (memory.contents block) := by
  induction bytes generalizing memory offset with
  | nil =>
      simp only [byteInitializers, List.map_nil, storeInitDataList,
        Option.some.injEq] at storedEquation
      subst stored
      rfl
  | cons byte bytes inductionHypothesis =>
      simp only [byteInitializers, List.map_cons, storeInitDataList]
          at storedEquation
      cases firstEquation :
          storeInitData environment memory block offset
            (.int8 (UInt32.ofNat byte.toNat)) with
      | none =>
          rw [firstEquation] at storedEquation
          contradiction
      | some first =>
          rw [firstEquation] at storedEquation
          have firstStore :
              memory.store .int8Unsigned block offset
                  (.int (UInt32.ofNat byte.toNat)) =
                some first := by
            simpa only [storeInitData] using firstEquation
          have tailContents :=
            inductionHypothesis
              (memory := first)
              (offset := offset + 1)
              storedEquation
          have firstContents :
              first.contents block =
                setCells [.byte byte] offset
                  (memory.contents block) := by
            simp only [State.store] at firstStore
            split at firstStore
            · simp only [Option.some.injEq] at firstStore
              subst first
              simp only [updateBlock_same]
              rw [encode_int8_of_uint8]
            · contradiction
          rw [tailContents, firstContents]
          simp [injectBytes, setCells]

/-- Readback follows from matching cells and readable permissions. -/
theorem BytesReadback.ofContents
    {memory : State}
    {block : Block}
    {bytes : List UInt8}
    {priorContents : Int → MemValue}
    (contents :
      memory.contents block =
        setCells (injectBytes bytes) 0 priorContents)
    (readable :
      memory.rangePermission .current block 0
          (Int.ofNat bytes.length) .readable =
        true) :
    BytesReadback memory block bytes := by
  unfold BytesReadback State.loadBytes
  simp only [Int.zero_add]
  rw [ite_eq_left readable, contents]
  simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]
  simpa only [injectBytes, List.length_map] using
    congrArg some
      (getCells_setCells (injectBytes bytes) 0 priorContents)

/-- Later activity preserving an initialized global preserves its readback. -/
theorem BytesReadback.ofPreservesExistingBlocks
    {earlier later : State}
    {block : Block}
    {bytes : List UInt8}
    (readback :
      BytesReadback earlier block bytes)
    (valid :
      earlier.validBlock block)
    (preservation :
      earlier.PreservesExistingBlocks later) :
    BytesReadback later block bytes := by
  unfold BytesReadback at readback ⊢
  rw [← preservation.loadBytes valid]
  exact readback

/--
Initializing one byte global makes its bytes readable at the freshly allocated
global block.
-/
theorem allocateGlobal_bytesReadback
    {environment : Environment}
    {memory allocated : State}
    {definition : Clight.Ident × Clight.GlobDef}
    {bytes : List UInt8}
    (byteGlobal : ByteGlobal definition bytes)
    (allocatedEquation :
      allocateGlobal environment memory definition = some allocated) :
    BytesReadback allocated memory.nextBlock bytes := by
  obtain ⟨globalVariable, definition_eq, initializers_eq, nonvolatile⟩ :=
    byteGlobal
  obtain ⟨identifier, globalDefinition⟩ := definition
  dsimp only at definition_eq
  subst definition_eq
  have size_eq :
      initDataListSize globalVariable.initializers =
        Int.ofNat bytes.length := by
    rw [initializers_eq]
    exact byteInitializers_size _
  cases allocationEquation :
      memory.allocate 0
        (initDataListSize globalVariable.initializers) with
  | mk afterAllocation block =>
      cases zeroedEquation :
          storeZeros afterAllocation block 0
            (initDataListSize globalVariable.initializers) with
      | none =>
          simp [allocateGlobal, allocationEquation, zeroedEquation]
              at allocatedEquation
      | some zeroed =>
          cases initializedEquation :
              storeInitDataList environment block zeroed 0
                globalVariable.initializers with
          | none =>
              simp [allocateGlobal, allocationEquation, zeroedEquation,
                initializedEquation] at allocatedEquation
          | some initialized =>
              have finalEquation :
                  initialized.dropPermission block 0
                      (initDataListSize globalVariable.initializers)
                      (globalPermission globalVariable) =
                    some allocated := by
                simpa [allocateGlobal, allocationEquation, zeroedEquation,
                  initializedEquation] using allocatedEquation
              have block_eq :
                  block = memory.nextBlock := by
                calc
                  block =
                      (memory.allocate 0
                        (initDataListSize globalVariable.initializers)).2 := by
                    simp only [allocationEquation]
                  _ = memory.nextBlock :=
                    allocate_block memory 0
                      (initDataListSize globalVariable.initializers)
              have initializedContents :
                  initialized.contents block =
                    setCells (injectBytes bytes) 0
                      (zeroed.contents block) := by
                apply storeInitDataList_byteInitializers_contents
                simpa only [initializers_eq] using initializedEquation
              have finalContents :
                  allocated.contents block =
                    setCells (injectBytes bytes) 0
                      (zeroed.contents block) := by
                rw [dropPermission_contents finalEquation,
                  initializedContents]
              have readable :
                  (globalPermission globalVariable).implies .readable =
                    true := by
                unfold globalPermission
                simp only [nonvolatile, Bool.false_eq_true, ↓reduceIte]
                split <;> decide
              have finalReadable :
                  allocated.rangePermission .current block 0
                      (Int.ofNat bytes.length) .readable =
                    true := by
                rw [← size_eq]
                exact
                  dropPermission_rangePermission finalEquation
                    (initDataListSize_nonnegative _) readable
              rw [← block_eq]
              exact BytesReadback.ofContents finalContents finalReadable

/--
If a byte global occurs in a uniquely named definition list, successful
initialization leaves its bytes readable at the block selected by the
correspondingly folded symbol environment.
-/
theorem allocateGlobals_bytesReadback
    {allocationEnvironment lookupEnvironment : Environment}
    {memory allocated : State}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    {definition : Clight.Ident × Clight.GlobDef}
    {bytes : List UInt8}
    (byteGlobal : ByteGlobal definition bytes)
    (frontier :
      memory.nextBlock = lookupEnvironment.nextBlock)
    (namesNodup :
      (definitions.map Prod.fst).Nodup)
    (member : definition ∈ definitions)
    (allocatedEquation :
      allocateGlobals allocationEnvironment memory definitions =
        some allocated) :
    ∃ block,
      (definitions.foldl Environment.add lookupEnvironment).findSymbol
          definition.1 =
        some block ∧
      allocated.validBlock block ∧
      BytesReadback allocated block bytes := by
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
            have firstReadback :
                BytesReadback first memory.nextBlock bytes :=
              allocateGlobal_bytesReadback byteGlobal firstEquation
            have firstValid :
                first.validBlock memory.nextBlock := by
              unfold State.validBlock
              rw [nextBlock_allocateGlobal firstEquation,
                FrontendHelpers.positiveSucc_toNat]
              omega
            have finalReadback :
                BytesReadback allocated memory.nextBlock bytes :=
              BytesReadback.ofPreservesExistingBlocks
                firstReadback firstValid
                (allocateGlobals_preservesExistingBlocks
                  allocatedEquation)
            have finalValid :
                allocated.validBlock memory.nextBlock :=
              (allocateGlobals_preservesExistingBlocks
                allocatedEquation).validBlock firstValid
            refine ⟨memory.nextBlock, ?_, finalValid, finalReadback⟩
            rw [List.foldl_cons,
              foldl_findSymbol_of_name_not_mem
                (lookupEnvironment.add definition)
                rest definition.1 nodupParts.1,
              add_findSymbol_self, ← frontier]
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
An initialized program exposes every byte global through both its concrete
symbol environment and exact byte readback.
-/
theorem initialMemory_bytesReadback
    {program : Clight.ProgramInput}
    {memory : State}
    {definition : Clight.Ident × Clight.GlobDef}
    {bytes : List UInt8}
    (byteGlobal : ByteGlobal definition bytes)
    (namesNodup :
      (program.definitions.map Prod.fst).Nodup)
    (member : definition ∈ program.definitions)
    (memoryEquation :
      initialMemory program = some memory) :
    ∃ block,
      (ofProgram program).findSymbol definition.1 = some block ∧
      memory.validBlock block ∧
      BytesReadback memory block bytes := by
  simpa only [ofProgram, ofDefinitions] using
    allocateGlobals_bytesReadback
      (allocationEnvironment := ofProgram program)
      (lookupEnvironment := empty program.publicNames)
      (memory := Memory.empty)
      byteGlobal rfl namesNodup member (by
        simpa only [initialMemory] using memoryEquation)

/--
An initialized complete program exposes every exact generated string global
through both its concrete symbol environment and exact byte readback.
-/
theorem initialMemory_generatedStringReadback
    (program : Clight.ProgramInput)
    (context : ToClight.Context)
    (memory : State)
    (identifier : Clight.Ident)
    (value : String)
    (namesNodup :
      (program.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.stringGlobal context identifier value ∈
        program.definitions)
    (memoryEquation :
      initialMemory program = some memory) :
    ∃ block,
      (ofProgram program).findSymbol identifier = some block ∧
      memory.validBlock block ∧
      GeneratedStringReadback memory block value :=
  initialMemory_bytesReadback
    (stringGlobal_byteGlobal context identifier value)
    namesNodup member memoryEquation

end CertiLean.CompCert.V318.Concrete.Global
