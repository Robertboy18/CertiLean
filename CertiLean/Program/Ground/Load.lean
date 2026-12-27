/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteLoad
public import CertiLean.CompCert.V318.Concrete.Memory.ByteRange
public import CertiLean.Program.InitMem.Preserved

/-!
# Typed loads of global initializers in the initial memory

CompCert's `init_mem` stores the initializers of a global variable one after the other in its
fresh block, each at the sum of the sizes of those before it. This module reads the integer and
address initializers back with typed loads: `initDataLoad` gives the chunk and value of
`Init_int8` (of a value that fits in 8 bits), `Init_int16` (of a value that fits in 16 bits),
`Init_int32`, `Init_int64` and `Init_addrof`, and `InitializersReadback` says that a block holds
every such initializer of a list at its offset, readable. `InitializersCells` says it of the memory
cells: the block holds the encoded value of the initializer, so the bytes of an `Init_int64` can
also be read one by one (`InitializersCells.loadByte`), as `sproj` reads the scalar fields that a
constructor static packs into words. A non-volatile global variable holds
its initializers in the block that `allocateGlobal` gives it
(`allocateGlobal_initializersCells`), and the initial memory of a program with uniquely named
definitions holds the initializers of each of its global variables in the block of its symbol
(`initialMemory_initializersCells`, `initialMemory_initializersReadback`). The initializers may be
any list: the result holds for every global variable of every program whose initial memory exists.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory

/--
The chunk and value that a typed load at the offset of the initializer `initializer` reads in the
environment `environment`: `Init_int8 n` reads as the unsigned 8-bit integer `n` when `n` fits in
8 bits, `Init_int16 n` as the unsigned 16-bit integer `n` when `n` fits in 16 bits, `Init_int32 n`
as the 32-bit integer `n` and `Init_int64 n` as the 64-bit integer `n`; `Init_addrof id ofs` reads
as a 64-bit pointer to offset `ofs` of the block of `id`. None for the other initializers, for an
`Init_int8` or `Init_int16` that does not fit and for the address of an unknown symbol.
-/
def initDataLoad (environment : Environment) :
    Clight.InitData → Option (Clight.MemoryChunk × Value)
  | .int8 bits =>
      if Word32.cast .i8 .unsigned bits = bits then some (.int8Unsigned, .int bits) else none
  | .int16 bits =>
      if Word32.cast .i16 .unsigned bits = bits then some (.int16Unsigned, .int bits) else none
  | .int32 bits => some (.int32, .int bits)
  | .int64 bits => some (.int64, .long bits)
  | .addressOf identifier pointerOffset =>
      (environment.findSymbol identifier).map fun target =>
        (.int64, .pointer target (Offset.ofInt pointerOffset))
  | _ => none

/--
An initializer read by `initDataLoad` stores its value with its chunk, whose size is the size of
the initializer, and decoding the encoded value gives the value back.
-/
theorem initDataLoad_spec {environment : Environment} {initializer : Clight.InitData}
    {chunk : Clight.MemoryChunk} {value : Value}
    (load : initDataLoad environment initializer = some (chunk, value)) :
    (∀ memory block offset, storeInitData environment memory block offset initializer =
      memory.store chunk block offset value) ∧
    Int.ofNat (chunkSize chunk) = initDataSize initializer ∧
    decode chunk (encode chunk value) = value := by
  cases initializer with
  | int32 bits =>
      simp only [initDataLoad, Option.some.injEq, Prod.mk.injEq] at load
      obtain ⟨rfl, rfl⟩ := load
      refine ⟨fun _ _ _ => rfl, rfl, ?_⟩
      simp [decode, encode]
  | int64 bits =>
      simp only [initDataLoad, Option.some.injEq, Prod.mk.injEq] at load
      obtain ⟨rfl, rfl⟩ := load
      refine ⟨fun _ _ _ => rfl, rfl, ?_⟩
      have fits : natOfBytes (bytesOfNat 8 bits.toNat) = bits.toNat :=
        natOfBytes_bytesOfNat_of_lt 8 bits.toNat bits.toNat_lt
      simp [decode, encode, fits]
  | addressOf identifier pointerOffset =>
      cases symbol : environment.findSymbol identifier with
      | none => simp [initDataLoad, symbol] at load
      | some target =>
          simp only [initDataLoad, symbol, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at load
          obtain ⟨rfl, rfl⟩ := load
          refine ⟨fun _ _ _ => by simp [storeInitData, symbol], rfl, ?_⟩
          simp [decode, encode, loadResult]
  | int16 bits =>
      by_cases fits : Word32.cast .i16 .unsigned bits = bits
      · simp only [initDataLoad, fits, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at load
        obtain ⟨rfl, rfl⟩ := load
        exact ⟨fun _ _ _ => rfl, rfl,
          decode_encode_of_canonical (type := .int .i16 .unsigned Clight.noAttr) rfl fits⟩
      · simp [initDataLoad, fits] at load
  | int8 bits =>
      by_cases fits : Word32.cast .i8 .unsigned bits = bits
      · simp only [initDataLoad, fits, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at load
        obtain ⟨rfl, rfl⟩ := load
        exact ⟨fun _ _ _ => rfl, rfl,
          decode_encode_of_canonical (type := .int .i8 .unsigned Clight.noAttr) rfl fits⟩
      · simp [initDataLoad, fits] at load
  | float32 => simp [initDataLoad] at load
  | float64 => simp [initDataLoad] at load
  | space => simp [initDataLoad] at load

/-- A successful typed store leaves the cells of a range of its block that ends before it. -/
theorem store_getCells_of_read_before {memory stored : State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value} {readOffset : Int} {readCount : Nat}
    (storedEquation : memory.store chunk block offset value = some stored)
    (before : readOffset + Int.ofNat readCount ≤ offset) :
    getCells (stored.contents block) readOffset readCount =
      getCells (memory.contents block) readOffset readCount := by
  simp only [State.store] at storedEquation
  split at storedEquation
  · simp only [Option.some.injEq] at storedEquation
    subst stored
    simp only [updateBlock_same]
    exact getCells_setCells_of_read_before _ _ _ _ _ before
  · contradiction

/-- After a successful typed store, its block holds the encoded value at the stored offset. -/
theorem store_getCells_same {memory stored : State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value}
    (storedEquation : memory.store chunk block offset value = some stored) :
    getCells (stored.contents block) offset (chunkSize chunk) = encode chunk value := by
  simp only [State.store] at storedEquation
  split at storedEquation
  · simp only [Option.some.injEq] at storedEquation
    subst stored
    simp only [updateBlock_same]
    rw [← encode_length chunk value]
    exact getCells_setCells _ _ _
  · contradiction

/-- Storing one initializer leaves the cells of a range of its block that ends before it. -/
theorem storeInitData_getCells_of_read_before {environment : Environment}
    {memory stored : State} {block : Block} {offset : Int} {initializer : Clight.InitData}
    {readOffset : Int} {readCount : Nat}
    (storedEquation : storeInitData environment memory block offset initializer = some stored)
    (before : readOffset + Int.ofNat readCount ≤ offset) :
    getCells (stored.contents block) readOffset readCount =
      getCells (memory.contents block) readOffset readCount := by
  cases initializer with
  | space =>
      simp only [storeInitData, Option.some.injEq] at storedEquation
      subst stored
      rfl
  | addressOf identifier pointerOffset =>
      simp only [storeInitData] at storedEquation
      split at storedEquation
      · contradiction
      · exact store_getCells_of_read_before storedEquation before
  | int8 => exact store_getCells_of_read_before storedEquation before
  | int16 => exact store_getCells_of_read_before storedEquation before
  | int32 => exact store_getCells_of_read_before storedEquation before
  | int64 => exact store_getCells_of_read_before storedEquation before
  | float32 => exact store_getCells_of_read_before storedEquation before
  | float64 => exact store_getCells_of_read_before storedEquation before

/-- Storing an initializer list leaves the cells of a range of its block that ends before it. -/
theorem storeInitDataList_getCells_of_read_before {environment : Environment}
    {memory stored : State} {block : Block} {offset : Int}
    {initializers : List Clight.InitData} {readOffset : Int} {readCount : Nat}
    (storedEquation :
      storeInitDataList environment block memory offset initializers = some stored)
    (before : readOffset + Int.ofNat readCount ≤ offset) :
    getCells (stored.contents block) readOffset readCount =
      getCells (memory.contents block) readOffset readCount := by
  induction initializers generalizing memory offset with
  | nil =>
      simp only [storeInitDataList, Option.some.injEq] at storedEquation
      subst stored
      rfl
  | cons initializer rest inductionHypothesis =>
      simp only [storeInitDataList] at storedEquation
      cases firstEquation : storeInitData environment memory block offset initializer with
      | none =>
          rw [firstEquation] at storedEquation
          contradiction
      | some first =>
          rw [firstEquation] at storedEquation
          have nonnegative := initDataSize_nonnegative initializer
          rw [inductionHypothesis storedEquation (by omega)]
          exact storeInitData_getCells_of_read_before firstEquation before

/-- The size of the concatenation of two initializer lists is the sum of their sizes. -/
theorem initDataListSize_append (first second : List Clight.InitData) :
    initDataListSize (first ++ second) = initDataListSize first + initDataListSize second := by
  induction first with
  | nil => simp [initDataListSize]
  | cons initializer rest inductionHypothesis =>
      simp only [List.cons_append, initDataListSize, inductionHypothesis]
      omega

/--
Storing an initializer list whose element `initializer` is read by `initDataLoad` leaves its
block holding the encoded value at the offset of that element, which is aligned for its chunk.
-/
theorem storeInitDataList_getCells_mem {environment : Environment} {memory stored : State}
    {block : Block} {offset : Int} {before after : List Clight.InitData}
    {initializer : Clight.InitData} {chunk : Clight.MemoryChunk} {value : Value}
    (load : initDataLoad environment initializer = some (chunk, value))
    (storedEquation :
      storeInitDataList environment block memory offset (before ++ initializer :: after) =
        some stored) :
    getCells (stored.contents block) (offset + initDataListSize before) (chunkSize chunk) =
        encode chunk value ∧
      aligned chunk (offset + initDataListSize before) = true := by
  induction before generalizing memory offset with
  | nil =>
      obtain ⟨store_eq, size_eq, -⟩ := initDataLoad_spec load
      simp only [List.nil_append, storeInitDataList, store_eq] at storedEquation
      cases firstEquation : memory.store chunk block offset value with
      | none =>
          rw [firstEquation] at storedEquation
          contradiction
      | some first =>
          rw [firstEquation] at storedEquation
          simp only [initDataListSize, Int.add_zero]
          refine ⟨?_, ?_⟩
          · rw [storeInitDataList_getCells_of_read_before storedEquation (by omega)]
            exact store_getCells_same firstEquation
          · have access := State.validAccess_of_store firstEquation
            simp only [State.validAccess, Bool.and_eq_true] at access
            exact access.2
  | cons head before inductionHypothesis =>
      simp only [List.cons_append, storeInitDataList] at storedEquation
      cases firstEquation : storeInitData environment memory block offset head with
      | none =>
          rw [firstEquation] at storedEquation
          contradiction
      | some first =>
          rw [firstEquation] at storedEquation
          have shifted := inductionHypothesis storedEquation
          simp only [initDataListSize]
          rw [show offset + (initDataSize head + initDataListSize before) =
            offset + initDataSize head + initDataListSize before by omega]
          exact shifted

/--
The block `block` of `memory` holds, readable, every initializer of `initializers` that
`initDataLoad` reads in `environment`, at its offset: the value of the initializer is the typed
load of its chunk at the sum of the sizes of the initializers before it.
-/
def InitializersReadback (memory : State) (environment : Environment) (block : Block)
    (initializers : List Clight.InitData) : Prop :=
  ∀ before initializer after chunk value,
    initializers = before ++ initializer :: after →
      initDataLoad environment initializer = some (chunk, value) →
        memory.load chunk block (initDataListSize before) = some value

/-- Later activity preserving an initialized block preserves the readback of its initializers. -/
theorem InitializersReadback.ofAgreesAt {earlier later : State} {environment : Environment}
    {block : Block} {initializers : List Clight.InitData}
    (readback : InitializersReadback earlier environment block initializers)
    (agreement : earlier.AgreesAt later block) :
    InitializersReadback later environment block initializers := by
  intro before initializer after chunk value initializers_eq load
  rw [← agreement.load chunk (initDataListSize before)]
  exact readback before initializer after chunk value initializers_eq load

/--
The block `block` of `memory` holds, readable, the encoded value of every initializer of
`initializers` that `initDataLoad` reads in `environment`, at its offset: `InitializersReadback` at
the level of the memory cells.
-/
def InitializersCells (memory : State) (environment : Environment) (block : Block)
    (initializers : List Clight.InitData) : Prop :=
  ∀ before initializer after chunk value,
    initializers = before ++ initializer :: after →
      initDataLoad environment initializer = some (chunk, value) →
        memory.validAccess chunk block (initDataListSize before) .readable = true ∧
          getCells (memory.contents block) (initDataListSize before) (chunkSize chunk) =
            encode chunk value

namespace InitializersCells

variable {memory : State} {environment : Environment} {block : Block}
  {initializers : List Clight.InitData}

/-- Later activity preserving an initialized block preserves the cells of its initializers. -/
theorem ofAgreesAt {later : State} (cells : InitializersCells memory environment block initializers)
    (agreement : memory.AgreesAt later block) :
    InitializersCells later environment block initializers := by
  intro before initializer after chunk value initializers_eq load
  rw [← agreement.validAccess, ← agreement.contents]
  exact cells before initializer after chunk value initializers_eq load

/-- A block that holds the encoded initializers holds the initializers. -/
theorem readback (cells : InitializersCells memory environment block initializers) :
    InitializersReadback memory environment block initializers := by
  intro before initializer after chunk value initializers_eq load
  obtain ⟨access, held⟩ := cells before initializer after chunk value initializers_eq load
  obtain ⟨-, -, decode_eq⟩ := initDataLoad_spec load
  show
    (if memory.validAccess chunk block (initDataListSize before) .readable then
      some (decode chunk (getCells (memory.contents block) (initDataListSize before)
        (chunkSize chunk)))
    else none) = some value
  rw [ite_eq_left access, held, decode_eq]

/-- **The bytes of an `Init_int64` are read one by one**: byte `index` of the word `word`, the low
byte first, is the unsigned 8-bit load at `index` bytes from its offset. -/
theorem loadByte (cells : InitializersCells memory environment block initializers)
    {before after : List Clight.InitData} {word : UInt64}
    (initializers_eq : initializers = before ++ .int64 word :: after) {index : Nat} {byte : UInt8}
    (found : (bytesOfNat 8 word.toNat)[index]? = some byte) :
    memory.load .int8Unsigned block (initDataListSize before + index) =
      some (.int byte.toUInt32) := by
  obtain ⟨access, held⟩ := cells before _ after .int64 _ initializers_eq rfl
  have below : index < 8 := by
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rwa [bytesOfNat_length] at bound
  have cell : memory.contents block (initDataListSize before + index) = .byte byte := by
    have dropped :=
      drop_getCells (memory.contents block) (initDataListSize before) index (8 - index)
    rw [show index + (8 - index) = chunkSize .int64 by simp only [chunkSize]; omega, held,
      show 8 - index = (7 - index) + 1 by omega, getCells] at dropped
    have first := congrArg List.head? dropped
    simp only [encode, List.head?_drop, injectBytes, List.getElem?_map, found, Option.map_some,
      List.head?_cons, Option.some.injEq] at first
    exact first.symm
  simp only [State.validAccess, Bool.and_eq_true] at access
  have valid : memory.validAccess .int8Unsigned block (initDataListSize before + index)
      .readable = true := by
    simp only [State.validAccess, Bool.and_eq_true]
    refine ⟨memory.rangePermission_of_subrange .current block (initDataListSize before)
      (initDataListSize before + Int.ofNat (chunkSize .int64)) _ _ .readable access.1
      (by simp only [Int.ofNat_eq_natCast]; omega) (by omega)
      (by simp only [Int.ofNat_eq_natCast, chunkSize]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega), ?_⟩
    simp [aligned, chunkAlignment]
  show
    (if memory.validAccess .int8Unsigned block (initDataListSize before + index) .readable then
      some (decode .int8Unsigned (getCells (memory.contents block)
        (initDataListSize before + index) (chunkSize .int8Unsigned)))
    else none) = some (.int byte.toUInt32)
  rw [ite_eq_left valid]
  simp only [chunkSize, getCells, cell, decode_byte]

end InitializersCells

/--
Initializing a non-volatile global variable leaves its fresh block holding, readable, the encoded
value of every initializer of its list that `initDataLoad` reads, at its offset.
-/
theorem allocateGlobal_initializersCells {environment : Environment}
    {memory allocated : State} {identifier : Clight.Ident}
    {globalVariable : Clight.GlobVar Clight.CType}
    (volatile_eq : globalVariable.volatile = false)
    (allocatedEquation :
      allocateGlobal environment memory (identifier, .variable globalVariable) =
        some allocated) :
    InitializersCells allocated environment memory.nextBlock globalVariable.initializers := by
  intro before initializer after chunk value initializers_eq load
  obtain ⟨-, size_eq, -⟩ := initDataLoad_spec load
  have readable : (globalPermission globalVariable).implies .readable = true := by
    unfold globalPermission
    rw [volatile_eq]
    cases globalVariable.readonly <;> rfl
  cases allocationEquation :
      memory.allocate 0 (initDataListSize globalVariable.initializers) with
  | mk afterAllocation block =>
      have block_eq : block = memory.nextBlock := by
        calc
          block = (memory.allocate 0 (initDataListSize globalVariable.initializers)).2 := by
            simp only [allocationEquation]
          _ = memory.nextBlock :=
            allocate_block memory 0 (initDataListSize globalVariable.initializers)
      subst block_eq
      cases zeroedEquation :
          storeZeros afterAllocation memory.nextBlock 0
            (initDataListSize globalVariable.initializers) with
      | none =>
          simp [allocateGlobal, allocationEquation, zeroedEquation] at allocatedEquation
      | some zeroed =>
          cases initializedEquation :
              storeInitDataList environment memory.nextBlock zeroed 0
                globalVariable.initializers with
          | none =>
              simp [allocateGlobal, allocationEquation, zeroedEquation,
                initializedEquation] at allocatedEquation
          | some initialized =>
              have finalEquation :
                  initialized.dropPermission memory.nextBlock 0
                      (initDataListSize globalVariable.initializers)
                      (globalPermission globalVariable) =
                    some allocated := by
                simpa [allocateGlobal, allocationEquation, zeroedEquation,
                  initializedEquation] using allocatedEquation
              rw [initializers_eq] at initializedEquation
              obtain ⟨cells, alignedOffset⟩ :=
                storeInitDataList_getCells_mem load initializedEquation
              simp only [Int.zero_add] at cells alignedOffset
              have total :
                  initDataListSize globalVariable.initializers =
                    initDataListSize before + initDataSize initializer +
                      initDataListSize after := by
                rw [initializers_eq, initDataListSize_append]
                simp only [initDataListSize]
                omega
              have beforeNonnegative := initDataListSize_nonnegative before
              have afterNonnegative := initDataListSize_nonnegative after
              have range :
                  allocated.rangePermission .current memory.nextBlock 0
                      (initDataListSize globalVariable.initializers) .readable = true :=
                dropPermission_rangePermission finalEquation
                  (initDataListSize_nonnegative _) readable
              have access :
                  allocated.validAccess chunk memory.nextBlock (initDataListSize before)
                      .readable = true := by
                simp only [State.validAccess, Bool.and_eq_true]
                refine ⟨?_, alignedOffset⟩
                exact allocated.rangePermission_of_subrange .current memory.nextBlock 0
                  (initDataListSize globalVariable.initializers) (initDataListSize before)
                  (initDataListSize before + Int.ofNat (chunkSize chunk)) .readable range
                  (initDataListSize_nonnegative _) beforeNonnegative
                  (by rw [total, size_eq]; omega)
                  (by simp only [Int.ofNat_eq_natCast]; omega)
              exact ⟨access, by rw [dropPermission_contents finalEquation, cells]⟩

/--
Initializing a non-volatile global variable leaves its fresh block holding, readable, every
initializer of its list that `initDataLoad` reads, at its offset.
-/
theorem allocateGlobal_initializersReadback {environment : Environment}
    {memory allocated : State} {identifier : Clight.Ident}
    {globalVariable : Clight.GlobVar Clight.CType}
    (volatile_eq : globalVariable.volatile = false)
    (allocatedEquation :
      allocateGlobal environment memory (identifier, .variable globalVariable) =
        some allocated) :
    InitializersReadback allocated environment memory.nextBlock
      globalVariable.initializers :=
  (allocateGlobal_initializersCells volatile_eq allocatedEquation).readback

/--
In the initial memory of a program with uniquely named definitions, the block of the symbol of
each non-volatile global variable is valid and holds, readable, the encoded value of every
initializer of its list that `initDataLoad` reads in the environment of the program, at its offset.
-/
theorem initialMemory_initializersCells {program : Clight.ProgramInput} {memory : State}
    {identifier : Clight.Ident} {globalVariable : Clight.GlobVar Clight.CType}
    (volatile_eq : globalVariable.volatile = false)
    (namesNodup : (program.definitions.map Prod.fst).Nodup)
    (member : (identifier, .variable globalVariable) ∈ program.definitions)
    (memoryEquation : initialMemory program = some memory) :
    ∃ block,
      (ofProgram program).findSymbol identifier = some block ∧
      memory.validBlock block ∧
      InitializersCells memory (ofProgram program) block globalVariable.initializers := by
  obtain ⟨before, after, allocation, symbolOf, valid, preservation⟩ :=
    allocateGlobals_mem_allocateGlobal
      (ofProgram program) (empty program.publicNames)
      Memory.empty memory program.definitions identifier
      (.variable globalVariable) rfl namesNodup member
      (by simpa only [initialMemory] using memoryEquation)
  exact
    ⟨before.nextBlock,
      by simpa only [ofProgram, ofDefinitions] using symbolOf,
      preservation.validBlock valid,
      (allocateGlobal_initializersCells volatile_eq allocation).ofAgreesAt
        (preservation.agrees before.nextBlock valid)⟩

/--
In the initial memory of a program with uniquely named definitions, the block of the symbol of
each non-volatile global variable is valid and holds, readable, every initializer of its list that
`initDataLoad` reads in the environment of the program, at its offset.
-/
theorem initialMemory_initializersReadback {program : Clight.ProgramInput} {memory : State}
    {identifier : Clight.Ident} {globalVariable : Clight.GlobVar Clight.CType}
    (volatile_eq : globalVariable.volatile = false)
    (namesNodup : (program.definitions.map Prod.fst).Nodup)
    (member : (identifier, .variable globalVariable) ∈ program.definitions)
    (memoryEquation : initialMemory program = some memory) :
    ∃ block,
      (ofProgram program).findSymbol identifier = some block ∧
      memory.validBlock block ∧
      InitializersReadback memory (ofProgram program) block globalVariable.initializers := by
  obtain ⟨block, symbol, valid, cells⟩ :=
    initialMemory_initializersCells volatile_eq namesNodup member memoryEquation
  exact ⟨block, symbol, valid, cells.readback⟩

end CertiLean.CompCert.V318.Concrete.Global
