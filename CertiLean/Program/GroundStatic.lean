/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.InitMem
public import CertiLean.Program.InitMem.Preserved

/-!
# Ground statics in the initial memory of a certified program

Lean 4.37 prints a ground string `x` as a static `lean_string_object` `l_x_value`, initialized
with the designated fields of `lean.h` and the literal in its flexible array member, and a pointer
`l_x = (const lean_object*)&l_x_value`. `ToClight` lowers `l_x_value` to the byte initializers of
`StringObject.bytes` (`lp64ClightContext_groundStringObject`). This module carries those bytes
through lowering, assembly and CompCert's `init_mem`: in the initial memory of an LP64
complete-program certificate, the block of `l_x_value` holds them from offset 0, readable
(`Certificate.groundStringObject_bytesReadback`). The pointer `l_x` lowers to the single address
initializer `&l_x_value` (`lp64ClightContext_lowerGlobalDefinition_addressOf`), and the initial
memory holds in its block the pointer to the block of `l_x_value`
(`initialMemory_load_addressOf`, `Certificate.addressGlobal_load`); together, `l_x` points to the
bytes of its string object (`Certificate.groundStringPointer_bytesReadback`). The source-side
reading of the object (`Runtime.GroundStaticRead`) is not connected here: the concrete heap
relation has no byte layout for string objects.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory

/--
Initializing a non-volatile global variable whose initializer list is the single address
`&target + pointerOffset`, in an environment that gives `target` the block `block`, leaves its
fresh block holding, readable as a 64-bit word at offset `0`, the pointer to `block` at
`pointerOffset`.
-/
theorem allocateGlobal_load_addressOf
    {environment : Environment} {memory allocated : State}
    {identifier target : Clight.Ident} {globalVariable : Clight.GlobVar Clight.CType}
    {pointerOffset : Int} {block : Block}
    (initializers_eq : globalVariable.initializers = [.addressOf target pointerOffset])
    (volatile_eq : globalVariable.volatile = false)
    (symbol : environment.findSymbol target = some block)
    (allocatedEquation :
      allocateGlobal environment memory (identifier, .variable globalVariable) =
        some allocated) :
    allocated.load .int64 memory.nextBlock 0 =
      some (.pointer block (Offset.ofInt pointerOffset)) := by
  have readable : (globalPermission globalVariable).implies .readable = true := by
    unfold globalPermission
    rw [volatile_eq]
    cases globalVariable.readonly <;> rfl
  have listSize :
      initDataListSize [Clight.InitData.addressOf target pointerOffset] = 8 := rfl
  simp [allocateGlobal, initializers_eq, listSize, storeInitDataList,
    storeInitData, symbol] at allocatedEquation
  cases zeroedEquation :
      storeZeros (memory.allocate 0 8).1 memory.nextBlock 0 8 with
  | none =>
      simp [zeroedEquation] at allocatedEquation
  | some zeroed =>
      cases storedEquation :
          zeroed.store .int64 memory.nextBlock 0
            (.pointer block (Offset.ofInt pointerOffset)) with
      | none =>
          simp [zeroedEquation, storedEquation] at allocatedEquation
      | some stored =>
          have finalEquation :
              stored.dropPermission memory.nextBlock 0 8 (globalPermission globalVariable) =
                some allocated := by
            simpa [zeroedEquation, storedEquation] using allocatedEquation
          have storedContents :
              stored.contents memory.nextBlock =
                setCells (encode .int64 (.pointer block (Offset.ofInt pointerOffset))) 0
                  (zeroed.contents memory.nextBlock) := by
            simp only [State.store] at storedEquation
            split at storedEquation
            · simp only [Option.some.injEq] at storedEquation
              subst stored
              simp only [updateBlock_same]
            · contradiction
          have cells :
              getCells (allocated.contents memory.nextBlock) 0 8 =
                encode .int64 (.pointer block (Offset.ofInt pointerOffset)) := by
            rw [dropPermission_contents finalEquation, storedContents]
            exact getCells_setCells _ 0 (zeroed.contents memory.nextBlock)
          have access :
              allocated.validAccess .int64 memory.nextBlock 0 .readable = true := by
            simp only [State.validAccess, Bool.and_eq_true]
            exact ⟨dropPermission_rangePermission finalEquation (by decide) readable, by decide⟩
          show
            (if allocated.validAccess .int64 memory.nextBlock 0 .readable then
                some (decode .int64 (getCells (allocated.contents memory.nextBlock) 0 8))
              else none) =
              some (.pointer block (Offset.ofInt pointerOffset))
          rw [ite_eq_left access, cells]
          simp [decode, encode, loadResult]


/--
In a successfully initialized program with uniquely named definitions, a non-volatile global
variable whose initializer list is the single address `&target + pointerOffset`, where the
program's environment gives `target` the block `targetBlock`, has a valid block that holds,
readable as a 64-bit word at offset `0`, the pointer to `targetBlock` at `pointerOffset`.
-/
theorem initialMemory_load_addressOf
    {program : Clight.ProgramInput} {memory : State}
    {identifier target : Clight.Ident} {globalVariable : Clight.GlobVar Clight.CType}
    {pointerOffset : Int} {targetBlock : Block}
    (initializers_eq : globalVariable.initializers = [.addressOf target pointerOffset])
    (volatile_eq : globalVariable.volatile = false)
    (namesNodup : (program.definitions.map Prod.fst).Nodup)
    (member : (identifier, .variable globalVariable) ∈ program.definitions)
    (symbol : (ofProgram program).findSymbol target = some targetBlock)
    (memoryEquation : initialMemory program = some memory) :
    ∃ block,
      (ofProgram program).findSymbol identifier = some block ∧
      memory.validBlock block ∧
      memory.load .int64 block 0 = some (.pointer targetBlock (Offset.ofInt pointerOffset)) := by
  obtain ⟨before, after, allocation, symbolOf, valid, preservation⟩ :=
    allocateGlobals_mem_allocateGlobal
      (ofProgram program) (empty program.publicNames)
      Memory.empty memory program.definitions identifier
      (.variable globalVariable) rfl namesNodup member
      (by simpa only [initialMemory] using memoryEquation)
  have cell := allocateGlobal_load_addressOf initializers_eq volatile_eq symbol allocation
  have agreement := preservation.agrees before.nextBlock valid
  exact
    ⟨before.nextBlock,
      by simpa only [ofProgram, ofDefinitions] using symbolOf,
      preservation.validBlock valid,
      (agreement.load .int64 0).symm.trans cell⟩

/-- The global of a static object is a definition, not a declaration: its header has two
initializers. -/
theorem isFinal_of_groundObject {own : Clight.Function → Bool}
    {definition : Clight.GlobVar Clight.CType}
    {object : EmitC.ToClight.GroundObject} {identifier : String → Clight.Ident}
    (initializers_eq : definition.initializers = object.initializers identifier) :
    (Clight.GlobDef.variable definition).isFinal own = true := by
  unfold Clight.GlobDef.isFinal
  rw [initializers_eq]
  cases object <;> rfl

end CertiLean.CompCert.V318.Concrete.Global

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC

/--
A `lean_string_object` global whose initializer `StringObject.ofInitializer?` reads lowers, in the
concrete LP64 context, to a byte global of `StringObject.bytes` named by the identifier of its
name.
-/
theorem lp64ClightContext_lowerGlobalDefinition_byteGlobal
    {definition : Surface.GlobalDefinition} {initializer : Surface.Initializer}
    {object : ToClight.StringObject} {lowered : Clight.Ident × Clight.GlobDef}
    (type_eq : definition.type = .named "lean_string_object")
    (initializer_eq : definition.initializer = some initializer)
    (read : ToClight.StringObject.ofInitializer? initializer = some object)
    (lowering :
      ToClight.lowerGlobalDefinition LP64ClightContext.context definition = .ok lowered) :
    LP64ClightContext.context.identifier definition.name = some lowered.1 ∧
      ByteGlobal lowered object.bytes := by
  have data_eq := (lp64ClightContext_groundStringObject type_eq initializer_eq read).1
  unfold ToClight.lowerGlobalDefinition at lowering
  cases identifierLookup : LP64ClightContext.context.identifier definition.name with
  | none =>
      simp only [identifierLookup] at lowering
      cases lowering
  | some identifier =>
      cases typeLowering : ToClight.ofType LP64ClightContext.context definition.type with
      | error error =>
          simp only [identifierLookup, typeLowering, Bind.bind, Except.bind] at lowering
          cases lowering
      | ok type =>
          simp only [identifierLookup, typeLowering, initializer_eq, data_eq, Bind.bind,
            Except.bind, Pure.pure, Except.pure] at lowering
          injection lowering with lowered_eq
          subst lowered
          exact ⟨rfl, _, rfl, rfl, rfl⟩

/--
Every `lean_string_object` global of the translation unit of an LP64 complete-program
certificate whose initializer `StringObject.ofInitializer?` reads (the ground string static
`l_x_value` of Lean 4.37) has a valid block in the initial memory of the certified program, named
by the identifier of its name, that holds the bytes `StringObject.bytes` from offset 0, readable.
-/
theorem Certificate.groundStringObject_bytesReadback
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : initialMemory certificate.program = some memory)
    {definition : Surface.GlobalDefinition} {initializer : Surface.Initializer}
    {object : ToClight.StringObject}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (type_eq : definition.type = .named "lean_string_object")
    (initializer_eq : definition.initializer = some initializer)
    (read : ToClight.StringObject.ofInitializer? initializer = some object) :
    ∃ identifier block,
      LP64ClightContext.context.identifier definition.name = some identifier ∧
        (ofProgram certificate.program).findSymbol identifier = some block ∧
        memory.validBlock block ∧
        BytesReadback memory block object.bytes := by
  obtain ⟨lowered, lowering, loweredMember⟩ :=
    certificate.surfaceLoweredGlobal_mem itemMember
  obtain ⟨identifier_eq, byteGlobal⟩ :=
    lp64ClightContext_lowerGlobalDefinition_byteGlobal type_eq initializer_eq read lowering
  obtain ⟨block, symbol, valid, readback⟩ :=
    initialMemory_bytesReadback byteGlobal
      certificate.definitionNamesNodup
      (certificate.loweredDefinition_mem loweredMember
        (byteGlobal.isFinal (by simp [ToClight.StringObject.bytes])))
      initialized
  exact ⟨lowered.1, block, identifier_eq, symbol, valid, readback⟩

/--
A pointer global whose initializer `constantWord` reads as the address of the global `name` (the
pointer `l_x = (const lean_object*)&l_x_value` of a ground static) lowers, in the concrete LP64
context, to a non-volatile variable named by the identifier of its name whose initializer list is
the single address of the identifier of `name` at offset `0`.
-/
theorem lp64ClightContext_lowerGlobalDefinition_addressOf
    {definition : Surface.GlobalDefinition} {pointee : Surface.CType} {value : Surface.Expr}
    {name : String} {lowered : Clight.Ident × Clight.GlobDef}
    (type_eq : definition.type = .pointer pointee)
    (initializer_eq : definition.initializer = some (.expression value))
    (word :
      ToClight.constantWord (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) value =
        some (.address name))
    (lowering :
      ToClight.lowerGlobalDefinition LP64ClightContext.context definition = .ok lowered) :
    LP64ClightContext.context.identifier definition.name = some lowered.1 ∧
      ∃ globalVariable, lowered.2 = .variable globalVariable ∧
        globalVariable.initializers = [.addressOf (LP64ClightContext.sourceIdentifier name) 0] ∧
        globalVariable.volatile = false := by
  have data_eq :
      LP64ClightContext.context.globalInitializer definition =
        some [.addressOf (LP64ClightContext.sourceIdentifier name) 0] := by
    have onceCell : OnceCellClight.lowerGlobalInitializer definition = none := by
      unfold OnceCellClight.lowerGlobalInitializer
      rw [type_eq]
    have ground : ToClight.groundInitializer? definition = none := by
      unfold ToClight.groundInitializer?
      rw [type_eq]
      simp
    rw [LP64ClightContext.globalInitializer_eq, onceCell, ground]
    unfold ToClight.objectInitializer?
    rw [type_eq, initializer_eq]
    simp only [word, Option.map_some]
    rfl
  unfold ToClight.lowerGlobalDefinition at lowering
  cases identifierLookup : LP64ClightContext.context.identifier definition.name with
  | none =>
      simp only [identifierLookup] at lowering
      cases lowering
  | some identifier =>
      cases typeLowering : ToClight.ofType LP64ClightContext.context definition.type with
      | error error =>
          simp only [identifierLookup, typeLowering, Bind.bind, Except.bind] at lowering
          cases lowering
      | ok type =>
          simp only [identifierLookup, typeLowering, initializer_eq, data_eq, Bind.bind,
            Except.bind, Pure.pure, Except.pure] at lowering
          injection lowering with lowered_eq
          subst lowered
          exact ⟨rfl, _, rfl, rfl, rfl⟩

/--
Every pointer global of the translation unit of an LP64 complete-program certificate whose
initializer `constantWord` reads as the address of the global `name` has a valid block in the
initial memory of the certified program, named by the identifier of its name, that holds, readable
as a 64-bit word at offset `0`, the pointer to offset `0` of the block of the identifier of `name`.
-/
theorem Certificate.addressGlobal_load
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : initialMemory certificate.program = some memory)
    {definition : Surface.GlobalDefinition} {pointee : Surface.CType} {value : Surface.Expr}
    {name : String}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (type_eq : definition.type = .pointer pointee)
    (initializer_eq : definition.initializer = some (.expression value))
    (word :
      ToClight.constantWord (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) value =
        some (.address name)) :
    ∃ identifier block target,
      LP64ClightContext.context.identifier definition.name = some identifier ∧
        (ofProgram certificate.program).findSymbol identifier = some block ∧
        memory.validBlock block ∧
        (ofProgram certificate.program).findSymbol (LP64ClightContext.sourceIdentifier name) =
          some target ∧
        memory.load .int64 block 0 = some (.pointer target (Offset.ofInt 0)) := by
  obtain ⟨lowered, lowering, loweredMember⟩ :=
    certificate.surfaceLoweredGlobal_mem itemMember
  obtain ⟨identifier_eq, globalVariable, definition_eq, initializers_eq, volatile_eq⟩ :=
    lp64ClightContext_lowerGlobalDefinition_addressOf type_eq initializer_eq word lowering
  have variableMember :
      (lowered.1, .variable globalVariable) ∈ certificate.clight.lowered.definitions := by
    rw [← definition_eq]
    exact loweredMember
  have resolvedName :=
    ToClight.lowerTranslationUnit_addressesResolved certificate.clight.lower_eq variableMember
      (by rw [initializers_eq]; exact List.mem_singleton_self _)
  obtain ⟨target, symbolTarget⟩ :=
    certificate.findSymbol_of_mem_lowered resolvedName
  obtain ⟨block, symbol, valid, load⟩ :=
    initialMemory_load_addressOf initializers_eq volatile_eq
      certificate.definitionNamesNodup
      (certificate.loweredDefinition_mem variableMember
        (by unfold Clight.GlobDef.isFinal; rw [initializers_eq]; rfl))
      symbolTarget initialized
  exact ⟨lowered.1, block, target, identifier_eq, symbol, valid, symbolTarget, load⟩

/--
The ground string of Lean 4.37 in the initial memory of an LP64 complete-program certificate: if
the translation unit has a pointer global `l_x` whose initializer `constantWord` reads as the
address of a `lean_string_object` global `l_x_value` of the unit whose initializer
`StringObject.ofInitializer?` reads, then the block of `l_x` holds, readable as a 64-bit word at
offset `0`, the pointer to offset `0` of a valid block that holds the bytes `StringObject.bytes`
of `l_x_value` from offset 0, readable.
-/
theorem Certificate.groundStringPointer_bytesReadback
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : initialMemory certificate.program = some memory)
    {pointerDefinition objectDefinition : Surface.GlobalDefinition}
    {pointee : Surface.CType} {value : Surface.Expr}
    {initializer : Surface.Initializer} {object : ToClight.StringObject}
    (pointerMember : .globalDefinition pointerDefinition ∈ certificate.surfaceUnit.items)
    (pointerType_eq : pointerDefinition.type = .pointer pointee)
    (pointerInitializer_eq : pointerDefinition.initializer = some (.expression value))
    (word :
      ToClight.constantWord (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) value =
        some (.address objectDefinition.name))
    (objectMember : .globalDefinition objectDefinition ∈ certificate.surfaceUnit.items)
    (objectType_eq : objectDefinition.type = .named "lean_string_object")
    (objectInitializer_eq : objectDefinition.initializer = some initializer)
    (read : ToClight.StringObject.ofInitializer? initializer = some object) :
    ∃ identifier block target,
      LP64ClightContext.context.identifier pointerDefinition.name = some identifier ∧
        (ofProgram certificate.program).findSymbol identifier = some block ∧
        memory.load .int64 block 0 = some (.pointer target (Offset.ofInt 0)) ∧
        memory.validBlock target ∧
        BytesReadback memory target object.bytes := by
  obtain ⟨identifier, block, target, identifier_eq, symbol, -, symbolTarget, load⟩ :=
    certificate.addressGlobal_load initialized pointerMember pointerType_eq
      pointerInitializer_eq word
  obtain ⟨objectIdentifier, objectBlock, objectIdentifier_eq, objectSymbol, valid, readback⟩ :=
    certificate.groundStringObject_bytesReadback initialized objectMember objectType_eq
      objectInitializer_eq read
  cases objectIdentifier_eq
  rw [symbolTarget] at objectSymbol
  cases objectSymbol
  exact ⟨identifier, block, target, identifier_eq, symbol, load, valid, readback⟩

end CertiLean.EmitC.Program
