/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Program.Ground.Load
import CertiLean.Program.GroundStatic

/-!
# Constructor statics in the initial memory of a certified program

Lean 4.37 prints a simple ground declaration `x` whose value is a constructor as a static
`lean_ctor_object` `l_x_value` and a pointer `l_x = (const lean_object*)&l_x_value`. The object
is the header `{m_rc, m_cs_sz, m_other, m_tag}` and the words of `m_objs`: first the object
fields, each the address `&l_y_value` of another static or a boxed scalar
`(lean_object*)(((size_t)(n) << 1) | 1)`, then the `size_t` fields and the scalar area, packed
into words by `LEAN_SCALAR_PTR_LITERAL`. `ToClight` lowers the object to `Init_int32` of `m_rc`,
`Init_int32` of the carrier of the bit fields, and `Init_int64` or `Init_addrof` for each word
(`GroundObject.initializers`).

This module proves, for every program and every static: in the initial memory of an LP64
complete-program certificate, the block of a static object that `GroundObject.ofInitializer?`
reads holds each of its integer and address initializers at its offset, readable
(`Certificate.groundObject_initializersReadback`). For a constructor object, the block holds
`m_rc` at offset 0, the carrier of `m_cs_sz`, `m_other` and `m_tag` at offset 4 and word `i` of
`m_objs` at offset `8 + 8 * i`, readable as a 64-bit integer for a number and as the pointer to
offset 0 of the block of the named static for an address
(`Certificate.groundConstructorObject_readback`), and the block of the pointer `l_x` holds the
pointer to that block (`Certificate.groundConstructorPointer_readback`). This is the analogue for
constructors of `Certificate.groundStringObject_bytesReadback` and
`Certificate.groundStringPointer_bytesReadback`.
-/

namespace CertiLean.EmitC.ToClight

/-- The 32-bit carrier of the bit fields of a header: `m_cs_sz`, `m_other` and `m_tag`. -/
def ObjectHeader.carrier (header : ObjectHeader) : Nat :=
  header.compactSize + 2 ^ 16 * header.other + 2 ^ 24 * header.tag

end CertiLean.EmitC.ToClight

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory
open CertiLean.EmitC

/--
The word `word` of a static object is readable as a 64-bit word at offset `offset` of `block`:
a number `n` as the integer `n` and the address of `name` as the pointer to offset 0 of the
block of the identifier of `name`.
-/
def GroundWordReadback (memory : State) (environment : Environment)
    (identifier : String → Clight.Ident) (block : Block) (offset : Int) :
    ToClight.GroundWord → Prop
  | .number value => memory.load .int64 block offset = some (.long (UInt64.ofNat value))
  | .address name =>
      ∃ target, environment.findSymbol (identifier name) = some target ∧
        memory.load .int64 block offset = some (.pointer target (Offset.ofInt 0))

/-- The initializers of a list of words have 8 bytes each. -/
theorem initDataListSize_wordInitializers (identifier : String → Clight.Ident)
    (words : List ToClight.GroundWord) :
    initDataListSize (words.map (·.initializer identifier)) = 8 * words.length := by
  induction words with
  | nil => rfl
  | cons word words inductionHypothesis =>
      simp only [List.map_cons, initDataListSize, inductionHypothesis, List.length_cons]
      cases word <;> simp [ToClight.GroundWord.initializer, initDataSize] <;> omega

/--
A block that holds the initializers `before` followed by those of the words `words`, whose
addresses name symbols of the environment, holds word `i` at offset
`initDataListSize before + 8 * i`, readable.
-/
theorem InitializersReadback.words {memory : State} {environment : Environment}
    {identifier : String → Clight.Ident} {block : Block} {before : List Clight.InitData}
    {words : List ToClight.GroundWord}
    (readback : InitializersReadback memory environment block
      (before ++ words.map (·.initializer identifier)))
    (resolved : ∀ name ∈ before ++ words.map (·.initializer identifier), ∀ target offset,
      name = .addressOf target offset →
        ∃ targetBlock, environment.findSymbol target = some targetBlock) :
    ∀ index (bound : index < words.length),
      GroundWordReadback memory environment identifier block
        (initDataListSize before + 8 * index) words[index] := by
  intro index bound
  have split :
      before ++ words.map (·.initializer identifier) =
        (before ++ (words.take index).map (·.initializer identifier)) ++
          words[index].initializer identifier ::
            (words.drop (index + 1)).map (·.initializer identifier) := by
    have decomposition := List.take_append_drop index words
    rw [List.drop_eq_getElem_cons bound] at decomposition
    rw [List.append_assoc]
    congr 1
    calc words.map (·.initializer identifier)
        = (words.take index ++ words[index] :: words.drop (index + 1)).map
            (·.initializer identifier) := by rw [decomposition]
      _ = _ := by simp only [List.map_append, List.map_cons]
  have size_eq :
      initDataListSize (before ++ (words.take index).map (·.initializer identifier)) =
        initDataListSize before + 8 * index := by
    rw [initDataListSize_append, initDataListSize_wordInitializers, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt bound)]
  have member : words[index].initializer identifier ∈
      before ++ words.map (·.initializer identifier) := by
    rw [split]
    simp
  cases word_eq : words[index] with
  | number value =>
      have load := readback _ _ _ .int64 (.long (UInt64.ofNat value)) split
        (by rw [word_eq]; rfl)
      rw [size_eq] at load
      exact load
  | address name =>
      rw [word_eq] at member
      obtain ⟨target, symbol⟩ := resolved _ member _ 0 rfl
      refine ⟨target, symbol, ?_⟩
      have load := readback _ _ _ .int64 (.pointer target (Offset.ofInt 0)) split
        (by rw [word_eq]; simp [ToClight.GroundWord.initializer, initDataLoad, symbol])
      rw [size_eq] at load
      exact load

/--
A block that holds the initializers of a constructor object, whose addresses name symbols of the
environment, holds `m_rc` at offset 0, the carrier of the bit fields at offset 4 and word `i` of
`m_objs` at offset `8 + 8 * i`.
-/
theorem InitializersReadback.constructor {memory : State} {environment : Environment}
    {identifier : String → Clight.Ident} {block : Block} {header : ToClight.ObjectHeader}
    {objects : List ToClight.GroundWord}
    (readback : InitializersReadback memory environment block
      ((ToClight.GroundObject.constructor header objects).initializers identifier))
    (resolved : ∀ name ∈ (ToClight.GroundObject.constructor header objects).initializers
      identifier, ∀ target offset, name = .addressOf target offset →
        ∃ targetBlock, environment.findSymbol target = some targetBlock) :
    memory.load .int32 block 0 = some (.int (UInt32.ofNat header.referenceCount)) ∧
      memory.load .int32 block 4 = some (.int (UInt32.ofNat header.carrier)) ∧
      ∀ index (bound : index < objects.length),
        GroundWordReadback memory environment identifier block (8 + 8 * index)
          objects[index] := by
  have initializers_eq :
      (ToClight.GroundObject.constructor header objects).initializers identifier =
        .int32 (UInt32.ofNat header.referenceCount) ::
          .int32 (UInt32.ofNat header.carrier) :: objects.map (·.initializer identifier) :=
    rfl
  refine ⟨?_, ?_, fun index bound => ?_⟩
  · exact readback [] _ _ .int32 _ (by rw [initializers_eq]; rfl) rfl
  · exact readback [.int32 (UInt32.ofNat header.referenceCount)] _ _ .int32 _
      (by rw [initializers_eq]; rfl) rfl
  · have word := InitializersReadback.words (before := header.initializers) (words := objects)
      readback resolved index bound
    rwa [show initDataListSize header.initializers = 8 by
      simp [ToClight.ObjectHeader.initializers, initDataListSize, initDataSize]] at word

end CertiLean.CompCert.V318.Concrete.Global

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC

/--
A global of a static object type other than `lean_string_object` whose initializer
`GroundObject.ofInitializer?` reads lowers, in the concrete LP64 context, to a non-volatile
variable named by the identifier of its name whose initializers are `GroundObject.initializers`
of the object.
-/
theorem lp64ClightContext_lowerGlobalDefinition_groundObject
    {definition : Surface.GlobalDefinition} {type : String} {initializer : Surface.Initializer}
    {object : ToClight.GroundObject} {lowered : Clight.Ident × Clight.GlobDef}
    (type_eq : definition.type = .named type)
    (string_ne : type ≠ "lean_string_object")
    (initializer_eq : definition.initializer = some initializer)
    (read :
      ToClight.GroundObject.ofInitializer?
          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) type initializer =
        some object)
    (lowering :
      ToClight.lowerGlobalDefinition LP64ClightContext.context definition = .ok lowered) :
    LP64ClightContext.context.identifier definition.name = some lowered.1 ∧
      ∃ globalVariable, lowered.2 = .variable globalVariable ∧
        globalVariable.initializers = object.initializers LP64ClightContext.sourceIdentifier ∧
        globalVariable.volatile = false := by
  have data_eq :
      LP64ClightContext.context.globalInitializer definition =
        some (object.initializers LP64ClightContext.sourceIdentifier) := by
    have onceCell : OnceCellClight.lowerGlobalInitializer definition = none := by
      unfold OnceCellClight.lowerGlobalInitializer
      rw [type_eq, initializer_eq]
      cases initializer with
      | expression value =>
          unfold ToClight.GroundObject.ofInitializer? at read
          split at read <;> simp_all [ToClight.listItems?]
      | _ => rfl
    have ground : ToClight.groundInitializer? definition = none := by
      unfold ToClight.groundInitializer?
      rw [type_eq]
      simp [string_ne]
    rw [LP64ClightContext.globalInitializer_eq, onceCell, ground]
    unfold ToClight.objectInitializer?
    rw [type_eq, initializer_eq]
    simp only [read, Option.map_some]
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
Every global of a static object type other than `lean_string_object` of the translation unit of
an LP64 complete-program certificate whose initializer `GroundObject.ofInitializer?` reads (a
static `lean_ctor_object`, `lean_closure_object`, `lean_array_object` or `lean_sarray_object` of
Lean 4.37) has a valid block in the initial memory of the certified program, named by the
identifier of its name; every address among the initializers `GroundObject.initializers` of the
object names a symbol of the program, and the block holds the encoded value of each integer and
address initializer at its offset, readable (`InitializersCells`).
-/
theorem Certificate.groundObject_initializersCells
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
    {definition : Surface.GlobalDefinition} {type : String} {initializer : Surface.Initializer}
    {object : ToClight.GroundObject}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (type_eq : definition.type = .named type)
    (string_ne : type ≠ "lean_string_object")
    (initializer_eq : definition.initializer = some initializer)
    (read :
      ToClight.GroundObject.ofInitializer?
          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) type initializer =
        some object) :
    ∃ identifier block,
      LP64ClightContext.context.identifier definition.name = some identifier ∧
        (ofProgram certificate.program).findSymbol identifier = some block ∧
        memory.validBlock block ∧
        (∀ item ∈ object.initializers LP64ClightContext.sourceIdentifier,
          ∀ target offset, item = .addressOf target offset →
            ∃ targetBlock, (ofProgram certificate.program).findSymbol target = some targetBlock) ∧
        InitializersCells memory (ofProgram certificate.program) block
          (object.initializers LP64ClightContext.sourceIdentifier) := by
  obtain ⟨lowered, lowering, loweredMember⟩ :=
    certificate.surfaceLoweredGlobal_mem itemMember
  obtain ⟨identifier_eq, globalVariable, definition_eq, initializers_eq, volatile_eq⟩ :=
    lp64ClightContext_lowerGlobalDefinition_groundObject type_eq string_ne initializer_eq read
      lowering
  have variableMember :
      (lowered.1, .variable globalVariable) ∈ certificate.clight.lowered.definitions := by
    rw [← definition_eq]
    exact loweredMember
  obtain ⟨block, symbol, valid, cells⟩ :=
    initialMemory_initializersCells volatile_eq
      (Program.assemble_definitionNamesNodup _ _ _ _ _ _ certificate.assemble_eq)
      (Program.assemble_loweredDefinition_mem _ _ _ _ _ _ variableMember
        certificate.assemble_eq)
      initialized
  refine ⟨lowered.1, block, identifier_eq, symbol, valid, ?_, ?_⟩
  · intro item itemMember target offset item_eq
    subst item_eq
    exact assemble_findSymbol_of_mem_lowered certificate.assemble_eq
      (ToClight.lowerTranslationUnit_addressesResolved certificate.clight.lower_eq
        variableMember (by rw [initializers_eq]; exact itemMember))
  · rw [initializers_eq] at cells
    exact cells

/--
Every global of a static object type other than `lean_string_object` whose initializer
`GroundObject.ofInitializer?` reads holds each integer and address initializer of the object at its
offset, readable (`InitializersReadback`), in the block of its symbol in the initial memory:
`Certificate.groundObject_initializersCells`, read with `InitializersCells.readback`.
-/
theorem Certificate.groundObject_initializersReadback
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
    {definition : Surface.GlobalDefinition} {type : String} {initializer : Surface.Initializer}
    {object : ToClight.GroundObject}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (type_eq : definition.type = .named type)
    (string_ne : type ≠ "lean_string_object")
    (initializer_eq : definition.initializer = some initializer)
    (read :
      ToClight.GroundObject.ofInitializer?
          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) type initializer =
        some object) :
    ∃ identifier block,
      LP64ClightContext.context.identifier definition.name = some identifier ∧
        (ofProgram certificate.program).findSymbol identifier = some block ∧
        memory.validBlock block ∧
        (∀ item ∈ object.initializers LP64ClightContext.sourceIdentifier,
          ∀ target offset, item = .addressOf target offset →
            ∃ targetBlock, (ofProgram certificate.program).findSymbol target = some targetBlock) ∧
        InitializersReadback memory (ofProgram certificate.program) block
          (object.initializers LP64ClightContext.sourceIdentifier) :=
  let ⟨identifier, block, identifier_eq, symbol, valid, addresses, cells⟩ :=
    certificate.groundObject_initializersCells initialized itemMember type_eq string_ne
      initializer_eq read
  ⟨identifier, block, identifier_eq, symbol, valid, addresses, cells.readback⟩

/--
The constructor statics of Lean 4.37 in the initial memory of an LP64 complete-program
certificate: every `lean_ctor_object` global of the translation unit whose initializer
`GroundObject.ofInitializer?` reads as the header `header` and the words `objects` of `m_objs`
has a valid block in the initial memory of the certified program, named by the identifier of its
name, that holds, readable, `m_rc` as a 32-bit integer at offset 0, the carrier of `m_cs_sz`,
`m_other` and `m_tag` as a 32-bit integer at offset 4, and word `i` of `m_objs` as a 64-bit word
at offset `8 + 8 * i`: the integer of a number (a boxed scalar, a `size_t` field or a word of the
scalar area) and the pointer to offset 0 of the block of the named static for an address.
-/
theorem Certificate.groundConstructorObject_readback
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
    {objectHeader : ToClight.ObjectHeader} {objects : List ToClight.GroundWord}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (type_eq : definition.type = .named "lean_ctor_object")
    (initializer_eq : definition.initializer = some initializer)
    (read :
      ToClight.GroundObject.ofInitializer?
          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) "lean_ctor_object"
          initializer =
        some (.constructor objectHeader objects)) :
    ∃ identifier block,
      LP64ClightContext.context.identifier definition.name = some identifier ∧
        (ofProgram certificate.program).findSymbol identifier = some block ∧
        memory.validBlock block ∧
        memory.load .int32 block 0 = some (.int (UInt32.ofNat objectHeader.referenceCount)) ∧
        memory.load .int32 block 4 = some (.int (UInt32.ofNat objectHeader.carrier)) ∧
        ∀ index (bound : index < objects.length),
          GroundWordReadback memory (ofProgram certificate.program)
            LP64ClightContext.sourceIdentifier block (8 + 8 * index) objects[index] := by
  obtain ⟨identifier, block, identifier_eq, symbol, valid, addresses, readback⟩ :=
    certificate.groundObject_initializersReadback initialized itemMember type_eq (by decide)
      initializer_eq read
  obtain ⟨referenceCount, carrier, words⟩ := readback.constructor addresses
  exact ⟨identifier, block, identifier_eq, symbol, valid, referenceCount, carrier, words⟩

/--
The ground constructor of Lean 4.37 in the initial memory of an LP64 complete-program
certificate: if the translation unit has a pointer global `l_x` whose initializer `constantWord`
reads as the address of a `lean_ctor_object` global `l_x_value` of the unit whose initializer
`GroundObject.ofInitializer?` reads as the header `header` and the words `objects`, then the
block of `l_x` holds, readable as a 64-bit word at offset `0`, the pointer to offset `0` of a
valid block that holds `m_rc` at offset 0, the carrier of the bit fields at offset 4 and word `i`
of `m_objs` at offset `8 + 8 * i` (`Certificate.groundConstructorObject_readback`).
-/
theorem Certificate.groundConstructorPointer_readback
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
    {initializer : Surface.Initializer}
    {objectHeader : ToClight.ObjectHeader} {objects : List ToClight.GroundWord}
    (pointerMember : .globalDefinition pointerDefinition ∈ certificate.surfaceUnit.items)
    (pointerType_eq : pointerDefinition.type = .pointer pointee)
    (pointerInitializer_eq : pointerDefinition.initializer = some (.expression value))
    (word :
      ToClight.constantWord (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) value =
        some (.address objectDefinition.name))
    (objectMember : .globalDefinition objectDefinition ∈ certificate.surfaceUnit.items)
    (objectType_eq : objectDefinition.type = .named "lean_ctor_object")
    (objectInitializer_eq : objectDefinition.initializer = some initializer)
    (read :
      ToClight.GroundObject.ofInitializer?
          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) "lean_ctor_object"
          initializer =
        some (.constructor objectHeader objects)) :
    ∃ identifier block target,
      LP64ClightContext.context.identifier pointerDefinition.name = some identifier ∧
        (ofProgram certificate.program).findSymbol identifier = some block ∧
        memory.load .int64 block 0 = some (.pointer target (Offset.ofInt 0)) ∧
        memory.validBlock target ∧
        memory.load .int32 target 0 = some (.int (UInt32.ofNat objectHeader.referenceCount)) ∧
        memory.load .int32 target 4 = some (.int (UInt32.ofNat objectHeader.carrier)) ∧
        ∀ index (bound : index < objects.length),
          GroundWordReadback memory (ofProgram certificate.program)
            LP64ClightContext.sourceIdentifier target (8 + 8 * index) objects[index] := by
  obtain ⟨identifier, block, target, identifier_eq, symbol, -, symbolTarget, load⟩ :=
    certificate.addressGlobal_load initialized pointerMember pointerType_eq
      pointerInitializer_eq word
  obtain ⟨objectIdentifier, objectBlock, objectIdentifier_eq, objectSymbol, valid,
      referenceCount, carrier, words⟩ :=
    certificate.groundConstructorObject_readback initialized objectMember objectType_eq
      objectInitializer_eq read
  cases objectIdentifier_eq
  rw [symbolTarget] at objectSymbol
  cases objectSymbol
  exact ⟨identifier, block, target, identifier_eq, symbol, load, valid, referenceCount, carrier,
    words⟩

end CertiLean.EmitC.Program
