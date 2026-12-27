/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.InitMem.Readback

/-!
# Initial-memory readiness of the lowered sections

The second part of the concrete CompCert `init_mem` facts of `CertiLean.Program.InitMem`:
checked Surface-C lowering produces global definitions whose initializers are ready for
CompCert's static initialization. Function declarations and definitions carry no data; the
remaining premise of a surface global (`SurfaceGlobalInitializersReady`,
`TranslationUnitGlobalInitializersReady`) follows from the static initializer law of a checked
Clight-lowering context (`ClightContextInitializersReady`, `ClightContextInitializersAligned`),
which the concrete LP64 context satisfies (`lp64ClightContext_initializersAligned`); the lowered
string-literal globals are ready unconditionally (`lowerTranslationUnit_stringGlobals_initializersReady`).
-/

@[expose] public section

/-!
## Initial-memory readiness of lowered definition sections

Function declarations and definitions are automatically ready because they
carry no variable initializer data. Surface global definitions expose the
remaining static premise explicitly, scoped to the exact translation unit
accepted by checked lowering.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
Every Surface global in one exact item list lowers to a ready Clight variable.
-/
def SurfaceGlobalInitializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (items : List Surface.ExternalItem) :
    Prop :=
  ∀ definition lowered,
    .globalDefinition definition ∈ items →
      ToClight.lowerGlobalDefinition context definition = .ok lowered →
        DefinitionInitializersReady environment lowered

/-- The readiness premise for a complete Surface-C translation unit. -/
def TranslationUnitGlobalInitializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (unit : Surface.TranslationUnit) :
    Prop :=
  SurfaceGlobalInitializersReady environment context unit.items

/-- A successfully lowered function declaration is initializer-ready. -/
theorem lowerFunctionDeclaration_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (declaration : Surface.FunctionDeclaration)
    (lowered : Clight.Ident × Clight.GlobDef)
    (lowering :
      ToClight.lowerFunctionDeclaration context declaration =
        .ok lowered) :
    DefinitionInitializersReady environment lowered := by
  obtain ⟨identifier, function, lowered_eq⟩ :=
    ToClight.lowerFunctionDeclaration_isFunction
      context declaration lowering
  subst lowered
  trivial

/--
Successful checked item lowering makes its complete definition section ready
when the exact Surface globals satisfy their static initializer obligations.
-/
theorem lowerItems_definitions_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (definedFunctions : List String)
    {items : List Surface.ExternalItem}
    {inputStringTable : ToClight.StringTable}
    {lowered : ToClight.LoweredTranslationUnit}
    (globalsReady :
      SurfaceGlobalInitializersReady environment context items)
    (lowering :
      ToClight.lowerItems context definedFunctions items inputStringTable =
        .ok lowered) :
    DefinitionsInitializersReady environment lowered.definitions := by
  induction items generalizing inputStringTable lowered with
  | nil =>
      unfold ToClight.lowerItems at lowering
      injection lowering with lowered_eq
      subst lowered
      intro entry member
      simp at member
  | cons head tail inductionHypothesis =>
      have tailGlobalsReady :
          SurfaceGlobalInitializersReady environment context tail := by
        intro definition loweredDefinition itemMember definitionLowering
        exact
          globalsReady definition loweredDefinition
            (List.mem_cons_of_mem head itemMember) definitionLowering
      cases head with
      | «include» header =>
          unfold ToClight.lowerItems at lowering
          cases lowering
      | conditional condition thenItems elseItems =>
          unfold ToClight.lowerItems at lowering
          cases lowering
      | pragma body =>
          unfold ToClight.lowerItems at lowering
          cases lowering
      | functionDeclaration declaration =>
          unfold ToClight.lowerItems at lowering
          cases tailLowering :
              ToClight.lowerItems context definedFunctions tail
                inputStringTable with
          | error error =>
              simp only [tailLowering, Bind.bind, Except.bind] at lowering
              cases lowering
          | ok loweredTail =>
              simp only [tailLowering, Bind.bind, Except.bind] at lowering
              have tailReady :=
                inductionHypothesis tailGlobalsReady tailLowering
              split at lowering
              · injection lowering with lowered_eq
                subst lowered
                exact tailReady
              · cases declarationLowering :
                    ToClight.lowerFunctionDeclaration context declaration with
                | error error =>
                    simp only [declarationLowering] at lowering
                    cases lowering
                | ok loweredDeclaration =>
                    simp only [declarationLowering,
                      Pure.pure, Except.pure] at lowering
                    injection lowering with lowered_eq
                    subst lowered
                    exact
                      definitionsInitializersReady_cons environment
                        (lowerFunctionDeclaration_initializersReady
                          environment context declaration
                            loweredDeclaration declarationLowering)
                        tailReady
      | functionDefinition definition =>
          unfold ToClight.lowerItems at lowering
          cases functionLowering :
              ToClight.lowerFunction context definition inputStringTable with
          | error error =>
              simp only [functionLowering, Bind.bind, Except.bind]
                at lowering
              cases lowering
          | ok loweredFunction =>
              cases tailLowering :
                  ToClight.lowerItems context definedFunctions tail
                    loweredFunction.stringTable with
              | error error =>
                  simp only [functionLowering, tailLowering,
                    Bind.bind, Except.bind] at lowering
                  cases lowering
              | ok loweredTail =>
                  cases identifierLookup :
                      context.identifier definition.name with
                  | none =>
                      simp only [functionLowering, tailLowering,
                        identifierLookup, Bind.bind, Except.bind]
                        at lowering
                      cases lowering
                  | some functionIdentifier =>
                      simp only [functionLowering, tailLowering,
                        identifierLookup, Bind.bind, Except.bind,
                        Pure.pure, Except.pure] at lowering
                      have tailReady :=
                        inductionHypothesis tailGlobalsReady tailLowering
                      injection lowering with lowered_eq
                      subst lowered
                      exact
                        definitionsInitializersReady_cons environment
                          (by trivial)
                          tailReady
      | globalDefinition definition =>
          unfold ToClight.lowerItems at lowering
          cases globalLowering :
              ToClight.lowerGlobalDefinition context definition with
          | error error =>
              simp only [globalLowering, Bind.bind, Except.bind]
                at lowering
              cases lowering
          | ok loweredGlobal =>
              cases tailLowering :
                  ToClight.lowerItems context definedFunctions tail
                    inputStringTable with
              | error error =>
                  simp only [globalLowering, tailLowering,
                    Bind.bind, Except.bind] at lowering
                  cases lowering
              | ok loweredTail =>
                  simp only [globalLowering, tailLowering,
                    Bind.bind, Except.bind, Pure.pure, Except.pure]
                    at lowering
                  have tailReady :=
                    inductionHypothesis tailGlobalsReady tailLowering
                  have headReady :
                      DefinitionInitializersReady
                        environment loweredGlobal :=
                    globalsReady definition loweredGlobal
                      (List.mem_cons_self) globalLowering
                  injection lowering with lowered_eq
                  subst lowered
                  exact
                    definitionsInitializersReady_cons environment
                      headReady tailReady

/--
Successful checked translation-unit lowering makes its complete ordinary
definition section ready under the exact Surface-global premise.
-/
theorem lowerTranslationUnit_definitions_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    {unit : Surface.TranslationUnit}
    {lowered : ToClight.LoweredTranslationUnit}
    (globalsReady :
      TranslationUnitGlobalInitializersReady environment context unit)
    (lowering :
      ToClight.lowerTranslationUnit context unit = .ok lowered) :
    DefinitionsInitializersReady environment lowered.definitions := by
  obtain ⟨loweredItems, bodies, itemsLowering, bodiesLowering, -, rfl⟩ :=
    ToClight.lowerTranslationUnit_eq_ok lowering
  refine definitionsInitializersReady_append environment
    (definitionsInitializersReady_of_functions environment bodies fun entry member => ?_)
    (lowerItems_definitions_initializersReady
      environment context
      (ToClight.definedFunctionNames unit.items)
      globalsReady itemsLowering)
  obtain ⟨_, _, rfl⟩ := ToClight.exists_of_mem_headerDefinitions bodiesLowering member
  exact ⟨_, rfl⟩

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Static initializer law for a checked Clight-lowering context

`ToClight.lowerGlobalDefinition` handles declarations without explicit
initializers itself: external declarations contain no data and allocated
definitions contain one `.space` item. Only the frontend callback for an
explicit initializer needs a static alignment and address-resolution law.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
Every explicit initializer data list returned by a checked lowering context is
aligned and has all static addresses resolved in the completed environment.
-/
def ClightContextInitializersReady
    (environment : Environment)
    (context : ToClight.Context) :
    Prop :=
  ∀ definition initializers,
    context.globalInitializer definition = some initializers →
      InitDataListAligned 0 initializers ∧
        InitDataAddressesResolved environment initializers

/--
Every successfully lowered Surface global is ready under the context's
explicit-initializer law.
-/
theorem lowerGlobalDefinition_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (contextReady :
      ClightContextInitializersReady environment context)
    (definition : Surface.GlobalDefinition)
    (lowered : Clight.Ident × Clight.GlobDef)
    (lowering :
      ToClight.lowerGlobalDefinition context definition = .ok lowered) :
    DefinitionInitializersReady environment lowered := by
  unfold ToClight.lowerGlobalDefinition at lowering
  cases identifierLookup : context.identifier definition.name with
  | none =>
      simp only [identifierLookup] at lowering
      cases lowering
  | some identifier =>
      cases typeLowering : ToClight.ofType context definition.type with
      | error error =>
          simp only [identifierLookup, typeLowering, Bind.bind,
            Except.bind] at lowering
          cases lowering
      | ok type =>
          cases initializer_eq : definition.initializer with
          | none =>
              simp only [identifierLookup, typeLowering, initializer_eq,
                Bind.bind, Except.bind] at lowering
              split at lowering
              · simp only [Pure.pure, Except.pure] at lowering
                injection lowering with lowered_eq
                subst lowered
                constructor
                · simp [InitDataListAligned]
                · intro resolvedIdentifier pointerOffset member
                  simp at member
              · cases size_eq : context.sizeOf type with
                | none =>
                    simp only [size_eq] at lowering
                    cases lowering
                | some size =>
                    simp only [size_eq, Pure.pure, Except.pure] at lowering
                    injection lowering with lowered_eq
                    subst lowered
                    constructor
                    · simp [InitDataListAligned, initDataAlignment]
                    · intro resolvedIdentifier pointerOffset member
                      simp at member
          | some initializer =>
              simp only [identifierLookup, typeLowering, initializer_eq,
                Bind.bind, Except.bind] at lowering
              cases data_eq : context.globalInitializer definition with
              | none =>
                  simp only [data_eq] at lowering
                  cases lowering
              | some initializers =>
                  simp only [data_eq, Pure.pure, Except.pure] at lowering
                  injection lowering with lowered_eq
                  subst lowered
                  exact
                    contextReady definition initializers data_eq

/--
The context law discharges the exact Surface-global premise for every
translation unit successfully accepted by that context.
-/
theorem translationUnitGlobalInitializersReady_of_context
    (environment : Environment)
    (context : ToClight.Context)
    (contextReady :
      ClightContextInitializersReady environment context)
    (unit : Surface.TranslationUnit) :
    TranslationUnitGlobalInitializersReady
      environment context unit := by
  intro definition lowered itemMember lowering
  exact
    lowerGlobalDefinition_initializersReady
      environment context contextReady definition lowered lowering

/--
Every explicit initializer data list returned by a lowering context is aligned at offset 0
(CompCert's `Genv.init_data_list_aligned`). Unlike `ClightContextInitializersReady`, nothing is
required of the addresses the initializers take: `ToClight.lowerTranslationUnit` checks that they
name lowered definitions.
-/
def ClightContextInitializersAligned (context : ToClight.Context) : Prop :=
  ∀ definition initializers,
    context.globalInitializer definition = some initializers →
      InitDataListAligned 0 initializers

/--
For a context whose explicit initializers are aligned, every Surface global of a successfully
lowered translation unit is ready in an environment that gives a symbol to every name of the
lowered definitions, since the addresses its initializers take name lowered definitions
(`ToClight.lowerTranslationUnit_addressesResolved`).
-/
theorem translationUnitGlobalInitializersReady_of_aligned
    (environment : Environment)
    (context : ToClight.Context)
    (contextAligned : ClightContextInitializersAligned context)
    {unit : Surface.TranslationUnit}
    {lowered : ToClight.LoweredTranslationUnit}
    (lowering : ToClight.lowerTranslationUnit context unit = .ok lowered)
    (namesResolved :
      ∀ identifier ∈ lowered.definitions.map Prod.fst,
        ∃ block, environment.findSymbol identifier = some block) :
    TranslationUnitGlobalInitializersReady environment context unit := by
  intro definition loweredGlobal itemMember globalLowering
  obtain ⟨target, targetLowering, member⟩ :=
    ToClight.lowerTranslationUnit_globalDefinition_mem context itemMember lowering
  rw [globalLowering] at targetLowering
  injection targetLowering with target_eq
  subst target
  -- The alignment, from the environment in which every identifier names block one.
  have readyEverywhere :=
    translationUnitGlobalInitializersReady_of_context
      { empty [] with symbolTable := fun _ => some .one } context
      (fun definition initializers initializer_eq =>
        ⟨contextAligned definition initializers initializer_eq,
          fun _ _ _ => ⟨.one, rfl⟩⟩)
      unit definition loweredGlobal itemMember globalLowering
  obtain ⟨name, globalDefinition⟩ := loweredGlobal
  cases globalDefinition with
  | function =>
      trivial
  | «variable» globalVariable =>
      obtain ⟨aligned, -⟩ := readyEverywhere
      exact ⟨aligned, fun identifier _ addressMember =>
        namesResolved identifier
          (ToClight.lowerTranslationUnit_addressesResolved lowering member addressMember)⟩

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Static initialization law for the concrete LP64 lowering context

The concrete generated module-initialization flags lower to one zero byte, and the ground string
statics to their bytes: data that is naturally aligned and contains no symbolic address. The
other ground statics (`ToClight.objectInitializer?`: constructor, closure, array and byte-array
objects, and the pointers to them) lower to words, addresses and bytes at the offsets of the
`lean.h` structures, which are aligned too; their addresses resolve because
`ToClight.lowerTranslationUnit` checks that they name lowered definitions.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Byte initializers satisfy CompCert's alignment condition at any offset. -/
theorem byteInitializers_aligned (bytes : List UInt8) (offset : Int) :
    InitDataListAligned offset (byteInitializers bytes) := by
  induction bytes generalizing offset with
  | nil =>
      simp [byteInitializers, InitDataListAligned]
  | cons byte bytes inductionHypothesis =>
      simp only [byteInitializers, List.map_cons, InitDataListAligned]
      constructor
      · simp [initDataAlignment]
      · simpa [byteInitializers, initDataSize] using
          inductionHypothesis (offset := offset + 1)

/-- The initializers of a ground static (`ToClight.groundInitializer?`) are its bytes. -/
theorem groundInitializer_eq_byteInitializers {definition : Surface.GlobalDefinition}
    {initializers : List Clight.InitData}
    (initializer_eq : ToClight.groundInitializer? definition = some initializers) :
    ∃ initializer object, definition.initializer = some initializer ∧
      ToClight.StringObject.ofInitializer? initializer = some object ∧
      initializers = byteInitializers object.bytes := by
  obtain ⟨_, initializer, object, definition_eq, read, rfl⟩ :=
    ToClight.groundInitializer?_eq_some.mp initializer_eq
  exact ⟨initializer, object, definition_eq, read, rfl⟩

/-- The initializers of a ground static are aligned and contain no address. -/
theorem groundInitializer_ready (environment : Environment)
    {definition : Surface.GlobalDefinition} {initializers : List Clight.InitData}
    (initializer_eq : ToClight.groundInitializer? definition = some initializers) :
    InitDataListAligned 0 initializers ∧
      InitDataAddressesResolved environment initializers := by
  obtain ⟨_, object, _, _, rfl⟩ := groundInitializer_eq_byteInitializers initializer_eq
  refine ⟨byteInitializers_aligned _ _, ?_⟩
  intro identifier pointerOffset member
  simp [byteInitializers] at member

/-- The initializer of a word of a ground static (`Init_int64` or `Init_addrof`) has alignment 8
and size 8. -/
theorem groundWordInitializer_alignment (identifier : String → Clight.Ident)
    (word : ToClight.GroundWord) :
    initDataAlignment (word.initializer identifier) = 8 ∧
      initDataSize (word.initializer identifier) = 8 := by
  cases word <;> exact ⟨rfl, rfl⟩

/-- The initializers of the words of a ground static are aligned at every multiple of 8. -/
theorem groundWordInitializers_aligned (identifier : String → Clight.Ident)
    (words : List ToClight.GroundWord) {offset : Int} (aligned : offset % 8 = 0) :
    InitDataListAligned offset (words.map (·.initializer identifier)) :=
  initDataListAligned_of_alignment_eq_eight aligned fun initializer member => by
    obtain ⟨word, -, rfl⟩ := List.mem_map.mp member
    exact groundWordInitializer_alignment identifier word

/-- The initializers of a ground constructor, closure, array or byte-array object are aligned. -/
theorem groundObjectInitializers_aligned (identifier : String → Clight.Ident)
    (object : ToClight.GroundObject) :
    InitDataListAligned 0 (object.initializers identifier) := by
  cases object with
  | constructor header objects =>
      simp only [ToClight.GroundObject.initializers, ToClight.ObjectHeader.initializers,
        List.cons_append, List.nil_append, InitDataListAligned, initDataAlignment,
        initDataSize]
      exact ⟨by decide, by decide, groundWordInitializers_aligned identifier objects (by decide)⟩
  | closure header function arity fixed objects =>
      simp only [ToClight.GroundObject.initializers, ToClight.ObjectHeader.initializers,
        List.cons_append, List.nil_append, InitDataListAligned, initDataAlignment,
        initDataSize]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        groundWordInitializers_aligned identifier objects (by decide)⟩
  | array header size capacity elements =>
      simp only [ToClight.GroundObject.initializers, ToClight.ObjectHeader.initializers,
        List.cons_append, List.nil_append, InitDataListAligned, initDataAlignment,
        initDataSize]
      exact ⟨by decide, by decide, by decide, by decide,
        groundWordInitializers_aligned identifier elements (by decide)⟩
  | byteArray header size capacity bytes =>
      simp only [ToClight.GroundObject.initializers, ToClight.ObjectHeader.initializers,
        List.cons_append, List.nil_append, InitDataListAligned, initDataAlignment,
        initDataSize]
      refine ⟨by decide, by decide, by decide, by decide,
        initDataListAligned_of_alignment_eq_one fun initializer member => ?_⟩
      rcases List.mem_append.mp member with byteMember | paddingMember
      · obtain ⟨byte, -, rfl⟩ := List.mem_map.mp byteMember
        rfl
      · unfold ToClight.tailPadding at paddingMember
        split at paddingMember
        · cases paddingMember
        · rw [List.mem_singleton] at paddingMember
          subst initializer
          rfl

/-- The initializers of a ground static other than a string (`ToClight.objectInitializer?`) are
aligned. -/
theorem objectInitializer_aligned {identifier : String → Clight.Ident}
    {definition : Surface.GlobalDefinition} {initializers : List Clight.InitData}
    (initializer_eq : ToClight.objectInitializer? identifier definition = some initializers) :
    InitDataListAligned 0 initializers := by
  rcases ToClight.objectInitializer?_eq_some initializer_eq with ⟨object, rfl⟩ | ⟨word, rfl⟩
  · exact groundObjectInitializers_aligned identifier object
  · exact ⟨by rw [(groundWordInitializer_alignment identifier word).1]; rfl, trivial⟩

/-- Every explicit initializer accepted by the concrete LP64 context is aligned. -/
theorem lp64ClightContext_initializersAligned :
    ClightContextInitializersAligned LP64ClightContext.context := by
  intro definition initializers initializer_eq
  rw [LP64ClightContext.globalInitializer_eq] at initializer_eq
  cases onceCell_eq :
      OnceCellClight.lowerGlobalInitializer definition with
  | some onceCellInitializers =>
      simp only [onceCell_eq] at initializer_eq
      injection initializer_eq with initializers_eq
      subst initializers
      rw [OnceCellClight.initializerData_eq_of_lowerGlobalInitializer_eq_some
        definition onceCellInitializers onceCell_eq]
      simp [OnceCellClight.initializerData,
        InitDataListAligned, initDataAlignment, initDataSize]
  | none =>
      simp only [onceCell_eq] at initializer_eq
      split at initializer_eq
      · injection initializer_eq with initializers_eq
        subst initializers
        exact ⟨rfl, trivial⟩
      · split at initializer_eq
        · next groundInitializers ground_eq =>
            injection initializer_eq with initializers_eq
            subst initializers
            exact (groundInitializer_ready (empty []) ground_eq).1
        · exact objectInitializer_aligned initializer_eq

/--
For every `lean_string_object` definition whose initializer `StringObject.ofInitializer?` reads
(the initialized flexible array member of a ground string static), the concrete LP64 context gives
the byte initializers of `StringObject.bytes`, and storing them at `offset` of `block` writes
exactly those bytes there: the bytes its C initializer denotes under GNU C, with `m_data` sized
to its literal.
-/
theorem lp64ClightContext_groundStringObject
    {definition : Surface.GlobalDefinition} {initializer : Surface.Initializer}
    {object : ToClight.StringObject}
    (type_eq : definition.type = .named "lean_string_object")
    (initializer_eq : definition.initializer = some initializer)
    (read : ToClight.StringObject.ofInitializer? initializer = some object) :
    LP64ClightContext.context.globalInitializer definition =
        some (byteInitializers object.bytes) ∧
      ∀ {environment : Environment} {memory stored : Memory.State} {block : Block}
        {offset : Int},
        storeInitDataList environment block memory offset (byteInitializers object.bytes) =
            some stored →
          stored.contents block =
            Memory.setCells (Memory.injectBytes object.bytes) offset (memory.contents block) := by
  refine ⟨?_, fun storedEquation => storeInitDataList_byteInitializers_contents storedEquation⟩
  have onceCell : OnceCellClight.lowerGlobalInitializer definition = none := by
    unfold OnceCellClight.lowerGlobalInitializer
    rw [initializer_eq, type_eq]
    cases initializer with
    | expression value => simp [ToClight.StringObject.ofInitializer?] at read
    | _ => rfl
  have ground :
      ToClight.groundInitializer? definition = some (byteInitializers object.bytes) :=
    ToClight.groundInitializer?_eq_some.mpr
      ⟨type_eq, initializer, object, initializer_eq, read, rfl⟩
  rw [LP64ClightContext.globalInitializer_eq, onceCell, type_eq, ground]

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Initial-memory readiness of lowered string sections

Successful checked lowering constructs every string-literal definition through
`ToClight.stringGlobal`. This module transports the unconditional readiness of
those exact globals through function, item-list, and translation-unit lowering.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Every string global emitted by one successfully lowered function is ready. -/
theorem lowerFunction_stringGlobals_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (definition : Surface.FunctionDefinition)
    (inputStringTable : ToClight.StringTable)
    (lowered : ToClight.LoweredFunction)
    (lowering :
      ToClight.lowerFunction context definition inputStringTable =
        .ok lowered) :
    DefinitionsInitializersReady environment lowered.stringGlobals := by
  obtain ⟨certificate⟩ :=
    ToClight.FunctionRegistryCertificate.ofLowering lowering
  rw [certificate.stringGlobals]
  exact
    stringGlobalList_initializersReady
      environment context certificate.finalState.newStrings.reverse

/--
Every string global accumulated by successful item-list lowering is ready.
-/
theorem lowerItems_stringGlobals_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (definedFunctions : List String)
    {items : List Surface.ExternalItem}
    {inputStringTable : ToClight.StringTable}
    {lowered : ToClight.LoweredTranslationUnit}
    (lowering :
      ToClight.lowerItems context definedFunctions items inputStringTable =
        .ok lowered) :
    DefinitionsInitializersReady environment lowered.stringGlobals := by
  induction items generalizing inputStringTable lowered with
  | nil =>
      unfold ToClight.lowerItems at lowering
      injection lowering with lowered_eq
      subst lowered
      intro entry member
      simp at member
  | cons head tail inductionHypothesis =>
      cases head with
      | «include» header =>
          unfold ToClight.lowerItems at lowering
          cases lowering
      | conditional condition thenItems elseItems =>
          unfold ToClight.lowerItems at lowering
          cases lowering
      | pragma body =>
          unfold ToClight.lowerItems at lowering
          cases lowering
      | functionDeclaration declaration =>
          unfold ToClight.lowerItems at lowering
          cases tailLowering :
              ToClight.lowerItems context definedFunctions tail
                inputStringTable with
          | error error =>
              simp only [tailLowering, Bind.bind, Except.bind] at lowering
              cases lowering
          | ok loweredTail =>
              simp only [tailLowering, Bind.bind, Except.bind] at lowering
              split at lowering
              · injection lowering with lowered_eq
                subst lowered
                exact inductionHypothesis tailLowering
              · cases declarationLowering :
                    ToClight.lowerFunctionDeclaration context declaration with
                | error error =>
                    simp only [declarationLowering] at lowering
                    cases lowering
                | ok loweredDeclaration =>
                    simp only [declarationLowering,
                      Pure.pure, Except.pure] at lowering
                    have tailReady :=
                      inductionHypothesis tailLowering
                    injection lowering with lowered_eq
                    subst lowered
                    exact tailReady
      | functionDefinition definition =>
          unfold ToClight.lowerItems at lowering
          cases functionLowering :
              ToClight.lowerFunction context definition inputStringTable with
          | error error =>
              simp only [functionLowering, Bind.bind, Except.bind]
                at lowering
              cases lowering
          | ok loweredFunction =>
              cases tailLowering :
                  ToClight.lowerItems context definedFunctions tail
                    loweredFunction.stringTable with
              | error error =>
                  simp only [functionLowering, tailLowering,
                    Bind.bind, Except.bind] at lowering
                  cases lowering
              | ok loweredTail =>
                  cases identifierLookup :
                      context.identifier definition.name with
                  | none =>
                      simp only [functionLowering, tailLowering,
                        identifierLookup, Bind.bind, Except.bind]
                        at lowering
                      cases lowering
                  | some functionIdentifier =>
                      simp only [functionLowering, tailLowering,
                        identifierLookup, Bind.bind, Except.bind,
                        Pure.pure, Except.pure] at lowering
                      injection lowering with lowered_eq
                      subst lowered
                      exact
                        definitionsInitializersReady_append environment
                          (lowerFunction_stringGlobals_initializersReady
                            environment context definition inputStringTable
                              loweredFunction functionLowering)
                          (inductionHypothesis tailLowering)
      | globalDefinition definition =>
          unfold ToClight.lowerItems at lowering
          cases globalLowering :
              ToClight.lowerGlobalDefinition context definition with
          | error error =>
              simp only [globalLowering, Bind.bind, Except.bind]
                at lowering
              cases lowering
          | ok loweredGlobal =>
              cases tailLowering :
                  ToClight.lowerItems context definedFunctions tail
                    inputStringTable with
              | error error =>
                  simp only [globalLowering, tailLowering,
                    Bind.bind, Except.bind] at lowering
                  cases lowering
              | ok loweredTail =>
                  simp only [globalLowering, tailLowering,
                    Bind.bind, Except.bind, Pure.pure, Except.pure]
                    at lowering
                  have tailReady :=
                    inductionHypothesis tailLowering
                  injection lowering with lowered_eq
                  subst lowered
                  exact tailReady

/--
Every string global in a successfully lowered complete translation unit is
ready in every completed global environment.
-/
theorem lowerTranslationUnit_stringGlobals_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    {unit : Surface.TranslationUnit}
    {lowered : ToClight.LoweredTranslationUnit}
    (lowering :
      ToClight.lowerTranslationUnit context unit = .ok lowered) :
    DefinitionsInitializersReady environment lowered.stringGlobals := by
  obtain ⟨loweredItems, _bodies, itemsLowering, -, -, rfl⟩ :=
    ToClight.lowerTranslationUnit_eq_ok lowering
  exact
    lowerItems_stringGlobals_initializersReady (lowered := loweredItems)
      environment context
      (ToClight.definedFunctionNames unit.items)
      itemsLowering

end CertiLean.CompCert.V318.Concrete.Global
