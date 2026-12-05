/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.RocqExport

/-!
# The offsets of the address initializers of an exported program

The Rocq bridge maps the initializer `Clight.InitData.addressOf name offset` to CompCert's
`Init_addrof name (Ptrofs.repr offset)`, which is injective on the offsets in `[0, 2^64)`; its
theorem `program_of_lean_injective` assumes `program_in_range` of the two inputs
(`offset_in_range` and `program_in_range`, `audit/bridge/rocq/Program.v`). This
module states that condition in Lean (`Clight.InitData.OffsetInRange`,
`Clight.GlobDef.OffsetsInRange`, `Clight.ProgramInput.OffsetsInRange`), decides it
(`Clight.ProgramInput.offsetsInRange`), and proves it of every program that
`RocqExport.program?` exports (`RocqExport.program?_offsetsInRange`):

* the definitions of the CompCert helpers and of the header of `RocqExport.config` are in range
  (`ToClight.helperDefinitions_offsetsInRange`, `ToClight.inlineClosureHeader_offsetsInRange`);
* the string globals have `int8` initializers
  (`ToClight.lowerFunction_stringGlobals_offsetsInRange`);
* the global definitions that `ToClight.lowerItems` lowers under `LP64ClightContext.context` have
  `int8`, `int16`, `int32`, `int64` and `space` initializers and `addressOf` initializers at
  offset 0 (`ToClight.lp64_globalInitializer_offsetsInRange`,
  `ToClight.lowerItems_offsetsInRange`);
* the wrapper of `EntryAdapter.adaptProgram` is a function.

The statement is about the Lean value; that the Rocq term `lake exe certify --compcert` writes is
the image of that value under the bridge's translation is the transcription claim of
`audit/bridge/README.md`.
-/

namespace LeanCodegen.CompCert.V318.Clight

/-- The offset of an `addressOf` initializer is in `[0, 2^64)`; the other initializers have none. -/
def InitData.OffsetInRange : InitData → Prop
  | .addressOf _ offset => 0 ≤ offset ∧ offset < 2 ^ 64
  | _ => True

instance InitData.decidableOffsetInRange : DecidablePred InitData.OffsetInRange
  | .int8 _ | .int16 _ | .int32 _ | .int64 _ | .float32 _ | .float64 _ | .space _ => .isTrue trivial
  | .addressOf _ offset => inferInstanceAs (Decidable (0 ≤ offset ∧ offset < 2 ^ 64))

/--
An initializer that is not an `addressOf` is in range. As a `simp` lemma it proves the `int8`,
`int16`, `int32`, `int64`, `float32`, `float64` and `space` initializers in range.
-/
@[simp] theorem InitData.offsetInRange_of_ne_addressOf {item : InitData}
    (notAddress : ∀ name offset, item ≠ .addressOf name offset) : item.OffsetInRange := by
  cases item <;> first | trivial | exact absurd rfl (notAddress _ _)

/-- An `addressOf` initializer at offset 0 is in range. -/
@[simp] theorem InitData.offsetInRange_addressOf_zero (name : Ident) :
    (InitData.addressOf name 0).OffsetInRange :=
  ⟨Int.le_refl 0, by decide⟩

/--
The initializers of a global variable are in range; a function has none. This is the bridge's
`globdef_in_range` (`audit/bridge/rocq/Program.v`).
-/
def GlobDef.OffsetsInRange : GlobDef → Prop
  | .function _ => True
  | .variable globalVariable => ∀ item ∈ globalVariable.initializers, item.OffsetInRange

instance GlobDef.decidableOffsetsInRange : DecidablePred GlobDef.OffsetsInRange
  | .function _ => .isTrue trivial
  | .variable globalVariable =>
      inferInstanceAs (Decidable (∀ item ∈ globalVariable.initializers, item.OffsetInRange))

@[simp] theorem GlobDef.offsetsInRange_function (definition : Fundef) :
    (GlobDef.function definition).OffsetsInRange :=
  trivial

theorem GlobDef.offsetsInRange_variable {globalVariable : GlobVar CType} :
    (GlobDef.variable globalVariable).OffsetsInRange ↔
      ∀ item ∈ globalVariable.initializers, item.OffsetInRange :=
  Iff.rfl

/--
Every definition of `program` is in range: the Lean statement of the bridge's `program_in_range`
(`audit/bridge/rocq/Program.v`).
-/
def ProgramInput.OffsetsInRange (program : ProgramInput) : Prop :=
  ∀ definition ∈ program.definitions, definition.2.OffsetsInRange

/-- Whether every definition of `program` is in range. -/
def ProgramInput.offsetsInRange (program : ProgramInput) : Bool :=
  program.definitions.all fun definition => decide definition.2.OffsetsInRange

/-- `offsetsInRange` decides `OffsetsInRange`. -/
theorem ProgramInput.offsetsInRange_eq_true_iff (program : ProgramInput) :
    program.offsetsInRange = true ↔ program.OffsetsInRange := by
  simp only [offsetsInRange, OffsetsInRange, List.all_eq_true, decide_eq_true_eq]

end LeanCodegen.CompCert.V318.Clight

namespace LeanCodegen.EmitC.ToClight

open LeanCodegen.CompCert.V318

/-- The initializer of a word is in range: an `addressOf` has offset 0. -/
theorem GroundWord.initializer_offsetInRange (identifier : String → Clight.Ident)
    (word : GroundWord) : (word.initializer identifier).OffsetInRange := by
  cases word <;> simp [GroundWord.initializer]

/-- The initializers of a static object are in range. -/
theorem GroundObject.initializers_offsetInRange (identifier : String → Clight.Ident)
    (object : GroundObject) : ∀ item ∈ object.initializers identifier, item.OffsetInRange := by
  have padding (count : Nat) : ∀ item ∈ tailPadding count, item.OffsetInRange := by
    unfold tailPadding
    split <;> simp
  cases object <;>
    simp only [GroundObject.initializers, ObjectHeader.initializers, List.mem_append,
      List.mem_cons, List.mem_map, List.not_mem_nil, or_false, or_imp, forall_and,
      forall_exists_index, and_imp, forall_eq, forall_apply_eq_imp_iff₂,
      GroundWord.initializer_offsetInRange, Clight.InitData.offsetInRange_of_ne_addressOf,
      Clight.InitData.offsetInRange_addressOf_zero, ne_eq, reduceCtorEq, not_false_eq_true,
      implies_true,
      and_self, true_and] <;>
    exact padding _

/-- The initializers that `objectInitializer?` gives are in range. -/
theorem objectInitializer?_offsetsInRange {identifier : String → Clight.Ident}
    {definition : Surface.GlobalDefinition} {initializers : List Clight.InitData}
    (initializer_eq : objectInitializer? identifier definition = some initializers) :
    ∀ item ∈ initializers, item.OffsetInRange := by
  rcases objectInitializer?_eq_some initializer_eq with ⟨object, rfl⟩ | ⟨word, rfl⟩
  · exact object.initializers_offsetInRange identifier
  · simp [GroundWord.initializer_offsetInRange]

/-- The initializers that `groundInitializer?` gives are in range: they are `int8`. -/
theorem groundInitializer?_offsetsInRange {definition : Surface.GlobalDefinition}
    {initializers : List Clight.InitData}
    (initializer_eq : groundInitializer? definition = some initializers) :
    ∀ item ∈ initializers, item.OffsetInRange := by
  obtain ⟨-, initializer, object, -, -, rfl⟩ := groundInitializer?_eq_some.mp initializer_eq
  simp [StringObject.initializers]

/--
The global initializers of `LP64ClightContext.context` are in range: the once-cell data, the
`int8 0` of a `bool`, the bytes of a string object, and `objectInitializer?`.
-/
theorem lp64_globalInitializer_offsetsInRange {definition : Surface.GlobalDefinition}
    {initializers : List Clight.InitData}
    (initializer_eq : LP64ClightContext.context.globalInitializer definition = some initializers) :
    ∀ item ∈ initializers, item.OffsetInRange := by
  simp only [LP64ClightContext.context] at initializer_eq
  split at initializer_eq
  · rename_i once
    cases initializer_eq
    rw [OnceCellClight.initializerData_eq_of_lowerGlobalInitializer_eq_some _ _ once]
    simp [OnceCellClight.initializerData]
  · split at initializer_eq
    · cases initializer_eq
      simp
    · split at initializer_eq
      · rename_i ground
        cases initializer_eq
        exact groundInitializer?_offsetsInRange ground
      · exact objectInitializer?_offsetsInRange initializer_eq

/--
The definition that `lowerGlobalDefinition` lowers is in range when the global initializers of the
context are.
-/
theorem lowerGlobalDefinition_offsetsInRange {context : Context}
    (globalInitializer_inRange : ∀ {definition : Surface.GlobalDefinition}
      {initializers : List Clight.InitData},
      context.globalInitializer definition = some initializers →
        ∀ item ∈ initializers, item.OffsetInRange)
    {definition : Surface.GlobalDefinition} {lowered : Clight.Ident × Clight.GlobDef}
    (lowering : lowerGlobalDefinition context definition = .ok lowered) :
    lowered.2.OffsetsInRange := by
  unfold lowerGlobalDefinition at lowering
  cases identifier_eq : context.identifier definition.name with
  | none =>
      simp [identifier_eq] at lowering
  | some name =>
      cases type_eq : ofType context definition.type with
      | error error =>
          simp [identifier_eq, type_eq, bind, Except.bind] at lowering
      | ok type =>
          cases initializer_eq : definition.initializer with
          | none =>
              simp only [identifier_eq, type_eq, initializer_eq, bind, Except.bind] at lowering
              split at lowering
              · cases lowering
                simp [Clight.GlobDef.OffsetsInRange]
              · split at lowering
                · cases lowering
                  simp [Clight.GlobDef.OffsetsInRange]
                · simp at lowering
          | some initializer =>
              simp only [identifier_eq, type_eq, initializer_eq, bind, Except.bind] at lowering
              split at lowering
              · rename_i data_eq
                cases lowering
                exact Clight.GlobDef.offsetsInRange_variable.mpr (globalInitializer_inRange data_eq)
              · simp at lowering

/-- Every value that a successful `List.mapM` in `Except` returns is `f` of an element. -/
theorem exists_mem_of_mapM_eq_ok {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, mapped, y, member => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at mapped
      subst mapped
      cases member
  | head :: tail, ys, mapped, y, member => by
      rw [List.mapM_cons] at mapped
      cases headEq : f head with
      | error error => simp [headEq, bind, Except.bind] at mapped
      | ok headValue =>
          cases tailEq : tail.mapM f with
          | error error => simp [headEq, tailEq, bind, Except.bind] at mapped
          | ok tailValues =>
              simp only [headEq, tailEq, bind, Except.bind, pure, Except.pure,
                Except.ok.injEq] at mapped
              subst mapped
              rcases List.mem_cons.mp member with rfl | tailMember
              · exact ⟨head, List.mem_cons_self, headEq⟩
              · obtain ⟨x, xMember, xEq⟩ := exists_mem_of_mapM_eq_ok tailEq y tailMember
                exact ⟨x, List.mem_cons_of_mem _ xMember, xEq⟩

/-- The string globals of a lowered function are in range: their initializers are `int8`. -/
theorem lowerFunction_stringGlobals_offsetsInRange {context : Context}
    {definition : Surface.FunctionDefinition} {stringTable : StringTable}
    {lowered : LoweredFunction}
    (lowering : lowerFunction context definition stringTable = .ok lowered) :
    ∀ global ∈ lowered.stringGlobals, global.2.OffsetsInRange := by
  unfold lowerFunction at lowering
  lowering_cases lowering
  subst lowering
  intro global member
  obtain ⟨⟨value, identifier⟩, -, rfl⟩ := List.mem_map.mp member
  simp only [stringGlobal, stringGlobalDefinition, Clight.GlobDef.offsetsInRange_variable]
  intro item itemMember
  simp only [stringInitializers, List.mem_append, List.mem_map, List.mem_singleton] at itemMember
  rcases itemMember with ⟨byte, -, rfl⟩ | rfl <;> trivial

/--
The definitions and the string globals that `lowerItems` lowers are in range when the context's
global initializers are: the function declarations and definitions are functions, the global
definitions are in range by `lowerGlobalDefinition_offsetsInRange`, and the string globals by
`lowerFunction_stringGlobals_offsetsInRange`.
-/
theorem lowerItems_offsetsInRange {context : Context}
    (globalInitializer_inRange : ∀ {definition : Surface.GlobalDefinition}
      {initializers : List Clight.InitData},
      context.globalInitializer definition = some initializers →
        ∀ item ∈ initializers, item.OffsetInRange)
    (definedFunctions : List String) :
    ∀ {items : List Surface.ExternalItem} {stringTable : StringTable} {lowered : LoweredItems},
      lowerItems context definedFunctions items stringTable = .ok lowered →
        (∀ definition ∈ lowered.definitions, definition.2.OffsetsInRange) ∧
          ∀ global ∈ lowered.stringGlobals, global.2.OffsetsInRange
  | [], stringTable, lowered, lowering => by
      unfold lowerItems at lowering
      cases lowering
      simp
  | head :: tail, stringTable, lowered, lowering => by
      cases head with
      | functionDeclaration declaration =>
          unfold lowerItems at lowering
          lowering_cases lowering with loweredTail
          · subst lowering
            exact lowerItems_offsetsInRange globalInitializer_inRange definedFunctions hloweredTail
          · rename_i _ headDefinition headLowering
            subst lowering
            obtain ⟨tailDefinitions, tailGlobals⟩ :=
              lowerItems_offsetsInRange globalInitializer_inRange definedFunctions hloweredTail
            obtain ⟨identifier, function, rfl⟩ :=
              lowerFunctionDeclaration_isFunction context declaration headLowering
            refine ⟨?_, tailGlobals⟩
            intro definition member
            rcases List.mem_cons.mp member with rfl | member
            · trivial
            · exact tailDefinitions definition member
      | functionDefinition headDefinition =>
          unfold lowerItems at lowering
          lowering_cases lowering with loweredHead loweredTail
          subst lowering
          obtain ⟨tailDefinitions, tailGlobals⟩ :=
            lowerItems_offsetsInRange globalInitializer_inRange definedFunctions hloweredTail
          refine ⟨?_, ?_⟩
          · intro definition member
            rcases List.mem_cons.mp member with rfl | member
            · trivial
            · exact tailDefinitions definition member
          · intro global member
            rcases List.mem_append.mp member with member | member
            · exact lowerFunction_stringGlobals_offsetsInRange hloweredHead global member
            · exact tailGlobals global member
      | globalDefinition definition =>
          unfold lowerItems at lowering
          lowering_cases lowering with loweredHead loweredTail
          subst lowering
          obtain ⟨tailDefinitions, tailGlobals⟩ :=
            lowerItems_offsetsInRange globalInitializer_inRange definedFunctions hloweredTail
          refine ⟨?_, tailGlobals⟩
          intro member_definition member
          rcases List.mem_cons.mp member with rfl | member
          · exact lowerGlobalDefinition_offsetsInRange globalInitializer_inRange hloweredHead
          · exact tailDefinitions member_definition member
      | _ =>
          unfold lowerItems at lowering
          cases lowering

/-- Every definition of the CompCert helpers is in range: each is an external function. -/
theorem helperDefinitions_offsetsInRange {context : Context}
    {helpers : List (Clight.Ident × Clight.GlobDef)}
    (helpers_eq : Program.helperDefinitions context = .ok helpers) :
    ∀ definition ∈ helpers, definition.2.OffsetsInRange := by
  unfold Program.helperDefinitions at helpers_eq
  lowering_cases helpers_eq with types
  intro definition member
  obtain ⟨helper, -, lowered⟩ := exists_mem_of_mapM_eq_ok helpers_eq definition member
  unfold Program.lowerHelper at lowered
  lowering_cases lowered
  subst lowered
  trivial

/--
If every definition of a list is in range, so is every definition that
`Clight1.RestoreLiftedBindings.definitionsWithoutLiftedLocals` gives of it: it keeps the variables.
-/
theorem definitionsWithoutLiftedLocals_offsetsInRange
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (inRange : ∀ definition ∈ definitions, definition.2.OffsetsInRange) :
    ∀ definition ∈ Clight1.RestoreLiftedBindings.definitionsWithoutLiftedLocals definitions,
      definition.2.OffsetsInRange := by
  intro definition member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
  have := inRange original originalMember
  rcases original with ⟨identifier, _ | globalVariable⟩
  · trivial
  · exact this

/--
Every definition of the header of the inline-closure stage,
`GeneratedMain.InlineRuntimeHeaderClight.build`, is in range, for every context and every list of
imported initializers.
-/
theorem inlineClosureHeader_offsetsInRange {context : Context}
    {importedInitializers : List String} {header : Program.HeaderBoundary}
    (header_eq : GeneratedMain.InlineRuntimeHeaderClight.build context importedInitializers =
      .ok header) :
    ∀ definition ∈ header.definitions, definition.2.OffsetsInRange := by
  unfold GeneratedMain.InlineRuntimeHeaderClight.build at header_eq
  lowering_cases header_eq with onceCellIds initializationIds literalIds inlineIds
    externalDefinitions
  subst header_eq
  intro definition member
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with ((rfl | rfl | rfl | rfl | rfl | rfl) | member) | member
  any_goals trivial
  · refine definitionsWithoutLiftedLocals_offsetsInRange ?_ definition member
    simp [GeneratedMain.InlineHeaderClight.definitions, LeanObjectTagClight.definitions,
      ProjectionHeaderClight.definitions, GeneratedMain.InlineHeaderClight.inlineDefinitions]
  · obtain ⟨specification, -, lowered⟩ :=
      exists_mem_of_mapM_eq_ok hexternalDefinitions definition member
    unfold RuntimeHeaderClight.lowerExternal at lowered
    lowering_cases lowered
    subst lowered
    trivial

end LeanCodegen.EmitC.ToClight

namespace LeanCodegen.EndToEnd.RocqExport

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/--
Every program that `assembled?` assembles under `config` is in range: the CompCert helpers by
`ToClight.helperDefinitions_offsetsInRange`, the header by
`ToClight.inlineClosureHeader_offsetsInRange`, and the string globals and the definitions of the
lowered file unit by `ToClight.lowerItems_offsetsInRange`.
-/
theorem assembled?_offsetsInRange {importedInitializers : List String}
    {recording : Recording} {program : Clight.ProgramInput}
    (assembled : assembled? (config importedInitializers) recording = some program) :
    program.OffsetsInRange := by
  unfold assembled? at assembled
  split at assembled
  · rename_i header helpers evaluation header_eq helpers_eq evaluation_eq
    split at assembled
    · cases assembled
      have headerInRange := ToClight.inlineClosureHeader_offsetsInRange header_eq
      have helpersInRange := ToClight.helperDefinitions_offsetsInRange helpers_eq
      obtain ⟨items, bodies, itemsLowering, bodiesLowering, -, loweredEq⟩ :=
        ToClight.lowerTranslationUnit_eq_ok (evaluate_valid evaluation_eq).stages.lower_eq
      obtain ⟨definitionsInRange, globalsInRange⟩ :=
        ToClight.lowerItems_offsetsInRange ToClight.lp64_globalInitializer_offsetsInRange _
          itemsLowering
      intro definition member
      simp only [Program.assembled, List.mem_append] at member
      rw [loweredEq] at member
      rcases member with ((member | member) | member) | member
      · exact helpersInRange definition member
      · exact globalsInRange definition member
      · exact headerInRange definition member
      · rcases List.mem_append.mp
            ((Program.withoutRepeatedDeclarations_sublist _ _).subset member) with
          bodyMember | itemMember
        · obtain ⟨_, _, rfl⟩ := ToClight.exists_of_mem_headerDefinitions bodiesLowering bodyMember
          trivial
        · exact definitionsInRange definition itemMember
    · cases assembled
  · cases assembled

/--
Every program that `exported?` exports under `config` is in range: the wrapper is a function and
the other definitions are those of `assembled?`.
-/
theorem exported?_offsetsInRange {importedInitializers : List String}
    {recording : Recording} {program : Clight.ProgramInput}
    (exported : exported? (config importedInitializers) recording = some program) :
    program.OffsetsInRange := by
  unfold exported? at exported
  obtain ⟨assembledProgram, assembled_eq, adapted⟩ := Option.bind_eq_some_iff.mp exported
  split at adapted
  · cases adapted
    intro definition member
    simp only [EntryAdapter.adaptProgram, List.mem_cons] at member
    rcases member with rfl | member
    · trivial
    · exact assembled?_offsetsInRange assembled_eq definition member
  · cases adapted

/--
Every program that `lake exe certify --compcert` exports, `RocqExport.program?` of a recording,
has the offsets of its `addressOf` initializers in `[0, 2^64)`: the hypothesis `program_in_range`
of the bridge's `program_of_lean_injective` (`audit/bridge/rocq/Program.v`), stated in Lean.
-/
theorem program?_offsetsInRange {recording : Recording} {program : Clight.ProgramInput}
    (exported : program? recording = some program) :
    program.OffsetsInRange := by
  unfold program? at exported
  obtain ⟨initializers, -, exported⟩ := Option.bind_eq_some_iff.mp exported
  exact exported?_offsetsInRange exported

end LeanCodegen.EndToEnd.RocqExport
