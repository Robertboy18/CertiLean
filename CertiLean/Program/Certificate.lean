/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Assemble
public import CertiLean.Program.ModuleInitializer
public import CertiLean.Program.Unit
public import CertiLean.ToClight.Strings

/-!
# The complete-program certificate

Global lookup in the assembled generated program and the certificate that ties it to the
checked lowering. Program global-environment laws give function dereference, resolution
of function members with or without locals, and a `ProgramGlobalEnvironment`, also from
successful assembly. `AssembledFunctionResolution` records the checked lowering of one
emitted C function with its membership in the program and its concrete CompCert lookup.

`Certificate` combines a complete Clight certificate, the string-global order, a
successful `Program.assemble` and a program that the assembled file is linked into, and
`Certificate.sound` yields `HasAssembledProgram`. From a certificate the module
projects duplicate-free definition names, the program `main`, and the membership of
header, lowered and assembled functions and globals. What the program has at the name of a function
that the file only declares is a function of the declared type (`Certificate.declaredFunction_mem`).
`AssembledFunctionDeclarationResolution` resolves
external declarations, and `AssembledFunctionRegistryResolution` resolves emitted
functions while keeping them linked to the final string table.
-/

@[expose] public section

namespace CertiLean.EmitC.LeanObjectTagClight

open CertiLean.CompCert.V318

open CertiLean.EmitC

/-- Under the laws, dereferencing offset zero of any block at the Clight type of an internal function `function`
gives the pointer to offset zero of that block (`fundefDereference` at `.internal function`). -/
theorem ProgramGlobalEnvironmentLaws.functionDereference
    {model : ClightSemantics.Model}
    {program : Clight.ProgramInput}
    {memory : model.Memory}
    (laws : ProgramGlobalEnvironmentLaws model program memory)
    (function : Clight.Function)
    (block : model.Block) :
    model.dereference
      (ClightSemantics.functionType function)
      memory block model.zeroOffset model.fullBitfield
      (model.pointerValue block model.zeroOffset) := by
  simpa [ClightSemantics.fundefType] using
    laws.fundefDereference (.internal function) block

/-- The global environment of `program` that the laws give when its definition names are duplicate-free. For any
local environment that does not bind the identifier, an internal function definition of `program` resolves at its
Clight type through `internalDefinitionResolution`, and any function definition resolves through
`resolveFunctionMember`. -/
def ProgramGlobalEnvironmentLaws.toProgramGlobalEnvironment
    {model : ClightSemantics.Model}
    {program : Clight.ProgramInput}
    {memory : model.Memory}
    (laws : ProgramGlobalEnvironmentLaws model program memory)
    (definitionNamesNodup :
      (program.definitions.map Prod.fst).Nodup) :
    ProgramGlobalEnvironment model program memory where
  resolveInternal locals identifier type function localAbsent
      functionType definitionMember := by
    let resolution :=
      laws.internalDefinitionResolution definitionNamesNodup
        identifier function definitionMember
    exact
      { block := resolution.block
        value := model.pointerValue resolution.block model.zeroOffset
        localAbsent := localAbsent
        symbol := resolution.symbol
        dereference := by
          rw [← functionType]
          exact laws.functionDereference function resolution.block
        findFunction := by
          rw [laws.findFunctionAtZero, resolution.functionPointer] }
  resolveFunction locals _identifier _function localAbsent
      definitionMember :=
    laws.resolveFunctionMember definitionNamesNodup definitionMember
      locals localAbsent

/--
Successful checked assembly supplies the duplicate-free definition invariant
needed by concrete CompCert global lookup.
-/
def ProgramGlobalEnvironmentLaws.toProgramGlobalEnvironmentOfAssembly
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {lowered : ToClight.LoweredTranslationUnit}
    {strings : Program.StringGlobalOrder lowered.stringGlobals}
    {main : Clight.Ident}
    {program : Clight.ProgramInput}
    (laws : ProgramGlobalEnvironmentLaws model program memory)
    (assembled :
      Program.assemble context header lowered strings main =
        .ok program) :
    ProgramGlobalEnvironment model program memory :=
  laws.toProgramGlobalEnvironment
    (Program.assemble_definitionNamesNodup
      context header lowered strings main program assembled)

/--
The occurrence-specific checked lowering of one emitted C function, together
with its membership in the assembled program and its concrete CompCert global
lookup.
-/
structure AssembledFunctionResolution
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (definition : Surface.FunctionDefinition)
    (definitions : List (Clight.Ident × Clight.GlobDef)) : Type where
  identifier : Clight.Ident
  inputStringTable : ToClight.StringTable
  loweredFunction : ToClight.LoweredFunction
  identifier_eq :
    context.identifier definition.name = some identifier
  lowering_eq :
    ToClight.lowerFunction context definition inputStringTable =
      .ok loweredFunction
  definitionMember :
    (identifier,
      .function (.internal loweredFunction.function)) ∈ definitions
  resolution :
    InternalDefinitionResolution
      model identifier loweredFunction.function

end CertiLean.EmitC.LeanObjectTagClight

namespace CertiLean.EmitC.Program

open Lean

open Lean.Compiler.LCNF

open CertiLean.CompCert.V318

open CertiLean.EmitC

private theorem lowerM_mapM_length
    {α β : Type}
    (function : α → ToClight.LowerM β) :
    ∀ {inputs : List α}
      {outputs : List β}
      {initialState finalState : ToClight.State},
      (inputs.mapM function).run initialState =
          .ok (outputs, finalState) →
        outputs.length = inputs.length := by
  intro inputs outputs initialState finalState lowered
  exact Readiness.mapM_run_ok_induction (function := function)
    (motive := fun inputs _ outputs _ => outputs.length = inputs.length) (fun _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ (length_eq : List.length _ = List.length _) => by simp [length_eq]) lowered

/--
Successful whole-function lowering preserves the number of source
parameters. This exposes the process-entry calling convention without
depending on the generated parameter atoms.
-/
theorem lowerFunction_parameterCount
    {context : ToClight.Context}
    {definition : Surface.FunctionDefinition}
    {stringTable : ToClight.StringTable}
    {lowered : ToClight.LoweredFunction}
    (lowering :
      ToClight.lowerFunction context definition stringTable =
        .ok lowered) :
    lowered.function.parameters.length =
      definition.parameters.length := by
  lowering_cases lowering [ToClight.lowerFunction]
    with ⟨parameters, parameterState⟩ ⟨body, finalState⟩ result
  subst lowering
  exact lowerM_mapM_length (ToClight.addParameter context) hparameters

/--
Successful whole-function lowering preserves the exact checked Clight
function type, independently of the identifiers allocated to parameters.
-/
theorem lowerFunction_functionType
    {context : ToClight.Context}
    {definition : Surface.FunctionDefinition}
    {stringTable : ToClight.StringTable}
    {lowered : ToClight.LoweredFunction}
    {arguments : List Clight.CType}
    {result : Clight.CType}
    (arguments_eq :
      definition.parameters.mapM (fun parameter =>
        ToClight.ofType context parameter.type) =
          .ok arguments)
    (result_eq :
      ToClight.ofType context definition.result = .ok result)
    (lowering :
      ToClight.lowerFunction context definition stringTable =
        .ok lowered) :
    ClightSemantics.functionType lowered.function =
      .function arguments result Clight.defaultCallingConvention := by
  lowering_cases lowering [ToClight.lowerFunction, result_eq]
    with ⟨parameters, parameterState⟩ ⟨body, finalState⟩
  have parameterTypes :
      parameters.map Prod.snd = arguments :=
    ToClight.lowerParameters_result_types arguments_eq hparameters
  subst lowering
  simp [ClightSemantics.functionType, parameterTypes]

/--
A successful checked lowering and CompCert-program assembly `unit` of the complete
generated C translation unit, and a program that this file is linked into (`links`).

Every theorem about the certified program `program` holds in all such programs
(`Clight.ProgramInput.LinksInto`): other files may define the functions and constants that this one
only declares, except those of its header (`keepsHeader`), and the program may have other bodies for
the functions `own`, which are the initializers of the module at most (`ordinary`).
`Certificate.ofUnit` is the case of the file itself.
-/
structure Certificate
    (moduleName : Name)
    (declarationNames : Array Name)
    (output : String)
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (main : Clight.Ident) where
  clight :
    Clight.Certificate
      moduleName declarationNames output resolved runtime context
  strings :
    Program.StringGlobalOrder clight.lowered.stringGlobals
  unit : Clight.ProgramInput
  assemble_eq :
    Program.assemble context header clight.lowered strings main =
      .ok unit
  program : Clight.ProgramInput
  own : Clight.Function → Bool
  ordinary :
    ∀ {definition : Surface.FunctionDefinition} {stringTable : ToClight.StringTable}
      {lowered : ToClight.LoweredFunction}, ¬ definition.InitializesModule →
        ToClight.lowerFunction context definition stringTable = .ok lowered →
          own lowered.function = false
  links : unit.LinksInto program own
  keepsHeader : ∀ definition ∈ header.definitions, definition ∈ program.definitions

/-- The certificate of an assembled file in the file itself. -/
@[reducible]
def Certificate.ofUnit
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
    (clight : Clight.Certificate moduleName declarationNames output resolved runtime context)
    (strings : Program.StringGlobalOrder clight.lowered.stringGlobals)
    (unit : Clight.ProgramInput)
    (assemble_eq :
      Program.assemble context header clight.lowered strings main = .ok unit) :
    Certificate moduleName declarationNames output resolved runtime context header main where
  clight := clight
  strings := strings
  unit := unit
  assemble_eq := assemble_eq
  program := unit
  own _ := false
  ordinary _ _ := rfl
  links := .refl (Program.assemble_definitionNamesNodup _ _ _ _ _ _ assemble_eq)
  keepsHeader _ member := Program.assemble_headerDefinition_mem _ _ _ _ _ _ member assemble_eq

/--
The exact combined Surface-C translation unit lowered by a complete-program
certificate.
-/
def Certificate.surfaceUnit
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main) :
    Surface.TranslationUnit :=
  certificate.clight.sections.withFunctionSection
    certificate.clight.source.envelope.functionSection.unit
    context.target.charSignedness

/-- There is a Clight certificate `Clight.Certificate` for `output` and an order of its lowered string globals for
which `Program.assemble context header` of the lowered unit, with entry `main`, returns a program. -/
def HasAssembledProgram
    (moduleName : Name)
    (declarationNames : Array Name)
    (output : String)
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (main : Clight.Ident) : Prop :=
  ∃ certified :
      Clight.Certificate
        moduleName declarationNames output resolved runtime context,
    ∃ strings : Program.StringGlobalOrder certified.lowered.stringGlobals,
      ∃ program,
        Program.assemble context header certified.lowered strings main =
          .ok program

/-- The definition names of the certified program are duplicate-free. -/
theorem Certificate.definitionNamesNodup
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main) :
    (certificate.program.definitions.map Prod.fst).Nodup :=
  certificate.links.nodup

/-- The `main` of the certified program is the supplied `main`. -/
theorem Certificate.programMain_eq
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main) :
    certificate.program.main = main :=
  certificate.links.main.trans <| Program.assemble_main_eq
    context header certificate.clight.lowered certificate.strings
      main certificate.unit certificate.assemble_eq

/-- The composite types of the certified program are those of the header. -/
theorem Certificate.compositeTypes_eq
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime context header main) :
    certificate.program.compositeTypes = header.compositeTypes :=
  certificate.links.compositeTypes.trans <|
    Program.assemble_compositeTypes_eq _ _ _ _ _ _ certificate.assemble_eq

/-- What the certified program has at the name of a definition that the checked lowering produces:
the definition itself, or the one that resolves it when it is a declaration, or another initializer
of the module for one (`Clight.GlobDef.LinksTo`). -/
theorem Certificate.loweredDefinition_links
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime context header main)
    {definition : Clight.Ident × Clight.GlobDef}
    (member : definition ∈ certificate.clight.lowered.definitions) :
    ∃ resolved, (definition.1, resolved) ∈ certificate.program.definitions ∧
      definition.2.LinksTo certificate.own resolved :=
  certificate.links.definitions _ <|
    Program.assemble_loweredDefinition_mem _ _ _ _ _ _ member certificate.assemble_eq

/-- Every definition that the checked lowering produces and that is neither a declaration nor an
initializer of the module (`final`) is one of the certified program. -/
theorem Certificate.loweredDefinition_mem
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime context header main)
    {definition : Clight.Ident × Clight.GlobDef}
    (member : definition ∈ certificate.clight.lowered.definitions)
    (final : definition.2.isFinal certificate.own = true) :
    definition ∈ certificate.program.definitions :=
  certificate.links.mem_of_isFinal
    (Program.assemble_loweredDefinition_mem _ _ _ _ _ _ member certificate.assemble_eq) final

/--
Checked assembly preserves every definition supplied by the reconstructed
preprocessed-header boundary.
-/
theorem Certificate.headerDefinition_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {definition : Clight.Ident × Clight.GlobDef}
    (member : definition ∈ header.definitions) :
    definition ∈ certificate.program.definitions :=
  certificate.keepsHeader _ member

/--
Any Surface-C function in the combined checked unit has an
occurrence-specific lowering in the complete Clight definition list.
-/
theorem Certificate.surfaceLoweredFunction_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {definition : Surface.FunctionDefinition}
    (itemMember :
      .functionDefinition definition ∈
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items) :
    ToClight.LoweredFunctionDefinitionMember
      context definition certificate.clight.lowered.definitions :=
  ToClight.lowerTranslationUnit_functionDefinition_mem
    context itemMember certificate.clight.lower_eq

/--
Any Surface-C function in the combined checked unit retains the same exact
lowering together with preservation of its output string table into the
complete translation unit.
-/
theorem Certificate.surfaceLoweredFunctionRegistry_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {definition : Surface.FunctionDefinition}
    (itemMember :
      .functionDefinition definition ∈
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items) :
    ToClight.LoweredFunctionRegistryMember context definition
      certificate.clight.lowered.definitions
      certificate.clight.lowered.stringTable :=
  ToClight.lowerTranslationUnit_functionRegistry_mem
    itemMember certificate.clight.lower_eq

/--
Any Surface-C global in the combined checked unit has its exact occurrence in
the complete Clight definition list.
-/
theorem Certificate.surfaceLoweredGlobal_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {definition : Surface.GlobalDefinition}
    (itemMember :
      .globalDefinition definition ∈
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items) :
    ToClight.LoweredGlobalDefinitionMember
      context definition certificate.clight.lowered.definitions :=
  ToClight.lowerTranslationUnit_globalDefinition_mem
    context itemMember certificate.clight.lower_eq

/--
Any unshadowed Surface-C function declaration in the combined checked unit
has an exact external-function occurrence in the complete Clight definition
list.
-/
theorem Certificate.surfaceLoweredFunctionDeclaration_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {declaration : Surface.FunctionDeclaration}
    (itemMember :
      .functionDeclaration declaration ∈
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items)
    (notDefined :
      (ToClight.definedFunctionNames
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items).contains
          declaration.name = false) :
    ToClight.LoweredFunctionDeclarationMember
      context declaration certificate.clight.lowered.definitions :=
  ToClight.lowerTranslationUnit_functionDeclaration_mem
    context itemMember notDefined certificate.clight.lower_eq

/--
Checked assembly preserves every function definition from the complete generated-C translation unit
in the assembled file.
-/
theorem Certificate.unitFunction_mem
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime context header main)
    {definition : Surface.FunctionDefinition}
    (itemMember :
      .functionDefinition definition ∈
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items) :
    ToClight.LoweredFunctionDefinitionMember
      context definition certificate.unit.definitions := by
  obtain ⟨identifier, inputStringTable, loweredFunction, identifier_eq, lowering_eq, member⟩ :=
    certificate.surfaceLoweredFunction_mem itemMember
  exact ⟨identifier, inputStringTable, loweredFunction, identifier_eq, lowering_eq,
    Program.assemble_loweredDefinition_mem _ _ _ _ _ _ member certificate.assemble_eq⟩

/--
Checked assembly preserves every function definition from the complete
generated-C translation unit that is not an initializer of the module.
-/
theorem Certificate.surfaceAssembledFunction_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {definition : Surface.FunctionDefinition}
    (itemMember :
      .functionDefinition definition ∈
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items)
    (ordinary : ¬ definition.InitializesModule) :
    ToClight.LoweredFunctionDefinitionMember
      context definition certificate.program.definitions := by
  obtain ⟨identifier, inputStringTable, loweredFunction,
      identifier_eq, lowering_eq, member⟩ :=
    certificate.surfaceLoweredFunction_mem itemMember
  exact
    ⟨identifier, inputStringTable, loweredFunction,
      identifier_eq, lowering_eq,
      certificate.loweredDefinition_mem member
        (Clight.GlobDef.isFinal_internal (certificate.ordinary ordinary lowering_eq))⟩

/--
Checked assembly retains the exact registry-aware function occurrence, except of an initializer of
the module, while preserving its link to the complete translation unit's final string table.
-/
theorem Certificate.surfaceAssembledFunctionRegistry_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {definition : Surface.FunctionDefinition}
    (itemMember :
      .functionDefinition definition ∈
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items)
    (ordinary : ¬ definition.InitializesModule) :
    ToClight.LoweredFunctionRegistryMember context definition
      certificate.program.definitions
      certificate.clight.lowered.stringTable := by
  obtain ⟨identifier, inputStringTable, loweredFunction,
      identifier_eq, lowering_eq, definitionMember,
      finalStringEntryMember⟩ :=
    certificate.surfaceLoweredFunctionRegistry_mem itemMember
  exact
    ⟨identifier, inputStringTable, loweredFunction,
      identifier_eq, lowering_eq,
      certificate.loweredDefinition_mem definitionMember
        (Clight.GlobDef.isFinal_internal (certificate.ordinary ordinary lowering_eq)),
      finalStringEntryMember⟩

/--
Checked assembly preserves every global definition from the complete
generated-C translation unit in the assembled file.
-/
theorem Certificate.surfaceAssembledGlobal_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {definition : Surface.GlobalDefinition}
    (itemMember :
      .globalDefinition definition ∈
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items) :
    ToClight.LoweredGlobalDefinitionMember
      context definition certificate.unit.definitions := by
  obtain ⟨loweredDefinition, lowering_eq, member⟩ :=
    certificate.surfaceLoweredGlobal_mem itemMember
  exact
    ⟨loweredDefinition, lowering_eq,
      Program.assemble_loweredDefinition_mem _ _ _ _ _ _ member certificate.assemble_eq⟩

/--
Checked assembly preserves every unshadowed function declaration from the
complete generated-C translation unit in the assembled file as an exact external Clight function.
-/
theorem Certificate.surfaceAssembledFunctionDeclaration_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {declaration : Surface.FunctionDeclaration}
    (itemMember :
      .functionDeclaration declaration ∈
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items)
    (notDefined :
      (ToClight.definedFunctionNames
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items).contains
          declaration.name = false) :
    ToClight.LoweredFunctionDeclarationMember
      context declaration certificate.unit.definitions := by
  obtain ⟨loweredDefinition, lowering_eq, member⟩ :=
    certificate.surfaceLoweredFunctionDeclaration_mem
      itemMember notDefined
  exact
    ⟨loweredDefinition, lowering_eq,
      Program.assemble_loweredDefinition_mem _ _ _ _ _ _ member certificate.assemble_eq⟩

/--
**What the certified program has at the name of a function that the file only declares**: a function
of the declared type, which is the declaration itself or the definition that another file of the
program gives.
-/
theorem Certificate.declaredFunction_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {declaration : Surface.FunctionDeclaration}
    (itemMember :
      .functionDeclaration declaration ∈
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items)
    (notDefined :
      (ToClight.definedFunctionNames
        (certificate.clight.sections.withFunctionSection
          certificate.clight.source.envelope.functionSection.unit
          context.target.charSignedness).items).contains
          declaration.name = false) :
    ∃ identifier declared function,
      ToClight.lowerFunctionDeclaration context declaration = .ok (identifier, .function declared) ∧
        (identifier, .function function) ∈ certificate.program.definitions ∧
        ClightSemantics.fundefType function = ClightSemantics.fundefType declared := by
  obtain ⟨loweredDefinition, lowering_eq, member⟩ :=
    certificate.surfaceLoweredFunctionDeclaration_mem itemMember notDefined
  obtain ⟨identifier, declared, rfl⟩ :=
    ToClight.lowerFunctionDeclaration_isFunction context declaration lowering_eq
  obtain ⟨_, defined, links⟩ := certificate.loweredDefinition_links member
  obtain ⟨function, rfl, typed⟩ := links.fundefType
  exact ⟨identifier, declared, function, lowering_eq, defined, typed⟩

/--
One exact external-function declaration selected from the final assembled
program and resolved through the concrete CompCert global environment.
-/
structure AssembledFunctionDeclarationResolution
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (declaration : Surface.FunctionDeclaration)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (memory : model.Memory) : Type where
  identifier : Clight.Ident
  function : Clight.Fundef
  lowering_eq :
    ToClight.lowerFunctionDeclaration context declaration =
      .ok (identifier, .function function)
  definitionMember :
    (identifier, .function function) ∈ definitions
  resolution :
    LeanObjectTagClight.ProgramFundefResolution
      model memory identifier function

/--
Successful declaration lowering fixes both the selected identifier and the
Clight function type once the source identifier and source types are known.
-/
theorem AssembledFunctionDeclarationResolution.callShape
    {model : ClightSemantics.Model}
    {context : ToClight.Context}
    {declaration : Surface.FunctionDeclaration}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    {memory : model.Memory}
    (resolution :
      AssembledFunctionDeclarationResolution model context declaration
        definitions memory)
    {identifier : Clight.Ident}
    {arguments : List Clight.CType}
    {result : Clight.CType}
    (identifier_eq :
      context.identifier declaration.name = some identifier)
    (arguments_eq :
      declaration.parameters.mapM (fun parameter =>
        ToClight.ofType context parameter.type) =
          .ok arguments)
    (result_eq :
      ToClight.ofType context declaration.result = .ok result) :
    resolution.identifier = identifier ∧
      ClightSemantics.fundefType resolution.function =
        .function arguments result
          (ToClight.declarationCallingConvention declaration) := by
  exact ToClight.lowerFunctionDeclaration_callShape resolution.lowering_eq identifier_eq arguments_eq result_eq

/--
Successful lowering of an assembled internal function fixes both the selected
identifier and its exact Clight function type.
-/
theorem LeanObjectTagClight.AssembledFunctionResolution.callShape
    {model : ClightSemantics.Model}
    {context : ToClight.Context}
    {definition : Surface.FunctionDefinition}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (resolution :
      LeanObjectTagClight.AssembledFunctionResolution model context
        definition definitions)
    {identifier : Clight.Ident}
    {arguments : List Clight.CType}
    {result : Clight.CType}
    (identifier_eq :
      context.identifier definition.name = some identifier)
    (arguments_eq :
      definition.parameters.mapM (fun parameter =>
        ToClight.ofType context parameter.type) =
          .ok arguments)
    (result_eq :
      ToClight.ofType context definition.result = .ok result) :
    resolution.identifier = identifier ∧
      ClightSemantics.fundefType
          (.internal resolution.loweredFunction.function) =
        .function arguments result Clight.defaultCallingConvention := by
  constructor
  · rw [resolution.identifier_eq] at identifier_eq
    exact Option.some.inj identifier_eq
  · simpa only [ClightSemantics.fundefType] using
      lowerFunction_functionType arguments_eq result_eq
        resolution.lowering_eq

/--
Concrete global-environment laws resolve any exact lowered function
declaration retained by a duplicate-free Clight program.
-/
noncomputable def AssembledFunctionDeclarationResolution.ofMember
    {model : ClightSemantics.Model}
    {context : ToClight.Context}
    {program : Clight.ProgramInput}
    {memory : model.Memory}
    {declaration : Surface.FunctionDeclaration}
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model program memory)
    (definitionNamesNodup :
      (program.definitions.map Prod.fst).Nodup)
    (member :
      ToClight.LoweredFunctionDeclarationMember
        context declaration program.definitions) :
    AssembledFunctionDeclarationResolution model context declaration
      program.definitions memory := by
  cases lowering_eq :
      ToClight.lowerFunctionDeclaration context declaration with
  | error error =>
      have impossible : False := by
        obtain ⟨loweredDefinition, memberLowering, _⟩ := member
        rw [lowering_eq] at memberLowering
        cases memberLowering
      exact False.elim impossible
  | ok loweredDefinition =>
      rcases loweredDefinition with ⟨identifier, definition⟩
      cases definition with
      | «variable» global =>
          have impossible : False := by
            obtain ⟨candidateIdentifier, function, shape_eq⟩ :=
              ToClight.lowerFunctionDeclaration_isFunction
                context declaration lowering_eq
            cases shape_eq
          exact False.elim impossible
      | function function =>
          have definitionMember :
              (identifier, .function function) ∈
                program.definitions := by
            obtain ⟨candidate, candidateLowering, candidateMember⟩ :=
              member
            rw [lowering_eq] at candidateLowering
            injection candidateLowering with candidate_eq
            subst candidate
            exact candidateMember
          exact
            { identifier := identifier
              function := function
              lowering_eq := lowering_eq
              definitionMember := definitionMember
              resolution :=
                laws.resolveFunctionMemberWithoutLocals
                  definitionNamesNodup definitionMember }

/--
Any exact function supplied by the reconstructed header boundary resolves in
the assembled program without an additional global-lookup premise.
-/
def Certificate.headerFunctionResolution
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program memory)
    {identifier : Clight.Ident}
    {function : Clight.Fundef}
    (member :
      (identifier, .function function) ∈ header.definitions) :
    LeanObjectTagClight.ProgramFundefResolution
      model memory identifier function :=
  laws.resolveFunctionMemberWithoutLocals
    certificate.definitionNamesNodup
    (certificate.headerDefinition_mem member)

/--
Every item in the exact emitted function section remains present when the
generated initialization and entry-point suffix is appended.
-/
theorem Certificate.functionSectionItem_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {item : Surface.ExternalItem}
    (member :
      item ∈
        certificate.clight.source.envelope.functionSection.unit.items) :
    item ∈
      (certificate.clight.sections.withFunctionSection
        certificate.clight.source.envelope.functionSection.unit
        context.target.charSignedness).items :=
  List.mem_append_left _ member

/--
The combined Surface-C unit contains every function definition emitted from
the actual internalized impure-LCNF declaration array.
-/
theorem Certificate.emittedFunctionDefinition_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (emitted :
      Direct.emitFunctionDefinition
          (resolved.context runtime) declaration =
        .ok (some definition)) :
    .functionDefinition definition ∈
      (certificate.clight.sections.withFunctionSection
        certificate.clight.source.envelope.functionSection.unit
        context.target.charSignedness).items := by
  have functionMember :
      .functionDefinition definition ∈
        certificate.clight.source.envelope.functionSection.unit.items :=
    certificate.clight.source.envelope.functionSection
      |>.emittedFunctionDefinition_mem declarationMember emitted
  exact certificate.functionSectionItem_mem functionMember

/--
The complete checked translation-unit lowering contains the exact
occurrence-specific Clight function obtained from an emitted impure-LCNF
declaration.
-/
theorem Certificate.emittedLoweredFunction_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (emitted :
      Direct.emitFunctionDefinition
          (resolved.context runtime) declaration =
        .ok (some definition)) :
    ToClight.LoweredFunctionDefinitionMember
      context definition certificate.clight.lowered.definitions :=
  certificate.surfaceLoweredFunction_mem
    (certificate.emittedFunctionDefinition_mem declarationMember emitted)

/--
The final assembled CompCert program retains the exact occurrence-specific
lowering of every emitted impure-LCNF declaration.
-/
theorem Certificate.emittedAssembledFunction_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (emitted :
      Direct.emitFunctionDefinition
          (resolved.context runtime) declaration =
        .ok (some definition)) :
    ToClight.LoweredFunctionDefinitionMember
      context definition certificate.program.definitions := by
  exact certificate.surfaceAssembledFunction_mem
    (certificate.emittedFunctionDefinition_mem declarationMember emitted)
    (not_initializesModule emitted)

/--
The assembled program retains the same registry-aware occurrence selected
from an emitted impure-LCNF declaration.
-/
theorem Certificate.emittedAssembledFunctionRegistry_mem
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (emitted :
      Direct.emitFunctionDefinition
          (resolved.context runtime) declaration =
        .ok (some definition)) :
    ToClight.LoweredFunctionRegistryMember context definition
      certificate.program.definitions
      certificate.clight.lowered.stringTable :=
  certificate.surfaceAssembledFunctionRegistry_mem
    (certificate.emittedFunctionDefinition_mem declarationMember emitted)
    (not_initializesModule emitted)

/--
An assembled function resolution whose exact selected lowering remains linked
to the complete translation unit's final string table.
-/
structure AssembledFunctionRegistryResolution
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (definition : Surface.FunctionDefinition)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (finalStringTable : ToClight.StringTable) : Type where
  toAssembledFunctionResolution :
    LeanObjectTagClight.AssembledFunctionResolution
      model context definition definitions
  finalStringEntryMember :
    ∀ entry,
      entry ∈
          toAssembledFunctionResolution.loweredFunction.stringTable.entries →
        entry ∈ finalStringTable.entries

/--
Select concrete CompCert resolution and final-registry preservation from one
registry-aware lowered function occurrence.
-/
noncomputable def Certificate.functionRegistryResolutionOfMember
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program memory)
    {definition : Surface.FunctionDefinition}
    (member :
      ToClight.LoweredFunctionRegistryMember context definition
        certificate.program.definitions
        certificate.clight.lowered.stringTable) :
    AssembledFunctionRegistryResolution model context definition
      certificate.program.definitions
      certificate.clight.lowered.stringTable := by
  classical
  let identifier := Classical.choose member
  have selectedIdentifier := Classical.choose_spec member
  let inputStringTable := Classical.choose selectedIdentifier
  have selectedInput := Classical.choose_spec selectedIdentifier
  let loweredFunction := Classical.choose selectedInput
  have selectedLowered := Classical.choose_spec selectedInput
  exact {
    toAssembledFunctionResolution := {
      identifier := identifier
      inputStringTable := inputStringTable
      loweredFunction := loweredFunction
      identifier_eq := selectedLowered.1
      lowering_eq := selectedLowered.2.1
      definitionMember := selectedLowered.2.2.1
      resolution :=
        laws.internalDefinitionResolution
          certificate.definitionNamesNodup
          identifier loweredFunction.function selectedLowered.2.2.1
    }
    finalStringEntryMember := selectedLowered.2.2.2
  }

/--
Select concrete CompCert global-resolution evidence from any exact lowered
function occurrence retained by complete-program assembly.
-/
noncomputable def Certificate.functionResolutionOfMember
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program memory)
    {definition : Surface.FunctionDefinition}
    (member :
      ToClight.LoweredFunctionDefinitionMember
        context definition certificate.program.definitions) :
    LeanObjectTagClight.AssembledFunctionResolution
      model context definition certificate.program.definitions := by
  classical
  let identifier := Classical.choose member
  have selectedIdentifier := Classical.choose_spec member
  let inputStringTable := Classical.choose selectedIdentifier
  have selectedInput := Classical.choose_spec selectedIdentifier
  let loweredFunction := Classical.choose selectedInput
  have selectedLowered := Classical.choose_spec selectedInput
  exact
    { identifier := identifier
      inputStringTable := inputStringTable
      loweredFunction := loweredFunction
      identifier_eq := selectedLowered.1
      lowering_eq := selectedLowered.2.1
      definitionMember := selectedLowered.2.2
      resolution :=
        laws.internalDefinitionResolution
          certificate.definitionNamesNodup
          identifier loweredFunction.function selectedLowered.2.2 }

/--
Select the exact assembled occurrence of an emitted function together with
its preservation into the complete translation unit's final string table.
-/
noncomputable def Certificate.emittedFunctionRegistryResolution
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program memory)
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (emitted :
      Direct.emitFunctionDefinition
          (resolved.context runtime) declaration =
        .ok (some definition)) :
    AssembledFunctionRegistryResolution model context definition
      certificate.program.definitions
      certificate.clight.lowered.stringTable :=
  certificate.functionRegistryResolutionOfMember laws
    (certificate.emittedAssembledFunctionRegistry_mem
      declarationMember emitted)

/--
Complete-program assembly and the concrete CompCert global-environment laws
select the exact final-program occurrence of an emitted impure-LCNF function.
-/
noncomputable def Certificate.emittedFunctionResolution
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program memory)
    {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (emitted :
      Direct.emitFunctionDefinition
          (resolved.context runtime) declaration =
        .ok (some definition)) :
    LeanObjectTagClight.AssembledFunctionResolution
      model context definition certificate.program.definitions := by
  exact
    (certificate.emittedFunctionRegistryResolution laws declarationMember
      emitted).toAssembledFunctionResolution

/-- A certificate proves `HasAssembledProgram` for the same inputs. -/
theorem Certificate.sound
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime
        context header main) :
    HasAssembledProgram moduleName declarationNames output
      resolved runtime context header main :=
  ⟨certificate.clight, certificate.strings,
    certificate.unit, certificate.assemble_eq⟩

end CertiLean.EmitC.Program
