/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Pipeline

/-!
# Executable generated-C lowering

This module joins the checked function section, module
initializations, and optional process entry point into one non-Windows
preprocessed Surface C translation unit and one Clight lowering.

The exact generated source still includes headers, preprocessor directives,
and the fixed footer. Those pieces are retained by
`Pipeline.GeneratedCTranslationUnitCertificate`; declarations and definitions
provided by `lean.h`, plus the Windows-only header branch, remain explicit
frontend boundaries.
-/

@[expose] public section

namespace CertiLean.EmitC.Clight

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The failure of `build`: an error of the initialization build or of the entry-point build. -/
inductive Error where
  | initialization (error : InitializationClight.Error)
  | entryPoint (error : EntryPointClight.Error)
  deriving Repr

/-- The generated sections of a module after its function section: the initialization program and the entry-point
program, if the module has a `main`. -/
structure GeneratedSections where
  initialization : InitializationClight.Program
  entryPoint : Option EntryPointClight.Program

/-- The C text of the generated sections: the rendered initialization program followed by the rendered entry point,
if there is one. -/
def GeneratedSections.render
    (sections : GeneratedSections) : String :=
  sections.initialization.render ++
    match sections.entryPoint with
    | some entryPoint =>
        entryPoint.render
    | none =>
        ""

/-- The Surface-C items of the generated sections: those of the initialization program followed by those of the
non-Windows entry point at the character signedness `signedness`, if there is an entry point. -/
def GeneratedSections.nonWindowsSurfaceUnit
    (sections : GeneratedSections)
    (signedness : Clight.Signedness) :
    Surface.TranslationUnit where
  items :=
    sections.initialization.surfaceUnit.items ++
      match sections.entryPoint with
      | some entryPoint =>
          (entryPoint.nonWindowsSurfaceUnit signedness).items
      | none =>
          []

/-- The translation unit of the items of `functionSection` followed by the items of
`sections.nonWindowsSurfaceUnit signedness`. -/
def GeneratedSections.withFunctionSection
    (sections : GeneratedSections)
    (functionSection : Surface.TranslationUnit)
    (signedness : Clight.Signedness) :
    Surface.TranslationUnit where
  items :=
    functionSection.items ++
      (sections.nonWindowsSurfaceUnit signedness).items

section ByteComparisons

attribute [local instance high] Utf8.Name.bytesBEq

/-- The generated sections of a module: the initialization section `InitializationClight.build` of `declarations`,
and the entry point `EntryPointClight.build` of the first declaration named `main`, if there is one; the names are
compared with `main` by the UTF-8 bytes of their components (`Utf8.Name.bytesBEq`). -/
def build
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure)) :
    Except Error GeneratedSections := do
  let initialization ←
    Except.mapError Error.initialization <|
      InitializationClight.build
        moduleName environment declarations
  let entryPoint ←
    match declarations.find? fun declaration =>
        declaration.name == `main with
    | some declaration =>
        some <$> Except.mapError Error.entryPoint
          (EntryPointClight.build
            moduleName environment declaration)
    | none =>
        pure none
  return {
    initialization
    entryPoint
  }

end ByteComparisons

/--
Evidence that a generated C file lowers to Clight as one non-Windows unit: a generated-C certificate `source`, the
sections `build` returns for the local declarations of `resolved`, whose rendering is the certified initialization
text, the partial-application callable check of the function section followed by those sections, and the Clight
unit `lowered` that `ToClight.lowerTranslationUnit context` returns for it.
-/
structure Certificate
    (moduleName : Name)
    (declarationNames : Array Name)
    (output : String)
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (context : ToClight.Context) where
  source :
    Pipeline.GeneratedCTranslationUnitCertificate
      moduleName declarationNames output resolved runtime context
  sections : GeneratedSections
  build_eq :
    build moduleName
      resolved.environment
      resolved.localDeclarations = .ok sections
  render_eq :
    sections.render = source.initializationText
  partialApplications :
    PartialApplicationCallableReadiness.Certificate resolved runtime
      (sections.withFunctionSection
        source.envelope.functionSection.unit
        context.target.charSignedness)
  lowered : ToClight.LoweredTranslationUnit
  lower_eq :
    ToClight.lowerTranslationUnit context
      (sections.withFunctionSection
        source.envelope.functionSection.unit
        context.target.charSignedness) = .ok lowered

/--
`output` has a generated-C certificate whose function-section unit, followed by the sections `build` returns, lowers
to Clight under `context`; the initialization renderer returns the rendering of those sections, and `output` is the
file header, the rendered function-section unit, that rendering, and the file footer, in that order.
-/
def HasCheckedExecutableTranslationUnit
    (moduleName : Name)
    (declarationNames : Array Name)
    (output : String)
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (context : ToClight.Context) : Prop :=
  ∃ source :
      Pipeline.GeneratedCTranslationUnitCertificate
        moduleName declarationNames output resolved runtime context,
    ∃ sections lowered,
      build moduleName
          resolved.environment
          resolved.localDeclarations = .ok sections ∧
      Initialization.initializationAndMainText
          moduleName
          resolved.environment
          resolved.localDeclarations =
        .ok sections.render ∧
      ToClight.lowerTranslationUnit context
          (sections.withFunctionSection
            source.envelope.functionSection.unit
            context.target.charSignedness) =
        .ok lowered ∧
      output =
        Envelope.fileHeaderText
            moduleName
            resolved.environment.imports ++
          source.envelope.functionSection.unit.render ++
          sections.render ++
          Envelope.fileFooterText

/-- Under a certificate, the initialization renderer returns the rendering of the certified sections. -/
theorem Certificate.initializationAndMain_eq
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    (certificate :
      Certificate
        moduleName declarationNames output resolved runtime context) :
    Initialization.initializationAndMainText
        moduleName
        resolved.environment
        resolved.localDeclarations =
      .ok certificate.sections.render := by
  rw [certificate.source.initialization_render_eq,
    certificate.render_eq]

/--
Under a certificate, `output` is the file header, the rendered function-section unit, the rendering of the certified
sections, and the file footer, in that order.
-/
theorem Certificate.output_eq
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    (certificate :
      Certificate
        moduleName declarationNames output resolved runtime context) :
    output =
      Envelope.fileHeaderText
          moduleName
          resolved.environment.imports ++
        certificate.source.envelope.functionSection.unit.render ++
        certificate.sections.render ++
        Envelope.fileFooterText := by
  calc
    output =
        Envelope.fileHeaderText
            moduleName
            resolved.environment.imports ++
          certificate.source.envelope.functionSection.unit.render ++
          certificate.source.initializationText ++
          Envelope.fileFooterText :=
      certificate.source.output_eq
    _ =
        Envelope.fileHeaderText
            moduleName
            resolved.environment.imports ++
          certificate.source.envelope.functionSection.unit.render ++
          certificate.sections.render ++
          Envelope.fileFooterText := by
      rw [certificate.render_eq]

/-- Under a certificate, `InitializationClight.build` on the local declarations of `resolved` returns the
certificate's initialization program. -/
theorem Certificate.initializationBuild_eq
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    (certificate :
      Certificate
        moduleName declarationNames output resolved runtime context) :
    InitializationClight.build moduleName
        resolved.environment
        resolved.localDeclarations =
      .ok certificate.sections.initialization := by
  have built := certificate.build_eq
  unfold build at built
  rw [Utf8.Name.bytesBEq_eq] at built
  cases initialization_eq :
      InitializationClight.build moduleName
        resolved.environment
        resolved.localDeclarations with
  | error error =>
      rw [initialization_eq] at built
      simp [Except.mapError, Bind.bind, Except.bind] at built
  | ok initialization =>
      rw [initialization_eq] at built
      simp only [Except.mapError, Bind.bind, Except.bind] at built
      cases find_eq :
          resolved.localDeclarations.find?
            (fun declaration => declaration.name == `main) with
      | none =>
          simp only [find_eq, Pure.pure, Except.pure] at built
          have sections_eq :
              { initialization := initialization
                entryPoint := none } =
                certificate.sections := by
            exact Except.ok.inj built
          have initialization_field :=
            congrArg GeneratedSections.initialization sections_eq
          exact congrArg Except.ok initialization_field
      | some declaration =>
          simp only [find_eq] at built
          cases entry_eq :
              EntryPointClight.build moduleName
                resolved.environment
                declaration with
          | error error =>
              simp [entry_eq,
                Functor.map, Except.map] at built
          | ok entryPoint =>
              simp [entry_eq,
                Functor.map, Except.map] at built
              have sections_eq :
                  { initialization := initialization
                    entryPoint := some entryPoint } =
                    certificate.sections := by
                exact Except.ok.inj built
              have initialization_field :=
                congrArg GeneratedSections.initialization sections_eq
              exact congrArg Except.ok initialization_field

/--
When the complete build contains process entry, expose the exact source
declaration and successful checked entry-point sub-build that produced it.
-/
theorem Certificate.entryPointBuild_eq
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    (certificate :
      Certificate
        moduleName declarationNames output resolved runtime context)
    {entryPoint : EntryPointClight.Program}
    (entryPoint_eq :
      certificate.sections.entryPoint = some entryPoint) :
    ∃ declaration,
      resolved.localDeclarations.find?
          (fun declaration => declaration.name == `main) =
        some declaration ∧
      EntryPointClight.build moduleName
          resolved.environment
          declaration =
        .ok entryPoint := by
  have built := certificate.build_eq
  unfold build at built
  rw [Utf8.Name.bytesBEq_eq] at built
  cases initialization_eq :
      InitializationClight.build moduleName
        resolved.environment
        resolved.localDeclarations with
  | error error =>
      rw [initialization_eq] at built
      simp [Except.mapError, Bind.bind, Except.bind] at built
  | ok initialization =>
      rw [initialization_eq] at built
      simp only [Except.mapError, Bind.bind, Except.bind] at built
      cases find_eq :
          resolved.localDeclarations.find?
            (fun declaration => declaration.name == `main) with
      | none =>
          simp only [find_eq, Pure.pure, Except.pure] at built
          have sections_eq :
              { initialization := initialization
                entryPoint := none } =
                certificate.sections := by
            exact Except.ok.inj built
          have entry_field :=
            congrArg GeneratedSections.entryPoint sections_eq
          rw [← entry_field] at entryPoint_eq
          cases entryPoint_eq
      | some declaration =>
          simp only [find_eq] at built
          cases buildEntry_eq :
              EntryPointClight.build moduleName
                resolved.environment
                declaration with
          | error error =>
              simp [buildEntry_eq,
                Functor.map, Except.map] at built
          | ok builtEntryPoint =>
              simp [buildEntry_eq,
                Functor.map, Except.map] at built
              have sections_eq :
                  { initialization := initialization
                    entryPoint := some builtEntryPoint } =
                    certificate.sections := by
                exact Except.ok.inj built
              have entry_field :=
                congrArg GeneratedSections.entryPoint sections_eq
              have selected_eq :
                  builtEntryPoint = entryPoint := by
                apply Option.some.inj
                calc
                  some builtEntryPoint =
                      certificate.sections.entryPoint :=
                    entry_field
                  _ = some entryPoint := entryPoint_eq
              subst builtEntryPoint
              exact ⟨declaration, rfl, buildEntry_eq⟩

/-- A certificate proves `HasCheckedExecutableTranslationUnit` for the same inputs and output. -/
theorem Certificate.sound
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    (certificate :
      Certificate
        moduleName declarationNames output resolved runtime context) :
    HasCheckedExecutableTranslationUnit
      moduleName declarationNames output resolved runtime context := by
  exact ⟨certificate.source, certificate.sections,
    certificate.lowered, certificate.build_eq,
    certificate.initializationAndMain_eq, certificate.lower_eq,
    certificate.output_eq⟩

end CertiLean.EmitC.Clight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.Clight.GeneratedSections.render
