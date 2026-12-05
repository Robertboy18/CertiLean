/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Pipeline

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

namespace LeanCodegen.EmitC.Clight

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

inductive Error where
  | initialization (error : InitializationClight.Error)
  | entryPoint (error : EntryPointClight.Error)
  deriving Repr

abbrev BuildResult (α : Type) := Except Error α

def liftInitialization {α : Type}
    (result : InitializationClight.BuildResult α) :
    BuildResult α :=
  match result with
  | .ok value =>
      .ok value
  | .error error =>
      .error (.initialization error)

def liftEntryPoint {α : Type}
    (result : EntryPointClight.BuildResult α) :
    BuildResult α :=
  match result with
  | .ok value =>
      .ok value
  | .error error =>
      .error (.entryPoint error)

structure GeneratedSections where
  initialization : InitializationClight.Program
  entryPoint : Option EntryPointClight.Program

def GeneratedSections.render
    (sections : GeneratedSections) : String :=
  sections.initialization.render ++
    match sections.entryPoint with
    | some entryPoint =>
        entryPoint.render
    | none =>
        ""

def GeneratedSections.nonWindowsSurfaceUnit
    (sections : GeneratedSections)
    (signedness : Surface.Signedness) :
    Surface.TranslationUnit where
  items :=
    sections.initialization.surfaceUnit.items ++
      match sections.entryPoint with
      | some entryPoint =>
          (entryPoint.nonWindowsSurfaceUnit signedness).items
      | none =>
          []

def GeneratedSections.withFunctionSection
    (sections : GeneratedSections)
    (functionSection : Surface.TranslationUnit)
    (signedness : Surface.Signedness) :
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
    BuildResult GeneratedSections := do
  let initialization ←
    liftInitialization <|
      InitializationClight.build
        moduleName environment declarations
  let entryPoint ←
    match declarations.find? fun declaration =>
        declaration.name == `main with
    | some declaration =>
        some <$> liftEntryPoint
          (EntryPointClight.build
            moduleName environment declaration)
    | none =>
        pure none
  return {
    initialization
    entryPoint
  }

end ByteComparisons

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
      simp [liftInitialization, Bind.bind, Except.bind] at built
  | ok initialization =>
      rw [initialization_eq] at built
      simp only [liftInitialization, Bind.bind, Except.bind] at built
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
              simp [liftEntryPoint, entry_eq,
                Functor.map, Except.map] at built
          | ok entryPoint =>
              simp [liftEntryPoint, entry_eq,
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
      simp [liftInitialization, Bind.bind, Except.bind] at built
  | ok initialization =>
      rw [initialization_eq] at built
      simp only [liftInitialization, Bind.bind, Except.bind] at built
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
              simp [liftEntryPoint, buildEntry_eq,
                Functor.map, Except.map] at built
          | ok builtEntryPoint =>
              simp [liftEntryPoint, buildEntry_eq,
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

end LeanCodegen.EmitC.Clight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] LeanCodegen.EmitC.Clight.GeneratedSections.render
