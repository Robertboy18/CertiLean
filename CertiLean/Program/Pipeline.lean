/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.ToClight.Main
import CertiLean.ToClight.Ready.Callable
import CertiLean.ToClight.Ready.Section
import CertiLean.EmitC.Text
import CertiLean.EmitC.Run

/-!
# The certified pipeline run

The checked compiler boundary from impure LCNF to Clight: the function-section
certificate, its lowering to Surface C and Clight, the translation-unit
certificate, and the stage trace of the emitter's four append-only output stages.
-/

/-!
## Proof-carrying LCNF-to-Clight function-section pipeline

This module joins the certificate for the function section of a generated C
file to the checked surface-C lowering and CompCert program-input assembly.
The certificates are stated over the transparent emitter's output and contain
no emitter run; `EmitterBridge`, an exact run of the public `emitCForDecls`,
is the separate link to Lean's real emitter. The preprocessed `lean.h`
contribution, CompCert atom allocation, and final string-table order remain
explicit boundary data.
-/

namespace CertiLean.EmitC.Pipeline

open CertiLean.CompCert.V318

/--
Evidence that `output` contains the transparent rendering of the function section `resolved` and that
this section lowers to Clight: the runtime and Clight contexts have the same target, the section passes
`FunctionSectionReadiness`, `resolved.emit runtime` returns the Surface-C unit `unit`, which passes the
partial-application callable check, `output = before ++ unit.render ++ after`, and
`ToClight.lowerTranslationUnit clightContext unit` returns `lowered`. It contains no emitter run.
-/
structure FunctionSectionCertificate
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (clightContext : ToClight.Context)
    (output : String) where
  target_eq :
    runtime.target = clightContext.target
  readiness :
    FunctionSectionReadiness.Certificate resolved runtime
  unit : Surface.TranslationUnit
  emit_eq :
    resolved.emit runtime = .ok unit
  partialApplications :
    PartialApplicationCallableReadiness.Certificate
      resolved runtime unit
  before : String
  after : String
  output_eq :
    output = before ++ unit.render ++ after
  lowered : ToClight.LoweredTranslationUnit
  lower_eq :
    ToClight.lowerTranslationUnit clightContext unit =
      .ok lowered

/--
`output` contains the function section of `resolved`: `resolved.emit runtime` returns some Surface-C
unit whose rendering occurs in `output` between two strings, and that unit lowers to Clight under
`clightContext`.
-/
def ContainsLoweredFunctionSection
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (clightContext : ToClight.Context)
    (output : String) : Prop :=
  ∃ unit before after lowered,
    resolved.emit runtime = .ok unit ∧
    output = before ++ unit.render ++ after ∧
    ToClight.lowerTranslationUnit clightContext unit =
      .ok lowered

section Certificate

variable {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
  {clightContext : ToClight.Context} {output : String}
  (certificate : FunctionSectionCertificate resolved runtime clightContext output)

include certificate

/-- A function-section certificate proves `ContainsLoweredFunctionSection` for the same inputs and output. -/
theorem FunctionSectionCertificate.sound :
    ContainsLoweredFunctionSection
      resolved runtime clightContext output := by
  exact ⟨certificate.unit, certificate.before, certificate.after,
    certificate.lowered, certificate.emit_eq,
    certificate.output_eq, certificate.lower_eq⟩

/--
The exact direct-emitter context certified by the function section uses the
same target model as checked Clight lowering.
-/
theorem FunctionSectionCertificate.directTarget_eq :
    (resolved.context runtime).target =
      clightContext.target := by
  exact certificate.target_eq

/--
Select the exact generated-label uniqueness proof for one internalized code
declaration retained by this function-section certificate.
-/
theorem FunctionSectionCertificate.codeGeneratedLabelsUnique
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {code : Lean.Compiler.LCNF.Code .impure}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (value : declaration.value = .code code) :
    GeneratedLabelReadiness.Code.GeneratedLabelsUnique
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      code :=
  certificate.readiness.codeGeneratedLabelsUnique declarationMember value

/--
Select exact emitted-local name readiness for one internalized code
declaration retained by this function-section certificate.
-/
theorem FunctionSectionCertificate.codeCNamesReady
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {code : Lean.Compiler.LCNF.Code .impure}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (value : declaration.value = .code code) :
    NameReadiness.CodeCNamesReady
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      code :=
  certificate.readiness.codeCNamesReady declarationMember value

/--
Select exact lexical-to-resolved join agreement for one internalized code
declaration retained by this function-section certificate.
-/
theorem FunctionSectionCertificate.codeJoinResolutionReady
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {code : Lean.Compiler.LCNF.Code .impure}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (value : declaration.value = .code code) :
    Nonempty
      (JoinResolutionReadiness.CodeReady
        (FunctionContext.forDeclaration
          (resolved.context runtime) declaration)
        code) :=
  certificate.readiness.codeJoinResolutionReady declarationMember value

/--
Select exact emitted-local resolver readiness for every current parameter of
one internalized declaration retained by this function-section certificate.
-/
theorem FunctionSectionCertificate.functionParametersCNamesReady
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList) :
    NameReadiness.JoinParametersResolverReady
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      declaration.params.toList :=
  certificate.readiness.functionParametersCNamesReady declarationMember

/--
Select the checked object-pointer representations used by an actual boxed
entry for one internalized declaration retained by this certificate.
-/
theorem FunctionSectionCertificate.boxedEntryParametersReady
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList) :
    NameReadiness.BoxedEntryParametersReady
      (resolved.context runtime) declaration :=
  certificate.readiness.boxedEntryParametersReady declarationMember

/--
Select exact jump-representation readiness for one internalized code
declaration retained by this function-section certificate.
-/
theorem FunctionSectionCertificate.codeJumpTypesReady
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {code : Lean.Compiler.LCNF.Code .impure}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (value : declaration.value = .code code) :
    Readiness.CodeJumpTypesReady
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      code :=
  certificate.readiness.codeJumpTypesReady declarationMember value

/--
Select exact closure and reference-constructor object representation readiness
for one internalized code declaration retained by this certificate.
-/
theorem FunctionSectionCertificate.codeObjectRepresentationsReady
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {code : Lean.Compiler.LCNF.Code .impure}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (value : declaration.value = .code code) :
    ObjectRepresentationReadiness.CodeReady
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      code :=
  certificate.readiness.codeObjectRepresentationsReady
    declarationMember value

/--
Select exact scalar-boxing result representation readiness for one
internalized code declaration retained by this certificate.
-/
theorem FunctionSectionCertificate.codeScalarBoxingReady
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {code : Lean.Compiler.LCNF.Code .impure}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (value : declaration.value = .code code) :
    ScalarBoxingReadiness.CodeReady code :=
  certificate.readiness.codeScalarBoxingReady declarationMember value

/--
Select exact return-representation readiness for one internalized code
declaration retained by this certificate.
-/
theorem FunctionSectionCertificate.codeReturnTypesReady
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {code : Lean.Compiler.LCNF.Code .impure}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (value : declaration.value = .code code) :
    ReturnTypeReadiness.CodeReady
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      declaration.type
      code :=
  certificate.readiness.codeReturnTypesReady declarationMember value

/--
The text constructor `functionSectionFull?` on the internalized declarations of `resolved` returns the
rendering of the certificate's emitted unit.
-/
theorem FunctionSectionCertificate.text_eq :
    ConstructorCorrespondence.functionSectionFull?
        (resolved.context runtime)
        resolved.otherModuleNames
        resolved.internalized.declarations.toList =
      some certificate.unit.render := by
  exact
    ConstructorCorrespondence.emitFunctionSectionFull_text
      certificate.emit_eq

/--
An exact function definition emitted from a member of the
internalized declaration array occurs in the certified generated-C unit.
-/
theorem FunctionSectionCertificate.emittedFunctionDefinition_mem
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {definition : Surface.FunctionDefinition}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (emitted :
      Direct.emitFunctionDefinition
          (resolved.context runtime) declaration =
        .ok (some definition)) :
    .functionDefinition definition ∈ certificate.unit.items := by
  exact
    Direct.emitFunctionSection_functionDefinition_mem
      (resolved.context runtime)
      resolved.otherModuleNames
      declarationMember emitted certificate.emit_eq

/--
The checked lowering of a certified function section contains the exact
internal Clight definition corresponding to any emitted declaration member.
-/
theorem FunctionSectionCertificate.emittedLoweredFunction_mem
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {definition : Surface.FunctionDefinition}
    (declarationMember :
      declaration ∈ resolved.internalized.declarations.toList)
    (emitted :
      Direct.emitFunctionDefinition
          (resolved.context runtime) declaration =
        .ok (some definition)) :
    ToClight.LoweredFunctionDefinitionMember
      clightContext definition certificate.lowered.definitions := by
  exact
    ToClight.lowerTranslationUnit_functionDefinition_mem
      clightContext
      (certificate.emittedFunctionDefinition_mem
        declarationMember emitted)
      certificate.lower_eq

/--
`output` is the certificate's `before`, then the text returned by `functionSectionFull?` on the
internalized declarations of `resolved`, then `after`.
-/
theorem FunctionSectionCertificate.output_contains_text :
    ∃ text,
      ConstructorCorrespondence.functionSectionFull?
          (resolved.context runtime)
          resolved.otherModuleNames
          resolved.internalized.declarations.toList =
        some text ∧
      output =
        certificate.before ++ text ++ certificate.after := by
  exact ⟨certificate.unit.render, certificate.text_eq,
    certificate.output_eq⟩

end Certificate

/--
Build a `FunctionSectionCertificate` for caller-supplied `before` and `after` strings. Returns `none`
when the targets differ, a readiness check fails, the emitter or the Clight lowering fails, or
`output` is not `before ++ unit.render ++ after`.
-/
def validateFunctionSection
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (clightContext : ToClight.Context)
    (output before after : String) :
    Option
      (FunctionSectionCertificate
        resolved runtime clightContext output) :=
  if targetEq : runtime.target = clightContext.target then
    match FunctionSectionReadiness.check resolved runtime with
    | some readiness =>
        match emitEq : resolved.emit runtime with
        | .ok unit =>
            match PartialApplicationCallableReadiness.check
                resolved runtime unit with
            | .ok partialApplications =>
                if outputEq :
                    output = before ++ unit.render ++ after then
                  match lowerEq :
                      ToClight.lowerTranslationUnit clightContext unit with
                  | .ok lowered =>
                      some {
                        target_eq := targetEq
                        readiness
                        unit
                        emit_eq := emitEq
                        partialApplications
                        before
                        after
                        output_eq := outputEq
                        lowered
                        lower_eq := lowerEq
                      }
                  | .error _ =>
                      none
                else
                  none
            | .error _ =>
                none
        | .error _ =>
            none
    | none =>
        none
  else
    none

/--
Locate the resolved function section in the actual C output and lower it to
Clight without requiring caller-supplied prefix or suffix strings.
-/
def validateFunctionSectionAutomatic
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (clightContext : ToClight.Context)
    (output : String) :
    Option
      (FunctionSectionCertificate
        resolved runtime clightContext output) :=
  if targetEq : runtime.target = clightContext.target then
    match FunctionSectionReadiness.check resolved runtime with
    | some readiness =>
        match emitEq : resolved.emit runtime with
        | .ok unit =>
            match PartialApplicationCallableReadiness.check
                resolved runtime unit with
            | .ok partialApplications =>
                match Public.findRenderedSplit unit.render output with
                | some split =>
                    match lowerEq :
                        ToClight.lowerTranslationUnit clightContext unit with
                    | .ok lowered =>
                        some {
                          target_eq := targetEq
                          readiness
                          unit
                          emit_eq := emitEq
                          partialApplications
                          before := split.before
                          after := split.after
                          output_eq := split.output_eq
                          lowered
                          lower_eq := lowerEq
                        }
                    | .error _ =>
                        none
                | none =>
                    none
            | .error _ =>
                none
        | .error _ =>
            none
    | none =>
        none
  else
    none

/--
The bridge from transparent certificates to Lean's real C emitter: an exact
successful run of the pinned public entry point `emitCForDecls` returning the
certified text.

No certificate in this pipeline contains a bridge. The certificates are stated
over the transparent emitter's output, which the kernel can compute for a
concrete declaration; a bridge is a separate argument of every theorem that
speaks about the real emitter. `UpstreamBridge` reconstructs the emitter's
stages by `rfl`, and `Audit.EmitCTranslationUnit` runs the real emitter and
compares its output with the transparent renderers.
-/
abbrev EmitterBridge
    (moduleName : Lean.Name)
    (declarationNames : Array Lean.Name)
    (output : String) : Type :=
  Public.EmitCForDeclsRun moduleName declarationNames output

/-- The emit half of a combined emit-and-prepare run is an emitter bridge. -/
def Public.ResolvedEmitCForDeclsRun.toEmitterBridge
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    (run :
      Public.ResolvedEmitCForDeclsRun
        moduleName declarationNames output resolved) :
    EmitterBridge moduleName declarationNames output where
  coreContext := run.coreContext
  coreState := run.coreState
  finalCoreState := run.emitFinalCoreState
  ioState := run.emitIOState
  finalIOState := run.emitFinalIOState
  run_eq := run.emit_run_eq

/--
The checked generated-C file envelope around an exact resolved function
section. The header lists the imports of `resolved.environment`;
`initializationAndMain` is the text between the function section and the
file footer. This structure does not check that text against the
initialization renderer; `GeneratedCTranslationUnitCertificate` does.
-/
structure FileEnvelopeCertificate
    (moduleName : Lean.Name)
    (declarationNames : Array Lean.Name)
    (output : String)
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (clightContext : ToClight.Context) where
  functionSection :
    FunctionSectionCertificate
      resolved runtime clightContext output
  initializationAndMain : String
  header_eq :
    functionSection.before =
      Envelope.fileHeaderText
        moduleName resolved.environment.imports
  footer_eq :
    functionSection.after =
      initializationAndMain ++ Envelope.fileFooterText

/--
Automatically check the deterministic file header and footer around an
already certified function section.
-/
def FunctionSectionCertificate.certifyFileEnvelope
    (moduleName : Lean.Name)
    (declarationNames : Array Lean.Name)
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (certificate :
      FunctionSectionCertificate
        resolved runtime clightContext output) :
    Option
      (FileEnvelopeCertificate
        moduleName declarationNames output resolved
        runtime clightContext) :=
  if headerEq :
      certificate.before =
        Envelope.fileHeaderText
          moduleName resolved.environment.imports then
    match Public.findRenderedSuffix
        Envelope.fileFooterText
        certificate.after with
    | some footer =>
        some {
          functionSection := certificate
          initializationAndMain := footer.before
          header_eq := headerEq
          footer_eq := footer.output_eq
        }
    | none =>
        none
  else
    none

/--
Under a file-envelope certificate, `output` is the file header for the imports of
`resolved.environment`, the rendered function-section unit, `initializationAndMain`, and the file
footer, in that order.
-/
theorem FileEnvelopeCertificate.output_eq
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (certificate :
      FileEnvelopeCertificate
        moduleName declarationNames output resolved
        runtime clightContext) :
    output =
      Envelope.fileHeaderText
          moduleName resolved.environment.imports ++
        certificate.functionSection.unit.render ++
        certificate.initializationAndMain ++
        Envelope.fileFooterText := by
  calc
    output =
        certificate.functionSection.before ++
          certificate.functionSection.unit.render ++
          certificate.functionSection.after :=
      certificate.functionSection.output_eq
    _ =
        Envelope.fileHeaderText
            moduleName resolved.environment.imports ++
          certificate.functionSection.unit.render ++
          certificate.initializationAndMain ++
          Envelope.fileFooterText := by
      rw [certificate.header_eq, certificate.footer_eq]
      simp only [String.append_assoc]

/--
Under a file-envelope certificate, `functionSectionFull?` returns some text, and `output` is the file
header, that text, `initializationAndMain`, and the file footer, in that order.
-/
theorem FileEnvelopeCertificate.output_contains_text
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (certificate :
      FileEnvelopeCertificate
        moduleName declarationNames output resolved
        runtime clightContext) :
    ∃ text,
      ConstructorCorrespondence.functionSectionFull?
          (resolved.context runtime)
          resolved.otherModuleNames
          resolved.internalized.declarations.toList =
        some text ∧
      output =
        Envelope.fileHeaderText
            moduleName resolved.environment.imports ++
          text ++
          certificate.initializationAndMain ++
          Envelope.fileFooterText := by
  exact ⟨certificate.functionSection.unit.render,
    certificate.functionSection.text_eq,
    certificate.output_eq⟩

/--
A complete checked decomposition of the generated C translation unit. The
initialization and optional process-entry-point text is computed from the
same environment view and sorted source declarations used by the function
section.
-/
structure GeneratedCTranslationUnitCertificate
    (moduleName : Lean.Name)
    (declarationNames : Array Lean.Name)
    (output : String)
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (clightContext : ToClight.Context) where
  envelope :
    FileEnvelopeCertificate
      moduleName declarationNames output resolved
      runtime clightContext
  initializationText : String
  initialization_render_eq :
    Initialization.initializationAndMainText
        moduleName resolved.environment
        resolved.localDeclarations =
      .ok initializationText
  envelope_initialization_eq :
    envelope.initializationAndMain = initializationText

/--
Check the complete pure initialization and optional `main` renderer against
the exact text left between the certified function section and file footer.
-/
def FileEnvelopeCertificate.certifyGeneratedCTranslationUnit
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (certificate :
      FileEnvelopeCertificate
        moduleName declarationNames output resolved
        runtime clightContext) :
    Option
      (GeneratedCTranslationUnitCertificate
        moduleName declarationNames output resolved
        runtime clightContext) :=
  match initializationEq :
      Initialization.initializationAndMainText
        moduleName resolved.environment
        resolved.localDeclarations with
  | .ok initializationText =>
      if envelopeEq :
          certificate.initializationAndMain =
            initializationText then
        some {
          envelope := certificate
          initializationText
          initialization_render_eq := initializationEq
          envelope_initialization_eq := envelopeEq
        }
      else
        none
  | .error _ =>
      none

/--
Build the complete IR-to-generated-C certificate in one checked operation:
locate and lower the independently reconstructed function section, validate
the exact file envelope, and validate initialization plus optional `main`.
No emitter run is consulted; `output` is any candidate text.
-/
def validateGeneratedCTranslationUnit
    (moduleName : Lean.Name)
    (declarationNames : Array Lean.Name)
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (clightContext : ToClight.Context)
    (output : String) :
    Option
      (GeneratedCTranslationUnitCertificate
        moduleName declarationNames output resolved
        runtime clightContext) := do
  let functionSection ←
    validateFunctionSectionAutomatic
      resolved runtime clightContext output
  let envelope ←
    functionSection.certifyFileEnvelope moduleName declarationNames
  envelope.certifyGeneratedCTranslationUnit

/--
Under a generated-C certificate, `output` is the file header, the rendered function-section unit, the
checked `initializationText`, and the file footer, in that order.
-/
theorem GeneratedCTranslationUnitCertificate.output_eq
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (certificate :
      GeneratedCTranslationUnitCertificate
        moduleName declarationNames output resolved
        runtime clightContext) :
    output =
      Envelope.fileHeaderText
          moduleName resolved.environment.imports ++
        certificate.envelope.functionSection.unit.render ++
        certificate.initializationText ++
        Envelope.fileFooterText := by
  calc
    output =
        Envelope.fileHeaderText
            moduleName resolved.environment.imports ++
          certificate.envelope.functionSection.unit.render ++
          certificate.envelope.initializationAndMain ++
          Envelope.fileFooterText :=
      certificate.envelope.output_eq
    _ =
        Envelope.fileHeaderText
            moduleName resolved.environment.imports ++
          certificate.envelope.functionSection.unit.render ++
          certificate.initializationText ++
          Envelope.fileFooterText := by
      rw [certificate.envelope_initialization_eq]

/--
Under a generated-C certificate, `functionSectionFull?` returns some text `functionText`,
`initializationAndMainText` returns some text `initializationText`, and `output` is the file header,
`functionText`, `initializationText`, and the file footer, in that order.
-/
theorem GeneratedCTranslationUnitCertificate.output_contains_text
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (certificate :
      GeneratedCTranslationUnitCertificate
        moduleName declarationNames output resolved
        runtime clightContext) :
    ∃ functionText initializationText,
      ConstructorCorrespondence.functionSectionFull?
          (resolved.context runtime)
          resolved.otherModuleNames
          resolved.internalized.declarations.toList =
        some functionText ∧
      Initialization.initializationAndMainText
          moduleName resolved.environment
          resolved.localDeclarations =
        .ok initializationText ∧
      output =
        Envelope.fileHeaderText
            moduleName resolved.environment.imports ++
          functionText ++
          initializationText ++
          Envelope.fileFooterText := by
  exact
    ⟨certificate.envelope.functionSection.unit.render,
      certificate.initializationText,
      certificate.envelope.functionSection.text_eq,
      certificate.initialization_render_eq,
      certificate.output_eq⟩

/--
A generated-C certificate gives three facts together: the initialization and
entry-point renderer returns `initializationText`, the emitted function-section
unit lowers to the certificate's Clight unit, and `output` is the file header,
the rendered unit, `initializationText`, and the file footer, in that order.
-/
theorem GeneratedCTranslationUnitCertificate.sound
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (certificate :
      GeneratedCTranslationUnitCertificate
        moduleName declarationNames output resolved
        runtime clightContext) :
    Initialization.initializationAndMainText
        moduleName resolved.environment
        resolved.localDeclarations =
      .ok certificate.initializationText ∧
    ToClight.lowerTranslationUnit
        clightContext
        certificate.envelope.functionSection.unit =
      .ok certificate.envelope.functionSection.lowered ∧
    output =
      Envelope.fileHeaderText
          moduleName resolved.environment.imports ++
        certificate.envelope.functionSection.unit.render ++
        certificate.initializationText ++
        Envelope.fileFooterText := by
  exact
    ⟨certificate.initialization_render_eq,
      certificate.envelope.functionSection.lower_eq,
      certificate.output_eq⟩

end CertiLean.EmitC.Pipeline

/-!
## Checked stage traces for complete generated C output

The pinned emitter writes one append-only buffer through four top-level
stages: the file header, the declaration/function section, initialization and
the optional process entry point, and the file footer.

`VerifiedStageTrace` is the interface required from a future instrumented
emitter or explicit `ST.Ref` refinement. It carries the emitter run, so it is
the bridge side of the pipeline. Its equations are sufficient to build the
complete generated-C certificate directly, without searching the returned
output for an independently rendered substring.
-/

namespace CertiLean.EmitC.StageTrace

open Lean

/--
The top-level append order of the pinned C emitter.
-/
structure Trace where
  header : String
  functionSection : String
  initializationAndMain : String
  footer : String

/-- The output of a stage trace: header, function section, initialization and `main`, and footer, concatenated. -/
def Trace.render (trace : Trace) : String :=
  trace.header ++
    trace.functionSection ++
    trace.initializationAndMain ++
    trace.footer

/--
A successful public-emitter run together with exact output from every
top-level stage. The stage equations use the independent transparent
renderers and checked Clight lowering already established by the pipeline.
-/
structure VerifiedStageTrace
    (moduleName : Name)
    (declarationNames : Array Name)
    (output : String)
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (clightContext : ToClight.Context) where
  target_eq :
    runtime.target = clightContext.target
  readiness :
    FunctionSectionReadiness.Certificate resolved runtime
  run :
    Public.ResolvedEmitCForDeclsRun
      moduleName declarationNames output resolved
  trace : Trace
  unit : Surface.TranslationUnit
  function_emit_eq :
    resolved.emit runtime = .ok unit
  partialApplications :
    PartialApplicationCallableReadiness.Certificate
      resolved runtime unit
  lowered : ToClight.LoweredTranslationUnit
  lower_eq :
    ToClight.lowerTranslationUnit clightContext unit =
      .ok lowered
  initialization_render_eq :
    Initialization.initializationAndMainText
        moduleName resolved.environment resolved.localDeclarations =
      .ok trace.initializationAndMain
  header_eq :
    trace.header =
      Envelope.fileHeaderText moduleName resolved.environment.imports
  function_section_eq :
    trace.functionSection = unit.render
  footer_eq :
    trace.footer = Envelope.fileFooterText
  output_eq :
    output = trace.render

/--
Check stage strings supplied by an instrumented emitter and retain all
successful equations in a verified trace. Unlike the current public-output
certificate path, this operation does not search for stage boundaries.
-/
private def certifyMatchingTarget
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    (run :
      Public.ResolvedEmitCForDeclsRun
        moduleName declarationNames output resolved)
    (runtime : Resolve.RuntimeBoundary)
    (clightContext : ToClight.Context)
    (targetEq : runtime.target = clightContext.target)
    (trace : Trace) :
    Option
      (VerifiedStageTrace
        moduleName declarationNames output resolved
        runtime clightContext) :=
  match FunctionSectionReadiness.check resolved runtime with
  | some readiness =>
      match functionEmitEq : resolved.emit runtime with
      | .ok unit =>
          match PartialApplicationCallableReadiness.check
              resolved runtime unit with
          | .ok partialApplications =>
              match lowerEq :
                  ToClight.lowerTranslationUnit clightContext unit with
              | .ok lowered =>
                  match initializationRenderEq :
                      Initialization.initializationAndMainText
                        moduleName resolved.environment
                        resolved.localDeclarations with
                  | .ok initializationAndMain =>
                      if initializationEq :
                          trace.initializationAndMain =
                            initializationAndMain then
                        if headerEq :
                            trace.header =
                              Envelope.fileHeaderText
                                moduleName resolved.environment.imports then
                          if functionSectionEq :
                              trace.functionSection = unit.render then
                            if footerEq :
                                trace.footer = Envelope.fileFooterText then
                              if outputEq :
                                  output = trace.render then
                                some {
                                  target_eq := targetEq
                                  readiness
                                  run
                                  trace
                                  unit
                                  function_emit_eq := functionEmitEq
                                  partialApplications
                                  lowered
                                  lower_eq := lowerEq
                                  initialization_render_eq := by
                                    simpa only [initializationEq] using
                                      initializationRenderEq
                                  header_eq := headerEq
                                  function_section_eq := functionSectionEq
                                  footer_eq := footerEq
                                  output_eq := outputEq
                                }
                              else
                                none
                            else
                              none
                          else
                            none
                        else
                          none
                      else
                        none
                  | .error _ =>
                      none
              | .error _ =>
                  none
          | .error _ =>
              none
      | .error _ =>
          none
  | none =>
      none

/--
Check a stage trace only when the direct emitter and Clight lowerer use the
same target model.
-/
def certify
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    (run :
      Public.ResolvedEmitCForDeclsRun
        moduleName declarationNames output resolved)
    (runtime : Resolve.RuntimeBoundary)
    (clightContext : ToClight.Context)
    (trace : Trace) :
    Option
      (VerifiedStageTrace
        moduleName declarationNames output resolved
        runtime clightContext) :=
  if targetEq : runtime.target = clightContext.target then
    certifyMatchingTarget run runtime clightContext targetEq trace
  else
    none

/--
Under a verified stage trace, `output` is the file header, the rendered function-section unit, the
traced initialization and `main` text, and the file footer, in that order.
-/
theorem VerifiedStageTrace.output_eq_append
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (trace :
      VerifiedStageTrace
        moduleName declarationNames output resolved
        runtime clightContext) :
    output =
      Envelope.fileHeaderText
          moduleName resolved.environment.imports ++
        trace.unit.render ++
        trace.trace.initializationAndMain ++
        Envelope.fileFooterText := by
  calc
    output = trace.trace.render :=
      trace.output_eq
    _ =
        Envelope.fileHeaderText
            moduleName resolved.environment.imports ++
          trace.unit.render ++
          trace.trace.initializationAndMain ++
          Envelope.fileFooterText := by
      rw [Trace.render, trace.header_eq,
        trace.function_section_eq, trace.footer_eq]

/--
Convert a checked stage trace directly into the complete generated-C
certificate. No substring search or output-boundary discovery occurs here.
-/
def VerifiedStageTrace.toGeneratedCTranslationUnitCertificate
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (trace :
      VerifiedStageTrace
        moduleName declarationNames output resolved
        runtime clightContext) :
    Pipeline.GeneratedCTranslationUnitCertificate
      moduleName declarationNames output resolved
      runtime clightContext :=
  let functionSection :
      Pipeline.FunctionSectionCertificate
        resolved runtime clightContext output := {
    target_eq := trace.target_eq
    readiness := trace.readiness
    unit := trace.unit
    emit_eq := trace.function_emit_eq
    partialApplications := trace.partialApplications
    before := trace.trace.header
    after :=
      trace.trace.initializationAndMain ++ trace.trace.footer
    output_eq := by
      calc
        output = trace.trace.render :=
          trace.output_eq
        _ =
            trace.trace.header ++ trace.unit.render ++
              (trace.trace.initializationAndMain ++
                trace.trace.footer) := by
          rw [Trace.render, trace.function_section_eq]
          simp only [String.append_assoc]
    lowered := trace.lowered
    lower_eq := trace.lower_eq
  }
  let envelope :
      Pipeline.FileEnvelopeCertificate
        moduleName declarationNames output resolved
        runtime clightContext := {
    functionSection
    initializationAndMain := trace.trace.initializationAndMain
    header_eq := trace.header_eq
    footer_eq := by
      change
        trace.trace.initializationAndMain ++ trace.trace.footer =
          trace.trace.initializationAndMain ++ Envelope.fileFooterText
      rw [trace.footer_eq]
  }
  {
    envelope
    initializationText := trace.trace.initializationAndMain
    initialization_render_eq := trace.initialization_render_eq
    envelope_initialization_eq := rfl
  }

/--
The trace interface implies the same exact public-run, initialization,
Clight-lowering, and complete generated-C equation as the search-based
certificate path.
-/
theorem VerifiedStageTrace.sound
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (trace :
      VerifiedStageTrace
        moduleName declarationNames output resolved
        runtime clightContext) :
    (OutputComposition.emitCForDeclsViaBridge
          moduleName declarationNames
        |>.run trace.run.coreContext trace.run.coreState)
        trace.run.emitIOState =
      EST.Out.ok
        (output, trace.run.emitFinalCoreState)
        trace.run.emitFinalIOState ∧
    Initialization.initializationAndMainText
        moduleName resolved.environment
        resolved.localDeclarations =
      .ok trace.trace.initializationAndMain ∧
    ToClight.lowerTranslationUnit
        clightContext trace.unit =
      .ok trace.lowered ∧
    output =
      Envelope.fileHeaderText
          moduleName resolved.environment.imports ++
        trace.unit.render ++
        trace.trace.initializationAndMain ++
        Envelope.fileFooterText :=
  ⟨(Pipeline.Public.ResolvedEmitCForDeclsRun.toEmitterBridge trace.run).bridge_run_eq,
    trace.toGeneratedCTranslationUnitCertificate.sound⟩

/--
Some verified stage trace for `runtime` and `clightContext` has `run` as its
public-emitter run. Proving this for every successful run is the open
universal output-refinement goal.
-/
def HasVerifiedStageTrace
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    (run :
      Public.ResolvedEmitCForDeclsRun
        moduleName declarationNames output resolved)
    (runtime : Resolve.RuntimeBoundary)
    (clightContext : ToClight.Context) : Prop :=
  ∃ trace :
      VerifiedStageTrace
        moduleName declarationNames output resolved
        runtime clightContext,
    trace.run = run

/--
If `run` has a verified stage trace, then `resolved.emit runtime` returns some unit, the initialization
renderer returns some text, the unit lowers to Clight, and `output` is the file header, the rendered
unit, that text, and the file footer, in that order.
-/
theorem HasVerifiedStageTrace.sound
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {run :
      Public.ResolvedEmitCForDeclsRun
        moduleName declarationNames output resolved}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (hasTrace : HasVerifiedStageTrace run runtime clightContext) :
    ∃ unit initializationAndMain lowered,
      resolved.emit runtime = .ok unit ∧
      Initialization.initializationAndMainText
          moduleName resolved.environment resolved.localDeclarations =
        .ok initializationAndMain ∧
      ToClight.lowerTranslationUnit clightContext unit =
        .ok lowered ∧
      output =
        Envelope.fileHeaderText
            moduleName resolved.environment.imports ++
          unit.render ++
          initializationAndMain ++
          Envelope.fileFooterText := by
  rcases hasTrace with ⟨trace, rfl⟩
  exact ⟨trace.unit, trace.trace.initializationAndMain,
    trace.lowered, trace.function_emit_eq,
    trace.initialization_render_eq, trace.lower_eq,
    trace.output_eq_append⟩

/--
The existing checked complete-output certificate, together with an exact
public-emitter run for the same output, determines a verified four-stage
trace. This direction retains its original checked decomposition; the converse
constructor above is the path that does not perform a search.
-/
def ofGeneratedCTranslationUnitCertificate
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (certificate :
      Pipeline.GeneratedCTranslationUnitCertificate
        moduleName declarationNames output resolved
        runtime clightContext)
    (run :
      Public.ResolvedEmitCForDeclsRun
        moduleName declarationNames output resolved) :
    VerifiedStageTrace
      moduleName declarationNames output resolved
      runtime clightContext := {
  target_eq :=
    certificate.envelope.functionSection.target_eq
  readiness :=
    certificate.envelope.functionSection.readiness
  run := run
  trace := {
    header :=
      Envelope.fileHeaderText
        moduleName resolved.environment.imports
    functionSection :=
      certificate.envelope.functionSection.unit.render
    initializationAndMain := certificate.initializationText
    footer := Envelope.fileFooterText
  }
  unit := certificate.envelope.functionSection.unit
  function_emit_eq :=
    certificate.envelope.functionSection.emit_eq
  partialApplications :=
    certificate.envelope.functionSection.partialApplications
  lowered := certificate.envelope.functionSection.lowered
  lower_eq :=
    certificate.envelope.functionSection.lower_eq
  initialization_render_eq :=
    certificate.initialization_render_eq
  header_eq := rfl
  function_section_eq := rfl
  footer_eq := rfl
  output_eq := certificate.output_eq
}

/--
A generated-C certificate and a public-emitter run for the same output give `HasVerifiedStageTrace`
for that run, through `ofGeneratedCTranslationUnitCertificate`.
-/
theorem Pipeline.GeneratedCTranslationUnitCertificate.hasVerifiedStageTrace
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    (certificate :
      Pipeline.GeneratedCTranslationUnitCertificate
        moduleName declarationNames output resolved
        runtime clightContext)
    (run :
      Public.ResolvedEmitCForDeclsRun
        moduleName declarationNames output resolved) :
    HasVerifiedStageTrace run runtime clightContext :=
  ⟨ofGeneratedCTranslationUnitCertificate certificate run, rfl⟩

end CertiLean.EmitC.StageTrace
