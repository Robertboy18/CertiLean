/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Tactic.Certify.Reduction
public meta import CertiLean.Runtime.Header.Data
public meta import CertiLean.EndToEnd.Target
import all CertiLeanExamples.DropExport.Source
public import CertiLeanExamples.DropExport.Source
public import CertiLean.Simulation.Concrete.Main.Program
public import CertiLean.CompCert.V318.IdentifierNodup
public import CertiLean.Tactic.Certify.Certificate
public import CertiLean.EndToEnd.Target

/-!
# The checked complete program generated for `dropExport`

Every certificate of the generated-C pipeline, built by the kernel for the data
recorded in `CertiLeanExamples.DropExport.Source`:

* the function-section, file-envelope, and translation-unit certificates for
  `output`, the C file the real emitter produces for the module; `output`,
  `functionSection`, `initializationText`, `resolved` and `runtime` are added by
  `certilean_certificate`, and the kernel checks that the transparent emitter on
  `recording` produces `functionSection` and `initializationText` (`emit_eq`,
  `initializationText_eq`);
* `header`, the runtime header of `DataRuntimeHeaderClight.build` for the LP64
  context, evaluated once by `kernel_eval`, which supplies the pinned Clight1
  bodies of `lean_dec_ref` and the helpers it calls, with the source-stage
  `lean_box` and literal boundaries obtained from it (`headerCertificates`) and
  its `lean_dec` / `lean_dec_ref` chain (`releaseHeader`); `dropExport` calls
  `lean_dec_ref`; `prelude_nodup`: the LP64 CompCert helpers and `header` define
  distinct names;
* `programCertificate`, the `Program.Certificate` of the whole file, whose
  CompCert program is `Program.assembled` of the helpers, `header` and the
  lowered unit (`Program.assemble_eq_ok`, from `prelude_nodup` and the checks
  of the lowered names, so the kernel does not rerun the assembly);
* `checked`, the program with the checked composite environment of the header,
  on which the concrete Clight model is defined; and
* `lowered`, the Clight lowering of the C function `t3_drop_export`, whose body
  is `lean_dec_ref(v_p_1_); v___x_2_ = 7; return v___x_2_;` under the label
  `_start` (`lowered_body`), and which `checked` defines (`function_mem`).

Each computation is evaluated by the kernel (`decide +kernel`, `kernel_eval` or
`kernel_rfl`); no proof runs Lean's compiler or emitter (`check_bridge recording`
in `CertiLeanExamples.DropExport.Source` runs them outside any proof). `FirstExport` reuses `header`,
`prelude_nodup` and `checkedOf`.

`lake exe certify` certifies `dropExport` on the counted route, under the premises
`ArgumentsReady` and `CountsReady` (`ArgumentsCountedRefines`). This module holds no
execution proof, only the kernel-checked certificates of the program, which
`EndToEnd.FirstExport` reuses.
-/

@[expose] public section

namespace CertiLean.EndToEnd.DropExport

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

certilean_certificate resolved

certilean_certificate runtime

certilean_certificate functionSection

certilean_certificate initializationText

certilean_certificate output

/-! ## The function section -/

/-- The finite readiness checks of the function section. -/
def readiness : FunctionSectionReadiness.Certificate resolved runtime :=
  (FunctionSectionReadiness.check resolved runtime).get (by decide +kernel)

certilean_certificate emit_eq

certilean_certificate initializationText_eq

/-- The callable-occurrence checks of the function section. -/
def partialApplications :
    PartialApplicationCallableReadiness.Certificate resolved runtime
      functionSection :=
  okValue (PartialApplicationCallableReadiness.check resolved runtime
    functionSection) (by decide +kernel)

/-- The checked Clight lowering of the function section. -/
def loweredFunctionSection : ToClight.LoweredTranslationUnit :=
  okValue (ToClight.lowerTranslationUnit clightContext functionSection)
    (by decide +kernel)

/-- The function section of `output`, its emission, and its lowering. -/
def functionSectionCertificate :
    Pipeline.FunctionSectionCertificate resolved runtime clightContext
      output where
  target_eq := rfl
  readiness := readiness
  unit := functionSection
  emit_eq := emit_eq
  partialApplications := partialApplications
  before := Envelope.fileHeaderText moduleName environment.imports
  after := initializationText ++ Envelope.fileFooterText
  output_eq := by
    simp only [output, String.append_assoc]
  lowered := loweredFunctionSection
  lower_eq := eq_okValue _ _

/-! ## The generated C file -/

/-- The header and footer around the function section of `output`. -/
def envelope :
    Pipeline.FileEnvelopeCertificate moduleName declarationNames output
      resolved runtime clightContext where
  functionSection := functionSectionCertificate
  initializationAndMain := initializationText
  header_eq := rfl
  footer_eq := rfl

/-- The complete decomposition of `output`. -/
def translationUnit :
    Pipeline.GeneratedCTranslationUnitCertificate moduleName declarationNames
      output resolved runtime clightContext where
  envelope := envelope
  initializationText := initializationText
  initialization_render_eq := initializationText_eq
  envelope_initialization_eq := rfl

/-! ## Initialization, the header, and the assembled program -/

certilean_certificate build_eq

certilean_certificate render_eq

/-- The complete Surface C unit: the function section and initialization. -/
def unit : Surface.TranslationUnit :=
  sections.withFunctionSection functionSection
    clightContext.target.charSignedness

/-- The callable-occurrence checks of the complete unit. -/
def unitPartialApplications :
    PartialApplicationCallableReadiness.Certificate resolved runtime
      unit :=
  okValue (PartialApplicationCallableReadiness.check resolved runtime
    unit) (by decide +kernel)

/--
The Clight lowering of the complete unit, computed by the interpreter and checked once by the
kernel (`loweredUnit_eq`), so that the checks of the assembled program read its names.
-/
kernel_eval +compile loweredUnit : ToClight.LoweredTranslationUnit :=
  ToClight.lowerTranslationUnit clightContext unit

/-- The complete generated C file and its Clight lowering. -/
def clight :
    Clight.Certificate moduleName declarationNames output resolved
      runtime clightContext where
  source := translationUnit
  sections := sections
  build_eq := build_eq
  render_eq := render_eq
  partialApplications := unitPartialApplications
  lowered := loweredUnit
  lower_eq := loweredUnit_eq

set_option maxRecDepth 32768 in
/--
The runtime header of `DataRuntimeHeaderClight.build` for the LP64 context (the value of
`DataRuntimeHeaderClight.lp64Header`): the replacement header of
`InlineRuntimeHeaderClight.build` with the pinned reference-count bodies added. No imported
initializer is added: generated code declares those itself.
-/
kernel_eval +compile header : Program.HeaderBoundary :=
  DataRuntimeHeaderClight.build clightContext []

/-- The LP64 CompCert helpers and `header` define distinct names. -/
certilean_certificate prelude_nodup

/--
The header supplies the source-stage `lean_box` and literal boundaries
consumed by the straight-line `let` edges.
-/
theorem headerCertificates :
    Nonempty
        (Clight1.BoxHeader.HeaderBoundaryCertificate clightContext header) ∧
      Nonempty
        (Clight1.LiteralRuntimeHeader.BoundaryCertificate clightContext
          header) :=
  ⟨DataRuntimeHeaderClight.boxCertificate_of_build _ _ _ header_eq,
    DataRuntimeHeaderClight.literalCertificate_of_build _ _ _ header_eq⟩

/--
The header defines the Clight1 `lean_dec` / `lean_dec_ref` chain: the bodies
of `lean_internal_get_rc`, `lean_internal_sub_rc`, `lean_dec_ref` and
`lean_dec`, the adapted external `lean_is_scalar`, and the external
`lean_dec_ref_cold`, at identifiers whose projection identifiers are those of the
generated-main inline header.
-/
theorem releaseHeader :
    ∃ ids,
      DataRuntimeHeaderClight.ReleaseBoundaryCertificate clightContext header
        ids ∧
        ids.projection = Concrete.Program.GeneratedMainInlineHeader.identifiers.projection :=
  DataRuntimeHeaderClight.releaseBoundaryCertificate_of_build clightContext []
    header Concrete.Program.GeneratedMainInlineHeader.identifiers
    Concrete.Program.GeneratedMainInlineHeader.identifiers_eq
    Concrete.Program.GeneratedMainInlineHeader.pointerBits_eq
    Concrete.Program.GeneratedMainInlineHeader.leanObjectType_eq header_eq

/-- The string globals in the order of the lowering. -/
def strings : Program.StringGlobalOrder loweredUnit.stringGlobals :=
  ⟨loweredUnit.stringGlobals, List.Perm.refl _⟩

/--
The complete-program certificate of the generated C file `output`: its program is
`Program.assembled` of the LP64 helpers, `header` and the lowered unit.
-/
noncomputable def programCertificate :
    Program.Certificate moduleName declarationNames output resolved
      runtime clightContext header main :=
  .ofUnit clight strings (Program.assembled lp64Helpers header loweredUnit strings main)
    (Program.assemble_eq_ok lp64Helpers_eq
      (Program.nodup_of_prelude prelude_nodup (by identifiers_nodup) (by decide +kernel))
      (by decide +kernel))

/--
The checked program of an assembled program `input` whose composite types are those of
`header` (`compositeTypes_eq`): its composites are those of `InlineRuntimeHeaderClight.build`
(`DataRuntimeHeaderClight.build_compositeTypes_eq`).
-/
def checkedOf (input : Clight.ProgramInput)
    (compositeTypes_eq : input.compositeTypes = header.compositeTypes) :
    Concrete.CheckedProgram where
  input := input
  composites := Concrete.Program.GeneratedMainInlineHeader.compositeEnvironment
  compositeCheck := by
    have headerCompositeTypes_eq :
        header.compositeTypes =
          Clight1Header.compositeTypes
              Concrete.Program.GeneratedMainInlineHeader.identifiers ++
            [OnceCellClight.composite LP64ClightContext.onceCellIdentifiers] :=
      DataRuntimeHeaderClight.build_compositeTypes_eq clightContext [] header
        LP64ClightContext.onceCellIdentifiers
        Concrete.Program.GeneratedMainInlineHeader.identifiers
        LP64ClightContext.onceCellIdentifiers_eq
        Concrete.Program.GeneratedMainInlineHeader.identifiers_eq header_eq
    rw [compositeTypes_eq, headerCompositeTypes_eq]
    exact Concrete.Program.GeneratedMainInlineHeader.build_compositeEnvironment

/-- The assembled program with the checked composite environment of the header. -/
noncomputable def checked : Concrete.CheckedProgram :=
  checkedOf programCertificate.program
    (Program.assemble_compositeTypes_eq clightContext header
      programCertificate.clight.lowered programCertificate.strings main programCertificate.program
      programCertificate.assemble_eq)

certilean_certificate checked_input

/-! ## The generated function -/

/-- The C definition the emitter produces for `dropExport`. -/
certilean_certificate definition

certilean_certificate lowered

export CertiLean.EmitC.ScalarClight (uint32Type)

/--
The Clight body of `dropExport`'s C function: under the label `_start`, the
call `lean_dec_ref(v_p_1_)` of `void lean_dec_ref(lean_object *)`, the
assignment `v___x_2_ = 7` of the `int` constant `7`, then `return v___x_2_`,
where `v_p_1_` is the `lean_object *` parameter and `v___x_2_` the `uint32_t`
local.
-/
theorem lowered_body :
    lowered.function.body =
      .label (LP64ClightContext.sourceIdentifier "_start")
        (.sequence
          (.sequence .skip
            (.call none
              (.variable (LP64ClightContext.sourceIdentifier "lean_dec_ref")
                (.function [objectPointer] .void
                  Clight.defaultCallingConvention))
              [.variable (LP64ClightContext.sourceIdentifier "v_p_1_")
                objectPointer]))
          (.sequence
            (.sequence .skip
              (.assign
                (.variable (LP64ClightContext.sourceIdentifier "v___x_2_")
                  uint32Type)
                (.constInt 7 (ToClight.intType .signed))))
            (.sequence .skip
              (.return (some
                (.variable (LP64ClightContext.sourceIdentifier "v___x_2_")
                  uint32Type)))))) := by
  kernel_rfl

/-- The CompCert identifier `t3_drop_export` of `dropExport`'s C function. -/
certilean_certificate identifier

certilean_certificate lookup_identifier

certilean_certificate function_mem

end CertiLean.EndToEnd.DropExport
