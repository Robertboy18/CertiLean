/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Evaluation.Globals
import LeanCodegen.EndToEnd.KeepOpt.Source
import LeanCodegen.Simulation.Concrete.Main.Program
import LeanCodegen.Tactic.IdentifierNodup
import LeanCodegen.Tactic.Codegen.Certificate
import LeanCodegen.EndToEnd.Target

/-!
# The checked complete program generated for `keepOpt`

Every certificate of the generated-C pipeline, built by the kernel for the data
recorded in `EndToEnd.KeepOpt.Source`:

* the function-section, file-envelope, and translation-unit certificates for
  `output`, the C file the real emitter produces for the module;
* `header`, the replacement runtime header computed by
  `InlineRuntimeHeaderClight.build` for the LP64 context (the header of
  `Config.lp64InlineClosure`), with the source-stage `lean_box` and literal
  boundaries obtained from it
  (`InlineRuntimeHeaderClight.boxCertificate_of_build` and
  `literalCertificate_of_build` at `header_eq`, an example in
  `LeanCodegenTest.EndToEnd.HeaderForms`) and its external declarations of
  `lean_inc`, `lean_inc_ref`, `lean_inc_n` and `lean_inc_ref_n`
  (`ownershipHeader`); `keepOpt` calls `lean_inc`;
* `programCertificate`, the `Program.Certificate` of the whole file, whose
  program is `Program.assembled` of the LP64 helpers, `header` and the
  lowered unit (`Program.assemble_eq_ok`, from the distinct names of the
  prelude, `prelude_nodup`, and of the lowered unit);
* `checked`, the program with the checked composite environment of the
  replacement header, on which the concrete Clight model is defined; and
* `lowered`, the Clight lowering of the C function of `keepOpt`, whose body is
  `lean_inc(v_p_1_); return v_p_1_;` under the label `_start`
  (`lowered_body`), and which `checked` defines (`function_mem`).

Each computation is evaluated by the kernel (`decide +kernel` or
`kernel_rfl`), except `loweredUnit`, which the interpreter computes and the
kernel checks (`kernel_eval`); the `ofChecks` constructors of
`EndToEnd.Evaluation.Certificates` build the translation-unit certificate from
these checks; no emitter run occurs in this module.
-/

namespace LeanCodegen.EndToEnd.KeepOpt

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

/-! ## The function section -/

codegen_certificate emit_eq

codegen_certificate initializationText_eq

/-- The decomposition of `output`, from the kernel's checks of the function section. -/
def translationUnit :
    Pipeline.GeneratedCTranslationUnitCertificate moduleName declarationNames
      output resolved runtime clightContext :=
  .ofChecks rfl (by decide +kernel) emit_eq (by decide +kernel)
    (by decide +kernel) initializationText_eq rfl

/-- The function section of `output`, its emission, and its lowering. -/
def functionSectionCertificate :
    Pipeline.FunctionSectionCertificate resolved runtime clightContext
      output :=
  translationUnit.envelope.functionSection

/-! ## Initialization, the header, and the assembled program -/

codegen_certificate build_eq

codegen_certificate render_eq

/-- The complete Surface C unit: the function section and initialization. -/
def unit : Surface.TranslationUnit :=
  sections.withFunctionSection translationUnit.envelope.functionSection.unit
    clightContext.target.charSignedness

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
  partialApplications :=
    okValue (PartialApplicationCallableReadiness.check resolved runtime unit)
      (by decide +kernel)
  lowered := loweredUnit
  lower_eq := loweredUnit_eq

/--
The replacement runtime header built by `InlineRuntimeHeaderClight.build` for
the LP64 context: the header `lp64InlineClosureHeader` of
`Config.lp64InlineClosure`, evaluated once by the kernel. No imported
initializer is added: generated code declares those itself.
-/
noncomputable def header : Program.HeaderBoundary :=
  lp64InlineClosureHeader

theorem header_eq :
    InlineRuntimeHeaderClight.build clightContext [] = .ok header :=
  lp64InlineClosureHeader_eq

/--
The replacement header declares the four increment functions `lean_inc`,
`lean_inc_ref`, `lean_inc_n` and `lean_inc_ref_n` as external functions with
their exact types; none of them is among the names its inline slice defines.
-/
theorem ownershipHeader :
    Nonempty
      (OwnershipHeaderClight.HeaderBoundaryCertificate clightContext header) := by
  obtain ⟨inc⟩ :=
    InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build
      clightContext [] header (OwnershipHeaderClight.incSpec clightContext)
      (InlineRuntimeHeaderClight.mem_externalSpecs
        (OwnershipHeaderClight.incSpec_mem_externalSpecs clightContext) rfl)
      header_eq
  obtain ⟨incRef⟩ :=
    InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build
      clightContext [] header (OwnershipHeaderClight.incRefSpec clightContext)
      (InlineRuntimeHeaderClight.mem_externalSpecs
        (OwnershipHeaderClight.incRefSpec_mem_externalSpecs clightContext) rfl)
      header_eq
  obtain ⟨incN⟩ :=
    InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build
      clightContext [] header (OwnershipHeaderClight.incNSpec clightContext)
      (InlineRuntimeHeaderClight.mem_externalSpecs
        (OwnershipHeaderClight.incNSpec_mem_externalSpecs clightContext) rfl)
      header_eq
  obtain ⟨incRefN⟩ :=
    InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build
      clightContext [] header (OwnershipHeaderClight.incRefNSpec clightContext)
      (InlineRuntimeHeaderClight.mem_externalSpecs
        (OwnershipHeaderClight.incRefNSpec_mem_externalSpecs clightContext) rfl)
      header_eq
  exact ⟨{
    incIdentifier := inc.identifier
    incRefIdentifier := incRef.identifier
    incNIdentifier := incN.identifier
    incRefNIdentifier := incRefN.identifier
    incIdentifier_eq := inc.identifier_eq
    incRefIdentifier_eq := incRef.identifier_eq
    incNIdentifier_eq := incN.identifier_eq
    incRefNIdentifier_eq := incRefN.identifier_eq
    incMember := inc.member
    incRefMember := incRef.member
    incNMember := incN.member
    incRefNMember := incRefN.member
  }⟩

/-- The string globals of the lowered unit, in the order of the lowering. -/
def strings : Program.StringGlobalOrder clight.lowered.stringGlobals :=
  ⟨clight.lowered.stringGlobals, List.Perm.refl _⟩

/-- The LP64 CompCert helpers and `header` define distinct names. -/
theorem prelude_nodup : ((lp64Helpers ++ header.definitions).map Prod.fst).Nodup :=
  lp64InlineClosurePrelude_nodup

/--
No name of the string globals or lowered definitions is a name of the LP64 CompCert helpers or
of `header`: the test of their numbers against `lp64InlineClosureReservedNumbers`.
-/
theorem lowered_disjoint :
    ∀ name ∈ (strings.ordered ++ clight.lowered.definitions).map Prod.fst,
      name ∉ (lp64Helpers ++ header.definitions).map Prod.fst := by
  refine not_mem_of_natDisjointCheck_map Clight.Positive.toNat ?_
  rw [show ((lp64Helpers ++ header.definitions).map Prod.fst).map Clight.Positive.toNat =
    lp64InlineClosureReservedNumbers from lp64InlineClosureFacts_reservedNumbers]
  decide +kernel

/--
The complete-program certificate of the generated C file `output`: its program is
`Program.assembled` of the LP64 helpers, `header` and the lowered unit.
-/
noncomputable def programCertificate :
    Program.Certificate moduleName declarationNames output resolved
      runtime clightContext header main where
  clight := clight
  strings := strings
  program := Program.assembled lp64Helpers header clight.lowered strings main
  assemble_eq :=
    Program.assemble_eq_ok lp64Helpers_eq
      (Program.nodup_of_prelude prelude_nodup (by identifiers_nodup) lowered_disjoint)
      (by decide +kernel)

/--
The assembled program with the checked composite environment of the
replacement runtime header.
-/
noncomputable def checked : Concrete.CheckedProgram :=
  programCertificate.lp64_headerCheckedProgram [] header_eq

codegen_certificate checked_input

/-! ## The generated function -/

/-- The C definition the emitter produces for `keepOpt`. -/
def definition : Surface.FunctionDefinition :=
  (okValue
      (Direct.emitFunctionDefinition (resolved.context runtime)
        internalDeclaration)
      (by decide +kernel)).get
    (by decide +kernel)

codegen_certificate definition_eq

/-- The checked Clight lowering of `definition`. -/
def lowered : ToClight.LoweredFunction :=
  okValue (ToClight.lowerFunction clightContext definition {})
    (by decide +kernel)

codegen_certificate lowered_eq

/--
The Clight body of `keepOpt`'s C function: under the label `_start`, the call
`lean_inc(v_p_1_)` of the external `void lean_inc(lean_object *)`, then
`return v_p_1_`, where `v_p_1_` is the `lean_object *` parameter.
-/
theorem lowered_body :
    lowered.function.body =
      .label (LP64ClightContext.sourceIdentifier "_start")
        (.sequence
          (.sequence .skip
            (.call none
              (.variable (LP64ClightContext.sourceIdentifier "lean_inc")
                (.function [objectPointer] .void
                  Clight.defaultCallingConvention))
              [.variable (LP64ClightContext.sourceIdentifier "v_p_1_")
                objectPointer]))
          (.sequence .skip
            (.return (some
              (.variable (LP64ClightContext.sourceIdentifier "v_p_1_")
                objectPointer))))) := by
  kernel_rfl

/-- The CompCert identifier of `keepOpt`'s C function. -/
def identifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier definition.name

codegen_certificate lookup_identifier

codegen_certificate function_mem

end LeanCodegen.EndToEnd.KeepOpt
