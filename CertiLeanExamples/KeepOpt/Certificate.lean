/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.Globals
import CertiLeanExamples.KeepOpt.Source
import CertiLean.Simulation.Concrete.Main.Program
import CertiLean.CompCert.V318.IdentifierNodup
import CertiLean.Tactic.Certify.Certificate
import CertiLean.EndToEnd.Target

/-!
# The checked complete program generated for `keepOpt`

Every certificate of the generated-C pipeline, built by the kernel for the data
recorded in `CertiLeanExamples.KeepOpt.Source`:

* the function-section, file-envelope, and translation-unit certificates for
  `output`, the C file the real emitter produces for the module; `output`,
  `functionSection`, `initializationText`, `resolved` and `runtime` are added by
  `certilean_certificate`, and the kernel checks that the transparent emitter on
  `recording` produces `functionSection` and `initializationText` (`emit_eq`,
  `initializationText_eq`);
* `header`, the replacement runtime header computed by
  `InlineRuntimeHeaderClight.build` for the LP64 context (the header of
  `Config.lp64InlineClosure`), with the source-stage `lean_box` and literal
  boundaries obtained from it
  (`InlineRuntimeHeaderClight.boxCertificate_of_build` and
  `literalCertificate_of_build` at `header_eq`, an example in
  `CertiLeanTest.EndToEnd.HeaderClaims`) and its external declarations of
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

Each computation is evaluated by the kernel (`decide +kernel` or `kernel_rfl`),
except `loweredUnit`, which the interpreter computes and the kernel checks
(`kernel_eval`); the `ofChecks` constructors of
`EndToEnd.Evaluation.Certificates` build the translation-unit certificate from
these checks; no proof runs Lean's compiler or emitter (`check_bridge recording`
in `CertiLeanExamples.KeepOpt.Source` runs them outside any proof).
-/

namespace CertiLean.EndToEnd.KeepOpt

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

certilean_certificate emit_eq

certilean_certificate initializationText_eq

certilean_certificate translationUnit

certilean_certificate functionSectionCertificate

/-! ## Initialization, the header, and the assembled program -/

certilean_certificate build_eq

certilean_certificate render_eq

certilean_certificate unit

/--
The Clight lowering of the complete unit, computed by the interpreter and checked once by the
kernel (`loweredUnit_eq`), so that the checks of the assembled program read its names.
-/
kernel_eval +compile loweredUnit : ToClight.LoweredTranslationUnit :=
  ToClight.lowerTranslationUnit clightContext unit

certilean_certificate clight

/--
The replacement runtime header built by `InlineRuntimeHeaderClight.build` for
the LP64 context: the header `lp64InlineClosureHeader` of
`Config.lp64InlineClosure`, evaluated once by the kernel. No imported
initializer is added: generated code declares those itself.
-/
noncomputable def header : Program.HeaderBoundary :=
  lp64InlineClosureHeader

/-- `InlineRuntimeHeaderClight.build` succeeds on the LP64 context with no imported initializer, with the result
`header`. -/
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

certilean_certificate strings

/-- The LP64 CompCert helpers and `header` define distinct names. -/
certilean_certificate prelude_nodup (numbers := lp64InlineClosureReservedNumbers)
  (numbers_eq := lp64InlineClosureFacts_reservedNumbers)

/--
No name of the string globals or lowered definitions is a name of the LP64 CompCert helpers or
of `header`: the test of their numbers against `lp64InlineClosureReservedNumbers`.
-/
certilean_certificate lowered_disjoint (numbers := lp64InlineClosureReservedNumbers)
  (numbers_eq := lp64InlineClosureFacts_reservedNumbers)

certilean_certificate programCertificate (header := header)

/--
The assembled program with the checked composite environment of the
replacement runtime header.
-/
noncomputable def checked : Concrete.CheckedProgram :=
  programCertificate.lp64_headerCheckedProgram [] header_eq

certilean_certificate checked_input

/-! ## The generated function -/

/-- The C definition the emitter produces for `keepOpt`. -/
certilean_certificate definition

certilean_certificate definition_eq

certilean_certificate lowered

certilean_certificate lowered_eq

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
certilean_certificate identifier

certilean_certificate lookup_identifier

certilean_certificate function_mem

end CertiLean.EndToEnd.KeepOpt
