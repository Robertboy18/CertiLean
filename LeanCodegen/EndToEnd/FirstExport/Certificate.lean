/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.DropExport.Certificate
import LeanCodegen.EndToEnd.FirstExport.Source

/-!
# The checked complete program generated for `firstExport`

Every certificate of the generated-C pipeline, built by the kernel for the data
recorded in `EndToEnd.FirstExport.Source`:

* the function-section, file-envelope, and translation-unit certificates for
  `output`, the C file the real emitter produces for the module;
* the runtime header `DropExport.header` (`DataRuntimeHeaderClight.lp64Header`), which
  supplies the pinned Clight1 bodies of `lean_dec_ref` and the helpers it
  calls (`DropExport.releaseHeader`), with its external declarations of the
  increment functions (`ownershipHeader`); `firstExport` calls `lean_inc` and
  `lean_dec_ref`;
* `programCertificate`, the `Program.Certificate` of the whole file, whose
  CompCert program is `Program.assembled` of the LP64 helpers,
  `DropExport.header` and the lowered unit (`Program.assemble_eq_ok`, from
  `DropExport.prelude_nodup` and the checks of the lowered names);
* `checked`, the program with the checked composite environment of the header
  (`DropExport.checkedOf`), on which the concrete Clight model is defined; and
* `lowered`, the Clight lowering of the C function `t3_first_export`, whose
  body is `v_fst_2_ = lean_ctor_get(v_p_1_, 0); lean_inc(v_fst_2_);
  lean_dec_ref(v_p_1_); return v_fst_2_;` under the label `_start`
  (`lowered_body`), and which `checked` defines (`function_mem`).

Each computation is evaluated by the kernel (`decide +kernel` or
`kernel_rfl`), and the `ofChecks` constructors of
`EndToEnd.Evaluation.Certificates` build the certificates from these checks; no
emitter run occurs in this module.
-/

namespace LeanCodegen.EndToEnd.FirstExport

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

/-- The complete generated C file and its Clight lowering. -/
def clight :
    Clight.Certificate moduleName declarationNames output resolved
      runtime clightContext :=
  .ofChecks translationUnit build_eq render_eq (by decide +kernel)
    (by decide +kernel)

/--
The header declares `lean_inc`, `lean_inc_ref`, `lean_inc_n` and `lean_inc_ref_n` as external
functions; `firstExport` calls `lean_inc`.
-/
theorem ownershipHeader :
    Nonempty
      (OwnershipHeaderClight.HeaderBoundaryCertificate clightContext
        DropExport.header) :=
  DataRuntimeHeaderClight.ownershipCertificate_of_build clightContext [] DropExport.header
    DropExport.header_eq

/-- The string globals of the lowered unit, in the order of the lowering. -/
def strings : Program.StringGlobalOrder clight.lowered.stringGlobals :=
  ⟨clight.lowered.stringGlobals, List.Perm.refl _⟩

/--
The complete-program certificate of the generated C file `output`: its program is
`Program.assembled` of the LP64 helpers, `DropExport.header` and the lowered unit.
-/
noncomputable def programCertificate :
    Program.Certificate moduleName declarationNames output resolved
      runtime clightContext DropExport.header main where
  clight := clight
  strings := strings
  program := Program.assembled lp64Helpers DropExport.header clight.lowered strings main
  assemble_eq :=
    Program.assemble_eq_ok lp64Helpers_eq
      (Program.nodup_of_prelude DropExport.prelude_nodup (by identifiers_nodup)
        (by decide +kernel))
      (by decide +kernel)

/-- The assembled program with the checked composite environment of the header. -/
noncomputable def checked : Concrete.CheckedProgram :=
  DropExport.checkedOf programCertificate.program
    (Program.assemble_compositeTypes_eq clightContext DropExport.header
      programCertificate.clight.lowered programCertificate.strings main programCertificate.program
      programCertificate.assemble_eq)

codegen_certificate checked_input

/-! ## The generated function -/

/-- The C definition the emitter produces for `firstExport`. -/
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
The Clight body of `firstExport`'s C function: under the label `_start`, the
call of `lean_object * lean_ctor_get(lean_object *, unsigned)` on `v_p_1_` and
the `int` constant `0` into the compiler-generated temporary
`freshIdentifier 0`, the assignment of that temporary to the `lean_object *`
local `v_fst_2_`, the call `lean_inc(v_fst_2_)`, the call
`lean_dec_ref(v_p_1_)`, then `return v_fst_2_`, where `v_p_1_` is the
`lean_object *` parameter.
-/
theorem lowered_body :
    lowered.function.body =
      .label (LP64ClightContext.sourceIdentifier "_start")
        (.sequence
          (.sequence
            (.sequence .skip
              (.call (some (LP64ClightContext.freshIdentifier 0))
                (.variable (LP64ClightContext.sourceIdentifier "lean_ctor_get")
                  (.function [objectPointer, ToClight.intType .unsigned] objectPointer
                    Clight.defaultCallingConvention))
                [.variable (LP64ClightContext.sourceIdentifier "v_p_1_") objectPointer,
                  .constInt 0 (ToClight.intType .signed)]))
            (.assign
              (.variable (LP64ClightContext.sourceIdentifier "v_fst_2_") objectPointer)
              (.tempVariable (LP64ClightContext.freshIdentifier 0) objectPointer)))
          (.sequence
            (.sequence .skip
              (.call none
                (.variable (LP64ClightContext.sourceIdentifier "lean_inc")
                  (.function [objectPointer] .void Clight.defaultCallingConvention))
                [.variable (LP64ClightContext.sourceIdentifier "v_fst_2_") objectPointer]))
            (.sequence
              (.sequence .skip
                (.call none
                  (.variable (LP64ClightContext.sourceIdentifier "lean_dec_ref")
                    (.function [objectPointer] .void Clight.defaultCallingConvention))
                  [.variable (LP64ClightContext.sourceIdentifier "v_p_1_") objectPointer]))
              (.sequence .skip
                (.return (some
                  (.variable (LP64ClightContext.sourceIdentifier "v_fst_2_")
                    objectPointer))))))) := by
  kernel_rfl

/-- The CompCert identifier `t3_first_export` of `firstExport`'s C function. -/
def identifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier definition.name

codegen_certificate lookup_identifier

codegen_certificate function_mem

end LeanCodegen.EndToEnd.FirstExport
