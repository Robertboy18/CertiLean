/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Evaluation.Globals
import LeanCodegen.EndToEnd.MkPair32.Source
import LeanCodegen.Runtime.Header.DataSetters
import LeanCodegen.Simulation.Concrete.Main.Header
import LeanCodegen.Tactic.IdentifierNodup
import LeanCodegen.Tactic.Codegen.Certificate
import LeanCodegen.EndToEnd.Target

/-!
# The checked complete program generated for `mkPair32`

Every certificate of the generated-C pipeline, built by the kernel for the data
recorded in `EndToEnd.MkPair32.Source`:

* the function-section, file-envelope, and translation-unit certificates for
  `output`, the C file the real emitter produces for the module;
* `header`, the source-stage (pre-`SimplLocals`) slice of Lean 4.35's `lean.h`
  used by generated code, as computed by `DataSetterRuntimeHeaderClight.build`
  for the LP64 context (`DataSetterRuntimeHeaderClight.lp64Header`), which
  defines `lean_ctor_set_uint32` and the other integer and `size_t` setters
  by their Clight1 bodies;
* `programCertificate`, the `Program.Certificate` of the whole file, whose
  program is `Program.assembled` of the LP64 helpers, `header` and the
  lowered unit (`Program.assemble_eq_ok`, from the distinct names of the
  prelude, `prelude_nodup`, and of the lowered unit); and
* `checked`, its assembled CompCert program with the checked composite
  environment of the generated-main inline header, on which the concrete
  Clight model is defined.

Each computation is evaluated by the kernel (`decide +kernel` or
`kernel_rfl`), except `loweredUnit` and `reservedNumbers`, which the
interpreter computes and the kernel checks (`kernel_eval` and
`reservedNumbers_eq`); no emitter run occurs in this module.
-/

namespace LeanCodegen.EndToEnd.MkPair32

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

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
`DataSetterRuntimeHeaderClight.lp64Header`: the header of
`EndToEnd.DropExport` with the Clight1 bodies of the five integer and `size_t`
constructor setters in place of their external declarations. No imported
initializer is added: generated code declares those itself.
-/
def header : Program.HeaderBoundary :=
  GeneratedMain.DataSetterRuntimeHeaderClight.lp64Header

theorem header_eq :
    GeneratedMain.DataSetterRuntimeHeaderClight.build clightContext [] =
      .ok header :=
  GeneratedMain.DataSetterRuntimeHeaderClight.lp64Header_eq

/--
The numbers of the names that the LP64 CompCert helpers and `header` define, computed by the
interpreter when this module is elaborated; `reservedNumbers_eq` checks them in the kernel.
-/
def reservedNumbers : List Nat := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (Lean.toExpr
      (match Program.helperDefinitions clightContext,
          GeneratedMain.DataSetterRuntimeHeaderClight.build clightContext [] with
        | .ok helpers, .ok header =>
            ((helpers ++ header.definitions).map Prod.fst).map Clight.Positive.toNat
        | _, _ => []))

/-- `reservedNumbers` are the numbers of the names of the LP64 CompCert helpers and `header`. -/
theorem reservedNumbers_eq :
    ((lp64Helpers ++ header.definitions).map Prod.fst).map Clight.Positive.toNat =
      reservedNumbers := by
  decide +kernel

/-- The LP64 CompCert helpers and `header` define distinct names. -/
theorem prelude_nodup : ((lp64Helpers ++ header.definitions).map Prod.fst).Nodup :=
  nodup_of_natNodupCheck_map Clight.Positive.toNat (by rw [reservedNumbers_eq]; decide +kernel)

/-- The string globals of the lowered unit, in the order of the lowering. -/
def strings : Program.StringGlobalOrder clight.lowered.stringGlobals :=
  ⟨clight.lowered.stringGlobals, List.Perm.refl _⟩

/--
No name of the string globals or lowered definitions is a name of the LP64 CompCert helpers or
of `header`: the test of their numbers against `reservedNumbers`.
-/
theorem lowered_disjoint :
    ∀ name ∈ (strings.ordered ++ clight.lowered.definitions).map Prod.fst,
      name ∉ (lp64Helpers ++ header.definitions).map Prod.fst := by
  refine not_mem_of_natDisjointCheck_map Clight.Positive.toNat ?_
  rw [reservedNumbers_eq]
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
The assembled program with the checked composite environment of the header:
its composites are those of `InlineRuntimeHeaderClight.build`
(`DataSetterRuntimeHeaderClight.build_compositeTypes_eq`).
-/
noncomputable def checked : Concrete.CheckedProgram where
  input := programCertificate.program
  composites := Concrete.Program.GeneratedMainInlineHeader.compositeEnvironment
  compositeCheck := by
    have programCompositeTypes_eq :
        programCertificate.program.compositeTypes = header.compositeTypes :=
      Program.assemble_compositeTypes_eq clightContext header
        programCertificate.clight.lowered programCertificate.strings main programCertificate.program
        programCertificate.assemble_eq
    have headerCompositeTypes_eq :
        header.compositeTypes =
          GeneratedMain.Clight1Header.compositeTypes
              Concrete.Program.GeneratedMainInlineHeader.identifiers ++
            [OnceCellClight.composite LP64ClightContext.onceCellIdentifiers] :=
      GeneratedMain.DataSetterRuntimeHeaderClight.build_compositeTypes_eq
        clightContext [] header LP64ClightContext.onceCellIdentifiers
        Concrete.Program.GeneratedMainInlineHeader.identifiers
        LP64ClightContext.onceCellIdentifiers_eq
        Concrete.Program.GeneratedMainInlineHeader.identifiers_eq header_eq
    rw [programCompositeTypes_eq, headerCompositeTypes_eq]
    exact Concrete.Program.GeneratedMainInlineHeader.build_compositeEnvironment

codegen_certificate checked_input

/-! ## The generated function -/

/-- The C definition the emitter produces for `mkPair32`. -/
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

/-- The CompCert identifier of `mkPair32`'s C function. -/
def identifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier definition.name

/--
The assembled program defines `identifier` as the lowered function: `identifier` is not a name
of the prelude (its number is not in `reservedNumbers`) or of a string global, and the lowered
unit defines it so.
-/
theorem lookup_identifier :
    checked.input.definitions.lookup identifier =
      some (.function (.internal lowered.function)) := by
  have outside : identifier ∉ (lp64Helpers ++ header.definitions).map Prod.fst :=
    not_mem_of_natDisjointCheck_map Clight.Positive.toNat (values := [identifier])
      (by rw [reservedNumbers_eq]; decide +kernel) identifier (List.mem_singleton_self _)
  have notString : identifier ∉ strings.ordered.map Prod.fst := by decide +kernel
  have prelude :
      (lp64Helpers ++ strings.ordered ++ header.definitions).lookup identifier = none := by
    refine List.lookup_eq_none_iff.mpr fun p member => bne_iff_ne.mpr fun same => ?_
    have named : identifier ∈ (lp64Helpers ++ strings.ordered ++ header.definitions).map
        Prod.fst := by
      rw [same]
      exact List.mem_map_of_mem member
    simp only [List.map_append, List.mem_append] at named outside
    rcases named with (named | named) | named
    · exact outside (Or.inl named)
    · exact notString named
    · exact outside (Or.inr named)
  show (lp64Helpers ++ strings.ordered ++ header.definitions ++
    Program.withoutRepeatedDeclarations header.definitions clight.lowered.definitions).lookup
      identifier = _
  rw [List.lookup_append, prelude, Option.none_or]
  kernel_rfl

codegen_certificate function_mem

end LeanCodegen.EndToEnd.MkPair32
