/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.Globals
import CertiLean.EndToEnd.MkPair32.Source
import CertiLean.Runtime.Header.DataSetters
import CertiLean.Simulation.Concrete.Main.Header
import CertiLean.Tactic.IdentifierNodup
import CertiLean.Tactic.Certify.Certificate
import CertiLean.EndToEnd.Target

/-!
# The checked complete program generated for `mkPair32`

Every certificate of the generated-C pipeline, built by the kernel for the data
recorded in `EndToEnd.MkPair32.Source`:

* the function-section, file-envelope, and translation-unit certificates for
  `output`, the C file the real emitter produces for the module; `output`,
  `functionSection`, `initializationText`, `resolved` and `runtime` are added by
  `certilean_certificate`, and `#guard` checks that the transparent emitter on
  `recording` returns `output`;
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

Each computation is evaluated by the kernel (`decide +kernel` or `kernel_rfl`),
except `loweredUnit` and `reservedNumbers`, which the interpreter computes and
the kernel checks (`kernel_eval` and `reservedNumbers_eq`); no proof runs an
emitter (the `#guard` on `recording` runs the transparent emitter outside any
proof).
-/

namespace CertiLean.EndToEnd.MkPair32

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

certilean_certificate resolved

certilean_certificate runtime

certilean_certificate functionSection

certilean_certificate initializationText

certilean_certificate output

#guard recording.output.toOption == some output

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
certilean_certificate prelude_nodup

certilean_certificate strings

/--
No name of the string globals or lowered definitions is a name of the LP64 CompCert helpers or
of `header`: the test of their numbers against `reservedNumbers`.
-/
certilean_certificate lowered_disjoint

certilean_certificate programCertificate (header := header)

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

certilean_certificate checked_input

/-! ## The generated function -/

/-- The C definition the emitter produces for `mkPair32`. -/
certilean_certificate definition

certilean_certificate definition_eq

certilean_certificate lowered

certilean_certificate lowered_eq

/-- The CompCert identifier of `mkPair32`'s C function. -/
certilean_certificate identifier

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

certilean_certificate function_mem

end CertiLean.EndToEnd.MkPair32
