/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation
import CertiLean.Tactic.Certify.Record

/-!
# Tests for `EndToEnd.evaluate`

`kernel_eval` evaluates the pipeline on the recording of the identity on
`UInt32`, `evaluate_valid` gives its stage facts, and the kernel checks the
rendering of its typed sections and the freshness of its lowered names for the
LP64 prelude, which yields the checked program. A recording without the
internalized local context fails at a named stage.
-/

namespace CertiLean.Tactic.EvaluationTests

open Lean
open Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- The identity on `UInt32`. -/
def identity (x : UInt32) : UInt32 := x

certilean_record identity

check_bridge identity.certified.record

kernel_eval identityEvaluation : Evaluation := evaluate Config.lp64 identity.certified.record

/-- The stage facts of `identityEvaluation`. -/
theorem identityValid : identityEvaluation.Valid Config.lp64 identity.certified.record :=
  evaluate_valid identityEvaluation_eq

/-- The typed sections built for the identity's recording. -/
kernel_eval identitySections : CertiLean.EmitC.Clight.GeneratedSections :=
  CertiLean.EmitC.Clight.build identity.certified.record.moduleName
    identity.certified.record.emitEnvironment identity.certified.record.localDeclarations

/--
The typed sections of `identityEvaluation` render to the identity's initialization text,
and its lowered names are fresh for the LP64 prelude.
-/
theorem identityChecks :
    identityEvaluation.Checks Config.lp64Facts identity.certified.record where
  render_eq := identityValid.render_eq_of_build identitySections_eq <| by
    simp only [identitySections, CertiLean.EmitC.Clight.GeneratedSections.render,
      CertiLean.EmitC.InitializationClight.Program.render,
      CertiLean.EmitC.InitializationClight.Section.render,
      CertiLean.EmitC.InitializationClight.importedDeclarationText,
      CertiLean.EmitC.InitializationClight.renderStatements,
      CertiLean.EmitC.InitializationClight.Statement.render,
      CertiLean.EmitC.Surface.Expr.render, CertiLean.EmitC.Surface.IntegerSuffix.render,
      List.map_cons, List.map_nil]
    decide +kernel
  own := by decide +kernel
  disjoint := by decide +kernel

/-- The checked program of the identity's C file. -/
noncomputable def identityProgram : CertiLean.CompCert.V318.Concrete.CheckedProgram :=
  identityValid.program Config.lp64Facts identityChecks

/-- The identity's C file emits one function definition. -/
example : identityEvaluation.definitions.length = 1 := by
  decide +kernel

/-- A recording whose internalized declarations have no local context. -/
def noLocals : Recording :=
  { identity.certified.record with
    internalized := { identity.certified.record.internalized with locals := {} } }

#guard
  match evaluate Config.lp64 noLocals with
  | .error .notReady => true
  | _ => false

end CertiLean.Tactic.EvaluationTests
