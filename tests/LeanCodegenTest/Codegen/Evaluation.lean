/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Evaluation
import LeanCodegen.Tactic.Codegen.Record

/-!
# Tests for `EndToEnd.evaluate`

`kernel_eval` evaluates the pipeline on the recording of the identity on
`UInt32`, `evaluate_valid` gives its stage facts, and the kernel checks the
rendering of its typed sections and the freshness of its lowered names for the
LP64 prelude, which yields the checked program. A recording without the
internalized local context fails at a named stage.
-/

namespace LeanCodegen.Tactic.EvaluationTests

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.EndToEnd

/-- The identity on `UInt32`. -/
def identity (x : UInt32) : UInt32 := x

record_codegen identity

check_bridge identity.codegen.record

kernel_eval identityEvaluation : Evaluation := evaluate Config.lp64 identity.codegen.record

/-- The stage facts of `identityEvaluation`. -/
theorem identityValid : identityEvaluation.Valid Config.lp64 identity.codegen.record :=
  evaluate_valid identityEvaluation_eq

/-- The typed sections built for the identity's recording. -/
kernel_eval identitySections : LeanCodegen.EmitC.Clight.GeneratedSections :=
  LeanCodegen.EmitC.Clight.build identity.codegen.record.moduleName
    identity.codegen.record.emitEnvironment identity.codegen.record.localDeclarations

/--
The typed sections of `identityEvaluation` render to the identity's initialization text,
and its lowered names are fresh for the LP64 prelude.
-/
theorem identityChecks :
    identityEvaluation.Checks Config.lp64Facts identity.codegen.record where
  render_eq := identityValid.render_eq_of_build identitySections_eq <| by
    simp only [identitySections, LeanCodegen.EmitC.Clight.GeneratedSections.render,
      LeanCodegen.EmitC.InitializationClight.Program.render,
      LeanCodegen.EmitC.InitializationClight.Section.render,
      LeanCodegen.EmitC.InitializationClight.importedDeclarationText,
      LeanCodegen.EmitC.InitializationClight.renderStatements,
      LeanCodegen.EmitC.InitializationClight.Statement.render,
      LeanCodegen.EmitC.Surface.Expr.render, LeanCodegen.EmitC.Surface.IntegerSuffix.render,
      List.map_cons, List.map_nil]
    decide +kernel
  own := by decide +kernel
  disjoint := by decide +kernel

/-- The checked program of the identity's C file. -/
noncomputable def identityProgram : LeanCodegen.CompCert.V318.Concrete.CheckedProgram :=
  identityValid.program Config.lp64Facts identityChecks

/-- The identity's C file emits one function definition. -/
example : identityEvaluation.definitions.length = 1 := by
  decide +kernel

/-- A recording whose internalized declarations have no local context. -/
def noLocals : Recording :=
  { identity.codegen.record with
    internalized := { identity.codegen.record.internalized with locals := {} } }

#guard
  match evaluate Config.lp64 noLocals with
  | .error .notReady => true
  | _ => false

end LeanCodegen.Tactic.EvaluationTests
