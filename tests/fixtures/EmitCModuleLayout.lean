/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.Elab.Frontend
import CertiLeanTest.EmitC

/-! # Checking the emitted layout of a module with private declarations -/

open Lean Lean.Elab CertiLean.Audit.EmitCTranslationUnit

set_option Elab.async false

run_cmd do
  let source := "module\n\npublic import Init\n\nprivate def seven : UInt32 := 7\npublic def main : IO UInt32 := pure seven\n"
  unsafe enableInitializersExecution
  let some environment ← runFrontend source (Elab.async.set {} false)
      "Layout.lean" `Layout (trustLevel := 0)
    | throwError "could not elaborate the module layout fixture"
  Elab.Command.liftCoreM <| withEnv environment do
    let names ← Compiler.LCNF.getLocalImpureDecls
    unless names.contains `main && names.any isPrivateName do
      throwError "fixture did not compile both a private declaration and `main`"
    let actual ← Compiler.LCNF.emitCForDecls `Layout names
    let model ← CertiLean.EmitC.OutputComposition.emitCForDeclsViaBridge `Layout names
    unless actual == model && actual.contains "l___private_Layout_0__seven" &&
        actual.contains "_lean_main()" && actual.contains "int main(int argc, char ** argv)" do
      throwError "the complete module-layout output or its expected symbols differ"
  checkLayout "module" `CertiLean.Audit.EmitCTranslationUnit.Module true environment
