/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.EmitC

/-! The module-layout differential test imports a fresh frontend environment. Run it in an
isolated, single-threaded compiler so initializing its imports cannot affect other tests. -/

run_cmd do
  let source := System.FilePath.mk (← Lean.getFileName)
  let fixture := source.parent.get! / ".." / "fixtures" / "EmitCModuleLayout.lean"
  let result ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-j1", "--trust=0", fixture.toString]
    env := #[("LEAN_PATH", some (← Lean.searchPathRef.get).toString)] }
  unless result.exitCode == 0 do
    throwError "module-layout emitter check failed:\n{result.stdout}{result.stderr}"
