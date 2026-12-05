/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import Lean

/-!
# A compiler pass whose code an imported module replaces under its own name

The imported half of a test that pass labels cannot establish built-in compiler provenance, for a
module `PassRunImported` that imports this one. When a module imports this one and initializers
run, as where certify elaborates a module, the initializer of this module puts
`replacingCompiler` around the compiler that `Lean.compileDeclsRef` holds: in the module
`PassRunImported` only, each call of the compiler runs with the impure pass `simpCase`
(occurrence 0) of `Lean.Compiler.LCNF.passManagerExt` replaced, at its position, by a pass of
the same phase, phase after it, name and occurrence whose code replaces the literal `1` that a
declaration's code begins with by `0` (`replacedPasses`), and the passes are restored when the
call ends. Nothing of this module runs where Lake builds it, and no module of the package
imports it.
-/

namespace LeanCodegenTest.Codegen.PassRunSupport

open Lean

/-- `decl` with the literal `1` of type `UInt32` that its code begins with replaced by `0`. -/
def oneToZero (decl : Compiler.LCNF.Decl .impure) : Compiler.LCNF.Decl .impure :=
  match decl.value with
  | .code (.let letDecl k) =>
    if letDecl.value == .lit (.uint32 1) then
      { decl with value := .code (.let { letDecl with value := .lit (.uint32 0) } k) }
    else decl
  | _ => decl

/-- The passes `manager` with the impure pass `simpCase` of occurrence 0 replaced, at its position,
by a pass of the same phase, phase after it, name and occurrence that applies `oneToZero`. -/
def replacedPasses (manager : Compiler.LCNF.PassManager) : Compiler.LCNF.PassManager :=
  let replacement := Compiler.LCNF.Pass.mkPerDeclaration `simpCase .impure
    (fun decl => pure (oneToZero decl))
  { manager with impurePasses := manager.impurePasses.map fun pass =>
      if pass.name == `simpCase && pass.occurrence == 0 then replacement else pass }

/-- The compiler `compile`, which in the module `PassRunImported` runs with the passes of the
environment replaced by `replacedPasses` and restores them when it ends. -/
def replacingCompiler (compile : Array Name → Options → CoreM Unit) (names : Array Name)
    (options : Options) : CoreM Unit := do
  unless (← getEnv).mainModule == `PassRunImported do
    return ← compile names options
  let passes := Compiler.LCNF.passManagerExt.getState (← getEnv)
  modifyEnv fun env => Compiler.LCNF.passManagerExt.modifyState env fun (installers, manager) =>
    (installers, replacedPasses manager)
  try compile names options
  finally
    modifyEnv fun env => Compiler.LCNF.passManagerExt.modifyState env fun _ => passes

initialize compileDeclsRef.modify replacingCompiler

end LeanCodegenTest.Codegen.PassRunSupport
