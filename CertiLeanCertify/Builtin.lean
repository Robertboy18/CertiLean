/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean.Compiler.LCNF.Main
public meta import Lean.Compiler.LCNF.Passes
public meta import Lean.Compiler.LCNF.Simp.ConstantFold
public meta import Lean.CoreM

public import Lean.Compiler.LCNF.Main

/-!
# Lean's compiler of certify's own binary

Lean's compiler runs code that the environment of a module holds, besides its own: the passes of
`Lean.Compiler.LCNF.passManagerExt`, whose `run` fields `Lean.Compiler.LCNF.PassManager.run`
executes, and the constant folders of `Lean.Compiler.LCNF.Simp.ConstantFold.folderExt`, which the
simplifier applies; and `Lean.compileDecls` calls whatever function `Lean.compileDeclsRef` holds,
which the initializer of an imported module can replace. A command of the module, or an imported
module, can therefore change the code of a pass while it keeps its phase, name and occurrence.

`builtinCompile` compiles declarations in a given state of Lean's elaborator with none of that
code: with the passes and the constant folders of the environment set to Lean's built-in ones
(`withBuiltinCompiler`), and with `Lean.compileDeclsRef` holding the function
`Lean.Compiler.LCNF.main` of certify's binary while it runs, for the calls that the compilation
makes through it. It returns the environment after it, and the declarations it generates code
for.

Everything else that the compilation reads comes from that state: the declarations and their
attributes (`@[csimp]`, `@[inline]`, `@[specialize]`, `@[implemented_by]`, `@[extern]` and the
others), the options, and the state of the compiler's other environment extensions, which hold
data, not code. certify gives it the module's final definitions and attributes with the compiler
data of the module's imports alone (`CertiLeanCertify.compileControlled`,
`CertiLeanCertify.withImportedCompilerData`).
-/

public meta section

namespace CertiLeanCertify

open Lean

/-- `env` with the passes of Lean's compiler set to the built-in passes of Lean 4.37 in certify's
binary (`Lean.Compiler.LCNF.builtinPassManager`) and no pass installer, and the constant folders to
the built-in ones (`Lean.Compiler.LCNF.Simp.ConstantFold.builtinFolders`) and no registered
folder: the two environment extensions of the compiler that hold code. -/
def withBuiltinCompiler (env : Environment) : Environment :=
  let env := Compiler.LCNF.passManagerExt.modifyState (asyncMode := .local) env
    fun _ => ([], Compiler.LCNF.builtinPassManager)
  Compiler.LCNF.Simp.ConstantFold.folderExt.modifyState env
    fun _ => ([], Compiler.LCNF.Simp.ConstantFold.builtinFolders)

/--
The environment after Lean's compiler of certify's binary, `Lean.Compiler.LCNF.main`, compiles the
declarations `names` with the options `options` from the context `context` and the state `state`
of a call of the compiler, the environment of `state` with the built-in passes and constant folders
(`withBuiltinCompiler`), with those of `names` that it generates code for, as
`Lean.Compiler.LCNF.PassManager.run` selects them (`Lean.Compiler.LCNF.shouldGenerateCode`, false
for a `@[macro_inline]` or `@[implemented_by]` declaration, a matcher, a proposition or a type
former, among others), or the message of the error it ends with. While it runs,
`Lean.compileDeclsRef` holds `Lean.Compiler.LCNF.main`, so that the compilations it makes through
`Lean.compileDecls`, of the implementations of `@[implemented_by]` declarations whose compilation
was postponed among them, run the same compiler; the function it held before is restored when it
ends.
-/
def builtinCompile (context : Core.Context) (state : Core.State) (names : Array Name)
    (options : Options) : IO (Except String (Environment × Array Name)) := do
  let compile ← compileDeclsRef.get
  compileDeclsRef.set Compiler.LCNF.main
  try
    let state := { state with env := withBuiltinCompiler state.env }
    let run : CoreM (Environment × Array Name) := do
      Compiler.LCNF.main names options
      let env ← getEnv
      return (env, ← names.filterM (Compiler.LCNF.shouldGenerateCode ·))
    match ← (run.toIO { context with cancelTk? := none } state).toBaseIO with
    | .ok (compiled, _) => return .ok compiled
    | .error error => return .error (toString error)
  finally
    compileDeclsRef.set compile

end CertiLeanCertify
