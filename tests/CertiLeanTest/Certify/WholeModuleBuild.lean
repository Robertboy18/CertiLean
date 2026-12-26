/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.WholeModule
import CertiLeanTest.Certify.ModuleHidden

/-!
# The comparison of an elaborated module with its build

`recordModuleFrom` compares the source of `CertiLeanTest.Certify.ModuleHidden` and changed copies of
it with the build of this module.

* A source without the function `hidden`, which the module does not export and which nothing calls: the
  build has a declaration that the source does not have.
* A source with its two exported functions in the other order. Each function is the one of the build, so
  only the C file of the build shows the difference.

`builtFile?` finds this C file for every build directory with Lake's layout. For another layout the
command takes its name.
-/

namespace CertiLeanTest.Certify.WholeModuleBuild

open Lean Elab Command
open CertiLean.Tactic.Certify CertiLean.Tactic.Certify.WholeModule

/-- The compared module. -/
def moduleName : Name := `CertiLeanTest.Certify.ModuleHidden

/-- The source text of the module. -/
def source : IO String := do
  let some path ← Imported.source? moduleName | throw <| IO.userError "no source"
  IO.FS.readFile path

/-- The source text of the module with each text `before` replaced by `after`. -/
def changed (changes : List (String × String)) : IO String := do
  changes.foldlM (init := ← source) fun text (before, after) => do
    unless (text.splitOn before).length == 2 do
      throw <| IO.userError s!"the source does not have {before} once"
    return text.replace before after

/-- The C text of the recording of the module from the source text `input`, compared with the C file
`built?`. -/
def recordText (input : String) (built? : Option System.FilePath := none) : CoreM String := do
  let recording ← recordModuleFrom moduleName "changed.lean" input built?
  let .ok text := recording.output | throwError "no C text"
  return text

/-! ## A function that is not exported -/

-- Another file of the module system sees the compiled functions `next` and `double` and not `hidden`.
/-- info: [CertiLeanTest.Certify.ModuleHidden.double, CertiLeanTest.Certify.ModuleHidden.next] -/
#guard_msgs in
run_cmd liftCoreM do
  let (env, messages) ← Imported.elaborate `other none "other.lean" s!"module\n\nimport {moduleName}\n"
  if messages.hasErrors then throwError "the file does not elaborate"
  let some idx := env.getModuleIdx? moduleName | throwError "not imported"
  let names := (Compiler.LCNF.impureSigExt.getModuleEntries env idx).map (·.name)
  logInfo m!"{((names.filter (!·.isInternal)).qsort Name.lt).toList}"

-- The source without `hidden`.
/--
error: certilean_module: the build of CertiLeanTest.Certify.ModuleHidden has compiled declarations that changed.lean does not have: _private.CertiLeanTest.Certify.ModuleHidden.0.CertiLeanTest.Certify.ModuleHidden.hidden, _private.CertiLeanTest.Certify.ModuleHidden.0.CertiLeanTest.Certify.ModuleHidden.hidden._boxed
-/
#guard_msgs in
run_cmd liftCoreM do
  discard <| recordText <| ← changed
    [("/-- A compiled function that the module does not export. -/\n", ""),
      ("def hidden (n : UInt32) : UInt32 := n * n\n", "")]

/-! ## The order of the definitions -/

/-- The source with `next` and `double` in the other order. -/
def swapped : IO String :=
  changed [("def next (n : UInt32) : UInt32 := n + 1", "def other (n : UInt32) : UInt32 := n + n"),
    ("def double (n : UInt32) : UInt32 := n + n", "def next (n : UInt32) : UInt32 := n + 1"),
    ("def other", "def double")]

run_cmd liftCoreM do
  let text ← recordText (← source)
  let other ← recordText (← swapped)
  -- Without a C file of the build both sources pass, and their C files differ.
  if text == other then throwError "the C files are the same"
  IO.FS.withTempDir fun dir => do
    -- A build directory `out` of Lake's layout with the C file of the build.
    let library := dir / "out" / "lib" / "lean"
    let olean := modToFilePath library moduleName "olean"
    let some file := cFileIn library moduleName | throwError "no C file for {library}"
    for path in [olean, file] do IO.FS.createDirAll (path.parent.getD dir)
    IO.FS.writeFile olean ""
    let saved ← searchPathRef.get
    try
      searchPathRef.set (library :: saved)
      if (← builtFile? moduleName).isSome then throwError "a C file before it exists"
      IO.FS.writeFile file text
      unless (← builtFile? moduleName) == some file do throwError "the C file is not found"
    finally searchPathRef.set saved
    discard <| recordText (← source) file
    let rejected ← try discard <| recordText (← swapped) file; pure none
      catch error => pure (some (← error.toMessageData.toString))
    let expected := s!"certilean_module: the C file {file} of the build of {moduleName} has another \
      text than the one that Lean writes for changed.lean"
    unless rejected == some expected do throwError "unexpected result {rejected}"

-- The command compares with the C file that it names, so this file has to exist. It adds nothing then.
/--
error: certilean_module: R (record): no such file or directory (error code: 2)
  file: missing.c
-/
#guard_msgs in
certilean_module CertiLeanTest.Certify.ModuleHidden with_c "missing.c"

run_cmd do
  if (← getEnv).contains (moduleNamespace moduleName ++ `record) then throwError "it adds a constant"

end CertiLeanTest.Certify.WholeModuleBuild
