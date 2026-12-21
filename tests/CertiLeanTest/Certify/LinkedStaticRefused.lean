/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Linked

/-!
# A link is refused when one of its declarations would be static only here

`certify` on a module of the module system links into an environment that imports the modules at
the exported level, and reads the stored bodies in one that imports them at the private level
(`CertiLeanCertify.Main`). There a linked constant of another module can be a static value
(`isSimpleGroundDecl`), and so can a closed term that reads it.

`Std.Http.Protocol.H1.Machine.errorHead` is a private function of `Std.Http.Protocol.H1` with two
parameters. Its closed term `errorHead._closed_1` pairs `Std.Http.Header.Name.contentType`, a
constant of `Std.Http.Data.Headers.Name`, with a string. In the C of its own module it is a once
cell that the initializer sets: that file declares
`static lean_object* l___private_Std_Http_Protocol_H1_0__Std_Http_Protocol_H1_Machine_errorHead___closed__1;`,
and `errorHead` reads it with `lean_obj_once`. Once `contentType` is linked here it is a static
value, so `errorHead._closed_1` would be one too, and the link of `errorHead` is refused
(`foreignGround?`). Linked alone, `errorHead` reads `contentType` as a constant of another module,
and of its closed terms only `errorHead._closed_0`, the string `text/plain; charset=utf-8`, is a
static value, as it is in the C of its module. The check covers every linked declaration, not
only constants without parameters.
-/

namespace CertiLean.Tactic.LinkedStaticRefusedTests

open Lean

/-- Runs `k` in the environment of `Std.Http.Protocol.H1` imported at the exported level, with the
same modules imported at the private level as its argument, then restores the environment. -/
def withModuleSystem {α : Type} (k : Environment → CoreM α) : CoreM α := do
  let imports := #[{ module := `Std.Http.Protocol.H1 }]
  let source ← importModules imports {} (level := .private) (loadExts := false)
  let current ← importModules imports {} (level := .exported) (loadExts := false)
  let env ← getEnv
  setEnv current
  try k source finally setEnv env

/-- `Std.Http.Protocol.H1.Machine.errorHead`, a private function. -/
def errorHead : Name :=
  mkPrivateNameCore `Std.Http.Protocol.H1 `Std.Http.Protocol.H1.Machine.errorHead

/-- Links each of `names` in turn with its closed terms (`linkCallee`): for each, the reason when
it is not linked, else its linked declarations that are static values, private names without
their prefix. -/
def linkInTurn (names : Array Name) : CoreM (Array (Except String (Array Name))) :=
  withModuleSystem fun source => names.mapM fun g => do
    match ← Decide.linkCallee g (some source) (closedTerms := true) with
    | .error reason => return .error reason
    | .ok link =>
      let env ← getEnv
      return .ok ((link.declarations.filter (Compiler.LCNF.isSimpleGroundDecl env ·)).map
        privateToUserName)

/-- info: #[Except.ok #[`Std.Http.Protocol.H1.Machine.errorHead._closed_0]] -/
#guard_msgs in
#eval linkInTurn #[errorHead]

/-- info: #[Except.ok #[`Std.Http.Header.Name.contentType._closed_0, `Std.Http.Header.Name.contentType],
  Except.error "_private.Std.Http.Protocol.H1.0.Std.Http.Protocol.H1.Machine.errorHead._closed_1 would be a static value here, reading the static value Std.Http.Header.Name.contentType of another module, but in its own module it is a once cell that the initializer sets"] -/
#guard_msgs in
#eval linkInTurn #[`Std.Http.Header.Name.contentType, errorHead]

end CertiLean.Tactic.LinkedStaticRefusedTests
