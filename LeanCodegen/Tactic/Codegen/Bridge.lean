/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Recording

/-!
# The bridge check

`check_bridge r` evaluates the `Recording` constant `r` and fails unless the
real compiler, the emitter's preparation run, the real environment and Lean's
C emitter compute what `r` records:

* the current module, whose environment the recording describes;
* the impure declaration Lean's compiler stores for each local declaration;
* the prepared local declarations, internalized declarations, internalized
  local context and other-module signatures;
* the environment answers at every recorded key;
* `Lean.closureMaxArgs`;
* the C text of `emitCForDecls r.moduleName r.declarationNames`, which must
  equal `r.output`. A difference is reported as the first differing line.

The check is run by the interpreter; no proof depends on it. It ties the
kernel-checked statements about a recording to what Lean itself computes.
-/

namespace LeanCodegen.Tactic.Codegen

open Lean Elab Command
open Lean.Compiler.LCNF
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd

/--
Run the emitter's preparation for `names` from a fresh name generator, as a
separate compilation of the module would, and restore the generator.
-/
def prepare (names : Array Name) : CoreM (Except String Resolve.FunctionSection) := do
  let saved ← getNGen
  setNGen {}
  let prepared ← Resolve.prepareFunctionSection names
  setNGen saved
  return match prepared with
    | .ok resolved => .ok resolved
    | .error error => .error s!"the emitter's preparation run failed: {reprStr error}"

/--
The first line at which `expected` and `actual` differ, with its number and both
versions, or `none` when the texts are equal.
-/
def lineDifference (expected actual : String) : Option String :=
  let expectedLines := expected.splitOn "\n"
  let actualLines := actual.splitOn "\n"
  let rec go (number : Nat) : List String → List String → Option String
    | [], [] => none
    | left :: lefts, right :: rights =>
        if left == right then go (number + 1) lefts rights
        else some s!"line {number}:\n  recorded: {left}\n  emitted:  {right}"
    | left :: _, [] => some s!"line {number}:\n  recorded: {left}\n  emitted:  (end of text)"
    | [], right :: _ => some s!"line {number}:\n  recorded: (end of text)\n  emitted:  {right}"
  go 1 expectedLines actualLines

/--
Compare the recording `r` with the real compiler, preparation run, environment
and emitter. The result is the first disagreement, or `.ok ()`.
-/
def bridgeCheck (r : Recording) : CoreM (Except String Unit) := do
  let fail (message : String) : CoreM (Except String Unit) := pure (.error message)
  let current ← getMainModule
  unless r.moduleName == current do
    return .error s!"the recording is for module {r.moduleName}, not this module"
  for declaration in r.localDeclarations do
    let some compiled ← getLocalImpureDecl? declaration.name
      | return .error s!"no impure declaration is stored for {declaration.name}"
    unless compiled == declaration do
      return .error s!"the compiler's impure declaration {declaration.name} differs"
  let actual ← match ← prepare r.declarationNames with
    | .ok actual => pure actual
    | .error message => return .error message
  unless actual.localDeclarations == r.localDeclarations do
    return .error "the prepared local declarations differ"
  unless actual.internalized.declarations == r.internalized.declarations do
    return .error "the internalized declarations differ"
  unless actual.internalized.locals.letDecls == r.internalized.locals.letDecls &&
      actual.internalized.locals.params == r.internalized.locals.params &&
      actual.internalized.locals.funDecls == r.internalized.locals.funDecls do
    return .error "the internalized local context differs"
  unless actual.otherModuleDeclarations == r.otherModuleDeclarations do
    return .error "the other-module signatures differ"
  match r.environment.mismatches (.ofEnvironment (← getEnv)) with
  | [] => pure ()
  | keys => return .error s!"the environment answers differ at {keys}"
  unless Lean.closureMaxArgs == r.closureMaxArgs do
    return .error s!"the closure-arity limit differs: recorded {r.closureMaxArgs}, \
      runtime {Lean.closureMaxArgs}"
  let transparent ← match r.output with
    | .ok text => pure text
    | .error message => return .error s!"the transparent emitter fails: {message}"
  let real ← emitCForDecls r.moduleName r.declarationNames
  match lineDifference transparent real with
  | none => pure (.ok ())
  | some difference => fail s!"the real emitter's output differs at {difference}"

/-- The value the interpreter computes for the `Recording` constant `name`. -/
def evalRecording (name : Name) : CoreM Recording :=
  unsafe evalConst Recording name

/-- Evaluate the `Recording` constant `name` and run `bridgeCheck` on it. -/
def checkBridge (name : Name) : CoreM Unit := do
  let info ← getConstInfo name
  unless info.type == mkConst ``Recording do
    throwError "check_bridge: {name} is not a `Recording`"
  let recording ← evalRecording name
  match ← bridgeCheck recording with
  | .ok () => pure ()
  | .error message => throwError "check_bridge {name}: {message}"

/--
`check_bridge r` fails unless the real compiler, preparation run, environment
and C emitter compute what the `Recording` constant `r` records.
-/
syntax (name := checkBridgeCmd) "check_bridge " ident : command

@[command_elab checkBridgeCmd] def elabCheckBridge : CommandElab := fun stx => do
  match stx with
  | `(check_bridge $id) =>
      liftCoreM do checkBridge (← realizeGlobalConstNoOverloadWithInfo id)
  | _ => throwUnsupportedSyntax

end LeanCodegen.Tactic.Codegen
