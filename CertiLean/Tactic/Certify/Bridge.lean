/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EmitC.Upstream
public meta import CertiLean.EndToEnd.Recording
public meta import Lean

public import CertiLean.EmitC.Upstream
public import CertiLean.EndToEnd.Recording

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
  equal `r.output`. A difference is reported as the first differing line. For a
  recording that leaves the chains of the closed terms it reads out
  (`Resolve.collectUsedDeclsCut`), the text of Lean's emitter on its declarations
  alone, with each such closed term declared by its cell, slot and initializer
  prototype (`declareCut`).

The check is run by the interpreter; no proof depends on it. It ties the
kernel-checked statements about a recording to what Lean itself computes.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Elab Command
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EndToEnd

/--
Run the emitter's preparation for `names` from a fresh name generator, as a
separate compilation of the module would, and restore the generator; with `cut`,
on the declarations of `Resolve.collectUsedDeclsCut`, which leaves out the
chains of the closed terms that `names` read.
-/
def prepare (names : Array Name) (cut : Bool := false) :
    CoreM (Except String Resolve.FunctionSection) := do
  let saved ← getNGen
  setNGen {}
  let prepared ← if cut then
      Resolve.prepareUsedDeclarations names (← Resolve.collectUsedDeclsCut names)
    else Resolve.prepareFunctionSection names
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
Whether the recording `r` leaves closed-term chains out (`Resolve.collectUsedDeclsCut`): one of
its other-module signatures is a closed term in its recorded environment answers, which only a
declaration of the module it records can be (Lean keeps the closed-term names of the module it
compiles only). It reads the recording alone, so it gives the same answer in every environment.
-/
def _root_.CertiLean.EndToEnd.Recording.isCut (r : Recording) : Bool :=
  r.otherModuleDeclarations.any fun signature => r.environment.isClosedTermName.get signature.name

/--
Lean's C emitter (the pinned `UpstreamBridge.reconstructedMain`) run on the declarations of
`resolved` alone, as `emitCForDecls` runs it on those that `collectUsedDecls` finds.
-/
def emitSection (moduleName : Name) (resolved : Resolve.FunctionSection) : CoreM String := do
  let (_, state) ← EmitC.UpstreamBridge.reconstructedMain
    |>.run (EmitC.UpstreamBridge.Context.create resolved.localDeclarations
      resolved.otherModuleDeclarations moduleName)
    |>.run EmitC.UpstreamBridge.State.empty
    |>.run (phase := .impure)
  return EmitC.UpstreamBridge.State.buf state

/--
The text `real` with the line `extern T c;` of each closed term `(c, init)` of `cut` (its C name
and that of its initializer) replaced by the lines of its `_once` cell, its slot and the prototype
of its initializer: what the emitter writes for a closed term that a section declares without
its chain, where Lean's emitter, which declares every signature of another module as `extern`,
writes one line.
-/
def declareCut (cut : List (String × String)) (real : String) : String :=
  "\n".intercalate <| (real.splitOn "\n").flatMap fun line =>
    match line.splitOn " " with
    | ["extern", type, last] =>
        match cut.find? (fun entry => last == entry.1 ++ ";") with
        | some (c, init) =>
            [s!"static lean_once_cell_t {c}_once = LEAN_ONCE_CELL_INITIALIZER;",
              s!"static {type} {c};", s!"{type} {init}(void);"]
        | none => [line]
    | _ => [line]

/--
Compare the recording `r` with the real compiler, preparation run, environment
and emitter. The result is the first disagreement, or `.ok ()`. A recording that
leaves closed-term chains out (`Recording.isCut`) is compared with the preparation
run of `Resolve.collectUsedDeclsCut` and with Lean's emitter on its declarations
alone (`emitSection`), whose `extern` line of each closed term it leaves out
becomes the cell, slot and initializer prototype that the emitter writes
(`declareCut`).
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
  let cut := r.isCut
  let actual ← match ← prepare r.declarationNames cut with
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
  let real ← if cut then
      let cells := actual.functions.entries.filterMap fun info =>
        if r.otherModuleDeclarations.any (·.name == info.signature.name) &&
            info.declarationMode == .closedTerm then
          some (info.declarationCName, info.initName)
        else none
      pure (declareCut cells (← emitSection r.moduleName actual))
    else emitCForDecls r.moduleName r.declarationNames
  match lineDifference transparent real with
  | none => pure (.ok ())
  | some difference => fail s!"the real emitter's output differs at {difference}"

/-- Evaluate a recording. Modules store it as an ordinary definition, so evaluate its name
through a temporary metaprogram that checks its type. Plain files can run it directly. -/
def evalRecording (name : Name) : CoreM Recording :=
  unsafe do
    if (← getEnv).header.isModule then
      (Meta.evalExpr Recording (mkConst ``Recording) (mkConst name)).run'
    else
      evalConst Recording name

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

/-- Elaborates `check_bridge r`: resolves `r` to one constant and runs `checkBridge` on it. -/
@[command_elab checkBridgeCmd] def elabCheckBridge : CommandElab := fun stx => do
  match stx with
  | `(check_bridge $id) =>
      liftCoreM do checkBridge (← realizeGlobalConstNoOverloadWithInfo id)
  | _ => throwUnsupportedSyntax

end CertiLean.Tactic.Certify
