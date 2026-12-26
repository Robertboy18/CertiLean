/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Preparation

/-!
# certify elaborates a module as Lean's command line does

certify elaborates the source of a module again and compares its constants with those of the compiled
module. Lean numbers the auxiliary definitions of a declaration by a counter that the asynchronous
branches of the elaboration advance, so the names agree only under the options of Lean's command
line (`commandLineOptions`).

The first check elaborates `instanceText` with `elaborateCommands` and compares every constant with
the constant of that name in this file, which has the same declarations and is elaborated by the
command line. With the option `Elab.async` off the comparison fails, so the check does depend on it.

The second check is about a splitter that Lean generates in the proof of a theorem, on another
branch than the module's commands: `Environment.contains` must find it after `elaborateCommands`,
and certify's own compilation must give the code and the inline attribute that the module has for
it. One splitter is that of a matcher of the module, the other that of a matcher of `Init` with an
alternative for the constructors that it does not name: Lean generates a sparse `casesOn` with that
splitter, and its compiler reads the mark of the sparse `casesOn`, which stays on that branch too.
-/

namespace CertiLeanTest.Certify.Elaboration

open Lean Elab CertiLeanCertify CertiLean.Tactic.Certify

/-- A function monad under a name of its own. -/
def Reading (m : Type → Type) (α : Type) : Type := ReaderT Nat m α

instance instMonadReading (m : Type → Type) [Monad m] : Monad (Reading m) :=
  inferInstanceAs (Monad (ReaderT Nat m))

/-- The declarations above, as the text of a module. -/
def instanceText : String := "import Init

namespace CertiLeanTest.Certify.Elaboration

/-- A function monad under a name of its own. -/
def Reading (m : Type → Type) (α : Type) : Type := ReaderT Nat m α

instance instMonadReading (m : Type → Type) [Monad m] : Monad (Reading m) :=
  inferInstanceAs (Monad (ReaderT Nat m))

end CertiLeanTest.Certify.Elaboration
"

/-- A module with a theorem whose proof uses the splitter of the matcher in its statement. -/
def splitterText : String := "module

public import Init

theorem pick_eq (o : Option Nat) (n : Nat) :
    (match o, n with | none, m => m | some k, _ => k) = o.getD n := by
  split <;> rfl
"

/-- A module with a theorem whose proof uses the splitter of the matcher of `Ordering.isLT`. -/
def importedSplitterText : String := "module

public import Init

theorem isLT_of_eq (o : Ordering) (h : o = .lt) : o.isLT = true := by
  unfold Ordering.isLT
  split
  · rfl
  · contradiction
"

/-- What certify makes of the module `text` elaborated under `options`. -/
unsafe def elaborateText (options : Options) (text : String) : IO Elaborated := do
  enableInitializersExecution
  let inputCtx := Parser.mkInputContext text "<text>"
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let header : HeaderSyntax := header
  let (env, messages) ← processHeaderCore header.startPos header.imports header.isModule options
    messages inputCtx (mainModule := `Text) (headerStx? := header)
  let elaborated ← elaborateCommands inputCtx parserState (Command.mkState env messages options)
  for message in elaborated.state.messages.toList do
    if message.severity == .error then throw <| IO.userError (← message.toString)
  return elaborated

/-- Why the constants of the module `text` elaborated under `options` are not those of this file. -/
unsafe def disagreement (options : Options) (text : String) : CoreM (Option String) := do
  let moduleEnv := (← elaborateText options text).state.env
  let names := moduleEnv.constants.map₂.toList.map (·.1)
  if names.isEmpty then throwError "the module has no constants"
  for name in names do
    unless (← getEnv).contains name do return some s!"{name} is not a constant of this file"
  match originDisagreement moduleEnv (← getEnv) (fun _ => false) names {} with
  | .ok _ => return none
  | .error (_, why) => return some why

run_cmd Command.liftCoreM do
  if let some why ← disagreement commandLineOptions instanceText then throwError "{why}"

run_cmd Command.liftCoreM do
  if (← disagreement (Elab.async.set {} false) instanceText).isNone then
    throwError "the names no longer depend on asynchronous elaboration"

/-- Check that certify finds the splitters of the module `text` and compiles them as the module
does; the names of the constants that Lean generated with them. -/
unsafe def checkSplitters (text : String) : CoreM (List Name) := do
  let elaborated ← elaborateText commandLineOptions text
  let env := elaborated.state.env
  let names := env.constants.map₂.toList.map (·.1)
  let splitters := names.filter (· matches .str _ "splitter")
  if splitters.isEmpty then throwError "the proof generates no splitter"
  let code (env : Environment) (name : Name) := (Compiler.LCNF.impureExt.getState env).find? name
  for name in splitters do
    unless env.contains name do throwError "{name} is not found by its name"
    let some declaration := code env name | throwError "the module has no code of {name}"
    if declaration.inlineAttr?.isNone then throwError "{name} has no inline attribute"
    if let some why := moduleDifference? elaborated.controlled.env name #[declaration] then
      throwError "{why}"
  return names.filter fun name => splitters.any fun splitter =>
    name != splitter && splitter.isPrefixOf name && isSparseCasesOn env name

run_cmd Command.liftCoreM do
  discard <| checkSplitters splitterText

run_cmd Command.liftCoreM do
  if (← checkSplitters importedSplitterText).isEmpty then
    throwError "the splitter uses no sparse casesOn of its own"

end CertiLeanTest.Certify.Elaboration
