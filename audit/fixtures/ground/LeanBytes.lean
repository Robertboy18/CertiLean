/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Config
import LeanCodegen.Tactic.Codegen.Record

/-!
# The Lean lowering of the ground statics of the fixture

Run from the repository root, after `lake build LeanCodegen`:

```bash
lake env lean audit/fixtures/ground/LeanBytes.lean
```

`check.sh` runs it and passes its output to `compare.py`. For each fixture module
`GroundStatics.lean` and `GroundEmpty.lean` of this directory, the script

1. elaborates the commands of the module's file in the current environment, with the fixture's
   module name as main module, so Lean's compiler compiles exactly the fixture's declarations and
   names their C symbols as `lean -c` does;
2. records the compiler output for the module's compiled definitions
   (`Tactic.Codegen.recordingFor`, what `record_codegen` records) and checks the recording
   against the real compiler, preparation run and C emitter (`Tactic.Codegen.bridgeCheck`, what
   `check_bridge` checks), failing when they differ;
3. emits the function section of the recording with the transparent emitter
   (`Resolve.FunctionSection.emit`) and lowers each of its global definitions with
   `ToClight.lowerGlobalDefinition` under the context of `EndToEnd.Config.lp64`, the context of
   `certify_codegen`;
4. restores the environment.

It prints, for each module, `module NAME` and `definitions NAMES`, and for each global definition
of the function section `global NAME`, `c LINE` (the C line the transparent emitter renders for
it), and either `lowered BYTES` (the bytes that the lowering's initializers store,
little-endian, `Init_space n` as n zeros, as `Genv.store_init_data` writes them, and
`&NAME+OFFSET` for the address initializer `Init_addrof` of the global `NAME`) or
`not-lowered ERROR` (the lowering error). This is an audit script: no theorem depends on it, and
it does not show that CompCert's front end computes these bytes.
-/

namespace LeanCodegen.Audit.GroundBytes

open Lean Elab Command
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd

/-- The decimal bytes of the `width`-byte little-endian encoding of `value`. -/
def byteTokens (width value : Nat) : List String :=
  (ToClight.littleEndianBytes width value).map (toString ·.toNat)

/-- `text` on one line: its lines joined by spaces, without leading spaces. -/
def oneLine (text : String) : String :=
  " ".intercalate ((text.splitOn "\n").map fun line => line.trimAsciiStart.toString)

/-- The bits of a positive identifier from its outermost constructor in, without its `one`. -/
def positiveBits : Clight.Positive → List Bool
  | .one => []
  | .bit0 inner => false :: positiveBits inner
  | .bit1 inner => true :: positiveBits inner

/-- The characters of 21-bit groups of bits, the most significant bit of each group first. -/
def bitCharacters : List Bool → Option (List Char)
  | [] => some []
  | bits =>
      if bits.length < 21 then none else
        let value := (bits.take 21).foldl (fun value bit => 2 * value + if bit then 1 else 0) 0
        (bitCharacters (bits.drop 21)).map (Char.ofNat value :: ·)
termination_by bits => bits.length
decreasing_by simp_wf; omega

/--
The name whose `LP64ClightContext.sourceIdentifier` is `identifier`: each character appends its
21 bits, least significant first, so the outermost group is the last character. `none` when
`identifier` is not such an identifier.
-/
def sourceName? (identifier : Clight.Positive) : Option String :=
  match identifier with
  | .bit0 payload => do
      let characters ← bitCharacters (positiveBits payload)
      let name := String.ofList characters.reverse
      if LP64ClightContext.sourceIdentifier name = identifier then some name else none
  | _ => none

/--
The bytes that the initializer `item` stores, or `&NAME+OFFSET` for an address of the global
`NAME` (the raw identifier when it is not a source name).
-/
def initDataTokens : Clight.InitData → List String
  | .int8 bits => byteTokens 1 bits.toNat
  | .int16 bits => byteTokens 2 bits.toNat
  | .int32 bits => byteTokens 4 bits.toNat
  | .int64 bits => byteTokens 8 bits.toNat
  | .float32 bits => byteTokens 4 bits.toNat
  | .float64 bits => byteTokens 8 bits.toNat
  | .space bytes => List.replicate bytes.toNat "0"
  | .addressOf name offset =>
      [s!"&{(sourceName? name).getD (oneLine (reprStr name))}+{offset}"]

/-- The global definitions of `items` in order, including those under a conditional. -/
partial def globalDefinitions : List Surface.ExternalItem → List Surface.GlobalDefinition
  | [] => []
  | .globalDefinition definition :: items => definition :: globalDefinitions items
  | .conditional _ thenItems elseItems :: items =>
      globalDefinitions thenItems ++ globalDefinitions elseItems ++ globalDefinitions items
  | _ :: items => globalDefinitions items

/-- Parse and elaborate the commands of `inputContext` from `state` to the end of the input. -/
partial def elabCommandsFrom (inputContext : Parser.InputContext)
    (state : Parser.ModuleParserState) : CommandElabM Unit := do
  let scope ← getScope
  let parserContext : Parser.ParserModuleContext :=
    { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace,
      openDecls := scope.openDecls }
  let (command, state, messages) := Parser.parseCommand inputContext parserContext state {}
  if messages.hasErrors then
    modify fun commandState => { commandState with messages := commandState.messages ++ messages }
    throwError "LeanBytes: {inputContext.fileName} does not parse"
  if Parser.isTerminalCommand command then
    return
  elabCommand command
  elabCommandsFrom inputContext state

/-- Elaborate the commands of the file `path`, which has no `import` header. -/
def elabFile (path : System.FilePath) : CommandElabM Unit := do
  let input ← IO.FS.readFile path
  let inputContext := Parser.mkInputContext input path.toString
  withReader (fun context =>
      { context with fileName := path.toString, fileMap := inputContext.fileMap }) do
    elabCommandsFrom inputContext {}
  if (← get).messages.hasErrors then
    throwError "LeanBytes: {path} does not elaborate"

/-- The modules whose declarations the fixture is elaborated with: `Init` and this script's. -/
def fixtureImports : Array Import :=
  #[{ module := `Init }, { module := `LeanCodegen.EndToEnd.Config },
    { module := `LeanCodegen.Tactic.Codegen.Record }]

/--
Elaborate the fixture module `moduleName` (the file `directory/moduleName.lean`) in a fresh
import of `fixtureImports` whose main module is `moduleName`, so that no declaration, closed
term or specialization of this script is in the module, print the lowering of the global
definitions of its function section, and restore the environment. It is `unsafe` because
`enableInitializersExecution` is, which `importModules (loadExts := true)` needs first.
-/
unsafe def reportModule (directory : System.FilePath) (moduleName : Name) : CommandElabM Unit := do
  let saved ← getEnv
  try
    enableInitializersExecution
    setEnv ((← importModules fixtureImports (← getOptions) (loadExts := true)).setMainModule
      moduleName)
    elabFile (directory / s!"{moduleName}.lean")
    let mut names := #[]
    for info in ← (← getEnv).getLocalConstantInfos do
      let name := info.name
      if name.isInternal then
        continue
      if (← liftCoreM (getLocalImpureDecl? name)).isSome then
        names := names.push name
    IO.println s!"module {moduleName}"
    IO.println s!"definitions {" ".intercalate (names.toList.map toString)}"
    let recording ← liftCoreM (Tactic.Codegen.recordingFor names)
    match ← liftCoreM (Tactic.Codegen.bridgeCheck recording) with
    | .ok () => pure ()
    | .error message => throwError "LeanBytes: the bridge check fails on {moduleName}: {message}"
    let resolved ← match recording.resolved with
      | .ok resolved => pure resolved
      | .error message => throwError "LeanBytes: {message}"
    let unit ← match resolved.emit recording.runtime with
      | .ok unit => pure unit
      | .error error => throwError "LeanBytes: the emitter fails: {reprStr error}"
    for definition in globalDefinitions unit.items do
      IO.println s!"global {definition.name}"
      IO.println s!"c {definition.render.trimAsciiEnd.toString}"
      match ToClight.lowerGlobalDefinition Config.lp64.context definition with
      | .ok (_, .variable globalVariable) =>
          IO.println s!"lowered {" ".intercalate
            (globalVariable.initializers.flatMap initDataTokens)}"
      | .ok (_, .function _) => IO.println "lowered-function"
      | .error error => IO.println s!"not-lowered {oneLine (reprStr error)}"
  finally
    setEnv saved

end LeanCodegen.Audit.GroundBytes

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let directory := (System.FilePath.mk (← read).fileName).parent.getD "."
  for moduleName in [`GroundStatics, `GroundEmpty] do
    LeanCodegen.Audit.GroundBytes.reportModule directory moduleName
