/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenCertify.Bridge

/-!
# The C files of the certify rows

Run from the repository root, after `audit/bridge/certify/run.sh`:

```bash
lake env lean audit/bridge/frontend/EmitRows.lean
```

For each row `<module> <function> <Lean Entry constant> <ENTRY> <expected int>` of CERT's table
`audit/bridge/certify/entries.txt`, the command reads the bridge module that `certify --bridge`
wrote for the row's module (`LeanCodegenCertify.Bridge.outputPath` under
`build/bridge/certify/lean`; the `.olean` is read with `readModuleData`, not imported, so its
copies of this library's constants do not clash with the imported ones), takes the definition
`<function>.codegen.bridge.code` there (`Closing.Input.ofChecks` applied to the recording, the
evaluation and the closure flag of the request, or `Closing.Input.ofDefinedChecks`, the `filtered`
input under `Config.lp64`, applied to the recording and the evaluation: the values certify
computed and from which it computed the row's `<function>.codegen.bridge.input`, the literal of
`RocqExport.assembled? (Config.lp64With inlineClosure) recording`, or of
`LeanCodegenCertify.Bridge.definedAssembled?` with the filtered header), adds the recording here as
`FrontendRows.<S>.recording` (`<S>`: the last component of the row's Lean Entry constant), and
writes `build/frontend/c/<S>.c`: `evaluation.output recording` for the result `evaluation` of
`evaluate (Config.lp64With inlineClosure) recording` (the evaluation that `assembled?` lowers), as
`EmitFiles.lean` does for its five modules; the trust in this step is the same (compiled code
computes what the definitions say). The text must also be `recording.output` (the text of the
transparent emitter that certify's B phase compares with Lean's own C emitter).

It writes `build/frontend/c/certify-runs.txt`, one line `<S> <expected int> <module> <function>
<ENTRY>` per row with a C file (diff-asm.sh writes the row's include-form wrapper `<S>Wrap.c`,
wrap-run.sh compiles and runs it, c4.sh compares its export with the row's
`<function>.codegen.bridge.input`, and c5.sh applies the front-end theorem at the row), and
`build/frontend/c/certify-missing.txt`, one line `<S> <module> <function>: <reason>` per row
without one (no bridge module, no `code` definition, a recording that does not add, or an
evaluation that fails). One table drives every row; no file is written by hand per row.
-/

open Lean Elab Command
open LeanCodegen.EndToEnd

namespace FrontendRows

/-- A row of CERT's entry table. -/
structure Row where
  module : Name
  function : Name
  stem : String
  entry : String
  word : String

/-- The rows of `path` (a line starting with `#` is a comment), or the first malformed line. -/
def readRows (path : System.FilePath) : IO (Except String (Array Row)) := do
  let mut rows := #[]
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let fields := (line.splitOn " ").filter (· ≠ "")
    if fields.isEmpty || line.startsWith "#" then continue
    if fields.length < 5 then return .error s!"a row with fewer than five fields: {line}"
    let constant := fields[2]!
    let stem := (constant.splitOn ".").getLast!
    rows := rows.push { module := fields[0]!.toName, function := fields[1]!.toName
                        stem := if constant == "-" then "" else stem
                        entry := " ".intercalate (fields.drop 3 |>.dropLast)
                        word := fields.getLast! }
  return .ok rows

/-- The C file of `row`, or why there is none. -/
def emitRow (directory : System.FilePath) (row : Row) : CoreM (Except String String) := do
  if row.stem.isEmpty then return .error "the row names no Lean Entry constant"
  let path := LeanCodegenCertify.Bridge.outputPath directory row.module
  unless ← path.pathExists do return .error s!"no {path} (audit/bridge/certify/run.sh writes it)"
  let (data, _) ← readModuleData path
  let codeName := row.function ++ `codegen ++ `bridge ++ `code
  let some index := data.constNames.findIdx? (· == codeName)
    | return .error s!"{path} has no {codeName}"
  let .defnInfo info := data.constants[index]!
    | return .error s!"{codeName} is not a definition"
  -- `ofChecks` takes the closure flag; the `filtered` input `ofDefinedChecks` is evaluated under
  -- `Config.lp64` (the flag `false`)
  let filtered := info.value.isAppOfArity ``Closing.Input.ofDefinedChecks 7
  unless info.value.isAppOfArity ``Closing.Input.ofChecks 7 || filtered do
    return .error s!"{codeName} is not a Closing.Input.ofChecks or \
      Closing.Input.ofDefinedChecks application"
  let arguments := info.value.getAppArgs
  let inlineClosure ← if filtered then pure false else match arguments[2]! with
    | .const ``Bool.true _ => pure true
    | .const ``Bool.false _ => pure false
    | _ => return .error s!"the closure flag of {codeName} is not a Bool literal"
  let name := `FrontendRows ++ Name.mkSimple row.stem ++ `recording
  try
    addAndCompile <| .defnDecl {
      name, levelParams := [], type := mkConst ``Recording, value := arguments[0]!
      hints := .regular 0, safety := .safe }
  catch error =>
    return .error s!"the recording of {codeName} does not add: {← error.toMessageData.toString}"
  let recording ← LeanCodegen.Tactic.Codegen.evalRecording name
  match evaluate (Config.lp64With inlineClosure) recording with
  | .error _ => return .error s!"the evaluation of the recording of {codeName} fails"
  | .ok evaluation =>
    let text := evaluation.output recording
    if text.isEmpty then return .error s!"the C file of {codeName} is empty"
    match recording.output with
    | .ok transparent =>
      if transparent != text then
        return .error s!"evaluation.output and recording.output of {codeName} differ"
    | .error message => return .error s!"recording.output of {codeName} fails: {message}"
    return .ok text

end FrontendRows

set_option maxRecDepth 65536 in
run_cmd do
  let rows ← match ← FrontendRows.readRows "audit/bridge/certify/entries.txt" with
    | .ok rows => pure rows
    | .error message => throwError "audit/bridge/certify/entries.txt: {message}"
  IO.FS.createDirAll "build/frontend/c"
  let mut runs := ""
  let mut missing := ""
  for row in rows do
    match ← liftCoreM (FrontendRows.emitRow "build/bridge/certify/lean" row) with
    | .ok text =>
      IO.FS.writeFile s!"build/frontend/c/{row.stem}.c" text
      runs := runs ++ s!"{row.stem} {row.word} {row.module} {row.function} {row.entry}\n"
      logInfo m!"{row.module} {row.function}: wrote build/frontend/c/{row.stem}.c: \
        {text.utf8ByteSize} bytes"
    | .error message =>
      missing := missing ++ s!"{if row.stem.isEmpty then "-" else row.stem} {row.module} \
        {row.function}: {message}\n"
      logInfo m!"{row.module} {row.function}: no C file: {message}"
  IO.FS.writeFile "build/frontend/c/certify-runs.txt" runs
  IO.FS.writeFile "build/frontend/c/certify-missing.txt" missing
  logInfo m!"{rows.size} certify rows: {(runs.splitOn "\n").length - 1} C files, \
    {(missing.splitOn "\n").length - 1} without"
