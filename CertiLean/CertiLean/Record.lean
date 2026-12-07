/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Record

/-!
# Recordings of imported declarations

`record_imported f g ...` adds `f.codegen.record : Recording` for declarations `f g ...` of one
imported module `M`, computed as `record_codegen f g ...` computes it at the end of `M`. Lean keeps
the impure LCNF declarations of a module only while that module compiles (the extension
`impureExt` is not persistent), so they cannot be read from the `.olean` of `M`. The command
therefore elaborates the source of `M` again, as a separate compilation of `M` would (its own
imports, its main module and its package, asynchronous elaboration off), and runs LeanCodegen's
`recordingFor` in the environment after the last command of `M`. The recording is quoted by
LeanCodegen's `addRecordingConstant`, so it has the shape of every other recording.

The kernel checks every statement made about the quoted recording (an entry check, a
translation): such theorems are about the recorded program. Before it adds the recording, the
command checks in the interpreter (`recordImportedFrom`) that
* the names are declarations of one imported module `M` with compiled code in its build, and the
  source of `M` is found and elaborates without errors;
* the recording is what Lean's compiler, the emitter's preparation and Lean's real C emitter
  `emitCForDecls` compute for the elaborated source (`bridgeCheck`, run in the elaborated
  environment, whose main module is `M`);
* the elaborated source agrees with the build of `M` at the recorded names (the requested
  declarations and the local declarations they use): at the kernel type and value of each
  (`kernelDeclaration?`), at the IR declaration of each and of its boxed variant up to the
  renaming of variables (`codeDifference?`; the build's IR is the one Lean loads from the `.olean`
  of `M`, or from its `.ir` for a file of the module system), and at the emitter's environment
  answers (`answerDifferences`): every name-keyed table of the recording (export names, symbol
  stems, extern data, initializer attributes, closed terms, simple ground values, `meta` marks, the
  packages of the imports of `M`) against the importing environment, and the imports, the
  module-system flag and the package of `M` against what the header of the importing environment
  stores for `M`.

Not checked:
* the details of the impure LCNF that the lowering to IR forgets: the recording holds the final
  impure LCNF of the elaborated source, and the comparison with the build sees only its IR;
* the Lake `leanOptions` of the package of `M`: the source is elaborated with Lean's default
  options. An option of the build that changes the kernel value or the IR of a recorded
  declaration is refused by the comparisons above; one that changes neither is not seen;
* the two answers about the main module itself (`usesModuleFrom` of `Lean` and the type of
  `main`), which enter only the C of `main` and of the module initializer: they depend on the
  import closure of `M` with the phases its main module gives each import and on the `main` of
  that closure, which the importing environment answers for its own main module, not for `M`.

The source of `M` (`source?`) is `M.lean` under the source search path (`LEAN_SRC_PATH`, then the
toolchain's sources, where `Init`, `Std` and `Lean` live). Otherwise, when the first entry of the
search path (`LEAN_PATH`) that holds `M.olean` is the build directory `<root>/.lake/build/lib/lean`
of a Lake package, it is the one existing file among `<root>/M.lean` and `<root>/<d>/M.lean` for
the subdirectories `d` of `<root>` whose names do not start with `.`. This finds the modules of a
library whose source directory is the package root (Lake's default) or one directory below it
(as `srcDir := "tests"`), not one deeper. `lake env` puts the source directories of the libraries
of the workspace on `LEAN_SRC_PATH`, so there the first lookup finds the source; `lake build`
passes only `LEAN_PATH` to Lean, so there the second does. When the package has several of these
files, the command refuses and names them rather than choosing one; whichever file is found, the
checks above compare it with the build.
-/

namespace CertiLean.Record

open Lean Elab Command
open LeanCodegen.EndToEnd LeanCodegen.EmitC LeanCodegen.Tactic.Codegen

/-- The source file of the module `m`: the file `m.lean` under the source search path
(`getSrcSearchPath`: `LEAN_SRC_PATH`, then the toolchain's sources) when there is one; otherwise,
when the first entry of the search path (`LEAN_PATH`) that holds `m.olean` is the build directory
`<root>/.lake/build/lib/lean` of a Lake package, the one existing file among `<root>/m.lean` and
`<root>/<d>/m.lean`, for the subdirectories `d` of `<root>` whose names do not start with `.`
(`.lake`, `.git`). `none` when there is no such file or no such entry; fails, naming the files
relative to `<root>` (`m.lean` first, then by the name `d`), when several of them exist. -/
def source? (m : Name) : IO (Option System.FilePath) := do
  if let some path ← (← getSrcSearchPath).findModuleWithExt "lean" m then
    return some path
  let some dir ← (← searchPathRef.get).findM? fun dir => (modToFilePath dir m "olean").pathExists
    | return none
  let parts := dir.components
  unless parts.reverse.take 4 == ["lean", "lib", "build", ".lake"] do return none
  let root := System.mkFilePath (parts.take (parts.length - 4))
  let file := System.mkFilePath (m.components.map (·.toString (escape := false)))
    |>.addExtension "lean"
  let mut dirs := #[]
  for entry in ← root.readDir do
    if !entry.fileName.startsWith "." && (← entry.path.isDir) then dirs := dirs.push entry.fileName
  let files ← (#[file] ++ dirs.qsortOrd.map (System.FilePath.mk · / file)).filterM
    fun f => (root / f).pathExists
  match files with
  | #[] => return none
  | #[f] => return some (root / f)
  | _ => throw <| IO.userError s!"record_imported: several source files of {m} in the package at \
      {root}: {", ".intercalate (files.toList.map toString)}"

/-- The environment after the last command of the module `m`, elaborated from the source text
`input` of the file `path` with its imports, the main module `m`, the package `package?` and
asynchronous elaboration off, and the messages of the elaboration. -/
def elaborate (m : Name) (package? : Option PkgId) (path : System.FilePath) (input : String) :
    IO (Environment × MessageLog) := do
  let options := Elab.async.set {} false
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let header : HeaderSyntax := header
  unsafe enableInitializersExecution
  let (env, messages) ← processHeaderCore header.startPos header.imports header.isModule options
    messages inputCtx (mainModule := m) (package? := package?) (headerStx? := header)
  let state ← IO.processCommands inputCtx parserState (Command.mkState env messages options)
  return (state.commandState.env, state.commandState.messages)

/-- The first of `names` at which the lookups `found` and `stored` disagree: one of them finds a
value and the other does not, or both find values that `same` does not identify; `none` when they
agree at every name. -/
def difference? {α : Type} (same : α → α → Bool) (names : Array Name)
    (found stored : Name → Option α) : Option Name :=
  names.find? fun n => match found n, stored n with
    | some a, some b => !same a b
    | none, none => false
    | _, _ => true

/-- Whether two IR declarations are the same compiled code: the same name and result type, the
same parameter types and borrow annotations, and either both are definitions with the same `sorry`
dependency whose bodies are alpha-equivalent under the renaming of the parameters
(`IR.FnBody.alphaEqv`), or both are external declarations with the same implementations. -/
def sameCode : IR.Decl → IR.Decl → Bool
  | .fdecl f xs t b i, .fdecl g ys u c j =>
    f == g && t == u && i.sorryDep? == j.sorryDep? &&
      (IR.addParamsRename ∅ xs ys).any (IR.FnBody.alphaEqv · b c)
  | .extern f xs t e, .extern g ys u d =>
    f == g && t == u && e == d && (IR.addParamsRename ∅ xs ys).isSome
  | _, _ => false

/-- The first of `names` and their boxed variants `n._boxed` whose compiled code differs between
the IR lookups `found` and `stored` (`sameCode`), or that only one of them finds; `none` when they
agree at all of them. -/
def codeDifference? (names : Array Name) (found stored : Name → Option IR.Decl) : Option Name :=
  difference? sameCode (names.flatMap fun n => #[n, Compiler.LCNF.mkBoxedName n]) found stored

/-- The kernel type and value (opaque values included) of the declaration `n` of `env`; `none`
when `env` has no declaration `n`. -/
def kernelDeclaration? (env : Environment) (n : Name) : Option (Expr × Option Expr) :=
  (env.find? n).map fun c => (c.type, c.value? (allowOpaque := true))

/-- The emitter's environment answers about the module of index `idx` of `env`, imported by the
main module of `env`: the answers of `env` at every name (`EmitEnvironment.ofEnvironment`), with
the imports and the module-system flag that the header of `env` stores for that module (its
`ModuleData`) and its package (`getModulePackageByIdx?`) in place of those of the main module. -/
def importedView (env : Environment) (idx : ModuleIdx) : Resolve.EmitEnvironment :=
  let data := env.header.moduleData[idx.toNat]!
  { Resolve.EmitEnvironment.ofEnvironment env with
    imports := data.imports, isModule := data.isModule,
    package? := env.getModulePackageByIdx? idx }

/-- The keys at which the recorded answers `r` differ from `importedView env idx`
(`EnvironmentRecord.mismatches`), at every table of `r` except the two answers about the main
module itself, `usesModuleFrom` and `constantType?` (of `main`): the importing environment gives
them for its own main module, not for the module `idx`, and they enter only the C of `main` and
of the module initializer. -/
def answerDifferences (env : Environment) (idx : ModuleIdx) (r : EnvironmentRecord) :
    List String :=
  EnvironmentRecord.mismatches (importedView env idx)
    { r with usesModuleFrom := { r.usesModuleFrom with entries := [] }
             constantType? := { r.constantType? with entries := [] } }

/-- The index of the imported module of the declarations `requested`. Fails with a message
naming the cause when there is no name, a name is of the current module, the names are of two
modules, or a name has no compiled code in the build of its module. -/
def moduleOf (requested : Array Name) : CoreM ModuleIdx := do
  let env ← getEnv
  let some first := requested[0]? | throwError "record_imported: no declaration"
  let some idx := env.getModuleIdxFor? first
    | throwError "record_imported: {first} is a declaration of this module, not of an imported \
        one (use record_codegen)"
  let m := env.header.moduleNames[idx.toNat]!
  for n in requested do
    unless env.getModuleIdxFor? n == some idx do
      throwError "record_imported: {n} is not a declaration of {m}"
    unless (IR.findEnvDecl env n).isSome do
      throwError "record_imported: {n} has no compiled code in {m}"
  return idx

/-- The recording of the declarations `requested` of one imported module `M`, closed under the
local declarations they use: `recordingFor requested` in the environment of `M` elaborated from
the source text `input` of the file `path` (`elaborate`, Lean's default options), after the
refusal `refusal` computed in that environment. Fails with a message naming the cause when
`moduleOf requested` fails, the text does not elaborate, `refusal` gives a reason, `bridgeCheck`
of the recording fails in the elaborated environment (main module `M`), or at a declaration of
the recording (requested or local) the elaborated source and the build of `M` differ in the
kernel type or value (`kernelDeclaration?`), in the compiled code (`codeDifference?`) or in the
emitter's environment answers (`answerDifferences`). -/
def recordImportedFrom (requested : Array Name) (path : System.FilePath) (input : String)
    (refusal : CoreM (Option String) := pure none) : CoreM Recording := do
  let env ← getEnv
  let idx ← moduleOf requested
  let m := env.header.moduleNames[idx.toNat]!
  let (inner, messages) ← elaborate m (env.getModulePackageByIdx? idx) path input
  if messages.hasErrors then
    let errors ← (messages.toList.filter (·.severity == .error)).mapM (·.toString)
    throwError "record_imported: {path} does not elaborate:\n{"\n".intercalate errors}"
  let kernel (names : Array Name) :=
    difference? (· == ·) names (kernelDeclaration? inner) (kernelDeclaration? env)
  if let some n := kernel requested then
    throwError "record_imported: {n} of {path} is not the {n} of {m}"
  let ((recording, bridge), _) ← (withOptions (fun _ => Elab.async.set {} false) do
      if let some reason ← refusal then throwError reason
      let recording ← recordingFor requested
      return (recording, ← bridgeCheck recording)).run (← read) { env := inner }
  if let .error message := bridge then
    throwError "record_imported: the bridge check fails on {path}: {message}"
  let names := recording.declarationNames ++
    (recording.localDeclarations.map (·.name)).filter (!recording.declarationNames.contains ·)
  if let some n := kernel names then
    throwError "record_imported: {n} of {path} is not the {n} of {m}"
  if let some n := codeDifference? names (IR.findEnvDecl inner) (IR.findEnvDecl env) then
    throwError "record_imported: the compiled code of {n} in {path} differs from the one in {m}"
  let keys := answerDifferences env idx recording.environment
  unless keys.isEmpty do
    throwError "record_imported: the emitter's environment answers of {path} differ from those \
      of {m} at {", ".intercalate keys}"
  return recording

/-- `recordImportedFrom requested path input refusal` on the source file `path` of the module of
`requested` and its text: `path` is `source? M` for that module `M` (under the source search path,
or else in the Lake package whose build directory holds `M.olean`, at its root or in one of its
subdirectories). Fails when `moduleOf requested` fails, when `source? M` finds no file or several
files of its package, and when `recordImportedFrom` fails. -/
def recordImported (requested : Array Name) (refusal : CoreM (Option String) := pure none) :
    CoreM Recording := do
  let m := (← getEnv).header.moduleNames[(← moduleOf requested).toNat]!
  let some path ← source? m | throwError "record_imported: no source file of {m}"
  recordImportedFrom requested path (← IO.FS.readFile path) refusal

/-- `record_imported f g ...` adds `f.codegen.record : Recording`, what Lean's compiler and the
emitter's preparation compute for `emitCForDecls` on `f g ...` (closed under the local declarations
they use) in their module `M`, an imported module, elaborated again from its source with Lean's
default options (`recordImported`). The source is `M.lean` under `LEAN_SRC_PATH` or the
toolchain's sources, or else at the root or in a subdirectory of the root of the Lake package
whose build directory holds `M.olean` (`source?`); the command refuses when that package has
several. Before adding the recording, the command checks in the interpreter that Lean's compiler,
the emitter's preparation and the real C emitter compute it for the elaborated source
(`bridgeCheck`), and that the elaborated source agrees with the build of `M` at the recorded
names: at the kernel declarations, the compiled code (IR) and the emitter's environment answers
(`answerDifferences`). The kernel checks the statements about the constant against its quoted
data. -/
elab "record_imported " ids:ident+ : command => liftCoreM do
  let names ← ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
  discard <| addRecordingConstant (← recordImported names)

/-! ## Refusals -/

/-- error: Unknown constant `CertiLean.Record.missing` -/
#guard_msgs in
record_imported CertiLean.Record.missing

/-- error: record_imported: Nat.add_comm has no compiled code in Init.Data.Nat.Basic -/
#guard_msgs in
record_imported Nat.add_comm

/-- error: record_imported: CertiLean.Record.source? is a declaration of this module, not of an
imported one (use record_codegen) -/
#guard_msgs in
record_imported source?

/-! ## The source lookup in a Lake package

`source?` on the module `Probe.M` with the search path set to the build directory
`<root>/.lake/build/lib/lean` of a fresh directory `<root>` that holds `Probe/M.olean` there. -/

/-- The answer of `source? `Probe.M` when the search path is the build directory of a fresh
package root that holds `Probe/M.olean` and the empty files `files` (paths relative to the root):
the file found, `none`, or the error, with the root written `<root>`; for the tests below. -/
private def lookupAmong (files : List String) : IO String := do
  let root ← IO.FS.createTempDir
  let saved ← searchPathRef.get
  try
    for f in ".lake/build/lib/lean/Probe/M.olean" :: files do
      if let some parent := (root / f).parent then IO.FS.createDirAll parent
      IO.FS.writeFile (root / f) ""
    searchPathRef.set [root / ".lake" / "build" / "lib" / "lean"]
    let answer := match ← (source? `Probe.M).toBaseIO with
      | .ok (some path) => path.toString
      | .ok none => "none"
      | .error e => toString e
    return answer.replace root.toString "<root>"
  finally
    searchPathRef.set saved
    IO.FS.removeDirAll root

/-- info: "<root>/Probe/M.lean" -/
#guard_msgs in
#eval lookupAmong ["Probe/M.lean", "src/Probe/N.lean", "a/b/Probe/M.lean"]

/-- info: "<root>/tests/Probe/M.lean" -/
#guard_msgs in
#eval lookupAmong ["tests/Probe/M.lean", ".hidden/Probe/M.lean", ".lake/Probe/M.lean"]

/-- info: "none" -/
#guard_msgs in
#eval lookupAmong ["a/b/Probe/M.lean", "tests/M.lean"]

/-- info: "record_imported: several source files of Probe.M in the package at <root>: Probe/M.lean,
src/Probe/M.lean, tests/Probe/M.lean" -/
#guard_msgs in
#eval lookupAmong ["tests/Probe/M.lean", "Probe/M.lean", "src/Probe/M.lean"]

/-! ## The comparison of compiled code -/

/-- The IR definition `f (x_p : obj) : obj := body`, for the tests below. -/
private def definition (f : Name) (p : Nat) (body : IR.FnBody) : IR.Decl :=
  (IR.mkDummyExternDecl f #[{ x := ⟨p⟩, borrow := false, ty := .object }] .object).updateBody! body

/-- The IR body `let x_v : obj := e; ret x_v`, for the tests below. -/
private def returning (v : Nat) (e : IR.Expr) : IR.FnBody :=
  .vdecl ⟨v⟩ .object e (.ret (.var ⟨v⟩))

/-- The lookup that finds each of the IR declarations `ds` under its name, for the tests below. -/
private def lookup (ds : List IR.Decl) (n : Name) : Option IR.Decl :=
  ds.find? (·.name == n)

/-- info: some `f -/
#guard_msgs in
#eval codeDifference? #[`f] (lookup [definition `f 1 (returning 2 (.lit (.num 1)))])
  (lookup [definition `f 1 (returning 2 (.lit (.num 2)))])

/-- info: some `f -/
#guard_msgs in
#eval codeDifference? #[`f] (lookup [definition `f 1 (returning 2 (.fap `g #[.var ⟨1⟩]))])
  (lookup [definition `f 1 (returning 2 (.fap `h #[.var ⟨1⟩]))])

/-- info: some `f._boxed -/
#guard_msgs in
#eval codeDifference? #[`f]
  (lookup [definition `f 1 (returning 2 (.lit (.num 1))),
    definition `f._boxed 1 (returning 2 (.fap `f #[.var ⟨1⟩]))])
  (lookup [definition `f 1 (returning 2 (.lit (.num 1)))])

/-- info: none -/
#guard_msgs in
#eval codeDifference? #[`f] (lookup [definition `f 1 (returning 2 (.fap `g #[.var ⟨1⟩]))])
  (lookup [definition `f 5 (returning 7 (.fap `g #[.var ⟨5⟩]))])

/-! ## The whole check on edited sources

The source of `Lean.Data.Name`, whose `Lean.Name.hashEx : Name → UInt64` is exported as
`lean_name_hash_exported`, with one edit. -/

/-- The names of the recording `recordImportedFrom` computes at `Lean.Name.hashEx` from the
source of `Lean.Data.Name` with its one occurrence of `old` replaced by `new`, for the tests
below. -/
private def hashExWith (old new : String) : CoreM (Array Name) := do
  let some file ← source? `Lean.Data.Name | throwError "no source of Lean.Data.Name"
  let input ← IO.FS.readFile file
  unless (input.splitOn old).length == 2 do throwError "{old} does not occur once"
  return (← recordImportedFrom #[``Lean.Name.hashEx] "Lean/Data/Name.lean"
    (input.replace old new)).declarationNames

/-- info: #[`Lean.Name.hashEx] -/
#guard_msgs in
#eval hashExWith "lean_name_hash_exported" "lean_name_hash_exported"

/-- error: record_imported: the emitter's environment answers of Lean/Data/Name.lean differ from
those of Lean.Data.Name at exportName? Lean.Name.hashEx -/
#guard_msgs in
#eval hashExWith "lean_name_hash_exported" "lean_name_hash_renamed"

/-- error: record_imported: Lean.Name.hashEx of Lean/Data/Name.lean is not the Lean.Name.hashEx of
Lean.Data.Name -/
#guard_msgs in
#eval hashExWith "UInt64 :=\n  Name.hash\n" "UInt64 :=\n  fun n => n.hash + 1\n"

end CertiLean.Record
