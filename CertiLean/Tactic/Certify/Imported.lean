/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Closing.StoredReader
public meta import CertiLean.Tactic.Certify.ImportedIdentity
public meta import CertiLean.Tactic.Decide.Link

public import CertiLean.EndToEnd.Closing.StoredReader
public import CertiLean.Tactic.Certify.Declaration
public import CertiLean.Tactic.Certify.ImportedIdentity
public import CertiLean.Tactic.Certify.Publication.Path
public import CertiLean.Tactic.Certify.Record
public import CertiLean.Tactic.Decide.Link
import all CertiLean.Tactic.Axioms

/-!
# Recordings and certificates of imported declarations

`recordImported #[f, g, ...]` is the recording of declarations `f g ...` of one imported module `M`,
computed as `certilean_record f g ...` computes it at the end of `M`, and `certifyImported f` the
certification of the declaration `f` of an imported module, as `certifyDeclaration f` certifies a
declaration of the current module; `certilean_record f g ...` takes the first and `certilean f`
the second when `f` is imported (the elaborator below, `Certify`). Lean keeps
the impure LCNF declarations of a module only while that module compiles (the extension
`impureExt` is not persistent), so they cannot be read from the `.olean` of `M`. The recording
therefore elaborates the source of `M` again, as a separate compilation of `M` would (its own
imports, its main module and its package, with the CLI elaboration mode), and runs `recordingFor`
in the environment after the last command of `M`.

The kernel checks every statement made about the recording (an entry check, a translation): such
theorems are about the recorded program. Before it returns the recording, `recordImportedFrom`
checks in the interpreter that
* the names are declarations of one imported module `M` with compiled code in its build, and the
  source of `M` is found and elaborates without errors;
* the recording is what Lean's compiler, the emitter's preparation and Lean's real C emitter
  `emitCForDecls` compute for the elaborated source (`bridgeCheck`, run in the elaborated
  environment, whose main module is `M`);
* the elaborated source agrees with the build of `M` at the recorded names (the requested
  declarations and the local declarations they use): at the kernel type and value of each
  (`kernelDeclaration?`). For a module import that hides bodies, `kernelComparison` checks
  the visible declarations against the exported part of the build and the complete declarations
  against the private part. This does not expose those bodies in the client kernel. A theorem
  requiring unfolding the source may need `import all` of the defining module. Further checks
  compare the IR declaration of each and of its boxed variant up to renaming of variables
  (`codeDifference?`; the build's IR is the one Lean loads from the `.olean`
  of `M`, or from its `.ir` for a file of the module system), and the emitter's environment
  answers (`answerDifferences`): every name-keyed table of the recording (export names, symbol
  stems, extern data, initializer attributes, `meta` marks, the packages of the imports of `M`)
  against the importing environment, the imports, the module-system flag and the package of `M`
  against what the header of the importing environment stores for `M`, and the closed terms and
  simple ground values of the recording as declarations of `M` whose kernel declaration and
  compiled code are compared above (`compilationOnly`).

Not checked:
* the details of the impure LCNF that the lowering to IR forgets: the recording holds the final
  impure LCNF of the elaborated source, and the comparison with the build sees only its IR;
* the Lake `leanOptions` of the package of `M`: the source is elaborated with Lean's default
  options. An option of the build that changes the kernel value or the IR of a recorded
  declaration is refused by the comparisons above; one that changes neither is not seen;
* the two answers about the main module itself (`usesModuleFrom` of `Lean` and the type of
  `main`), which enter only the C of `main` and of the module initializer: they depend on the
  import closure of `M` with the phases its main module gives each import and on the `main` of
  that closure, which the importing environment answers for its own main module, not for `M`;
* which recorded declarations are closed terms (`isClosedTermName`) and simple ground values
  (`isSimpleGroundDecl`, `simpleGroundExpr?`) beyond their compiled code: Lean's compiler keeps
  these tables in environment extensions that are not persistent, so no build file of `M` stores
  them and the importing environment answers `false` and `none` at every name of `M`. The
  recording takes them from the compilation of the elaborated source, and only for declarations
  whose kernel declaration and compiled code agree with the build of `M`.

The source of `M` (`source?`) is `M.lean` under Lean's source search path. A standalone executable
also looks under the active toolchain's `src/lean` for a module loaded from its `lib/lean`.
When the first entry of the search path (`LEAN_PATH`) that holds `M.olean` is the
build directory `<root>/.lake/build/lib/lean`
of a Lake package, it is the one existing file among `<root>/M.lean` and `<root>/<d>/M.lean` for
the subdirectories `d` of `<root>` whose names do not start with `.`. This finds the modules of a
library whose source directory is the package root (Lake's default) or one directory below it
(as `srcDir := "tests"`), not one deeper. `lake env` puts the source directories of the libraries
of the workspace on `LEAN_SRC_PATH`, so there the first lookup finds the source; `lake build`
passes only `LEAN_PATH` to Lean, so there the second does. When the package has several of these
files, the lookup refuses and names them rather than choosing one; whichever file is found, the
checks above compare it with the build.

`certifyImported f` differs from `certifyDeclaration f` only in the recording step (R) and the
bridge step (B): the recording is `recordImported #[f]`, with `kindRejection f` (extern,
implemented by another declaration, no impure LCNF declaration) run in the elaborated environment
and the size limit (`Size.tooLarge?`) checked on it, added as `f.certified.record` by `addRecorded`;
`bridgeCheck` runs inside `recordImported`, in the elaborated environment, since the current
module has no impure LCNF declaration of `f`. The other steps are `certifyRecorded` on the
recording, called as `certifyDeclaration` calls it. Its certificates are declarations of the
current module, which every importing module sees.
-/

public meta section

namespace CertiLean.Tactic.Certify.Imported

open Lean Elab Command
open CertiLean.EndToEnd CertiLean.EmitC CertiLean.Tactic.Certify

/-- Look up `m.lean` on Lean's source path, then use the first directory holding `m.olean`.
For the toolchain library, search its installed sources. For a Lake build directory
`<root>/.lake/build/lib/lean`, look for `<root>/m.lean` and `<root>/<d>/m.lean` for each
subdirectory `d` whose name does not start with `.`. Return `none` if no file matches.
If several match, report their paths relative to `<root>`, starting with `m.lean` and
then in order of subdirectory name. -/
def source? (m : Name) : IO (Option System.FilePath) := do
  if let some path ← (← getSrcSearchPath).findModuleWithExt "lean" m then
    return some path
  let some dir ← (← searchPathRef.get).findM? fun dir => (modToFilePath dir m "olean").pathExists
    | return none
  let parts := dir.components
  unless parts.reverse.take 4 == ["lean", "lib", "build", ".lake"] do
    -- Lean appends sources relative to the running executable. For `lake exe certify`
    -- that is the project's build directory. Only use the toolchain that owns the import.
    let sysroot ← findSysroot
    unless dir == (← getLibDir sysroot) do return none
    let src := sysroot / "src" / "lean"
    return ← Lean.SearchPath.findModuleWithExt [src / "lake", src] "lean" m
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
the options of Lean's command line (`commandLineOptions`), and the messages of the elaboration. -/
def elaborate (m : Name) (package? : Option PkgId) (path : System.FilePath) (input : String) :
    IO (Environment × MessageLog) := do
  -- IO.processCommands gathers diagnostics from the nested snapshot tasks.
  let options := commandLineOptions
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let header : HeaderSyntax := header
  unsafe enableInitializersExecution
  let (env, messages) ← processHeaderCore header.startPos header.imports header.isModule options
    messages inputCtx (mainModule := m) (package? := package?) (headerStx? := header)
  let state ← IO.processCommands inputCtx parserState (Command.mkState env messages options)
  return (state.commandState.env, state.commandState.messages)

/-- The emitter's environment answers about the module of index `idx` of `env`, imported by the
main module of `env`: the answers of `env` at every name (`EmitEnvironment.ofEnvironment`), with
the imports and the module-system flag that the header of `env` stores for that module (its
`ModuleData`) and its package (`getModulePackageByIdx?`) in place of those of the main module. -/
def importedView (env : Environment) (idx : ModuleIdx) : Resolve.EmitEnvironment :=
  let data := env.header.moduleData[idx.toNat]!
  { Resolve.EmitEnvironment.ofEnvironment env with
    imports := data.imports, isModule := data.isModule,
    package? := env.getModulePackageByIdx? idx }

/-- The answers of `r` that Lean keeps only while a module compiles, the closed terms
(`isClosedTermName`) and the simple ground values (`isSimpleGroundDecl`, `simpleGroundExpr?`),
read against the declarations `compared`: the keys at which `r` answers other than the default of
its table at a name not of `compared`, and `r` with these three tables emptied. Their environment
extensions are not persistent, so an importing environment answers the default at every name of
an imported module; a recorded answer is taken only at a declaration whose kernel declaration and
compiled code the caller compares with the build. -/
def compilationOnly (compared : Array Name) (r : EnvironmentRecord) :
    List String × EnvironmentRecord :=
  let outside {α : Type} [BEq α] (label : String) (table : Table Name α) : List String :=
    table.entries.filterMap fun (key, value) =>
      if value == table.default || compared.contains key then none else some s!"{label} {key}"
  (outside "isSimpleGroundDecl" r.isSimpleGroundDecl ++
      outside "isClosedTermName" r.isClosedTermName ++
      outside "simpleGroundExpr?" r.simpleGroundExpr?,
    { r with isSimpleGroundDecl := { r.isSimpleGroundDecl with entries := [] }
             isClosedTermName := { r.isClosedTermName with entries := [] }
             simpleGroundExpr? := { r.simpleGroundExpr? with entries := [] } })

/-- The keys at which the recorded answers `r` differ from `importedView env idx`
(`EnvironmentRecord.mismatches`), at every table of `r` except the two answers about the main
module itself, `usesModuleFrom` and `constantType?` (of `main`): the importing environment gives
them for its own main module, not for the module `idx`, and they enter only the C of `main` and
of the module initializer. The closed terms and simple ground values of `r` are read against the
declarations `compared` instead (`compilationOnly`): the importing environment does not keep them
for the module `idx`. -/
def answerDifferences (env : Environment) (idx : ModuleIdx) (compared : Array Name)
    (r : EnvironmentRecord) : List String :=
  let (outside, rest) := compilationOnly compared r
  outside ++ EnvironmentRecord.mismatches (importedView env idx)
    { rest with usesModuleFrom := { rest.usesModuleFrom with entries := [] }
                constantType? := { rest.constantType? with entries := [] } }

/-- The index of the imported module of the declarations `requested`. Fails with a message
naming the cause when there is no name, a name is of the current module, the names are of two
modules, or a name has no compiled code in the build of its module. -/
def moduleOf (requested : Array Name) : CoreM ModuleIdx := do
  let env ← getEnv
  let some first := requested[0]? | throwError "record_imported: no declaration"
  let some idx := env.getModuleIdxFor? first
    | throwError "record_imported: {first} is a declaration of this module, not of an imported \
        one (use certilean_record)"
  let m := env.header.moduleNames[idx.toNat]!
  for n in requested do
    unless env.getModuleIdxFor? n == some idx do
      throwError "record_imported: {n} is not a declaration of {m}"
    unless (IR.findEnvDecl env n).isSome do
      throwError "record_imported: {n} has no compiled code in {m}"
  return idx

/-- A closed getter may need one imported initializer helper, called by one or several cells.
Link that body alone when the original recording identifies a publication order with one such
helper. The new recording still has to pass the bridge and all proof checks. -/
private def linkImports (root : Name) (limit : Nat) (source : Environment)
    (recording : Recording) : CoreM (Array Decide.Linked) := do
  let fallback := Decide.linkRequired root limit (some source)
  if limit == 0 then return ← fallback
  let some defn := recording.localDeclarations.find? (·.name == root) | return ← fallback
  unless defn.params.isEmpty do return ← fallback
  let .code body@(.let d _) := defn.value | return ← fallback
  let .fap cell _ := d.value | return ← fallback
  unless readsStored cell body do return ← fallback
  let .ok ev := evaluate Config.lp64 recording | return ← fallback
  let some name := Once.missingPublicationHelper? ev root none | return ← fallback
  let .ok linked ← Decide.linkCallee name (some source) true | return ← fallback
  return #[linked]

/-- An ordinary module import can expose only the type of a definition.
In that case compare the loaded view to the exported artifact and the
full source declaration to the private part of that same build.
The IR and emitter comparisons below still use the importing environment. -/
private def kernelComparison (env source : Environment) (idx : ModuleIdx) :
    IO (Array Name → Option Name) := do
  let expected := kernelDeclaration? source
  let current := kernelDeclaration? env
  let base (names : Array Name) := difference? (· == ·) names expected current
  let dep := env.header.modules[idx.toNat]!
  unless env.header.isModule && dep.hasData && !dep.importAll &&
      env.header.moduleData[idx.toNat]!.isModule do return base
  -- Use the file from the import, even if the search path has since changed.
  let index := CertiLean.Tactic.Axioms.Bodies.indexThrough {} env idx
  let some (some file) := index.files[idx.toNat]?
    | throw <| IO.userError s!"record_imported: no loaded module file for {dep.module}"
  let parts ← readModuleDataParts #[file, OLeanLevel.server.adjustFileName file,
    OLeanLevel.private.adjustFileName file]
  let #[(exported, _), _, (complete, _)] := parts
    | throw <| IO.userError s!"record_imported: incomplete module data for {dep.module}"
  unless exported.isModule && exported.constNames == env.header.moduleData[idx.toNat]!.constNames do
    throw <| IO.userError s!"record_imported: inconsistent module data for {dep.module}"
  let (some publicDefs, some privateDefs) := (exported.constTrie?, complete.constTrie?)
    | throw <| IO.userError s!"record_imported: missing constant table for {dep.module}"
  let lookup (defs : ConstTrie ConstantInfo) (name : Name) :=
    (defs.find? name).map fun c => (c.type, c.value? (allowOpaque := true))
  return fun names => names.find? fun n =>
    let visible := current n
    let actual := expected n
    visible != lookup publicDefs n || actual != lookup privateDefs n ||
      match visible with
      | none => false
      | some (ty, none) => actual.map Prod.fst != some ty
      | some (_, some _) => actual != visible

/-- Validate the source and unlinked file once. An optional second pass
runs only in that isolated elaboration, followed by its own bridge check. -/
private def checkedFrom (requested : Array Name) (path : System.FilePath) (input : String)
    (refusal : CoreM (Option String))
    (link? : Option (Environment → Recording → CoreM (Array Decide.Linked))) :
    CoreM Recording := do
  let env ← getEnv
  let idx ← moduleOf requested
  let m := env.header.moduleNames[idx.toNat]!
  let (inner, messages) ← elaborate m (env.getModulePackageByIdx? idx) path input
  if messages.hasErrors then
    let errors ← (messages.toList.filter (·.severity == .error)).mapM (·.toString)
    throwError "record_imported: {path} does not elaborate:\n{"\n".intercalate errors}"
  let kernel ← kernelComparison env inner idx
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
  let keys := answerDifferences env idx names recording.environment
  unless keys.isEmpty do
    throwError "record_imported: the emitter's environment answers of {path} differ from those \
      of {m} at {", ".intercalate keys}"
  let some link := link? | return recording
  -- The caller passed all source and build checks before linking. Only the isolated
  -- environment gains bodies. The bridge must check the new C file independently.
  let ((recording, callees), _) ← (withOptions (fun _ => Elab.async.set {} false) do
      let linked ← link env recording
      let recording ← recordingFor requested
      if let .error message ← bridgeCheck recording then
        throwError "record_imported: linked bridge check fails on {path}: {message}"
      return (recording, linked.map Decide.Linked.callee)).run (← read) { env := inner }
  logInfo m!"certilean: checking the C file with recompiled imports {callees}"
  return recording

/-- The recording of the declarations `requested` of one imported module `M`, closed under the
local declarations they use: `recordingFor requested` in the environment of `M` elaborated from
the source text `input` of the file `path` (`elaborate`, Lean's default options), after the
refusal `refusal` computed in that environment. Fails with a message naming the cause when
`moduleOf requested` fails, the text does not elaborate, `refusal` gives a reason, `bridgeCheck`
of the recording fails in the elaborated environment (main module `M`), or at a declaration of
the recording (requested or local) the elaborated source and the build of `M` differ in the
kernel type or value (`kernelDeclaration?`), in the compiled code (`codeDifference?`) or in the
emitter's environment answers (`answerDifferences`, with the closed terms and simple ground values
read against the recorded declarations). With `linkLimit?`, validate the original
module first, then return a separately checked recording with recompiled imports. -/
def recordImportedFrom (requested : Array Name) (path : System.FilePath) (input : String)
    (refusal : CoreM (Option String) := pure none) (linkLimit? : Option Nat := none) :
    CoreM Recording := do
  checkedFrom requested path input refusal (linkLimit?.map fun limit => fun env recording => do
    let #[root] := requested | throwError "with_imports needs one root"
    linkImports root limit env recording)

/-- A checked module section can include both a registered global and
its supplier. Link calls only from its first requested declaration.
Retain every declaration of the recording and refuse truncated input. -/
def recordImportedSection (requested : Array Name) (select : Decide.BodySelection)
    (limit declarations : Nat) (refusal : CoreM (Option String) := pure none) :
    CoreM Recording := do
  let m := (← getEnv).header.moduleNames[(← moduleOf requested).toNat]!
  let some path ← source? m | throwError "record_imported: no source file of {m}"
  checkedFrom requested path (← IO.FS.readFile path) refusal (some fun env _ => do
    let links ← Decide.linkRecordedSection select requested[0]! limit (some env) declarations
    if links.cut then throwError "record_imported: truncated section of {m}"
    return links.linked)

/-- `recordImportedFrom requested path input refusal` on the source file `path` of the module of
`requested` and its text: `path` is `source? M` for that module `M` (under the source search path,
or else in the Lake package whose build directory holds `M.olean`, at its root or in one of its
subdirectories). Fails when `moduleOf requested` fails, when `source? M` finds no file or several
files of its package, and when `recordImportedFrom` fails. -/
def recordImported (requested : Array Name) (refusal : CoreM (Option String) := pure none)
    (linkLimit? : Option Nat := none) :
    CoreM Recording := do
  let m := (← getEnv).header.moduleNames[(← moduleOf requested).toNat]!
  let some path ← source? m | throwError "record_imported: no source file of {m}"
  recordImportedFrom requested path (← IO.FS.readFile path) refusal linkLimit?

/-- `certilean_record f g ...` when `f` is a declaration of an imported module `M`: adds
`f.certified.record : Recording`, the recording `recordImported #[f, g, ...]` of the declarations
`f g ...` of `M` (closed under the local declarations they use), quoted by `addRecordingConstant`
as `certilean_record` quotes the recording of declarations of the current module. Fails with the
message of `recordImported` when it fails (another name not of `M`, no compiled code, no source,
or a check of the source against the build of `M`). When `f` is a declaration of the current
module it leaves the command to the elaborator of `Record` (`addRecording`). -/
@[command_elab recordCertiLean] def elabRecordImported : CommandElab := fun stx => do
  match stx with
  | `(certilean_record $ids*) =>
      let names ← liftCoreM <| ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
      unless (names[0]?.bind (← getEnv).getModuleIdxFor?).isSome do throwUnsupportedSyntax
      liftCoreM do discard <| addRecordingConstant (← recordImported names)
  | _ => throwUnsupportedSyntax

/-- Apply the same provenance, size, namespace and bridge checks to both
complete certification and an open forwarding theorem. -/
private def checkedRecording (f : Name) (linkLimit? : Option Nat) :
    DecisionM (Name × Name × Recording) := do
  let env ← getEnv
  let f := codeName env f
  let spec := specName env f
  let ns := spec ++ `certified
  for suffix in certificateSuffixes do
    if (← getEnv).contains (ns ++ suffix) then
      reject "R (record)" s!"{ns ++ suffix} exists already; certilean adds it"
  if ((← getEnv).getModuleIdxFor? f).isNone then
    reject "R (record)" s!"{f} is a declaration of this module, not of an imported one \
      (use certilean)"
  let refusal : CoreM (Option String) := do
    let rebuilt ← getEnv
    if let .error reason := matchingCodeName env rebuilt spec then
      return some s!"record_imported: {reason}"
    kindRejection f
  let recording ← inPhase "R (record)" (recordImported #[f] refusal linkLimit?)
  if let some reason := Size.tooLarge? recording then
    reject "R (record)" reason
  let (_, recording) ← addRecorded recording (ns ++ `record)
  return (f, spec, recording)

/-- Check a forwarding site independently of its helper body. The theorem
`f.certified.forward` takes the helper refinement as an explicit premise.
Returns the theorem name and audited axioms, never a certification verdict. -/
def forwardingSite (f : Name) (linkLimit? : Option Nat := none) :
    DecisionM (Name × Array Name) := do
  let (f, spec, recording) ← checkedRecording f linkLimit?
  Forward.buildSite f (spec ++ `certified) recording

/-- Both searches use the same source and bridge checks. A reason to omit the total
keeps the call route from preempting a refinement of the recorded body. -/
private def certifyBody (f : Name) (closeResidual? : Option (MVarId → TermElabM Bool))
    (linkLimit? : Option Nat) (refinementOnly : Bool) : DecisionM Certified := do
  let (f, spec, recording) ← checkedRecording f linkLimit?
  let reason ← if refinementOnly then pure (some "requested an LCNF refinement")
    else noTotalReason? spec
  let result ← certifyRecorded f recording (← constructorCounts f) (← optionParameter f)
    closeResidual? reason
  -- A ground constant can have a ground claim without a theorem about an LCNF body.
  if refinementOnly && !(← getEnv).contains (spec ++ `certified.refines) then
    reject "S (selection)" s!"{spec}: the {result.fragment} route produced no LCNF refinement"
  return result

/-- The certification of the declaration `f` of an imported module: `certifyRecorded` (with the
constructor counts, the `Option` parameter test, the tactic `closeResidual?` for residual goals
and the reason for no `total` of `f`, as `certifyDeclaration` passes them) on the recording
`recordImported #[f] (kindRejection f)`, added as `f.certified.record` by `addRecorded`. Rejects in
the phase `R (record)` when a constant `f.certified.s` of `certificateSuffixes` exists already, `f`
is of the current module, or `recordImported` fails (its message), and when the recording is over
the size limit (`Size.tooLarge?`). -/
def certifyImported (f : Name) (closeResidual? : Option (MVarId → TermElabM Bool) := none)
    (linkLimit? : Option Nat := none) :
    DecisionM Certified :=
  certifyBody f closeResidual? linkLimit? false

/-- Request a refinement of the impure LCNF of an imported declaration, even when a
proof of its Lean result would normally be selected first. -/
def certifyRefinement (f : Name) (linkLimit? : Option Nat := none) : DecisionM Certified :=
  certifyBody f none linkLimit? true

end CertiLean.Tactic.Certify.Imported
