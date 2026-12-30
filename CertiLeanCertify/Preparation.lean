/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Domain
public import CertiLean.Tactic.Certify.Route.World
public import CertiLean.Tactic.Decide
public import CertiLean.Tactic.Certify.Blockers
public import CertiLeanCertify.Claim
public import CertiLeanCertify.Controlled
public import CertiLeanCertify.Extern
public import CertiLeanCertify.PublicationRetries
public import CertiLeanCertify.Replay
public import CertiLeanCertify.Report
public import CertiLeanCertify.Residual
public import CertiLeanCertify.Selection
public import CertiLeanCertify.Statement
public import CertiLeanCertify.TrustPolicy

/-!
# Preparing a module for certification

Parse the options, record how each declaration was compiled and check the dependencies
that enter the environment where the kernel checks the certificates.
-/

public meta section

open Lean Elab
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- The options of a run. -/
structure Arguments where
  selection : Selection String := .all
  /-- Additional parts of one partition, in output order. -/
  moreShards : Array Nat := #[]
  /-- Attempt an additional proof for the closures of this module (`--world`). -/
  world : Bool := false
  /-- Whether every certified function gets the claims over worlds of certified functions, also one
  that applies no closures (`--members`). Such a function can be one that the claim of another
  function needs in its worlds (`EveryWorldClaim.needs`). -/
  members : Bool := false
  /-- Full-module report whose existing certificates the new run should preserve. -/
  against? : Option String := none
  /-- Use a report to try a successful import proof or closure section first. -/
  plan? : Option String := none
  json : Bool := false
  statements : Bool := false
  strict : Bool := false
  timings : Bool := false
  package? : Option String := none
  module : Name := .anonymous
  /-- The names that `--allow-axiom` admits beyond the standard axioms (`TrustPolicy`). -/
  allowed : Array String := #[]
  /-- Whether the functions are decided with the option `certified.ground` set (`--ground`). -/
  ground : Bool := false
  /-- Whether the JSON report has the blockers of the module route and the auxiliaries
  (`--blockers`). -/
  blockers : Bool := false
  /-- Whether, with `--blockers`, the auxiliaries are decided by certify's routes
  (`--auxiliaries`). -/
  auxiliaries : Bool := false
  /-- The largest number of declarations, with the local declarations they use, on which the ground
  route runs for several simple ground declarations at once (`--ground-batch <n>`, `batchGround`);
  0 runs it on each declaration alone. The kernel's work on a batch grows about linearly with its
  declarations, and each batch evaluates again the declarations that its constants share with
  those of other batches, so the default takes a batch to a few hundred declarations. -/
  groundBatch : Nat := 256
  /-- The limit of heartbeats, in thousands as the option `maxHeartbeats`, of each step of the
  second decision of a function with the functions of other modules linked (`--linked-heartbeats
  <n>`; 0 is no limit): a step that reaches it ends that decision, and the function keeps its first
  verdict. The kernel's checks of a step count toward the limit (`certified.checkHeartbeats`). The
  kernel stops a check at its steps, not at its allocations: a check of certify's
  (`EndToEnd.withOwnHeartbeats`) does not start once the limit is spent, has what is left of it over
  `EndToEnd.kernelHeartbeatsPerStep` for its steps, at least 1,000 (`EndToEnd.kernelStepLimit`), and
  is followed by a check of the limit; a check that Lean makes itself has for its steps what was
  left when the step started, except in a realization of a constant (`realizeConst`), which Lean
  checks with no limit and does not count. So there is no fixed bound on what a step spends over the
  limit. An optional attempt of a decision has a share of what is left, at least one heartbeat
  (`boundedHeartbeats`), and in a step of a retry that is not a publication's, a form that a
  decision tries after a failed one has the limit without the heartbeats of the failed one
  (`skipHeartbeats`). Without a limit one such decision took 1,074 s (`Std.ExtTreeSet.erase`) and
  was rejected. The steps of the retry of a publication share twice the limit
  (`retryLimit`, `publicationBudget`). By default the retry of a publication and the last passes get
  more for a large recording (`allowance`).
  -/
  linkedHeartbeats : Nat := 300000
  /-- A caller-specified limit also opts out of the limit by size and of the attempts of the counted
  pass after a limit stopped it. -/
  explicitLinkedLimit : Bool := false
  /-- The ceiling of one kernel check, in thousands of its steps as the option `maxHeartbeats`
  (`--kernel-heartbeats <n>`, at most `largestCeiling`; 0 is no ceiling). The other limits are for the
  work of all checks of a step together, and grow with the recording (`allowance`). A check has this
  ceiling, or a sixth of what is left of such a limit when that is less (`EndToEnd.kernelStepLimit`).
  It limits steps, not memory. The kernel keeps its caches until a check ends, so its memory follows
  its largest check: over seven functions about 3 GB and 24 bytes for each heartbeat. A step takes
  about two to 6.5 heartbeats on the checks measured. The default is Lean's own. By these numbers a
  check that reaches it takes about 13 to 34 GB. A check that the ceiling stops counts as stopped by
  a limit of heartbeats, and the reason names the ceiling (`Context.nameCeiling`). It holds for
  every declaration that certify adds, for the constants of the module that it checks again
  (`replayClosure`) and for the trial of a source run (`Certify.checkTrue`). Lean's realizations of
  constants have no limit, and neither do the small reductions and comparisons that a route asks of
  the kernel while it builds a proof (`Kernel.whnf`, `Kernel.isDefEq`). -/
  kernelHeartbeats : Nat := 200000
  /-- The heartbeats, in thousands, that the linked retries of the publications of certified
  functions share in one module (`--publication-budget <n>`; 0 is no limit). A retry runs only while
  the module has spent less, or, for a function that reads fewer declarations of the module than
  every one whose retry failed, from a reserve of a third of the budget (`Retries.allowance?`), and
  all its steps share one allowance from its start, `retryLimit` of `linkedHeartbeats` or by default
  the limit by size when that is more, but at most
  what is left (`Context.start`, `certified.sharedHeartbeats`): the kernel's checks count toward it,
  those of the attempts that fail and are dropped included (and the forms that `kernel_eval` tries
  after a split that does not fit), each check of certify's has a share of what is left of it for
  its steps and is followed by a check of it, as for `linkedHeartbeats`, and an optional attempt has
  a share of what is left (`boundedHeartbeats`). The limit is checked where the elaboration checks
  it and after each check, so a retry can pass its allowance by the work after its last check, by a
  check that allocates more than `EndToEnd.kernelHeartbeatsPerStep` a step or has its 1,000 steps
  when less is left, and by a check that Lean makes itself. No fixed bound holds for any of them,
  and Lean's realizations of constants are not counted (`linkedHeartbeats`). A retry that is not
  run or that the limit stops keeps the function's first verdict. A certificate that a retry finished
  past its allowance is compared and kept like any other, since its work is done.
  The module counts all the heartbeats of a retry, its checks included (`allHeartbeats`), so by this
  count it passes this budget and its reserve by at most what its last retry spent over its
  allowance. One retry over a push tree of 27 cells took about 350,000 (172 s). At that rate the
  default is about 4,400 s of one core and its reserve about 1,500 s more, which is an estimate, not
  a bound on time. The decisions that give a linked certificate more initializers of closed terms
  share another budget of the same size. -/
  publicationBudget : Nat := 9000000
  /-- The limit of heartbeats, in thousands, of the step that adds the counted claims
  of a function to its verdict (`--cells-heartbeats <n>`), when given; else the default of the option
  `certified.cellsHeartbeats`, which it sets (0: no limit but the one of the decision). -/
  cellsHeartbeats? : Option Nat := none
  /-- Admit deeper bodies and their linked initializer chains, with the same
  heartbeat limits, symbol checks and cap on imported functions. -/
  largeRecordings : Bool := false

/-- Read the command line. -/
def parseArguments : List String → Arguments → Option Arguments
  | [], parsed => if parsed.module.isAnonymous then none else some parsed
  | "--world" :: rest, parsed => parseArguments rest { parsed with world := true }
  | "--members" :: rest, parsed => parseArguments rest { parsed with members := true }
  | "--plan" :: path :: rest, parsed =>
      if parsed.plan?.isSome || path.startsWith "--" then none
      else parseArguments rest { parsed with plan? := some path }
  | "--against" :: path :: rest, parsed =>
      if parsed.against?.isSome || path.startsWith "--" then none
      else parseArguments rest { parsed with against? := some path }
  | "--json" :: rest, parsed => parseArguments rest { parsed with json := true }
  | "--statements" :: rest, parsed => parseArguments rest { parsed with json := true, statements := true }
  | "--strict" :: rest, parsed => parseArguments rest { parsed with strict := true }
  | "--large-recordings" :: rest, parsed => parseArguments rest { parsed with largeRecordings := true }
  | "--timings" :: rest, parsed => parseArguments rest { parsed with timings := true }
  | "--ground" :: rest, parsed => parseArguments rest { parsed with ground := true }
  | "--blockers" :: rest, parsed => parseArguments rest { parsed with blockers := true }
  | "--auxiliaries" :: rest, parsed => parseArguments rest { parsed with auxiliaries := true }
  | "--functions" :: file :: rest, parsed =>
      (Selection.parse? parsed.selection "--functions" file).bind fun selection =>
        parseArguments rest { parsed with selection }
  | "--shards" :: parts :: rest, parsed => do
      let first :: more := parts.splitOn "," | none
      let .shard i n ← Selection.parse? parsed.selection "--shard" first | none
      let mut indices := #[]
      for part in more do
        let .shard j m ← Selection.parse? .all "--shard" part | none
        guard (n == m && i != j && !indices.contains j)
        indices := indices.push j
      parseArguments rest { parsed with selection := .shard i n, moreShards := indices, json := true }
  | "--shard" :: part :: rest, parsed =>
      (Selection.parse? parsed.selection "--shard" part).bind fun selection =>
        parseArguments rest { parsed with selection }
  | "--ground-batch" :: size :: rest, parsed =>
      size.toNat?.bind fun size => parseArguments rest { parsed with groundBatch := size }
  | "--linked-heartbeats" :: limit :: rest, parsed =>
      limit.toNat?.bind fun limit => parseArguments rest { parsed with linkedHeartbeats := limit, explicitLinkedLimit := true }
  | "--kernel-heartbeats" :: limit :: rest, parsed =>
      (limit.toNat?.filter (· ≤ largestCeiling)).bind fun limit =>
        parseArguments rest { parsed with kernelHeartbeats := limit }
  | "--publication-budget" :: limit :: rest, parsed =>
      limit.toNat?.bind fun limit => parseArguments rest { parsed with publicationBudget := limit }
  | "--cells-heartbeats" :: limit :: rest, parsed =>
      limit.toNat?.bind fun limit => parseArguments rest { parsed with cellsHeartbeats? := some limit }
  | "--package" :: package :: rest, parsed =>
      parseArguments rest { parsed with package? := some package }
  | "--allow-axiom" :: name :: rest, parsed =>
      parseArguments rest { parsed with allowed := parsed.allowed.push name }
  | name :: rest, parsed =>
      if parsed.module.isAnonymous && !name.startsWith "-" then
        parseArguments rest { parsed with module := name.toName }
      else none

/-- The `@[csimp]` entries of `env`: the global ones, and the local and scoped ones in force. -/
def csimpEntries (env : Environment) : List Compiler.CSimp.Entry :=
  (Compiler.CSimp.ext.getState env).map.toList.map (·.2)

/-- The commands of a module elaborated (`elaborateCommands`). -/
structure Elaborated where
  /-- The command state after the last command, with the messages of all commands. -/
  state : Command.State
  /-- How the passes of Lean's compiler differed from Lean's built-in passes in the first call of
  the compiler, while the module elaborated, where they did (`passesCustomized?`). -/
  customized? : Option String
  /-- certify's own compilation of the module (`compileControlled`). -/
  controlled : ControlledCompilation

/-- A call of Lean's compiler while the module elaborated (`recordingCompiler`). -/
structure CompiledUnder extends RecordedCall where
  /-- How the passes of the compiler of the environment of the call differ from Lean's built-in
  passes, when they do (`passesCustomized?`). -/
  customized? : Option String
  /-- Whether the call began while another recorded call ran on its thread: a call through
  `Lean.compileDeclsRef` again, nested in that one. -/
  nested : Bool

/-- The phase, the phase after it, the name and the occurrence of each pass of `passes`. -/
def passKeys (passes : Array Compiler.LCNF.Pass) : Array (Nat × Nat × Name × Nat) :=
  passes.map fun pass => (pass.phase.toNat, pass.phaseOut.toNat, pass.name, pass.occurrence)

/--
How the passes of Lean's compiler in `env` differ from the built-in passes of Lean 4.37
(`Lean.Compiler.LCNF.builtinPassManager`), when they do: a pass installer (`@[cpass]`) of the main
module of `env` or of a module it imports ran, or one of the four lists of passes (base, mono, mono
after lambda lifting, impure) differs from the built-in one in the phase, the phase after it, the
name or the occurrence of a pass, the first such position given, as when a command changes the
state of `Lean.Compiler.LCNF.passManagerExt` itself. A pass is identified by these four, not by its
code; certify compiles the module again with the built-in passes of its own binary
(`compileControlled`).
-/
def passesCustomized? (env : Environment) : Option String := Id.run do
  let (installers, manager) := Compiler.LCNF.passManagerExt.getState env
  if let some installer := installers.head? then
    return some s!"the module ran the pass installer {nameText installer}"
  for index in [0:env.header.moduleNames.size] do
    if let some installer := (Compiler.LCNF.passManagerExt.getModuleEntries env index)[0]? then
      return some s!"the imported module {nameText env.header.moduleNames[index]!} ran the pass \
        installer {nameText installer}"
  let builtin := Compiler.LCNF.builtinPassManager
  for (kind, passes, builtinPasses) in [("base", manager.basePasses, builtin.basePasses),
      ("mono", manager.monoPasses, builtin.monoPasses),
      ("mono after lambda lifting", manager.monoPassesNoLambda, builtin.monoPassesNoLambda),
      ("impure", manager.impurePasses, builtin.impurePasses)] do
    let keys := passKeys passes
    let builtinKeys := passKeys builtinPasses
    if keys != builtinKeys then
      let position := (List.range (max keys.size builtinKeys.size)).find?
        (fun position => keys[position]? != builtinKeys[position]?) |>.getD 0
      let passText (passes : Array Compiler.LCNF.Pass) : String :=
        match passes[position]? with
        | some pass => s!"{nameText pass.name} (occurrence {pass.occurrence})"
        | none => "no pass"
      return some s!"the {kind} pass {position} of the compiler is {passText passes} where \
        Lean's built-in passes have {passText builtinPasses}"
  return none

/--
Lean's compiler `compile`, the function that `Lean.compileDecls` calls through
`Lean.compileDeclsRef`, which first appends to `record` the call: the declarations `names` it
receives, the options `options`, the context and the state where it begins, how the passes of the
compiler of its environment differ from Lean's built-in ones (`passesCustomized?`), and whether it
begins while another recorded call runs on its thread (`running`, the number of recorded calls that
run on each thread). Calls of different branches of the elaboration can run at the same time, each
on a thread of its own, while a nested call runs on the thread of the call that it is nested in.
certify reads none of the compiler data that the call produces: it compiles the declarations that
the call received again (`compileControlled`).
-/
def recordingCompiler (record : IO.Ref (Array CompiledUnder))
    (running : IO.Ref (Std.HashMap UInt64 Nat))
    (compile : Array Name → Options → CoreM Unit) (names : Array Name) (options : Options) :
    CoreM Unit := do
  let thread ← IO.getTID
  let nested := (← running.get).getD thread 0 > 0
  record.modify (·.push {
    received := names, options, context := ← read, state := ← get,
    customized? := passesCustomized? (← getEnv), nested })
  running.modify fun counts => counts.insert thread (counts.getD thread 0 + 1)
  try compile names options
  finally running.modify fun counts => counts.insert thread (counts.getD thread 0 - 1)

/--
`env`, the environment after the last command of a module, with the constants and the extension
states that Lean writes into the file of the module (`Lean.mkModuleData`), as after an elaboration in
order: every constant that the kernel checked is found by its name, and an asynchronous extension has
the state that all branches of the elaboration contributed to. The main branch of an asynchronous
elaboration finds a constant that another branch added by the name of the declaration that the
branch elaborates, or by a reserved name (`Lean.isReservedName`). The equations and the splitter of
a private matcher have neither: Lean generates them on demand, in the proof that uses them, under
the name of the matcher (`Lean.Meta.Match.getEquationsFor`). What the extensions say of such a
constant, as the inline attribute of a splitter or the mark of a sparse `casesOn`
(`Lean.isSparseCasesOn`), stays on the branch that added it too, and Lean's compiler reads it. The
constants of the kernel in `env` stay as they are, and `env` itself when it finds all of them.
-/
def withCheckedConstants (env : Environment) : IO Environment := do
  let hidden := env.constants.map₂.foldl (init := #[]) fun hidden name info =>
    if env.contains name then hidden else hidden.push info
  if hidden.isEmpty then return env
  let mut env := env
  for extension in ← persistentEnvExtensionsRef.get do
    let extension := extension.toEnvExtension
    if extension.asyncMode matches .async _ then
      let checked := extension.getState (asyncMode := .sync) env
      env := extension.modifyState (asyncMode := .local) (log := .unlogged) env fun _ => checked
  for info in hidden do
    let added ← env.addConstAsync info.name (.ofConstantInfo info) (reportExts := false)
    added.commitConst added.asyncEnv (some info) (some info)
    added.commitCheckEnv added.asyncEnv
    env := added.mainEnv
  return env

/--
Elaborate the commands of the module after its header, as `IO.processCommands` does, with the
messages of all commands and with every constant that the kernel checked found by its name
(`withCheckedConstants`), and compile the module again (`compileControlled`): while the commands
elaborate, `Lean.compileDeclsRef` holds `recordingCompiler`, which records each call of Lean's
compiler; after the last command, Lean's compiler of certify's binary compiles again the
declarations that each recorded call not nested in another received, in the order the calls
began, in the environment after the last command with the compiler data of the environment of
`commandState`, that of the module's imports. A nested call, as the compilation of the
implementation of an `@[implemented_by]` declaration whose compilation was postponed
(`Lean.Compiler.LCNF.resumeCompilation`), is made again by the compilation of the call it is nested
in. The passes of the recorded calls are compared with Lean's built-in ones
(`passesCustomized?`, `Elaborated.customized?`).
-/
def elaborateCommands (inputCtx : Parser.InputContext) (parserState : Parser.ModuleParserState)
    (commandState : Command.State) : IO Elaborated := do
  let record ← IO.mkRef #[]
  let running ← IO.mkRef {}
  let compile ← compileDeclsRef.get
  compileDeclsRef.set (recordingCompiler record running compile)
  let (snap, messages) ← try
      let initialSnap := (← Language.Lean.processCommands inputCtx parserState commandState none).get
      let mut snap := initialSnap
      repeat
        match snap.nextCmdSnap? with
        | some next => snap := next.task.get
        | none => break
      let messages := Language.toSnapshotTree initialSnap |>.getAll.map (·.diagnostics.msgLog)
        |>.foldl (· ++ ·) {}
      pure (snap, messages)
    finally
      compileDeclsRef.set compile
  let calls ← record.get
  let last := snap.elabSnap.resultSnap.get.cmdState
  let env ← withCheckedConstants last.env
  let controlled ← compileControlled commandState.env env
    ((calls.filter (!·.nested)).map (·.toRecordedCall))
  let state := { last with env, messages }
  return { state, customized? := calls.findSome? (·.customized?), controlled }

/--
What certify knows of where the impure LCNF declarations of the module come from: its own
compilation of the module (`compileControlled`), in whose environment it records the functions,
and the modules of the imported constants.
-/
structure Provenance where
  /-- certify's compilation of the module (`Elaborated.controlled`). -/
  controlled : ControlledCompilation
  /-- The module that the constant of a name comes from, when an imported module declares it. -/
  importedFrom : Name → Option Name := fun _ => none

/--
Why certify does not certify the function `name` whose recording after its own compilation of the
module has the impure LCNF declarations `declarations` (`Recording.localDeclarations`), when one of
them is under the name of a constant of an imported module (`Provenance.importedFrom`): Lean's
compiler compiled that constant again in the module, through `Lean.compileDecls` too, so the C
file of the module defines the C function of a function of another module, which the C file of
that module defines too, and which of the two a call runs is not known. Also when, after that
compilation, one of them has no origin (`ControlledCompilation.origins`), when one under the name
of a constant of the module, `name` included, is not the compilation of that constant's definition
(`Origin.own`), and when one replaced a declaration that an earlier call stored under its name
(`Origin.replaced`): Lean's compiler names the declarations it derives from a declaration `f` after
`f`, whatever constant has that name, so that the declaration under the name of a constant is then
one that the compiler generated, or one of two. The reason names the declarations that the calls
received.
-/
def Provenance.rejection? (provenance : Provenance) (name : Name)
    (declarations : Array (Compiler.LCNF.Decl .impure)) : Option String := do
  if let some (declaration, module) := declarations.findSome? fun declaration =>
      (provenance.importedFrom declaration.name).map (declaration.name, ·) then
    let subject := if declaration == name then s!"{name} is"
      else s!"{name} uses {declaration}, which is"
    return s!"{subject} a function of the imported module {module} that Lean's compiler \
      compiled again in this module, so the C file of the module defines its C function, which \
      the C file of {module} defines too, and which of the two a call runs is not known"
  let constant declaration := provenance.controlled.env.contains declaration
  let (declaration, origin?) ← declarations.findSome? fun declaration =>
    match provenance.controlled.origins.get? declaration.name with
    | none => some (declaration.name, none)
    | some origin =>
        if !origin.replaced.isEmpty || (!origin.own && constant declaration.name) then
          some (declaration.name, some origin)
        else none
  let subject := if declaration == name then s!"the impure LCNF declaration of {name}"
    else s!"{name} uses {declaration}, whose impure LCNF declaration"
  let some origin := origin?
    | return s!"{subject} has no origin in certify's compilation of the module: the last call \
        of Lean's compiler to change it did not store it at its end, so it is not known to be \
        the compilation of a definition"
  let calls (received : Array Name) := ", ".intercalate (received.toList.map nameText)
  let over := origin.replaced.foldl (init := "") fun over received =>
    s!"{over}, over one it stored under that name while compiling {calls received}"
  let naming := "Lean's compiler names the declarations it derives from a declaration f after f \
    (f._redArg, f._lam_N, f._elam_N, f._closed_N, f._boxed, f._boxed_const_N, \
    g._at_.f.spec_N), whatever constant has that name"
  if origin.own then
    return s!"{subject} is the compilation of {declaration} that Lean's compiler stored while \
      compiling {calls origin.received}{over}, so the code that the module compiled before may \
      call the one it replaced: {naming}"
  let history := if origin.stores == 1 then
      s!"Lean's compiler generated it while compiling {calls origin.received}{over}"
    else s!"the call of Lean's compiler that compiled {calls origin.received} stored \
      {origin.stores} declarations under that name{over}"
  let kind := if constant declaration then
      s!"the compilation of the definition of the constant {declaration} of the module"
    else "the declaration that Lean's compiler generated under that name for the code that calls it"
  return s!"{subject} is not known to be {kind}: {history}, and {naming}"

/--
The environment where certify proves the certificates of the functions of the module whose
header is `header`: its imports, `Tactic.Certify.Certify` and `Tactic.Certify.Route.Everywhere`,
which is the generator of the claims over all worlds and over every closed world and imports every
theorem that it names. Its main module is that of `header`, so that a constant the module imports is
the same constant there; when these do not import together, the two CertiLean imports alone. `run`
imports it once, after the module's imports and before the first command of the module elaborates,
so that no code of the module has run when certify reads these .olean files ("Untrusted modules").
-/
def certifyingEnvironment (header : EnvironmentHeader) (options : Options) : IO Environment := do
  let certify : Import := { module := `CertiLean.Tactic.Certify.Certify }
  let world : Import := { module := `CertiLean.Tactic.Certify.Route.Everywhere }
  let imports := header.imports
  let imports := if imports.any (·.module == world.module) then imports else imports.push world
  let imports := if imports.any (·.module == certify.module) then imports
    else imports.push certify
  let env ← try
      enableInitializers
      importModules imports options (loadExts := true)
    catch error =>
      IO.eprintln s!"certify: the imports of the module do not import together with those of certify: {error}"
      enableInitializers
      importModules #[certify, world] options (loadExts := true)
  return env.setMainModule header.mainModule

/--
A constant added to `env` after its imports, other than `name`, whose name without a private
prefix is that of `name`. Lean panics when it adds `name` to an environment with such a constant
(`AsyncConsts.add`, `Lean/Environment.lean:459`).
-/
def privateHomonym? (env : Environment) (name : Name) : Option Name :=
  let user := privateToUserName name
  env.constants.map₂.foldl (init := none) fun found other _ =>
    found <|> if other != name && privateToUserName other == user then some other else none

/--
Why `missingDependencies` copies nothing: a constant of the module that the environment has under
another meaning (`originDisagreement`), or a constant certify does not copy.
-/
inductive Uncopied where
  /-- `constant`, a constant of the module that is not the constant of that name of the
  environment, with why. -/
  | disagreement (constant : Name) (why : String)
  /-- `constant`, an axiom of the module. -/
  | axiom (constant : Name)
  /-- `constant`, an unsafe constant of the module. -/
  | «unsafe» (constant : Name)
  /-- `type`, an inductive type of the module in a mutual block. -/
  | «mutual» (type : Name)
  /-- More than `limit` constants of the module to copy. -/
  | limit (limit : Nat)
  /-- `type`, an inductive type of the module whose constructor `ctor` the module lacks. -/
  | constructor (type ctor : Name)

/--
Which of the constants `subject` depends on, or `subject` itself when it is `self?`, certify does
not copy into the environment where it proves the certificates, and why (`missingDependencies`).
-/
def Uncopied.text (subject : String) (self? : Option Name) : Uncopied → String
  | .disagreement c why => s!"{subject} depends on {c}, a constant of the module that is not the \
      constant {c} of the environment where certify proves the certificates ({why})"
  | .axiom c => clause c "an axiom of the module"
  | .unsafe c => clause c "an unsafe constant of the module"
  | .mutual c => clause c "an inductive type of a mutual block of the module"
  | .limit n => s!"{subject} depends on more than {n} constants of the module that the \
      environment where certify proves the certificates lacks"
  | .constructor type ctor =>
      clause type s!"an inductive type of the module that has no constructor {ctor} there"
where
  clause (c : Name) (what : String) : String :=
    if self? == some c then s!"{subject} is {what}" else s!"{subject} depends on {c}, {what}"

/--
The constants of `moduleEnv` that the constants `roots` depend on (through types, values and the
inductive types of constructors and recursors) and `env` does not contain, with the `ctorIdx` of
each inductive type and the unfold equation of each definition by recursion among them
(`Calls.unfoldEquation?`, with the constants it uses), in an order where each follows the constants
it uses. Constructors and recursors are left out: the kernel generates them with their inductive
type. The proof of `f.certified.total` for a loop rewrites the body of `f` by that equation
(`Calls.bodyOf`), but no root depends on it, so it is left out when one of the errors below is
about it.
The error `some (c, why)` when `roots` depend on a constant of the module that `env` contains,
which is not the constant of that name of `env` or depends on a constant `c` that is not, with why
(`originDisagreement` with `inCertificates`, the certificates that `env` holds as generated,
the comparison `constantDisagreement` makes too), such as a constant the module defines under a
name of the certifying machinery: a copy in `env` would name the constant of `env`
instead (`Uncopied.disagreement`). The other errors of `Uncopied` when one of them is an axiom or
unsafe, a mutual block without `blocks`, or when there are more than `limit`.
A block occupies one slot per type in the schedule. Visit all constructor types
before installing any member, then visit the generated constructor indices.

The constants `originDisagreement` has compared are kept apart from those scheduled for the copy:
the comparison of a constant of `env` can visit constants of the module that `env` lacks under
their names (a matcher of the module that `env` names otherwise), which a constant to be copied
may use too and which must then be copied.
-/
partial def missingDependencies (moduleEnv env : Environment) (roots : List Name)
    (inCertificates : Name → Bool := fun _ => false) (limit : Nat := 4096) (blocks := false) :
    Except Uncopied (Array ConstantInfo) := do
  let state ← roots.foldlM (fun state root => visit root state) ({}, {}, #[])
  let equations := state.2.2.filterMap fun info =>
    if Meta.recExt.isTagged moduleEnv info.name then Calls.unfoldEquation? moduleEnv info.name
    else none
  let state := equations.foldl (init := state) fun state equation =>
    (visit equation state).toOption.getD state
  -- The kernel creates the primitive recursor. Source proofs by cases
  -- also use the generated eliminator. Check it like any other dependency,
  -- and keep the original copy if this extra declaration is unavailable.
  let state := state.2.2.foldl (init := state) fun state info =>
    match info with
    | .inductInfo type => (visit (type.name ++ `casesOn) state).toOption.getD state
    | _ => state
  return state.2.2
where
  visit (n : Name) (state : NameSet × NameSet × Array ConstantInfo) :
      Except Uncopied (NameSet × NameSet × Array ConstantInfo) := do
    let (scheduled, compared, order) := state
    if scheduled.contains n then return state
    if env.contains n then
      unless moduleEnv.contains n do return state
      -- The constants it checks are constants of `env` or stand for them; `visit` schedules
      -- those that `env` lacks when a constant to be copied uses them.
      match originDisagreement moduleEnv env inCertificates [n] compared with
      | .ok compared => return (scheduled, compared, order)
      | .error (constant, why) => throw (.disagreement constant why)
    let some info := moduleEnv.find? n | return state
    if info.isUnsafe then throw (.unsafe n)
    if order.size ≥ limit then throw (.limit limit)
    let scheduled := scheduled.insert n
    match info with
    | .axiomInfo _ => throw (.axiom n)
    | .ctorInfo ctor => visit ctor.induct (scheduled, compared, order)
    | .recInfo recursor =>
      recursor.all.foldlM (fun state m => visit m state) (scheduled, compared, order)
    | .inductInfo type =>
      unless (blocks || type.all.length == 1) && type.all.contains n do throw (.mutual n)
      -- Schedule the whole block before following fields that mention a sibling.
      -- Only the kernel may supply the constructors of the copied types.
      let mut names := scheduled
      let mut block := #[]
      for member in type.all do
        let some (.inductInfo ind) := moduleEnv.find? member | throw (.mutual n)
        unless ind.all == type.all && !env.contains member do throw (.mutual n)
        if ind.isUnsafe then throw (.unsafe member)
        names := ind.ctors.foldl (·.insert ·) (names.insert member)
        block := block.push ind
      let mut state := (names, compared, order)
      for ind in block do
        for m in ind.type.getUsedConstants do state ← visit m state
        for c in ind.ctors do
          let some ctor := moduleEnv.find? c | throw (.constructor ind.name c)
          for m in ctor.type.getUsedConstants do state ← visit m state
      if state.2.2.size + block.size > limit then throw (.limit limit)
      state := (state.1, state.2.1, state.2.2 ++ block.map ConstantInfo.inductInfo)
      type.all.foldlM (fun state member => visit (member ++ `ctorIdx) state) state
    | _ =>
      let mut state := (scheduled, compared, order)
      for m in info.getUsedConstantsAsSet do state ← visit m state
      return (state.1, state.2.1, state.2.2.push info)

/--
Add `infos` (`missingDependencies`) to the environment, each checked by the kernel (`addDeclSync`:
under a limit the check counts toward it and stays within it).

A definition by recursion comes with what Lean notes of it beside the constant, its mark
(`Lean.Meta.isRecursiveDefinition`) and its reducibility, so that the call route reads a loop here
as in the module (`Calls.recursionOf`, `Calls.bodyOf`).

An inductive type comes with its representation and constructor layouts in `compiled`
(`withCtorLayouts`), that of certify's compilation of the module (`ControlledCompilation.env`). The
kernel adds none: Lean's compiler computes the layouts of a type when it compiles the type
(`Lean.Compiler.LCNF.compileInductives`), which the copy does not do, and reads them from its cache
(`Lean.Compiler.LCNF.getCtorLayout` for the shaped route and the trivial-structure
entries for reading fields through wrappers).
-/
def addDependencies (moduleEnv compiled : Environment) (infos : Array ConstantInfo) :
    CoreM Unit := do
  for info in infos do
    match info with
    | .defnInfo value =>
      addDeclSync (.defnDecl value)
      if Meta.recExt.isTagged moduleEnv value.name then
        Meta.markAsRecursive value.name
        setReducibilityStatus value.name (getReducibilityStatusCore moduleEnv value.name)
    | .thmInfo value => addDeclSync (.thmDecl value)
    | .opaqueInfo value => addDeclSync (.opaqueDecl value)
    | .inductInfo value =>
      -- The schedule keeps the source order. One kernel declaration creates
      -- the entire block and its recursors, then each type gets its layout.
      if value.all.head? == some value.name then
        let types ← value.all.mapM fun name => do
          let some (.inductInfo ind) := moduleEnv.find? name | throwError "missing inductive {name}"
          let ctors ← ind.ctors.mapM fun c => do
            let some (.ctorInfo ctor) := moduleEnv.find? c | throwError "missing constructor {c}"
            return { name := c, type := ctor.type : Constructor }
          return { name, type := ind.type, ctors : InductiveType }
        addDeclSync (.inductDecl value.levelParams value.numParams types false)
      let env ← getEnv
      if value.all.length > 1 then
        -- Compare generated declarations as well. A caller cannot supply a
        -- sibling or constructor under the right name with another type.
        for name in value.name :: value.ctors do
          let some expected := moduleEnv.find? name | throwError "missing original {name}"
          let some actual := env.find? name | throwError "incomplete mutual block at {name}"
          unless sameCopy expected actual do throwError "mismatched declaration {name}"
      modifyEnv (withCtorLayouts compiled · value)
    | _ => throwError "{info.name} is not added"

/--
Add to the current environment, the environment where certify proves the certificates of `name`
after it has generated `name.certified.residual`, the constants of the module of `moduleEnv` that
`proof`, the proof of that residual in the module (`moduleResidualProof?`), uses and the
environment lacks, each checked by the kernel (`addDependencies`), and add their names to
`copied`. An error when the kernel does not accept a copy, when a constant it uses is not the constant of
that name of the environment, the constants under `name.certified` compared with the certificates
certify has generated (`missingDependencies`), or when a copy would be named like a certificate
(`certificateOwner?`) or beside a constant of the same name up to a private prefix
(`privateHomonym?`).
-/
def copyProofDependencies (moduleEnv compiled : Environment) (copied : IO.Ref NameSet)
    (name : Name) (proof : Expr) : Term.TermElabM Unit := do
  let ns := name ++ `certified
  let residual := ns ++ `residual
  let env ← getEnv
  match missingDependencies moduleEnv env proof.getUsedConstants.toList (ns.isPrefixOf ·) with
  | .error (.disagreement constant why) =>
      throwError "the proof of {residual} in the module uses {constant}, a constant of the \
        module that is not the constant {constant} of the environment where certify proves the \
        certificates ({why})"
  | .error uncopied =>
      throwError "{uncopied.text s!"the proof of {residual} in the module" none}, which certify \
        does not copy"
  | .ok infos =>
      if let some info := infos.find? fun info => (certificateOwner? info.name).isSome then
        throwError "the proof of {residual} in the module uses {info.name}, a constant of the \
          module named like a certificate of {(certificateOwner? info.name).getD .anonymous}, \
          which certify does not copy"
      if let some (info, other) := infos.findSome? fun info =>
          (privateHomonym? env info.name).map (info, ·) then
        throwError "the proof of {residual} in the module uses {info.name}, which certify \
          cannot copy into the environment where it proves the certificates, which has {other}, \
          of the same name without a private prefix"
      try addDependencies moduleEnv compiled infos catch error =>
        throwError "the kernel does not accept the copy of the constants of the module that the \
          proof of {residual} in the module uses into the environment where certify proves the \
          certificates: {error.toMessageData}"
      copied.modify fun names => infos.foldl (fun names info => names.insert info.name) names

/--
The constants of the module of `moduleEnv` outside `done` that the constants `roots` depend on,
through their types and values, the proofs of theorems included, with the whole mutual block and
the constructors of each inductive type among them: the declarations `replayClosure` sends to the
kernel again.
-/
partial def localClosure (moduleEnv : Environment) (roots : List Name) (done : NameSet) :
    Std.HashMap Name ConstantInfo :=
  visit roots {}
where
  visit : List Name → Std.HashMap Name ConstantInfo → Std.HashMap Name ConstantInfo
    | [], found => found
    | name :: pending, found =>
      if found.contains name || done.contains name then visit pending found else
      if (moduleEnv.getModuleIdxFor? name).isSome then visit pending found else
      match moduleEnv.find? name with
      | none => visit pending found
      | some info =>
        let related := match info with
          | .inductInfo type => type.all ++ type.ctors
          | .ctorInfo ctor => [ctor.induct]
          | .recInfo recursor => recursor.all
          | _ => []
        visit (info.getUsedConstantsAsSet.toList ++ related ++ pending) (found.insert name info)

/--
Check again with the kernel the constants of the module of `moduleEnv` that `roots` depend on
(`localClosure`), from the declarations the module holds, whatever the options under which the
module added them (`set_option debug.skipKernelTC true` adds a declaration without the kernel's
check), each with at most `ceiling` thousand steps (`replayWithin`, `Context.ceiling`): inductive types
by their whole mutual block, their constructors and recursors compared with those the kernel
generates. `replayed` is the environment of the module's imports with the constants of the module
checked so far, and their names. The result is `replayed` with the new constants, or why a check
failed, on one line.
-/
def replayClosure (ceiling : Nat) (moduleEnv : Environment) (replayed : Kernel.Environment × NameSet)
    (roots : List Name) : BaseIO (Except ReplayFailure (Kernel.Environment × NameSet)) := do
  let closure := localClosure moduleEnv roots replayed.2
  if closure.isEmpty then return .ok replayed
  match ← replayWithin ceiling closure replayed.1 with
  | .ok env => return .ok (env, closure.fold (init := replayed.2) fun done name _ => done.insert name)
  | .error failure =>
    let lines := (failure.reason.splitOn "\n").map (·.trimAscii.toString)
    return .error { failure with reason := " ".intercalate (lines.filter (!·.isEmpty)) }

/-- The error when the certifying environment was not imported before the module elaborated. -/
def notPreloaded : String :=
  "certify: the certifying environment was not imported before the module elaborated"

/-- `Context.run` renders kernel exceptions before returning them through `IO`. Recover only
the duplicate-constructor diagnostic of the scheduled byte enumeration, at a name already
present in the original destination. The recovery does not use the rejected safe definition. -/
def byteIndexCopyCollision (source controlled destination : Environment) (domain : Name)
    (infos : Array ConstantInfo) (options : Options) (error : IO.Error) : IO Bool := do
  let .userError message := error | return false
  let some ctors := byteEnumeration? source domain | return false
  unless !destination.contains domain && byteEnumeration? controlled domain == some ctors &&
      infos.any (fun info => info.name == domain && (info matches .inductInfo _)) do return false
  ctors.anyM fun ctor => do
    unless destination.contains ctor do return false
    let expected := Kernel.Exception.alreadyDeclared destination.toKernelEnv ctor
    return message == (← (expected.toMessageData options).toString)

/-- A local mutual enumeration can have a checked implementation recording even when its
safe specification cannot be copied. No member of its local closure is reused or installed. -/
def mutualByteIndexRecording (source controlled destination : Environment) (spec code domain : Name) : Bool := Id.run do
  unless spec == domain ++ `ctorIdx && ctorIdxImplementation? source spec == some code &&
      matchingCodeName source controlled spec matches .ok _ do return false
  let some (.inductInfo info) := source.find? domain | return false
  unless info.all.length > 1 && info.all.contains domain do return false
  for member in info.all do
    let some ctors := byteEnumeration? source member | return false
    unless byteEnumeration? controlled member == some ctors do return false
  let roots := spec :: code :: info.all
  let locals := localClosure source roots {}
  for (name, constant) in locals do
    let some observed := controlled.constants.map₂.find? name | return false
    unless sameCopy constant observed do return false
    if destination.contains name || (privateHomonym? destination name).isSome ||
        (certificateOwner? name).isSome || (constant matches .axiomInfo _) ||
        (constant.isUnsafe && name != code) then return false
  return (originDisagreement source controlled (fun _ => false) roots {}).isOk &&
    (originDisagreement source destination (fun _ => false) roots {}).isOk

/-- Restore only the recognized index implementation after copying its safe specification.
All its dependencies must already agree with the source. Never compile the unsafe definition
in the certifying environment or overwrite a binding there. Returns whether it added a constant. -/
def attachCtorIdx (source : Environment) (spec code : Name) : CoreM Bool := do
  let env ← getEnv
  unless ctorIdxImplementation? source spec == some code do
    throwError "{code} is not the constructor-index implementation of {spec}"
  let some (.defnInfo value) := source.find? code | throwError "no implementation {code}"
  if let some owner := certificateOwner? code then
    throwError "{code} is named like a certificate of {owner}"
  if let some other := privateHomonym? env code then
    throwError "{code} has the same name as {other} without a private prefix"
  let present := env.contains code
  let roots := spec :: (if present then [code] else (ConstantInfo.defnInfo value).getUsedConstantsAsSet.toList)
  match missingDependencies source env roots with
  | .error reason => throwError "{reason.text s!"{code}" (some code)}"
  | .ok infos =>
    unless infos.isEmpty do throwError "{code} requires uncopied declaration {infos[0]!.name}"
  if let some previous := Compiler.getImplementedBy? env spec then
    unless previous == code do throwError "{spec} already selects {previous}, not {code}"
  unless present do addDeclSync (.defnDecl value)
  if (Compiler.getImplementedBy? env spec).isNone then setImplementedBy spec code
  match matchingCodeName source (← getEnv) spec with
  | .error reason => throwError "{reason}"
  | .ok checked => unless checked == code do throwError "the copy of {spec} does not select {code}"
  return !present

end CertiLeanCertify
