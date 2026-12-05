/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenCertify.CompCert
import LeanCodegenCertify.EntryRuns

/-!
# `lake exe certify --bridge`

Every argument, not one call: `lake exe certify --bridge <f> <arguments> [--bridge-dir
<Directory>] <Module>` certifies the module as `lake exe certify <Module>` does and then, for each
`--bridge` request, states and proves from the total `f.codegen.total` the run of the entry
program that calls `<f>` at every argument `a` to the word of `<f> a`
(`LeanCodegenCertify.entry_runs_of_total`; `entry_runs_of_value_total` for a total whose outputs
are a relation that pins the Clight value, a `Nat` result below `2 ^ 63`). The scalar arguments
`<arguments>` (`uint8:1,uint32:7`; `-` for none) name one argument, the point at which the Rocq
side evaluates `entry_check` once (`entry_runs_arguments`, audit/bridge/compose/ShortPath.v); the
run is stated at every argument. With `ns = f ++ codegen` and `b = ns ++ bridge`:

* `b.input`, `b.function`, `b.callee`, `b.entry` and `b.temp` are literals that the interpreter
  computes (`literal`) from `b.code`, which is `ns.input` with the values of the recording and
  the evaluation in place of their constants (these may have no compiled code), compiled: the
  input of `ns.program` (by `RocqExport.assembled?` from the recording, by `definedAssembled?`,
  with the header filtered, for a `filtered` input `Closing.Input.ofDefinedChecks`), the Clight
  function `Closing.Input.function`, and the identifiers of the C function, of the entry
  `lean_codegen_entry` and of its temporary (`LP64ClightContext.freshIdentifier 0`);
* `b.arguments a`, `b.result a` and `b.word a` are, at every argument `a`, the scalars of the
  arguments and of the result of `f` and the 32-bit word that the entry's `return` casts from the
  Clight value of the result, read off the type of `ns.total` (`totalArguments`, `wordOf`): the
  encodings of the Lean values, and `f a` applied, with no value computed for a call. The word is
  the 32-bit Clight value of the result at an integer return type, and the low 32 bits of the
  64-bit Clight value (`Word64.toInt .i32 .signed`) at a `long` return type (UInt64 and USize
  results), whose high 32 bits the run does not state, and at the pointer return type
  (`lean_object *`) of a `Nat` result below `2 ^ 63`, the low 32 bits of its tagged word
  `lean_box(n)` (`taggedWord n`, `2 * n + 1`), the value that the entry's `return` casts;
* `b.point` is the Lean value of `<arguments>` (`pointOf`, `leanArgument`);
* `b.input_eq`, `b.member`, `b.namesNodup`, `b.fresh`, `b.parameterTypes` and `b.converted` are
  the premises of `entry_runs_of_total` after the total (of `entry_runs_of_value_total` after
  `b.value`, that every Clight value the outputs of the total relate to a result `b` is the Clight
  value of `b.result`, a projection of the relation), each checked by the kernel (`b.member`
  from `Closing.Input.function_mem`, `b.namesNodup` from `Program.Certificate.definitionNamesNodup`,
  `b.fresh` by `decide`, the others by evaluation, at every argument for `b.parameterTypes` and at
  every argument and memory for `b.converted`, the cast of the result to `int` giving `b.word a`);
* `b.Runs` states, at every argument `a`, every checked program whose input is `b.input` with the
  entry `callEntry b.callee b.temp b.function (b.arguments a)` appended as `main`, every runtime
  interface and every initial state, a run by the Clight steps of the concrete model to a final
  state with the word `b.word a` (`Entry.Runs` at the entry of `a`,
  audit/bridge/compose/GeneralEntryStatement.lean), and `b.runs` proves it from `ns.total`. `b.Runs`
  and the literals are what `audit/bridge/certify/run.sh` exports to Rocq; the proofs are not;
* `b.pointArguments`, `b.pointResult` and `b.pointWord` are the literals of `b.arguments b.point`,
  `b.result b.point` and `b.word b.point`: the kernel reduces each value to its literal, or, where
  that reduction stops at the opaque platform word size, the value is equal to it by a theorem by
  the cases of `System.Platform.numBits_eq` (the generated docstring of each literal says which),
  `b.pointResult_eq` proves `b.result b.point = b.pointResult`, and `b.runsAtPoint` is the body of
  `b.Runs` at `b.point` with the literals (`entryAtPoint`, the Rocq `Entry` of the request at its
  point); a request whose entry at the point fails is refused with the reason, so every bridged
  request has its entry, at an `int`, a `long` and a pointer return type alike (the Rocq `Entry` has
  no return type field: `Entry.PremisesAt` states the cast of the result to `int`, the premise
  `b.converted`).

These are statements about `ns.program`, the program `Evaluation.Valid.program` assembles from
the emitted C file (the Clight program that this library makes of it), not about the program
ccomp's front end makes of that file. A request is refused by reason
(`LeanCodegenCertify.bridgeRefusal?`) when `f` has no
total, or a total at a runtime interface of the program or with arguments or a result in memory;
and by `add` when the type of the total is the premise neither of `entry_runs_of_total` nor of
`entry_runs_of_value_total` (with a relation that pins the Clight value of each result,
`scalarOfRelation`), the Clight value of the result is neither a 32-bit integer at an `int` return
type nor a 64-bit integer at a `long` or pointer one (a floating-point result, whose cast to `int`
is partial), or the arguments of the request are not a Lean value of the parameters. Every module
that `--bridge` writes is a Lean result (the level-3 total and the run of the entry program in the
Clight semantics of this library, `b.Runs`); it
is not an acceptance by the assembly route (the Rocq composition of the entry, `entryAtPoint` and
audit/bridge/compose).

The declarations are made in an environment that imports the module's imports and
`bridgeModules`, not the module itself (`environment`, imported before the module elaborates, as
the certifying environment is). So no constant of the module's `.olean` enters it, and the
module's compiled initializers do not run. For each request, the constants of the certifying
environment that the request's certificates depend on (the closure of `roots`: the certificates
this run generated, `f`, and the constants of the module certify copied) are added to it again,
for the kernel to check (`replayConstant`). A constant of that closure that the environment
already has must be the same declaration (`disagreement?`: kind, universe parameters, type and
value, the proof of a theorem included); otherwise the request is refused by name. `run` takes a
request only when this run certified its function, and refuses it when a bridge declaration
depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`
(`axiomViolation?`). A refused request is printed with its reason and leaves the environment as it
was.

The module written imports the module's `.olean` (`moduleEnvironment`, imported without running its
code) instead of copies of its constants. The constants that the bridge declarations reach
(`reach`: their types and the definition values they use, not the proofs of theorems that the
`.olean` has with the same type) must be the constants of the `.olean` under their names, their
proofs aside; otherwise the request is refused. So what is exported, the statements and the values
they use, is the `.olean`'s, and a theorem of the `.olean` stands for a fresh one with the same
type (as Lean's import takes one theorem for two with one type); the axiom check is made again on
the module written. The constants reached that the `.olean` lacks are added (`transfer`), and the
module is written by a write to a temporary name and a rename (`publish`). Publication is per
request: a refused request leaves out only its own declarations. A run that bridges
every request writes the module `BridgeCertify.<tag>` (`moduleOf`, `tagOf`: one file per module
name) to `<Directory>/BridgeCertify/<tag>.olean`, the input of `audit/bridge/certify/run.sh`, and
exits with 0. A run that refuses some request and bridges another writes the declarations of the
bridged ones as the partial module `BridgePartial.<tag>` (`moduleOf module false`) to
`<Directory>/BridgePartial/<tag>.olean`, another name and another file than the complete module,
so that an import of `BridgeCertify.<tag>` never finds a partial one, and exits
with 1. A run that refuses every request, or in which a step after the checks of the requests
fails (the transfer, the axiom check of the module, the write), writes no module and exits with 1.
Before anything else the modules of an earlier run, complete and partial, are removed (`invalidate`,
called by certify's `main` before anything else), so a run that writes no module leaves none; when
that removal or its lock fails (for example in a read-only bridge directory without `.lock`), the
run stops there, before any check, with the one line
`certify --bridge: <error>; BridgeCertify.<tag> is not written` and exit 1 (`notWritten`). Each run
writes its module to a temporary file of its own (`partPath`, named by the run's `runId`), and the
removal and the rename into place hold the exclusive `flock` of `<Directory>/.lock` (`withLock`),
so two runs at one bridge directory never write or remove each other's temporary
file, and each rename puts a whole module of one run in place.
The log says each stage when it is done: the check of a request at the `.olean` and the
line `bridge summary` say that the module is not written yet, as do the lines
of the transfer (`bridge module: ...`) and of the axiom check of the module; `wrote <module> to
<path>` and `published: ...` follow the rename, so a log without them is a run that wrote no
module.
-/

open Lean Meta Elab
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic.Codegen

namespace LeanCodegenCertify.Bridge

/-- A function of the module and the scalar arguments of the call `--bridge` states. -/
structure Request where
  /-- The function as `--bridge` names it: for a private function, its name without the
  `_private` prefix. The bridge declarations are `function.codegen.bridge.*`. -/
  function : Name
  arguments : List (ScalarRow × Nat)
  /-- The constant of `function` in the certifying environment, whose certificates are
  `constant.codegen.*`: `function` itself, or the private constant `_private.<M>.0.<function>` of
  a private function (certify's `main` sets it from the functions the run decided). -/
  constant : Name := function

/-- The row of a scalar literal's prefix and its width in bits. -/
def rowOf? : String → Option (ScalarRow × Nat)
  | "uint8" => some (.uint8, 8)
  | "uint16" => some (.uint16, 16)
  | "uint32" => some (.uint32, 32)
  | "uint64" => some (.uint64, 64)
  | "usize" => some (.usize, 64)
  | _ => none

/-- The request of `--bridge <function> <arguments>`: `arguments` is `-` or comma-separated
`<row>:<value>` literals whose values fit their rows. -/
def Request.parse? (function arguments : String) : Option Request := do
  let literals := if arguments == "-" then [] else arguments.splitOn ","
  let parsed ← literals.mapM fun literal => do
    let [kind, digits] := literal.splitOn ":" | none
    let (row, width) ← rowOf? kind
    let value ← digits.toNat?
    if value < 2 ^ width then some (row, value) else none
  return { function := function.toName, arguments := parsed }

/-- The certificates of `f` that the bridge declarations of `f` are made from. -/
def certificateSuffixes : List Name := [`total, `input, `program, `function]

/-- The constants of the certifying environment that the requests depend on: the certificates of
`certificateSuffixes` of their functions and the functions themselves (whose types `pointOf`
reads), under the constant `request.constant` of each function. -/
def roots (requests : Array Request) : List Name :=
  requests.toList.flatMap fun request =>
    certificateSuffixes.map (request.constant ++ `codegen ++ ·) ++ [request.constant]

/-- The tag of `module` in the name of its bridge module: its name with each character that is
not an ASCII letter or digit written `_<hex>_`, its code point in lowercase hexadecimal (`.` is
`_2e_`, `_` is `_5f_`). A tag reads back as one name, so two modules never share an output file
(`outputPath`); `audit/bridge/certify/run.sh` and `generate.py` compute the same tag. -/
def tagOf (module : Name) : String :=
  String.join (module.toString.toList.map fun c =>
    if c.isAlphanum then c.toString else "_" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "_")

/-- The directory of the bridge modules: `BridgeCertify` for the module of a run that bridges
every request, `BridgePartial` (`complete := false`) for the module of a run that refuses some. -/
def moduleRoot (complete : Bool := true) : String :=
  if complete then "BridgeCertify" else "BridgePartial"

/-- The module `BridgeCertify.<tag>` of the bridge declarations of `module`, or
`BridgePartial.<tag>` for the partial module of a run that refuses a request
(`complete := false`). -/
def moduleOf (module : Name) (complete : Bool := true) : Name :=
  .str (.mkSimple (moduleRoot complete)) (tagOf module)

/-- The file `<directory>/BridgeCertify/<tag>.olean` of the bridge module of `module`
(`BridgePartial` for the partial module, `complete := false`). -/
def outputPath (directory : System.FilePath) (module : Name) (complete : Bool := true) :
    System.FilePath :=
  directory / moduleRoot complete / s!"{tagOf module}.olean"

/-- The identity of this run of certify: its process id and 8 random bytes in hex,
`<pid>-<nonce>`, drawn once when the executable starts. It names the run's temporary bridge module
(`partPath`), the run's certificate staging directory (`Certificate.runDirectory`) and is the
`run` of the certificate manifests that the run publishes (`Certificate.publish`). -/
initialize runId : String ← do
  let digit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
  let bytes ← IO.getRandomBytes 8
  let nonce := bytes.toList.foldl
    (fun text byte => (text.push (digit (byte.toNat / 16))).push (digit (byte.toNat % 16))) ""
  return s!"{← IO.Process.getPID}-{nonce}"

/-- The lock of the publications in `directory`: `<directory>/.lock`, whose exclusive `flock`
every update of the bridge modules (`invalidate`, `publish`) and of the certificates and manifests
(`Certificate.invalidate`, `Certificate.retract`, `Certificate.publish`) of `directory` holds
(`withLock`). -/
def lockPath (directory : System.FilePath) : System.FilePath :=
  directory / ".lock"

/-- Run `act` with the exclusive `flock` of `lockPath directory`: the lock file is
opened, created when it is missing, and locked (waiting for another run that holds it), and
unlocked after `act` on every exit path, an error of `act` included (`try`/`finally`); the
descriptor is closed with the handle, which also releases the lock when the process ends. The
updates of the bridge modules and of the certificates and manifests of `directory` run in it, so
that no two runs update them at once. It is not reentrant: `act` does not call it (a bridge
directory that is also the certificate directory has one lock, taken by one update at a time).
Creating `directory` and opening the lock file come first: when either fails (a directory in which
`.lock` cannot be created or opened for writing, as a read-only one without it) the error is
thrown before `act` runs. -/
def withLock {α : Type} (directory : System.FilePath) (act : IO α) : IO α := do
  IO.FS.createDirAll directory
  let handle ← IO.FS.Handle.mk (lockPath directory) .append
  handle.lock (exclusive := true)
  try act finally handle.unlock

/-- The temporary file `<tag>.olean.<runId>.part` of this run next to `outputPath`, which `publish`
writes and then renames to `outputPath` (named by the run, so that two runs at one directory write
two files and neither removes or overwrites the other's). A run that is killed between its write
and its rename leaves its file, which
no import reads and no other run touches. -/
def partPath (directory : System.FilePath) (module : Name) (complete : Bool := true) :
    System.FilePath :=
  directory / moduleRoot complete / s!"{tagOf module}.olean.{runId}.part"

/-- Remove the bridge modules of `module` that an earlier run wrote (`outputPath`, the complete
and the partial one) and this run's temporary files (`partPath`), under the lock of `directory`
(`withLock`), so that no failure of this run leaves an earlier output in place: certify's
`main` calls it before it does anything else when there is a `--bridge` request (`run` does not:
a removal after the start of the run could remove the module that a concurrent run published at
the same path). The temporary files of other runs stay. An error (the lock that `withLock` cannot
take, as in a read-only directory without `.lock`, or a file that cannot be removed) is thrown;
certify's `main` prints it as the one line `certify --bridge: <error>; BridgeCertify.<tag> is not
written` and exits with 1 before any check (`notWritten`). -/
def invalidate (directory : System.FilePath) (module : Name) : IO Unit := do
  withLock directory do
    for complete in [true, false] do
      for file in [outputPath directory module complete, partPath directory module complete] do
        if ← file.pathExists then IO.FS.removeFile file

/-- Write `env` with `write` to this run's temporary file `partPath directory module complete`
and rename it to `outputPath directory module complete` (POSIX `rename`, which replaces the name
in one step) under the lock of `directory` (`withLock`), so that the bridge module at that
path is the whole module of one run or absent; when `write` or the rename fails, the temporary
file is removed and the error is returned. The write is outside the lock, the rename inside: a
concurrent run waits only for the rename. -/
def publish (env : Environment) (directory : System.FilePath) (module : Name)
    (write : Environment → System.FilePath → IO Unit) (complete : Bool := true) :
    IO (Except String Unit) := do
  let part := partPath directory module complete
  try
    IO.FS.createDirAll (directory / moduleRoot complete)
    if ← part.pathExists then IO.FS.removeFile part
    write env part
    withLock directory (IO.FS.rename part (outputPath directory module complete))
    return .ok ()
  catch error =>
    try if ← part.pathExists then IO.FS.removeFile part catch _ => pure ()
    return .error (toString error)

/-- The modules of the statements and computations of `add`: `entry_runs_of_total` and
`entry_runs_of_value_total`, `RocqExport.assembled?`, `Closing.Input.function_mem` and the `ToExpr`
instances of the literals. -/
def bridgeModules : List Name :=
  [`LeanCodegenCertify.EntryRuns, `LeanCodegen.EndToEnd.RocqExport,
    `LeanCodegen.EndToEnd.Closing.Object, `LeanCodegen.EndToEnd.Evaluation.Certificates]

/-- The imports of `environment`: those of the certifying environment `certifying` and
`bridgeModules`, each once. -/
def bridgeImports (certifying : Environment) : Array Import :=
  (certifying.header.imports ++
    bridgeModules.toArray.map fun module => ({ module } : Import)).foldl (init := #[])
    fun (imports : Array Import) i =>
      if imports.any (·.module == i.module) then imports else imports.push i

/-- The environment of the bridge declarations of `module`, whose certifying environment is
`certifying`: the imports of `certifying` and `bridgeModules`, each once, with the main module
`moduleOf module`. It does not import `module`: a stale or forged `.olean` of the module cannot
stand in for the certificates this run generated, and the module's initializers do not run. -/
def environment (certifying : Environment) (module : Name) (options : Options) :
    IO (Except String Environment) := do
  let imports := bridgeImports certifying
  try
    enableInitializers
    let env ← importModules imports options (loadExts := true)
    return .ok (env.setMainModule (moduleOf module))
  catch error =>
    return .error s!"the modules {imports.map (·.module)} do not import together: {error}"

/-- The environment the bridge module of `module` is written from (`run`, `transfer`): the
imports of `environment` and the `.olean` of `module` itself, imported before the module
elaborates (as `environment` is) and without the data of the environment extensions
(`loadExts := false`), so that no code of the module runs. The bridge declarations are made in
`environment`, where the kernel checks every constant of the module that they use; the module
written imports `module` instead of holding copies of its constants, so it imports together with
a module that imports `module` (`audit/bridge/compose/run.sh` imports `EndToEnd.ToneOf.Source`,
where `tone` is defined), and `run` refuses a request whose bridge declarations reach a constant
that is not the constant of that `.olean` under its name (`reach`). -/
def moduleEnvironment (certifying : Environment) (module : Name) (options : Options) :
    IO (Except String Environment) := do
  let imports := bridgeImports certifying
  let imports := if imports.any (·.module == module) then imports else imports.push { module }
  try
    let env ← importModules imports options (loadExts := false)
    return .ok (env.setMainModule (moduleOf module))
  catch error =>
    return .error s!"the .olean of {module} does not import with the modules of the bridge \
      environment: {error}"

/-- What `add` printed and proved for one request, and every constant it added (`roots`). -/
structure Added where
  lines : Array String
  theorems : Array Name
  roots : Array Name := #[]

/-- `Eq.refl` of the left side of `equation`: the kernel proves the equation by evaluation. -/
def byEvaluation (equation : Expr) : MetaM Expr :=
  mkEqRefl equation.appFn!.appArg!

/-- `byEvaluation` under the binders of `statement`, `∀ x…, lhs = rhs`. -/
def byEvaluationAll (statement : Expr) : MetaM Expr :=
  forallTelescope statement fun xs equation => do mkLambdaFVars xs (← byEvaluation equation)

/-- The value of `term`, of type `type` or `Option type` (then its value under `some`), computed
by the interpreter and quoted as a literal: `EndToEnd.quotation` quotes the value and
`EndToEnd.evalQuoted` runs the interpreter on the quotation. The literal is shared by
`ShareCommon.shareCommon'`; an error with the reason when the computation fails or gives
`none`. -/
def literal (type term : Expr) : TermElabM Expr := do
  let (_, quoted, _) ← quotation type term
  match ← evalQuoted quoted with
  | .ok value => return _root_.ShareCommon.shareCommon' value
  | .error message => throwError "the interpreter did not compute {← ppExpr term}: {message}"

/-- The Lean value that the argument `(row, value)` of a request stands for at a parameter whose
type is the `LeanScalar` `scalar`: a numeral, `false` or `true` for the bytes 0 and 1, the
constructor of an enumeration at the index of the byte, `Char.ofNat` of the word, and the
constructor of a structure applied to the value of its field; an error when the row is not the
parameter's or the value is none of the type. -/
def leanArgument (f : Name) (index : Nat) (scalar : LeanScalar) (row : ScalarRow) (value : Nat) :
    MetaM Expr := do
  if scalar.isSmallInt then
    throwError "the parameter {index} of {f} is the scalar object of a small Int, \
      an argument of the call route only (`LeanScalar.intParameter?`), and no level-(3) claim \
      takes it"
  unless scalar.impureRow == row do
    throwError "the argument {index} of the call of {f} is a {repr row} literal, and the parameter \
      {index} has the row {repr scalar.impureRow}"
  let rec decode : LeanScalar → MetaM Expr
    | inner@(.row _) => mkNumeral inner.leanType value
    | .bool => match value with
      | 0 => return mkConst ``Bool.false
      | 1 => return mkConst ``Bool.true
      | _ => throwError "the argument {index} of the call of {f} is the byte {value}, not a Bool"
    | .char => return mkApp (mkConst ``Char.ofNat) (mkNatLit value)
    | .enum type constructors => match constructors[value]? with
      | some constructor => return mkConst constructor
      | none => throwError "the argument {index} of the call of {f} is the byte {value}, and \
          {type} has {constructors.length} constructors"
    | .wrap _ constructor _ inner => return mkApp constructor (← decode inner)
  decode scalar

/-- The point `b.point` of the request: the Lean values `x₁ … xₙ` of its arguments at the
parameters of `f` (`leanArgument`; `f` at the universe `0` for each of its universe parameters),
as the argument of `f.codegen.total`, whose type is `argument` (`x₁` for one parameter,
`(x₁, …, xₙ)` right-nested for more, `()` for none). It is the one argument at which the Rocq
side evaluates `entry_check`; the run is stated at every argument. An error with the reason when
a parameter has no `LeanScalar` type, the arguments do not fit the parameters, or the tuple is not
of the type `argument`. -/
def pointOf (request : Request) (argument : Expr) : MetaM Expr := do
  let f := request.function
  let some info := (← getEnv).find? request.constant
    | throwError "{f} is not a constant of the bridge environment"
  let levels := info.levelParams.map fun _ => Level.zero
  let values ← forallTelescope (info.instantiateTypeLevelParams levels) fun parameters _ => do
    unless parameters.size == request.arguments.length do
      throwError "{f} has {parameters.size} parameters and the request {request.arguments.length} \
        arguments"
    (parameters.toList.zip ((List.range parameters.size).zip request.arguments)).mapM
      fun (parameter, index, (row, value)) => do
        let type ← inferType parameter
        let some scalar ← LeanScalar.ofType? type
          | throwError "the parameter {index} of {f} has the type {← ppExpr type}, which no \
              LeanScalar encodes"
        leanArgument f index scalar row value
  let point ← tuple values
  let type ← inferType point
  unless ← isDefEq type argument do
    throwError "the arguments of the request are a {← ppExpr type}, and {f ++ `codegen ++ `total} \
      takes a {← ppExpr argument}"
  return point
where
  tuple : List Expr → MetaM Expr
    | [] => return mkConst ``Unit.unit
    | [x] => return x
    | x :: rest => do mkAppM ``Prod.mk #[x, ← tuple rest]

/-- The word that the entry's `return` casts from a result to `int`: `fun b => w[b]`, from the
Clight value `scalarValue (res b)` of the result `b : result` reduced (`whnf`) at a variable `b`,
so at every result. At the return type `returnType` `.int _ _ _` and the value `Value.int v[b]`
it is `v[b]`, the 32-bit value; at `.long _ _` and `Value.long v[b]` (a UInt64 or USize result),
and at `.pointer _ _` and `Value.long v[b]` (the tagged word `lean_box(n)` of a `Nat` result), it
is `Word64.toInt .i32 .signed v[b]`, the low 32 bits of the 64-bit value (CompCert's long-to-int
cast, the case `.longToInt` of `Concrete.Scalar.cast`, which `classifyCast` also takes from a
pointer type), and the high 32
bits are not in it. An error with the reason otherwise: a floating-point result, whose cast to
`int` is partial, or a value of another type than the return type. The kernel checks the premise
`converted` of `entry_runs_of_total` (`entry_runs_of_value_total`), that the cast gives this word
in every memory, at every argument. -/
def wordOf (result res returnType : Expr) : MetaM Expr :=
  withLocalDeclD `b result fun b => do
    let value ← whnf (mkApp (mkConst ``scalarValue) (res.beta #[b]))
    let word ←
      if value.isAppOfArity ``LeanCodegen.CompCert.V318.Concrete.Value.int 1 &&
          returnType.isAppOfArity ``LeanCodegen.CompCert.V318.Clight.CType.int 3 then
        pure value.appArg!
      else if value.isAppOfArity ``LeanCodegen.CompCert.V318.Concrete.Value.long 1 &&
          (returnType.isAppOfArity ``LeanCodegen.CompCert.V318.Clight.CType.long 2 ||
            returnType.isAppOfArity ``LeanCodegen.CompCert.V318.Clight.CType.pointer 2) then
        pure (mkApp3 (mkConst ``LeanCodegen.CompCert.V318.Concrete.Word64.toInt)
          (mkConst ``LeanCodegen.CompCert.V318.Clight.IntSize.i32)
          (mkConst ``LeanCodegen.CompCert.V318.Clight.Signedness.signed) value.appArg!)
      else
        throwError "the Clight value of the result {← ppExpr (res.beta #[b])} is \
          {← ppExpr value} at the C return type {← ppExpr returnType}, neither a 32-bit integer \
          at an int type nor a 64-bit integer at a long or pointer type, and the cast of the \
          entry's return to int is not a word at every value"
    mkLambdaFVars #[b] word

/-- The arguments of `entry_runs_of_total` before its premises, the first eight determined by
`total : type`, `f.codegen.total`: `A`, `B`, `program`, `function`, `enc`, `res`, `inj` and `f`
(the total at every runtime interface with scalar arguments `enc a` and a scalar result `res b`),
then five metavariables (`input`, `callee`, `entry`, `temp`, `word`). An error with the reason
when `type` is not the statement of the premise `total` (a total at a contract or a dispatcher
runtime, or with arguments or a result in memory). -/
def totalArguments (f : Name) (type : Expr) : MetaM (Array Expr) := do
  let (arguments, _, body) ←
    forallMetaTelescopeReducing (← inferType (mkConst ``entry_runs_of_total)) (some 13)
  let .forallE _ expected _ _ := body | throwError "entry_runs_of_total has no premise total"
  unless ← isDefEq expected type do
    throwError "{f ++ `codegen ++ `total} is not a total at every runtime interface with scalar \
      arguments and a scalar result (the premise of entry_runs_of_total): {← ppExpr type}"
  arguments.mapM instantiateMVars

/-- For a relation `Rep : B → Value → Prop` (the outputs of a total, `clightValueOutputs`) that
pins the Clight value of each result `b : result`: `Rep b v` reduces (`whnf`) to `v = e[b]` or
to `P[b] ∧ v = e[b]` with `v` not in `e[b]`, and `e[b]` to `Value.int w[b]` or `Value.long w[b]`
(`MemRep.nat.holds Memory.empty`: `n < 2 ^ 63 ∧ v = .long (taggedWord n)`). Then the scalar
`res := fun b => s[b]` (`.uint32 w[b]` or `.uint64 w[b]`), whose Clight value `scalarValue s[b]`
is `e[b]`, and the proof `fun b v h => h` or `fun b v h => h.2` of the premise `value` of
`entry_runs_of_value_total`, `∀ b v, Rep b v → v = scalarValue (res b)`, which the kernel checks
(`add`). An error with the reason otherwise: a relation that admits several Clight values of a
result (a constructor block read from the final memory) or another value. -/
def scalarOfRelation (result Rep : Expr) : MetaM (Expr × Expr) :=
  withLocalDeclD `b result fun b =>
    withLocalDeclD `v (mkConst ``LeanCodegen.CompCert.V318.Concrete.Value) fun v => do
      let holds ← whnf (mkApp2 Rep b v)
      let (pinned, conjunct) := match holds.and? with
        | some (_, right) => (right, true)
        | none => (holds, false)
      let failure : MetaM (Expr × Expr) := throwError "the outputs of the total relate a result to \
        {← ppExpr holds}, not to one Clight value of a scalar"
      let some (_, lhs, pinnedValue) := pinned.eq? | failure
      unless lhs == v && !pinnedValue.containsFVar v.fvarId! do return ← failure
      let pinnedValue ← whnf pinnedValue
      let scalar ←
        if pinnedValue.isAppOfArity ``LeanCodegen.CompCert.V318.Concrete.Value.int 1 then
          pure (mkApp (mkConst ``LeanCodegen.Runtime.Scalar.uint32) pinnedValue.appArg!)
        else if pinnedValue.isAppOfArity ``LeanCodegen.CompCert.V318.Concrete.Value.long 1 then
          pure (mkApp (mkConst ``LeanCodegen.Runtime.Scalar.uint64) pinnedValue.appArg!)
        else return ← failure
      let proof ← withLocalDeclD `h (mkApp2 Rep b v) fun h =>
        mkLambdaFVars #[b, v, h] (if conjunct then mkProj ``And 1 h else h)
      return (← mkLambdaFVars #[b] scalar, proof)

/-- The statement that `add` applies to the total `f.codegen.total`: `theorem`, its arguments
before the premise `total` (`arguments`: `A`, `B`, `program`, `function` and `enc` at positions 0
to 4, `f` at 7, and `input`, `callee`, `entry`, `temp`, `word` last), the scalar of the result
`res`, and the proof of the premise `value` of `entry_runs_of_value_total`. -/
structure TotalForm where
  /-- `entry_runs_of_total` or `entry_runs_of_value_total`. -/
  theoremName : Name
  /-- The arguments of `theoremName` before the premise `total`. -/
  arguments : Array Expr
  /-- The scalar `res b` of the result `b`. -/
  res : Expr
  /-- The proof of the premise `value` (`scalarOfRelation`), for `entry_runs_of_value_total`. -/
  value? : Option Expr := none

/-- The form of the total `f.codegen.total`, whose type is `type`: the premise of
`entry_runs_of_total` (`totalArguments`: scalar arguments and a scalar result), or else the
premise of `entry_runs_of_value_total` with the outputs `clightValueOutputs program runtime Rep _`
of a relation `Rep` that pins the Clight value of each result (`scalarOfRelation`: a `Nat` result
below `2 ^ 63`, `MemRep.nat.holds Memory.empty`), whose arguments before `total` are the first
eight (`A`, `B`, `program`, `function`, `enc`, `Rep`, `distinguishes`, `f`), determined by `type`,
the scalar `res`, and five metavariables (`input`, `callee`, `entry`, `temp`, `word`). An error
with both reasons otherwise. -/
def totalForm (f : Name) (type : Expr) : MetaM TotalForm := do
  try
    let arguments ← totalArguments f type
    return { theoremName := ``entry_runs_of_total, arguments, res := arguments[5]! }
  catch scalarError =>
    let (arguments, _, body) ←
      forallMetaTelescopeReducing (← inferType (mkConst ``entry_runs_of_value_total)) (some 14)
    let .forallE _ expected _ _ := body
      | throwError "entry_runs_of_value_total has no premise total"
    unless ← isDefEq expected type do
      throwError "{scalarError.toMessageData}; nor a total at every runtime interface with scalar \
        arguments and outputs a relation (the premise of entry_runs_of_value_total)"
    let arguments ← arguments.mapM instantiateMVars
    let (res, value) ← try scalarOfRelation arguments[1]! arguments[5]! catch error =>
      throwError "{f ++ `codegen ++ `total} is a total with outputs a relation, and \
        {error.toMessageData}"
    return { theoremName := ``entry_runs_of_value_total, arguments := arguments.set! 8 res, res,
             value? := some value }

/-- The names of the premises of `entry_runs_of_total` after `total`, which `add` proves as
`b.<name>`; `entry_runs_of_value_total` has the premise `value` before them. -/
def premiseNames : List Name :=
  [`input_eq, `member, `namesNodup, `fresh, `parameterTypes, `converted]

/-! ### The value at the point past the opaque word size

`System.Platform.numBits` is opaque: it is `(System.Platform.getNumBits ()).val`, and
`getNumBits` is an `opaque` constant. So Lean's kernel reduces no term that computes with the
platform word size to a numeral, and a `USize` literal is `USize.ofNat n`, `BitVec.ofNat numBits n`.
At `LeanCodegenTest.Corpus.Random.sample05` (a `USize` result) the kernel's reduction of the
result at the point stops at `Bool.rec … (decide (2 ^ numBits ≤ 200)) …`; at `sample29` (a `USize`
argument compared with the literal 4294967295) it stops at the projection
`(sample29 …).toBitVec.toFin.1` of a structure whose reduction stops there.

`valueOf` evaluates such a closed term with a proof. Where Lean's reduction (`whnf` at all
transparency, which computes the arithmetic of numerals in binary) stops at a term that mentions
the word size, the term is evaluated at 32 and at 64 bits, the two cases of
`System.Platform.numBits_eq`; when both give one value `v`, the term is `v` by cases on
`numBits_eq` (`numBitsCases`). Elsewhere the stuck major premise, projected structure or argument
is evaluated first and replaced by its value along its equation (`transportArgument`). There is
no premise: a term whose two values differ is refused, with both values.

Where that search finds no numeral, `natValue` tries a second one:
`arithValue?` brings the term to one of the kernel's operations on numbers (`kernelNatOps`)
without unfolding it, brings each operand to a numeral or to such an operation first, and computes
an operation on numerals as the kernel does; the term that is left mentions the word size only
through `System.Platform.numBits` and is evaluated at 32 and 64 bits as above. Lean's `whnf`
unfolds `Nat.add`, `Nat.sub` or `Nat.land` with an operand that is not a numeral into its
recursion on the other one, and evaluating that at 32 and 64 bits recurses as often as the numeral:
at `RandomSeed9.sample66` the first search exceeds the recursion depth, and at `sample25` it splits
at `2 ^ numBits`, whose two values differ; the second search gives `199` and `0`. -/

/-- `e` is `System.Platform.numBits` or its value `(System.Platform.getNumBits ()).val`. -/
def isWordSize (e : Expr) : Bool :=
  e.isConstOf ``System.Platform.numBits ||
    (match e with
     | .proj ``Subtype 0 x => x.isAppOfArity ``System.Platform.getNumBits 1
     | _ => e.isAppOfArity ``Subtype.val 3 && e.appArg!.isAppOfArity ``System.Platform.getNumBits 1)

/-- `e` mentions the platform word size. -/
def mentionsWordSize (e : Expr) : Bool :=
  (e.find? fun e => e.isConstOf ``System.Platform.numBits ||
    e.isConstOf ``System.Platform.getNumBits).isSome

/-- A proof of `a = c` (of type `α`) from proofs of `a = b` and `b = c`; `none` stands for a
proof by Lean's reduction (`a` and `b` are defeq). -/
def eqTrans (α a b c : Expr) (p q : Option Expr) : MetaM (Option Expr) := do
  match p, q with
  | none, q => return q
  | some p, none => return some p
  | some p, some q => return some (mkApp6 (mkConst ``Eq.trans [← getLevel α]) α a b c p q)

/-- `e`, in weak head normal form, is a value: a literal, a binder, a sort or a constructor
application. -/
def isValue (e : Expr) : MetaM Bool := do
  match e with
  | .lit _ | .lam .. | .forallE .. | .sort _ => return true
  | _ =>
    let .const name _ := e.getAppFn | return false
    return (← getEnv).find? name matches some (.ctorInfo _)

/-- The proof of `g System.Platform.numBits = v` (of type `type`) from `h32 : g 32 = v` and
`h64 : g 64 = v`, by `Or.elim System.Platform.numBits_eq` and `Eq.mpr` along `congrArg`: only
constants of `Init`, so the bridge module reaches no constant of certify. -/
def numBitsCases (type g v h32 h64 : Expr) : MetaM Expr := do
  let u ← getLevel type
  let numBits := mkConst ``System.Platform.numBits
  let nat := mkConst ``Nat
  let goal (n : Expr) := mkApp3 (mkConst ``Eq [u]) type (g.beta #[n]) v
  let motive ← withLocalDeclD `n nat fun n => mkLambdaFVars #[n] (goal n)
  let case (k : Nat) (h : Expr) : MetaM Expr :=
    withLocalDeclD `h (mkApp3 (mkConst ``Eq [1]) nat numBits (mkRawNatLit k)) fun hk => do
      let step := mkApp6 (mkConst ``congrArg [1, 1]) nat (.sort 0) numBits (mkRawNatLit k) motive hk
      mkLambdaFVars #[hk]
        (mkApp4 (mkConst ``Eq.mpr [0]) (goal numBits) (goal (mkRawNatLit k)) step h)
  return mkApp6 (mkConst ``Or.elim)
    (mkApp3 (mkConst ``Eq [1]) nat numBits (mkRawNatLit 32))
    (mkApp3 (mkConst ``Eq [1]) nat numBits (mkRawNatLit 64)) (goal numBits)
    (mkConst ``System.Platform.numBits_eq) (← case 32 h32) (← case 64 h64)

/-- The operations on natural numbers that Lean's kernel computes in binary on numerals, with
`Nat.succ`: `arithValue?` stops its reduction at them. -/
def kernelNatOps : List Name :=
  [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.pow, ``Nat.gcd, ``Nat.land,
   ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.beq, ``Nat.ble]

/-- `e` is an operation of `kernelNatOps` on its two operands, or `Nat.succ` of one. -/
def isKernelNatOp (e : Expr) : Bool :=
  e.isAppOfArity ``Nat.succ 1 || match e.getAppFn with
    | .const name _ => e.getAppNumArgs == 2 && kernelNatOps.contains name
    | _ => false

/-- `e` is a numeral, `false` or `true`. -/
def isNumeralOrBool (e : Expr) : Bool :=
  e.rawNatLit?.isSome || e.isConstOf ``Bool.true || e.isConstOf ``Bool.false

mutual
/-- The value of the closed term `e` at its head: `(v, p)` with `p : e = v` (`none`: `e` reduces
to `v`). Where the reduction stops at a term that mentions the word size, that term is evaluated
at 32 and at 64 bits (`wordSizeCases?`); where it stops at a major premise, a projected
structure or an argument (in that order), that one is evaluated and replaced by its value. -/
partial def valueStep (e : Expr) (fuel : Nat) : MetaM (Expr × Option Expr) := do
  if fuel == 0 then throwError "no value within the step bound at{indentExpr e}"
  let s ← withTransparency .all <| whnf e
  if ← isValue s then return (s, none)
  let type ← inferType e
  if mentionsWordSize s then
    if let some (v, p) ← wordSizeCases? s fuel then
      return (v, ← eqTrans type e s v none p)
  match s.getAppFn with
  | .proj structName index x =>
    let (vx, some hx) ← valueStep x (fuel - 1)
      | throwError "the reduction stops at the projection{indentExpr s}"
    let xType ← inferType x
    let args := s.getAppArgs
    let f ← withLocalDeclD `y xType fun y => do
      let body := mkAppN (.proj structName index y) args
      if (← inferType body).containsFVar y.fvarId! then
        throwError "the projection{indentExpr s}\nhas a type that depends on its structure"
      mkLambdaFVars #[y] body
    let step := mkApp6 (mkConst ``congrArg [← getLevel xType, ← getLevel type])
      xType type x vx f hx
    let s' := mkAppN (.proj structName index vx) args
    let (v, p) ← valueStep s' (fuel - 1)
    return (v, ← eqTrans type e s' v (some step) p)
  | fn@(.const name _) =>
    if name == ``System.Platform.getNumBits || name == ``System.Platform.numBits then
      throwError "the reduction stops at the opaque {name}"
    let args := s.getAppArgs
    let recursor := match (← getEnv).find? name with
      | some (.recInfo info) => some info
      | _ => none
    let candidates : Array Nat := match recursor with
      | some info => #[info.getMajorIdx]
      | none => Array.range args.size
    for i in candidates do
      let some a := args[i]? | continue
      let aType ← inferType a
      if (← isProp aType) || (← whnfD aType).isSort || (← whnfD aType).isForall then continue
      let (va, some ha) ← valueStep a (fuel - 1) | continue
      if let some info := recursor then
        if name == ``Nat.rec && (va.rawNatLit?.getD 0) ≥ 2 ^ 16 then
          if let some minor := args[info.numParams + info.numMotives + 1]? then
            if minor.isLambda && minor.bindingBody!.isLambda &&
                minor.bindingBody!.bindingBody!.hasLooseBVar 0 then
              throwError "the reduction would recurse {va} times on the numeral at{indentExpr s}"
      let (s', step) ← transportArgument s fn args i a va ha
      let (v, p) ← valueStep s' (fuel - 1)
      return (v, ← eqTrans type e s' v (some step) p)
    throwError "the reduction stops at{indentExpr s}"
  | _ => throwError "the reduction stops at{indentExpr s}"

/-- `(v, p)` where `m` is `g System.Platform.numBits` (`g` abstracts the word size in `m`), `g 32`
and `g 64` have one value `v` and `p : m = v` (`numBitsCases`); `none` where the type of `m`
mentions the word size or `g` is not type correct (a `USize` term of `m` has the type
`BitVec numBits` inside, which no abstraction changes); an error with both values where they
differ: a split at an enclosing term was not type correct, so none is tried there. -/
partial def wordSizeCases? (m : Expr) (fuel : Nat) : MetaM (Option (Expr × Option Expr)) := do
  let type ← inferType m
  if mentionsWordSize type then return none
  let g ← withLocalDeclD `n (mkConst ``Nat) fun n =>
    mkLambdaFVars #[n] (m.replace fun e => if isWordSize e then some n else none)
  unless ← isTypeCorrect g do return none
  let (v32, p32) ← valueOf (g.beta #[mkRawNatLit 32]) fuel
  let (v64, p64) ← valueOf (g.beta #[mkRawNatLit 64]) fuel
  unless v32 == v64 do
    throwError "the reduction stops at a term that depends on the platform word size \
      (System.Platform.numBits is opaque), with no case split on it of one value: the \
      term{indentExpr m}\nis{indentExpr v32}\nat 32 bits and{indentExpr v64}\nat 64 bits"
  let u ← getLevel type
  let at_ (k : Nat) (p : Option Expr) :=
    p.getD (mkApp2 (mkConst ``Eq.refl [u]) type (g.beta #[mkRawNatLit k]))
  return some (v32, some (← numBitsCases type g v32 (at_ 32 p32) (at_ 64 p64)))

/-- `(r, p)` with `p : e = r` (`none`: by Lean's reduction), where `r` is a numeral, `false`,
`true`, `System.Platform.numBits`, or an operation of `kernelNatOps` on such terms: `e` is reduced
only until its head is such an operation (at all transparency, `whnfHeadPred`), so the operation
is not unfolded into its recursion on an operand; each operand is brought to that form first
(`operandValue?`), and an operation on numerals is computed in binary, as the kernel does. `none`
where `e` reduces to no such operation or an operand has no such form. -/
partial def arithValue? (e : Expr) (fuel : Nat) : MetaM (Option (Expr × Option Expr)) := do
  if fuel == 0 then return none
  let s ← withTransparency .all <| whnfHeadPred e fun x =>
    return !(isKernelNatOp x || isWordSize x || isNumeralOrBool x)
  if isNumeralOrBool s then return some (s, none)
  if isWordSize s then return some (mkConst ``System.Platform.numBits, none)
  unless isKernelNatOp s do return none
  let type ← inferType s
  let nat := mkConst ``Nat
  let fn := s.getAppFn
  let args := s.getAppArgs
  let mut current := s
  let mut proof : Option Expr := none
  for i in [0:args.size] do
    let some (a, pa) ← operandValue? args[i]! (fuel - 1) | return none
    let pre := current.getAppArgs.extract 0 i
    let rest := args.extract (i + 1) args.size
    let next := mkAppN fn (pre ++ #[a] ++ rest)
    if let some pa := pa then
      let f ← withLocalDeclD `y nat fun y => mkLambdaFVars #[y] (mkAppN fn (pre ++ #[y] ++ rest))
      let step := mkApp6 (mkConst ``congrArg [1, ← getLevel type]) nat type args[i]! a f pa
      proof ← eqTrans type s current next proof (some step)
    current := next
  if current.getAppArgs.all isNumeralOrBool then
    let v ← whnf current
    if isNumeralOrBool v then return some (v, proof)
  return some (current, proof)

/-- An operand of an operation of `kernelNatOps`: its form by `arithValue?`, else its value by
`valueOf` where that is a numeral; `none` otherwise (an error of `valueOf` included). -/
partial def operandValue? (a : Expr) (fuel : Nat) : MetaM (Option (Expr × Option Expr)) := do
  if let some r ← arithValue? a fuel then return some r
  let found ← try some <$> valueOf a fuel catch _ => pure none
  let some (v, p) := found | return none
  return if isNumeralOrBool v then some (v, p) else none

/-- `valueStep`, with a natural number brought to its numeral. -/
partial def valueOf (e : Expr) (fuel : Nat) : MetaM (Expr × Option Expr) := do
  let (v, p) ← valueStep e fuel
  if v.isAppOfArity ``Nat.succ 1 then
    let (w, q) ← valueOf v.appArg! fuel
    let some n := w.rawNatLit? | return (v, p)
    let step := q.map fun q => mkApp6 (mkConst ``congrArg [1, 1]) (mkConst ``Nat) (mkConst ``Nat)
      v.appArg! w (mkConst ``Nat.succ) q
    return (mkRawNatLit (n + 1), ← eqTrans (mkConst ``Nat) e v (mkRawNatLit (n + 1)) p step)
  return (v, p)

/-- `(s', p)` with `p : s = s'`, where `s` is `fn pre m extras`, `m` its argument at `major`,
`hm : m = v`, and `s'` is `fn pre v extras'` with each later argument whose type mentions `m`
carried along `hm` (`Eq.rec`). -/
partial def transportArgument (s fn : Expr) (args : Array Expr) (major : Nat) (m v hm : Expr) :
    MetaM (Expr × Expr) := do
  let α ← inferType m
  let uα ← getLevel α
  let pre := args.extract 0 major
  let extras := args.extract (major + 1) args.size
  withLocalDeclD `y α fun y => do
  withLocalDeclD `hy (← mkEq m y) fun hy => do
    let mut type ← whnfCore (← inferType (mkAppN fn (pre.push y)))
    let mut extras' := #[]
    for ex in extras do
      let .forallE _ dom body _ ← whnfCore type
        | throwError "no argument type after the argument {major} of{indentExpr s}"
      let ex' ← if dom.containsFVar y.fvarId! then do
          let motive ← withLocalDeclD `z α fun z => do
            withLocalDeclD `hz (← mkEq m z) fun hz =>
              mkLambdaFVars #[z, hz] (dom.replaceFVar y z)
          pure (mkApp6 (mkConst ``Eq.rec [← getLevel dom, uα]) α m motive ex y hy)
        else pure ex
      extras' := extras'.push ex'
      type := body.instantiate1 ex'
    let rhs := mkAppN fn (pre.push y ++ extras')
    if (← inferType rhs).containsFVar y.fvarId! then
      throwError "the type of{indentExpr s}\ndepends on its argument{indentExpr m}"
    let sType ← inferType s
    let motive ← mkLambdaFVars #[y, hy] (mkApp3 (mkConst ``Eq [← getLevel sType]) sType s rhs)
    let proof := mkApp6 (mkConst ``Eq.rec [0, uα]) α m motive
      (mkApp2 (mkConst ``Eq.refl [← getLevel sType]) sType s) v hm
    return ((rhs.replaceFVar hy hm).replaceFVar y v, proof)
end

/-- The heartbeat bound of `natValue`'s search at one term, in `maxHeartbeats` units. -/
def valueHeartbeats : Nat := 2000000

/-- The numeral of the closed natural number `e` and a proof of `e = n`: `none` where Lean's kernel
reduces `e` to the numeral (or `valueOf` finds it by reduction alone), else `valueOf`'s proof,
found within `valueHeartbeats` (a runtime error such as the recursion depth is caught as the
reason), else that of `arithValue?`, with the word size's cases (`wordSizeCases?`) at
the term it leaves, within `valueHeartbeats` again; an error with `valueOf`'s reason where none
gives a numeral. -/
def natValue (e : Expr) : MetaM (Nat × Option Expr) := do
  let reduced ← LeanCodegen.Tactic.Body.kernelWhnf e
  if let .lit (.natVal value) := reduced then return (value, none)
  let found ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := valueHeartbeats * 1000 }) <|
      withCurrHeartbeats do
        let (v, p) ← valueOf e 100000  -- the step bound of `valueOf`
        match v.rawNatLit? <|> v.nat? with
        | some n => pure (Except.ok (n, p))
        | none => pure (Except.error m!"Lean's reduction gives{indentExpr v}"))
    fun error => pure (Except.error error.toMessageData)
  let found ← match found with
    | .ok r => pure (Except.ok r)
    | .error reason => do
      let second ← tryCatchRuntimeEx
        (withTheReader Core.Context (fun c => { c with maxHeartbeats := valueHeartbeats * 1000 }) <|
          withCurrHeartbeats do
            let some (r, p) ← arithValue? e 100000 | pure none
            if let some n := r.rawNatLit? then return some (n, p)
            unless mentionsWordSize r do return none
            let some (v, q) ← wordSizeCases? r 100000 | pure none
            let some n := v.rawNatLit? | pure none
            return some (n, ← eqTrans (mkConst ``Nat) e r v p q))
        fun _ => pure none
      pure (match second with | some r => Except.ok r | none => Except.error reason)
  match found with
  | .ok (n, p) => return (n, p)
  | .error reason => throwError "the kernel reduces{indentExpr e}\nto{indentExpr reduced}\nnot a \
      numeral, and no value with a proof is found: {reason}"

/-- The scalar rows of an entry's arguments and result: the constructor of `Scalar`, the C type
of the cast of an argument of the row, and the functions from and to the natural number of the
value. -/
def entryRows : List (Name × String × Name × Name) := [
  (``LeanCodegen.Runtime.Scalar.uint8, "uint8_t", ``UInt8.toNat, ``UInt8.ofNat),
  (``LeanCodegen.Runtime.Scalar.uint16, "uint16_t", ``UInt16.toNat, ``UInt16.ofNat),
  (``LeanCodegen.Runtime.Scalar.uint32, "uint32_t", ``UInt32.toNat, ``UInt32.ofNat),
  (``LeanCodegen.Runtime.Scalar.uint64, "uint64_t", ``UInt64.toNat, ``UInt64.ofNat),
  (``LeanCodegen.Runtime.Scalar.usize, "size_t", ``UInt64.toNat, ``UInt64.ofNat)]

/-- The literal of the scalar of the row `row` and the value `value`: its constructor applied to
the numeral (`toExpr`'s `OfNat.ofNat`, as a numeral elaborates). -/
def scalarLiteral (row : Name × String × Name × Name) (value : Nat) : Expr :=
  let number := mkRawNatLit value
  let (type, instance_) := match row.2.2.2 with
    | ``UInt8.ofNat => (``UInt8, ``UInt8.instOfNat)
    | ``UInt16.ofNat => (``UInt16, ``UInt16.instOfNat)
    | ``UInt32.ofNat => (``UInt32, ``UInt32.instOfNat)
    | _ => (``UInt64, ``UInt64.instOfNat)
  mkApp (mkConst row.1)
    (mkApp3 (.const ``OfNat.ofNat [0]) (mkConst type) number (.app (.const instance_ []) number))

/-- The row of `entryRows`, the value and a proof of `e = scalarLiteral row value` (`none`: by
the kernel's reduction) of the closed scalar `e`: Lean's kernel reduces `e` to the constructor of
the row, and the natural number of its field has the numeral `value` (`natValue`), so the field is
the literal's (`toNat.inj`); an error at a floating-point scalar or when `e` reduces to no
constructor. -/
def scalarValue (e : Expr) : MetaM ((Name × String × Name × Name) × Nat × Option Expr) := do
  let value ← LeanCodegen.Tactic.Body.kernelWhnf e
  let some row := entryRows.find? fun (constructor, _) => value.isAppOfArity constructor 1
    | throwError "the kernel reduces{indentExpr e}\nto{indentExpr value}\nnot an integer scalar"
  let field := value.appArg!
  let (number, proof) ← natValue (mkApp (mkConst row.2.2.1) field)
  let proof ← proof.mapM fun proof => do
    let literal := scalarLiteral row number
    let fieldEq := mkApp3 (mkConst (row.2.2.1 ++ `inj)) field literal.appArg! proof
    mkExpectedTypeHint (← mkCongrArg (mkConst row.1) fieldEq) (← mkEq e literal)
  return (row, number, proof)

/-- The docstring of the literal of the value `e` at the point (`what` says what it is): "the
kernel reduces `e` to" it where every one of its `count` parts (the elements of a list of
arguments, else the value itself) has its literal by the kernel's reduction; else the literal is
the one `e` is equal to by a theorem: the parts at `byCases` (counted from 0) are equal to theirs
by the cases of `System.Platform.numBits_eq` (each depends on the opaque platform word size and
both of its cases give its literal, `natValue`), the others by the kernel's reduction, and `use`
names the theorem that is or uses that equation. -/
def pointLiteralDoc (e what : String) (byCases : List Nat) (count : Nat) (use : String) :
    String :=
  if byCases.isEmpty then s!"The literal that the kernel reduces `{e}` to: {what}." else
  let cases := "the opaque platform word size `System.Platform.numBits`, so the kernel reduces"
  let split := "both cases of `System.Platform.numBits_eq` (32 and 64 bits) give"
  let body := if count == 1 then
      s!"The value depends on {cases} it to no literal; {split} this literal, and `natValue` \
        proves the equation by those cases."
    else
      let others := if byCases.length == count then "" else
        " (the kernel reduces the other elements to theirs)"
      s!"Its elements at the positions {", ".intercalate (byCases.map toString)} (counted from \
        0) depend on {cases} them to no literal; {split} their literals, and `natValue` proves \
        their equations by those cases{others}."
  s!"The literal that `{e}` is equal to by a theorem, not by the kernel's reduction: {what}. \
    {body} {use}"

/-- **The Rocq `Entry` of a request at its point** (`Entry`,
audit/bridge/compose/GeneralEntryStatement.lean), at every return type that `wordOf` takes: the
literals `b.pointArguments`, `b.pointResult` and `b.pointWord` of `b.arguments b.point`,
`b.result b.point` and `b.word b.point`, the theorem `b.pointResult_eq`
(`b.result b.point = b.pointResult`, by `Eq.refl` where the kernel reduces the left side), and the
theorem `b.runsAtPoint`, the body `runs` of `b.Runs` at `b.point` with `b.pointArguments` and
`b.pointWord` in place of `b.arguments b.point` and `b.word b.point`, proved by `b.runs b.point`
(the kernel converts the literals). Where the kernel's reduction of a value stops at the opaque
platform word size (as at a `USize` result or argument), `scalarValue` and `natValue` give
the literal with an equation, by the cases of `System.Platform.numBits_eq`, and the two theorems
are proved along those equations; a value that differs between 32 and 64 bits has no literal,
and the request is refused with both values. The docstring of each literal says which of the two
gives it (`pointLiteralDoc`). The lines: the call of the C function of `f` (the
name of `Closing.Input.definition` of `code`, computed by the interpreter) at the casts of the
point's arguments with the signed 32-bit value of `b.pointWord`, and whether the body of
`function` (the literal `b.function`) has a call or builtin statement; with none, the run of the
entry program makes no external call (its only call is the entry's call of `function`). Returns
the lines, the definitions and the two theorems. -/
def entryAtPoint (f b : Name) (code function runs : Expr) :
    TermElabM (Array String × Array Name × Array Name) := do
  let scalarType := mkConst ``LeanCodegen.Runtime.Scalar
  let pointE := mkConst (b ++ `point)
  let argumentsAt := mkApp (mkConst (b ++ `arguments)) pointE
  let wordAt := mkApp (mkConst (b ++ `word)) pointE
  let resultAt := mkApp (mkConst (b ++ `result)) pointE
  let arguments ← (← LeanCodegen.Tactic.Body.listElements argumentsAt).toList.mapM
    fun e => scalarValue e
  let (resultRow, resultValue, resultProof) ← scalarValue resultAt
  let (word, wordProof) ← natValue (mkApp (mkConst ``UInt32.toNat) wordAt)
  let argumentLiterals := arguments.map fun (row, value, _) => scalarLiteral row value
  let wordLiteral := toExpr (UInt32.ofNat word)
  let byCases := resultProof.isSome || wordProof.isSome || arguments.any (·.2.2.isSome)
  let how := "Lean's kernel checks the equations of `natValue` (the cases of the platform word \
    size)"
  let byCasesAt := (arguments.zipIdx.filter fun ((_, _, proof), _) => proof.isSome).map (·.2)
  let definitions : List (Name × Expr × Expr × String) := [
    (`pointArguments, mkApp (mkConst ``List [.zero]) scalarType,
      ← mkListLit scalarType argumentLiterals,
      pointLiteralDoc s!"{b ++ `arguments} {b ++ `point}" "the scalar arguments of the entry at \
        the point" byCasesAt arguments.length s!"`{b ++ `runsAtPoint}` is proved along it."),
    (`pointResult, scalarType, scalarLiteral resultRow resultValue,
      pointLiteralDoc s!"{b ++ `result} {b ++ `point}" s!"the scalar of the result of `{f}` at \
        the point" (if resultProof.isSome then [0] else []) 1
        s!"`{b ++ `pointResult_eq}` is that equation."),
    (`pointWord, mkConst ``UInt32, wordLiteral,
      pointLiteralDoc s!"{b ++ `word} {b ++ `point}" "the 32-bit word that the entry returns at \
        the point" (if wordProof.isSome then [0] else []) 1
        s!"`{b ++ `runsAtPoint}` is proved along it.")]
  for (suffix, type, value, doc) in definitions do
    addDefinition (b ++ suffix) type value doc
  let resultName := b ++ `pointResult_eq
  let resultCost ← addTheorem resultName
    (← mkEq resultAt (mkConst (b ++ `pointResult))) (← match resultProof with
      | some proof => pure proof
      | none => mkEqRefl resultAt)
    s!"The scalar of the result of `{f}` at the point is the literal `{b ++ `pointResult}`: \
      `{b ++ `result} {b ++ `point} = {b ++ `pointResult}`, \
      {if resultProof.isSome then s!"where {how}" else "by the kernel's reduction"}."
  let runsAt ← instantiateForall runs #[pointE]
  let atLiterals (arguments word : Expr) := runsAt.replace fun e =>
    if e == argumentsAt then some arguments else if e == wordAt then some word else none
  let statement := atLiterals (mkConst (b ++ `pointArguments)) (mkConst (b ++ `pointWord))
  let runsProof := mkApp (mkConst (b ++ `runs)) pointE
  -- Where `natValue` proves a value, `b.runs b.point` is carried along
  -- `b.arguments b.point = b.pointArguments` (`List.cons` congruence, element by element) and
  -- `b.word b.point = b.pointWord` (`UInt32.toNat.inj`); else the kernel converts the literals.
  let proof ← if !byCases then pure runsProof else do
    let cons := mkApp (mkConst ``List.cons [.zero]) scalarType
    let mut listEq ← mkEqRefl (mkApp (mkConst ``List.nil [.zero]) scalarType)
    for ((_, _, elementProof), literal) in (arguments.zip argumentLiterals).reverse do
      let elementEq ← match elementProof with
        | some proof => pure proof
        | none => mkEqRefl literal
      listEq ← mkCongr (← mkCongrArg cons elementEq) listEq
    let argumentsEq ← mkExpectedTypeHint listEq
      (← mkEq argumentsAt (mkConst (b ++ `pointArguments)))
    let wordEq ← mkExpectedTypeHint (← match wordProof with
        | some proof => pure (mkApp3 (mkConst ``UInt32.toNat.inj) wordAt wordLiteral proof)
        | none => mkEqRefl wordLiteral)
      (← mkEq wordAt (mkConst (b ++ `pointWord)))
    let motive ← withLocalDeclD `arguments (mkApp (mkConst ``List [.zero]) scalarType)
      fun arguments => withLocalDeclD `word (mkConst ``UInt32) fun word => do
        mkLambdaFVars #[arguments, word] (atLiterals arguments word)
    let equation ← mkCongr (← mkCongrArg motive argumentsEq) wordEq
    pure (mkApp4 (mkConst ``Eq.mp [0]) runsAt statement equation runsProof)
  let name := b ++ `runsAtPoint
  let cost ← addTheorem name statement proof
    s!"`{b ++ `Runs}` at `{b ++ `point}` with the literals `{b ++ `pointArguments}` and \
      `{b ++ `pointWord}`: every checked program whose input is `{b ++ `input}` with the entry \
      `callEntry {b ++ `callee} {b ++ `temp} {b ++ `function} {b ++ `pointArguments}` appended as \
      `main` runs at every runtime interface from every initial state to a final state with the \
      word `{b ++ `pointWord}` (`Entry.Runs` of the entry at the point), from `{b ++ `runs}`\
      {if byCases then s!", where {how}" else ""}."
  let .lit (.strVal cName) ← literal (mkConst ``String)
      (mkApp (mkConst ``LeanCodegen.EmitC.Surface.FunctionDefinition.name)
        (mkApp (mkConst ``Closing.Input.definition) code))
    | throwError "the interpreter computes no string literal for the C name of {f}"
  let casts := arguments.map fun ((_, cType, _), value, _) =>
    s!"({cType}){value}{if value ≥ 2 ^ 31 then "u" else ""}"
  let int := if word ≥ 2 ^ 31 then s!"-{2 ^ 32 - word}" else s!"{word}"
  let calls := (function.find? fun e =>
    e.isConstOf ``LeanCodegen.CompCert.V318.Clight.Statement.call ||
      e.isConstOf ``LeanCodegen.CompCert.V318.Clight.Statement.builtin).isSome
  let lines := #[
    s!"kernel checked {resultName} ({resultCost.heartbeats} heartbeats, \
      {resultCost.milliseconds} ms)",
    s!"kernel checked {name} ({cost.heartbeats} heartbeats, {cost.milliseconds} ms)",
    s!"bridge {f}: entry {cName}({",".intercalate casts}) {int}: Entry.Runs at \
      {b ++ `pointArguments}, {b ++ `pointResult} and {b ++ `pointWord} ({name}, from \
      {b ++ `runs} at {b ++ `point})",
    if calls then s!"bridge {f}: calls: the body of {b ++ `function} has a call or builtin \
      statement, so the run of the entry may call a function other than {b ++ `function}"
    else s!"bridge {f}: tier 1: the body of {b ++ `function} has no call or builtin statement, \
      so the run of the entry makes no external call"]
  return (lines, definitions.toArray.map (b ++ ·.1), #[resultName, name])

/-- `RocqExport.assembled?` with the header of `config` without the external declarations that the
lowered definitions define (`Program.HeaderBoundary.withoutDefined`): the input of the program of a
`filtered` input (`Closing.Input.ofDefinedChecks`, whose `Closing.Input.header` is that header), as
`Evaluation.Valid.definedCertificate` assembles it; `none` when a lowered function calls a header
function that no definition supplies (`Program.unresolvedHeaderCallees`). The bridge only computes
its literal with it: the kernel checks the literal against the program (`b.input_eq`). -/
def definedAssembled? (config : LeanCodegen.EndToEnd.Config) (recording : Recording) :
    Option LeanCodegen.CompCert.V318.Clight.ProgramInput :=
  match config.header, LeanCodegen.EmitC.Program.helperDefinitions config.context,
      LeanCodegen.EndToEnd.evaluate config recording with
  | .ok header, .ok helpers, .ok evaluation =>
      let header := header.withoutDefined evaluation.lowered.definitions
      if LeanCodegen.EmitC.Program.unresolvedHeaderCallees config.context
          evaluation.lowered.definitions (helpers ++ evaluation.lowered.stringGlobals ++
            header.definitions ++ evaluation.lowered.definitions) = [] then
        some (LeanCodegen.EmitC.Program.assembled helpers header evaluation.lowered
          ⟨evaluation.lowered.stringGlobals, List.Perm.refl _⟩ config.main)
      else none
  | _, _, _ => none

/-- Add the bridge declarations of `request` (the module docstring); what was proved, or an error
with the reason when the request is not stated. -/
def add (request : Request) : TermElabM Added := do
  let f := request.function
  -- The certificates are those of the constant (private for a private function); the bridge
  -- declarations are named after the function as requested.
  let ns := request.constant ++ `codegen
  let b := f ++ `codegen ++ `bridge
  let env ← getEnv
  let totalName := ns ++ `total
  let some totalInfo := env.find? totalName
    | throwError "{f} has no certificate {totalName}"
  let levels := totalInfo.levelParams.map fun _ => Level.zero
  let totalE := mkConst totalName levels
  let some (.defnInfo inputInfo) := env.find? (ns ++ `input)
    | throwError "{f} has no definition {ns ++ `input}"
  -- The input of an evaluation whose `Checks` hold (`ofChecks`), or the `filtered` input of a
  -- unit that defines a header declaration (`ofDefinedChecks`, `Closing.Input.header` filtered).
  let inputHead := inputInfo.value.getAppFn.constName?
  let filtered := inputHead == some ``Closing.Input.ofDefinedChecks
  unless inputInfo.value.getAppNumArgs == 7 &&
      (inputHead == some ``Closing.Input.ofChecks || filtered) do
    throwError "{ns ++ `input} is not a Closing.Input.ofChecks or Closing.Input.ofDefinedChecks \
      application"
  let inputE := mkConst (ns ++ `input)
  let form ← totalForm f (totalInfo.instantiateTypeLevelParams levels)
  let parts := form.arguments
  let theoremName := form.theoremName
  let (argumentType, resultType, res, fE) := (parts[0]!, parts[1]!, form.res, parts[7]!)
  -- The interpreter computes the literals. The definitions that the input names (the recording
  -- and the evaluation) may have no compiled code (a `noncomputable` mark, or `addDecl`), so the
  -- literals are computed from `b.code`: the input with their values in place, compiled here.
  let inputArguments ← inputInfo.value.getAppArgs.mapM fun argument => do
    match argument.constName?.bind env.find? with
    | some (.defnInfo value) => pure value.value
    | _ => pure argument
  let codeName := b ++ `code
  addAndCompile <| .defnDecl <| mkDefinitionValEx codeName [] (mkConst ``Closing.Input)
    (mkAppN (mkConst (if filtered then ``Closing.Input.ofDefinedChecks
      else ``Closing.Input.ofChecks)) inputArguments) .opaque .safe [codeName]
  addDocStringCore codeName s!"`{ns ++ `input}` with the values of the recording and the \
    evaluation in place of their constants, compiled, for the interpreter."
  let codeE := mkConst codeName
  let identifierType := mkConst ``LeanCodegen.CompCert.V318.Clight.Positive
  let inputLiteral ← literal (mkConst ``LeanCodegen.CompCert.V318.Clight.ProgramInput)
    (mkApp2 (mkConst (if filtered then ``definedAssembled? else ``RocqExport.assembled?))
      (mkApp (mkConst ``Config.lp64With) (mkApp (mkConst ``Closing.Input.inlineClosure) codeE))
      (mkApp (mkConst ``Closing.Input.recording) codeE))
  let functionLiteral ← literal (mkConst ``LeanCodegen.CompCert.V318.Clight.Function)
    (mkApp (mkConst ``Closing.Input.function) codeE)
  let calleeLiteral ← literal identifierType (mkApp (mkConst ``Closing.Input.identifier) codeE)
  let entryLiteral ← literal identifierType
    (mkApp (mkConst ``LeanCodegen.EmitC.LP64ClightContext.sourceIdentifier)
      (mkStrLit "lean_codegen_entry"))
  let tempLiteral ← literal identifierType
    (mkApp (mkConst ``LeanCodegen.EmitC.LP64ClightContext.freshIdentifier) (mkNatLit 0))
  let returnTypeE ← whnf (mkApp (mkConst ``LeanCodegen.CompCert.V318.Clight.Function.returnType)
    functionLiteral)
  let wordOfResult ← wordOf resultType res returnTypeE
  -- The arguments, the result and the word at the argument `a`, from the total: `enc a`,
  -- `res (f a)` and the word of `res (f a)`, with `f` applied (no value computed for a call).
  let atArgument (body : Expr → Expr) : MetaM Expr :=
    withLocalDeclD `a argumentType fun a => mkLambdaFVars #[a] (body a)
  let applied (a : Expr) : Expr := (mkApp fE a).headBeta
  let argumentsE ← atArgument fun a => (mkApp parts[4]! a).headBeta
  let resultE ← atArgument fun a => (mkApp res (applied a)).headBeta
  let wordE ← atArgument fun a => (mkApp wordOfResult (applied a)).headBeta
  let point ← pointOf request argumentType
  let scalarList := mkApp (mkConst ``List [.zero]) (mkConst ``LeanCodegen.Runtime.Scalar)
  let definitions : List (Name × Expr × Expr × String) := [
    (`input, mkConst ``LeanCodegen.CompCert.V318.Clight.ProgramInput, inputLiteral,
      s!"The input of `{ns ++ `program}` as a literal (`{b ++ `input_eq}`), computed from the \
      recording by `{if filtered then "LeanCodegenCertify.Bridge.definedAssembled?"
        else "RocqExport.assembled?"}`."),
    (`function, mkConst ``LeanCodegen.CompCert.V318.Clight.Function, functionLiteral,
      s!"The Clight function `{ns ++ `function}` of `{f}` as a literal."),
    (`callee, identifierType, calleeLiteral, s!"The identifier of the C function of `{f}` as a \
      literal."),
    (`entry, identifierType, entryLiteral, "The identifier of the entry `lean_codegen_entry` as a \
      literal."),
    (`temp, identifierType, tempLiteral, "The identifier of the temporary of the entry's call \
      (`LP64ClightContext.freshIdentifier 0`) as a literal."),
    (`arguments, ← mkArrow argumentType scalarList, argumentsE,
      s!"The scalars of the arguments of `{f}` at the argument `a` of `{totalName}`: the \
      encodings of the Lean values, as in `{totalName}`."),
    (`result, ← mkArrow argumentType (mkConst ``LeanCodegen.Runtime.Scalar), resultE,
      s!"The scalar of the result of `{f}` at the argument `a`: the encoding of `{f}` applied, as \
      in `{totalName}`."),
    (`word, ← mkArrow argumentType (mkConst ``UInt32), wordE,
      s!"The 32-bit word that the entry returns at the argument `a`: the cast to `int` of the \
      Clight value of the encoding of `{f}` applied, the value itself at an integer return type \
      and its low 32 bits at a 64-bit one (the source value of the run)."),
    (`point, argumentType, point, s!"The Lean value of the arguments of the request \
      `--bridge {f}`, at which the Rocq side evaluates `entry_check`.")]
  for (suffix, type, value, doc) in definitions do
    addDefinition (b ++ suffix) type value doc
  let mut lines := #[s!"bridge {f}: every argument of {← ppExpr argumentType}, word \
    {← ppExpr wordE}, {← ppExpr returnTypeE}, from {totalName} at every runtime interface, \
    entry_check at {← ppExpr point}"]
  let mut theorems := #[]
  let record (lines : Array String) (name : Name) (cost : KernelCost) : Array String :=
    lines.push s!"kernel checked {name} ({cost.heartbeats} heartbeats, {cost.milliseconds} ms)"
  -- `entry_runs_of_total` (`entry_runs_of_value_total`) at the total and the bridge constants.
  -- The function and the arguments are the literal `b.function` and `b.arguments`: the kernel
  -- converts the type of `f.codegen.total` (at `ns.function`) to the premise at the literal.
  let given := parts.size - 5
  let implicits := ((parts.extract 0 given).set! 3 (mkConst (b ++ `function))).set! 4
    (mkConst (b ++ `arguments)) ++ [b ++ `input, b ++ `callee, b ++ `entry, b ++ `temp,
    b ++ `word].toArray.map mkConst
  let mut statement ← instantiateForall (← inferType (mkConst theoremName)) implicits
  let .forallE _ _ rest _ := statement | throwError "{theoremName} has no premise total"
  if rest.hasLooseBVars then throwError "the premise total of {theoremName} is dependent"
  statement := rest
  let lookupType ← match ← inferType (mkApp (mkConst ``Closing.Input.function_mem) inputE) with
    | .forallE _ lookup _ _ => pure lookup
    | other => throwError "Closing.Input.function_mem has the type {← ppExpr other}"
  -- How each premise is proved (the kernel converts the computed constants of the certificates
  -- to the literals by evaluation).
  let valueProvers : List (Name × (Expr → MetaM Expr)) := match form.value? with
    | some value => [(`value, fun _ => pure value)]
    | none => []
  let provers : List (Expr → MetaM Expr) := [
    byEvaluation,
    fun _ => do
      return mkApp2 (mkConst ``Closing.Input.function_mem) inputE (← byEvaluation lookupType),
    fun _ => mkAppM ``LeanCodegen.EmitC.Program.Certificate.definitionNamesNodup
      #[mkApp (mkConst ``Closing.Input.programCertificate) inputE],
    mkDecideProof, byEvaluationAll, byEvaluationAll]
  for (suffix, prove) in valueProvers ++ premiseNames.zip provers do
    let .forallE _ premise rest _ := statement
      | throwError "{theoremName} has fewer premises than expected"
    if rest.hasLooseBVars then throwError "the premise {suffix} of {theoremName} is dependent"
    statement := rest
    let premise ← Core.betaReduce premise
    let name := b ++ suffix
    let cost ← addTheorem name premise (← prove premise) s!"The premise `{suffix}` of \
      `{theoremName}` for `{f}` at `{ns ++ `program}` and the literals."
    lines := record lines name cost
    theorems := theorems.push name
  addDefinition (b ++ `Runs) (mkSort .zero) statement s!"The run of the entry program of `{f}` at \
    every argument `a` of `{totalName}`: at every checked program whose input is the literal \
    `{b ++ `input}` with the entry `callEntry {b ++ `callee} {b ++ `temp} {b ++ `function} \
    ({b ++ `arguments} a)` appended as `main`, at every runtime interface, every initial state \
    runs by the Clight steps of `clightModel` at `Clight1FunctionEntry` to a final state with the \
    word `{b ++ `word} a` of `{f}` applied (`Entry.Runs` at the entry of `a`, \
    audit/bridge/compose/GeneralEntryStatement.lean)."
  let name := b ++ `runs
  let cost ← addTheorem name (mkConst (b ++ `Runs))
    (mkAppN (mkConst theoremName) (implicits ++ #[totalE] ++ theorems.map mkConst))
    s!"Lean's kernel proves `{b ++ `Runs}` from `{totalName}` (`{theoremName}`), at every \
      argument, not one call."
  lines := record lines name cost
  let axioms ← collectAxioms name
  lines := lines.push s!"axioms of {name}: \
    {if axioms.isEmpty then "none" else ", ".intercalate (axioms.toList.map toString)}"
  let mut proved := theorems.push name
  -- The Rocq entry at the point (`entryAtPoint`); a failure refuses the request with the reason
  -- (so no request counts as bridged without its entry).
  let (entryLines, entryNames, entryTheorems) ←
    tryCatchRuntimeEx (entryAtPoint f b codeE functionLiteral statement) fun error =>
      throwError "no entry at the point: {error.toMessageData}"
  lines := lines ++ entryLines
  proved := proved ++ entryTheorems
  return { lines, theorems := proved
           roots := #[codeName] ++ definitions.toArray.map (b ++ ·.1) ++ entryNames ++
             #[b ++ `Runs] ++ proved }

/-- The declaration that adds the constant `info` of `missing` again: an inductive type by its
whole mutual block (whose constructors and recursors the kernel generates), a constructor or a
recursor by the block of its type, a quotient constant by `quotDecl`. -/
def declarationOf (missing : Std.HashMap Name ConstantInfo) (info : ConstantInfo) :
    CoreM Declaration := do
  let constant (name : Name) : CoreM ConstantInfo := do
    match missing[name]? with
    | some info => pure info
    | none => getConstInfo name
  let block (names : List Name) : CoreM Declaration := do
    let types ← names.mapM fun name => do
      let .inductInfo type ← constant name | throwError "{name} is not an inductive type"
      let ctors ← type.ctors.mapM fun ctor => do
        pure { name := ctor, type := (← constant ctor).type : Constructor }
      pure ({ name, type := type.type, ctors } : InductiveType)
    let .inductInfo first ← constant names.head! | throwError "{names} is not a block"
    pure (.inductDecl first.levelParams first.numParams types first.isUnsafe)
  match info with
  | .defnInfo value => pure (.defnDecl value)
  | .thmInfo value => pure (.thmDecl value)
  | .opaqueInfo value => pure (.opaqueDecl value)
  | .axiomInfo value => pure (.axiomDecl value)
  | .quotInfo _ => pure .quotDecl
  | .inductInfo type => block type.all
  | .ctorInfo ctor => do
    let .inductInfo type ← constant ctor.induct | throwError "{ctor.induct} is not inductive"
    block type.all
  | .recInfo recursor => block recursor.all

/-- The names that `declarationOf` adds with the constant `info`. -/
def blockNames (missing : Std.HashMap Name ConstantInfo) (info : ConstantInfo) : List Name :=
  let members (name : Name) : List Name := match missing[name]? with
    | some (ConstantInfo.inductInfo type) => type.all
    | _ => [name]
  let inductive_ (name : Name) : List Name := (members name).flatMap fun member =>
    match missing[member]? with
    | some (ConstantInfo.inductInfo type) => member :: type.ctors ++ [mkRecName member]
    | _ => [member]
  match info with
  | .inductInfo type => inductive_ type.name
  | .ctorInfo ctor => inductive_ ctor.induct
  | .recInfo recursor => recursor.all.flatMap inductive_
  | _ => [info.name]

/-- Add the constant `name` of `missing` again with `addDecl`, after the constants of `missing`
that it uses, so that the kernel checks it; the state holds the names visited. -/
partial def replayConstant (missing : Std.HashMap Name ConstantInfo) (name : Name) :
    StateT NameSet CoreM Unit := do
  if (← get).contains name then return
  let some info := missing[name]? | return
  let names := blockNames missing info
  modify fun visited => names.foldl (·.insert ·) visited
  for member in names do
    if let some memberInfo := missing[member]? then
      for used in memberInfo.getUsedConstantsAsSet.toList do
        replayConstant missing used
  if (← getEnv).contains name then return
  withOptions (Elab.async.set · false) (addDecl (← declarationOf missing info))

/-- How `fresh`, a constant of the certifying environment, differs from `imported`, the constant
of the bridge environment under its name: the universe parameters, the type, or the kind and
value (`Validation.sameCopy`, with the parameters and constructors of an inductive type), or the
value of a theorem when `proofs`; none when they are the same declaration. -/
def difference? (imported fresh : ConstantInfo) (proofs : Bool := true) : Option String :=
  if imported.levelParams != fresh.levelParams then some "the universe parameters differ"
  else if imported.type != fresh.type then some "the types differ"
  else if !sameCopy imported fresh then some "the kinds or the values differ"
  else if proofs && imported.value? (allowOpaque := true) != fresh.value? (allowOpaque := true) then
    some "the proofs differ"
  else none

/-- The constants of `closure` that `env` has under the same name with another declaration
(`difference?`, the proofs of theorems compared when `proofs`), the least name first, as one
reason; none when every constant of `closure` that `env` has is the same declaration there. -/
def disagreement? (env : Environment) (closure : Std.HashMap Name ConstantInfo)
    (proofs : Bool := true) : Option String :=
  let found := (closure.toArray.filterMap fun (name, fresh) =>
    (env.find? name).bind fun imported => (difference? imported fresh proofs).map (name, ·)).qsort
      fun left right => Name.lt left.1 right.1
  match found[0]? with
  | none => none
  | some (name, why) =>
      let origin := match importedFrom? env name with
        | some module => s!" (imported from {module})"
        | none => ""
      some s!"{found.size} of the {closure.size} constants of the certifying environment that \
        the certificates depend on are not the constants of the bridge environment under their \
        names, the first {name}{origin}: {why}"

/-- The constants among `names` that depend on an axiom other than `propext`, `Classical.choice`
and `Quot.sound`, with those axioms (`Tactic.Axioms.offenders`), as one reason; none when there
is none. -/
def axiomViolation? (names : Array Name) : CoreM (Option String) := do
  let found ← LeanCodegen.Tactic.Axioms.offenders names LeanCodegen.Tactic.Axioms.defaultAllowed
  if found.isEmpty then return none
  return some s!"bridge declarations depend on axioms outside [propext, Classical.choice, \
    Quot.sound]: {"; ".intercalate (found.toList.map fun (name, axioms) =>
      s!"{name}: {", ".intercalate (axioms.toList.map toString)}")}"

/-- The declarations that add the constants of `missing` again, each after those of `missing`
that it uses (the order of `replayConstant`); the state holds the names visited. -/
partial def declarationsOf (missing : Std.HashMap Name ConstantInfo) (name : Name) :
    StateT (NameSet × Array Declaration) CoreM Unit := do
  if (← get).1.contains name then return
  let some info := missing[name]? | return
  let names := blockNames missing info
  modify fun (visited, declarations) => (names.foldl (·.insert ·) visited, declarations)
  for member in names do
    if let some memberInfo := missing[member]? then
      for used in memberInfo.getUsedConstantsAsSet.toList do
        declarationsOf missing used
  let declaration ← declarationOf missing info
  modify fun (visited, declarations) => (visited, declarations.push declaration)

/-- The constants of `env` (the bridge environment) that the declarations `roots` reach, checked
against `target` (`moduleEnvironment`, with the module's `.olean`): from each constant, the
constants of its type and, unless it is a theorem that `target` has with the same type, of its
value (definition values, and the proofs of theorems that `target` lacks), with the other members,
constructors and recursors of an inductive block. A constant reached that `target` has must be
the same declaration there (`difference?` without the proofs): a theorem of `target` with the same
type stands for the fresh one, and its proof is not followed, since the module written imports the
`.olean`'s proof (whose axioms `run` checks again there) and a proof does not change the statement
it proves. The constants imported by `env` are not followed (`target` imports the same `.olean`
files). The constants reached that `target` lacks (the ones `transfer` adds) and the number of
constants reached that `target` has; or the first constant that differs, with the reason. -/
partial def reach (env target : Environment) (roots : List Name) :
    Except String (Std.HashMap Name ConstantInfo × Nat) :=
  visit roots {} {} 0
where
  visit : List Name → NameSet → Std.HashMap Name ConstantInfo → Nat →
      Except String (Std.HashMap Name ConstantInfo × Nat)
    | [], _, missing, compared => .ok (missing, compared)
    | name :: pending, seen, missing, compared =>
      if seen.contains name || (env.getModuleIdxFor? name).isSome then
        visit pending seen missing compared
      else
        let seen := seen.insert name
        match env.find? name with
        | none => visit pending seen missing compared
        | some fresh =>
          let related := match fresh with
            | .inductInfo type => type.all ++ type.ctors
            | .ctorInfo ctor => [ctor.induct]
            | .recInfo recursor => recursor.all
            | _ => []
          let used := fresh.getUsedConstantsAsSet.toList ++ related
          match target.find? name with
          | none => visit (used ++ pending) seen (missing.insert name fresh) compared
          | some imported =>
            match difference? imported fresh (proofs := false) with
            | some why =>
                let origin := match importedFrom? target name with
                  | some module => s!" (imported from {module})"
                  | none => ""
                .error s!"the constants that the bridge declarations reach are not all the \
                  constants of the .olean under their names, the first {name}{origin}: {why}"
            | none =>
                let next := match fresh with
                  | .thmInfo _ => fresh.type.getUsedConstants.toList
                  | _ => used
                visit (next ++ pending) seen missing (compared + 1)

/-- `target` (`moduleEnvironment`) with the constants `missing` of `env` (those that the bridge
declarations reach and `target` lacks, `reach`), added without the kernel: the kernel checked
each of them in `env` (`bridgeOne`), and every constant they use is imported by both
environments, is one of `missing`, or is the same declaration in `target` (`reach`; a theorem by
its type). Each goes with its docstring in `env` (those that `add` wrote), so that the module
has them. -/
def transfer (context : Context) (env target : Environment)
    (missing : Std.HashMap Name ConstantInfo) : IO (Except String Environment) := do
  try
    let (((), (_, declarations)), _) ← context.run env do
      (missing.keys.forM (declarationsOf missing ·)).run ({}, #[])
    let mut target := target
    for declaration in declarations do
      match target.addDeclCore 0 0 declaration none (doCheck := false) with
      | .ok next => target := next
      | .error _ => return .error s!"the declaration of {declaration.getNames} does not add to \
          the environment of the module"
      for name in declaration.getNames do
        if let some doc := docStringExt.find? env name then
          target := docStringExt.insert target name doc
    return .ok target
  catch error =>
    return .error (toString error)

/-- The bridge declarations of `request` in `env`: the kernel checks again the constants of
`closure` (those of the certifying environment that the request's certificates depend on) that
`env` lacks (`replayConstant`), `add` makes the declarations, and every constant `add` added is
checked against the axiom policy (`axiomViolation?`). The environment with them and what was
printed and proved, or why the request is refused. -/
def bridgeOne (context : Context) (env : Environment) (closure : Std.HashMap Name ConstantInfo)
    (request : Request) : IO (Except String (Environment × Added)) := do
  try
    let missing := closure.filter fun name _ => !env.contains name
    let started ← IO.monoMsNow
    let ((), env) ← context.run env do
      let ((), _) ← (missing.keys.forM (replayConstant missing ·)).run {}
    let replayed := s!"bridge environment of {request.function}: the kernel checked again \
      {missing.size} of the {closure.size} constants of the certifying environment its \
      certificates depend on ({(← IO.monoMsNow) - started} ms)"
    let ((added, violation?), env) ← context.run env do
      let added ← add request
      return (added, ← axiomViolation? added.roots)
    if let some violation := violation? then return .error violation
    return .ok (env, { added with
      lines := #[replayed] ++ added.lines.push s!"axiom check of {request.function}: \
        {added.roots.size} bridge declarations, all within [propext, Classical.choice, \
        Quot.sound]" })
  catch error =>
    return .error (toString error)

/-- `text` on one line: its lines trimmed and joined by spaces (a pretty-printed expression can
span several), so that each record of the log is one line. -/
def oneLine (text : String) : String :=
  " ".intercalate ((text.splitOn "\n").map (·.trimAscii.toString))

/-- Print the one line `certify --bridge: <error>; <module> is not written` on standard error and
give the exit code 1: a failure of a bridge run that writes no module `module` (`run`), or of
`invalidate` or `Certificate.invalidate` at the start of certify's `main` (their errors joined by
`; `). Standard output is flushed first, so that a log of both keeps every line
whole; `oneLine` joins the lines of the error (an error of the file system spans two). -/
def notWritten (module : Name) (error : String) : IO UInt32 := do
  (← IO.getStdout).flush
  IO.eprintln s!"certify --bridge: {oneLine error}; {module} is not written"
  return 1

/-- The entry of a bridged function at its point, as `entryAtPoint` added it: the values of
`f.codegen.bridge.pointArguments`, `pointResult` and `pointWord` (closed literals), which
`Certificate.emitEntries` writes into the function's entry certificate. -/
structure EntryPoint where
  /-- The function as `--bridge` names it (`Request.function`). -/
  function : Name
  /-- The scalar arguments of the entry at the point, a literal `List Scalar`. -/
  arguments : Expr
  /-- The scalar of the result at the point, a literal `Scalar`. -/
  result : Expr
  /-- The 32-bit word that the entry returns at the point, a literal `UInt32`. -/
  word : Expr

/-- The entry of the bridged function `function` in `env` (`EntryPoint`): the values of its
definitions `function.codegen.bridge.pointArguments`, `pointResult` and `pointWord`; `none` when
one is missing. -/
def entryPointOf? (env : Environment) (function : Name) : Option EntryPoint := do
  let b := function ++ `codegen ++ `bridge
  let value (suffix : Name) : Option Expr := (env.find? (b ++ suffix)).bind (·.value?)
  return { function, arguments := ← value `pointArguments, result := ← value `pointResult,
           word := ← value `pointWord }

/-- The entries at their points of the requests that the last `run` of this process bridged
(`entryPointOf?`), in the order of the requests: `run` empties it first and adds the entry of each
bridged request; certify's `runWith` reads it for `Certificate.emitEntries`. -/
initialize entryPoints : IO.Ref (Array EntryPoint) ← IO.mkRef #[]

/-- Make the bridge declarations of `requests` in `bridgeEnv` (`environment`), one request after
the other (`bridgeOne`, on the closure `closureOf request` of the certifying environment), and
write the declarations of the bridged requests as the module `moduleOf module` when every
request is bridged, as the partial module `moduleOf module false` when some request is refused,
and as none when every request is refused: publication is per request, a refused request leaves
out only its own declarations. The modules that an earlier run wrote are removed before (certify's
`main` calls `invalidate` before anything else), so a run that refuses every request, or a failure
below, leaves no bridge module at `outputPath directory module`, complete or partial; `run` itself
removes none (a removal here could remove the module of a concurrent run). The entry at the
point of each bridged request is recorded in `entryPoints`.
A request is refused, with its reason printed, when
`refusal? request` gives one (the function is not accepted), when a constant of its closure
disagrees with the bridge environment (`disagreement?`), when `bridgeOne` fails, or when a
constant that its bridge declarations reach is not the constant of the `.olean` of `module` under
its name (`writeEnv`, `moduleEnvironment`; `reach`: a theorem of the `.olean` with the same type
stands for the fresh one, and its proof is not followed); the environment stays as it was before
the request. The module is made from `writeEnv` with the constants that the bridge declarations
reach and the `.olean` lacks (`transfer`), checked against the axiom policy there too
(`axiomViolation?`: the proofs of the `.olean` are the ones it imports), and written by `publish`
(with `write`, to a temporary file renamed into place). The exit code: 0 when every request is
bridged and the module is written; 1 otherwise, with the partial module of the bridged requests
when at least one is bridged and the module is written, and no module otherwise. Each stage prints
a line when it is done: the check of each bridged request at the `.olean`, the summary, the
transfer and the axiom check of the module say that the module is not written yet; the lines
`wrote <module> to <path>` and `published: <functions> in <module>` come after the rename only.
A failure prints one line `certify --bridge: <error>; <module> is not written` on standard error
(`notWritten`). -/
def run (context : Context) (bridgeEnv writeEnv : Except String Environment)
    (closureOf : Request → Std.HashMap Name ConstantInfo) (refusal? : Request → Option String)
    (module : Name) (requests : Array Request) (directory : System.FilePath)
    (write : Environment → System.FilePath → IO Unit := fun env file => writeModule env file) :
    IO UInt32 := do
  entryPoints.set #[]
  let fail := notWritten (moduleOf module)
  if let .error error := bridgeEnv then return ← fail error
  let .ok env := bridgeEnv | return 1
  if let .error error := writeEnv then return ← fail error
  let .ok target := writeEnv | return 1
  let mut env := env
  let mut names := #[]
  let mut roots := #[]
  let mut missing : Std.HashMap Name ConstantInfo := {}
  let mut refused : Array Name := #[]
  let mut bridgedFunctions : Array Name := #[]
  for request in requests do
    let closure := closureOf request
    let outcome ← match refusal? request <|> disagreement? env closure with
      | some reason => pure (.error reason)
      | none => bridgeOne context env closure request
    let outcome := outcome.bind fun (next, added) =>
      match reach next target added.roots.toList with
      | .error why => .error s!"at the .olean of {module}: {why}"
      | .ok (lacking, compared) => .ok (next, added, lacking, compared)
    match outcome with
    | .error reason =>
        IO.println s!"bridge {request.function}: refused: {oneLine reason}"
        refused := refused.push request.function
    | .ok (next, added, lacking, compared) =>
        env := next
        added.lines.forM (IO.println <| oneLine ·)
        IO.println s!"check of {request.function} at the .olean of {module}: the bridge \
          declarations reach {compared} of its constants, each the same declaration there (a \
          theorem by its type), and {lacking.size} constants it lacks; checked, the module is not \
          written yet"
        bridgedFunctions := bridgedFunctions.push request.function
        if let some point := entryPointOf? next request.function then
          entryPoints.modify (·.push point)
        names := names ++ added.theorems
        roots := roots ++ added.roots
        missing := lacking.fold (fun missing name info => missing.insert name info) missing
  let bridged := requests.size - refused.size
  IO.println s!"bridge summary: {bridged} bridged, {refused.size} refused\
    {if refused.isEmpty then "" else s!" ({", ".intercalate (refused.toList.map toString)})"}; \
    each bridged request with the Rocq entry at the point; the module is not written yet"
  if bridged == 0 && !refused.isEmpty then
    return ← fail s!"{refused.size} of the {requests.size} requests refused"
  -- The module of a run that refuses a request is the partial one, at another path.
  let complete := refused.isEmpty
  let written := moduleOf module complete
  let target ← match ← transfer context env target missing with
    | .ok target => pure (target.setMainModule written)
    | .error error => return ← notWritten written error
  IO.println s!"bridge module: imports {module}, with the {missing.size} constants that the \
    bridge declarations reach and its .olean lacks (checked in the bridge environment by the \
    kernel); transferred, the module is not written yet"
  let (violation?, _) ← context.run target (axiomViolation? roots)
  if let some violation := violation? then
    return ← notWritten written s!"in the module written from the .olean of {module}: {violation}"
  IO.println s!"axiom check of {written}: {roots.size} bridge declarations, all within [propext, \
    Classical.choice, Quot.sound]; the module is not written yet"
  if let .error error ← publish target directory module write complete then
    return ← notWritten written error
  IO.println s!"wrote {written} to {outputPath directory module complete}"
  IO.println s!"bridge theorems: {" ".intercalate (names.toList.map toString)}"
  IO.println s!"published: {", ".intercalate (bridgedFunctions.toList.map toString)} in {written}"
  if complete then return 0
  (← IO.getStdout).flush
  IO.eprintln s!"certify --bridge: {refused.size} of the {requests.size} requests refused; \
    {written} is written with the {bridged} bridged ones"
  return 1

end LeanCodegenCertify.Bridge
