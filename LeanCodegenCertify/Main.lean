/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Domain
import LeanCodegenCertify.Blockers
import LeanCodegenCertify.Controlled
import LeanCodegenCertify.Certificate
import LeanCodegenCertify.Residual
import LeanCodegenCertify.TrustPolicy

/-!
# `lake exe certify`

`lake exe certify [--json] [--strict] [--timings] [--ground] [--blockers] [--auxiliaries]
[--bridge <f> <arguments>]... [--bridge-dir <Directory>] [--emit-certificate <Directory>]
[--package <Package>] <Module>`
elaborates
the source of the module `<Module>` (found under the working directory or `tests/`) with the
module's own imports, as a module of the Lake package `<Package>` when given, and otherwise of
the root package of the Lake manifest `lake-manifest.json` of the working directory, when there
is one (`manifestPackage?`; Lake elaborates a module of a package with the package set, which the
compiler's C symbol names depend on, and the `#guard_msgs` of a test that prints them), then
decides each function of the module: a function is
*certified* when the kernel checks the theorem `f.codegen.refines` generated
for its current recording (on the call route its `Computes` theorem `f.codegen.computes`, which is
not a refinement of the recorded LCNF body: the JSON report gives it the field
`"certificate": "computes"`, `Certified.kind`), and *not certified* otherwise, with the phase and
the reason. A function is certified only when the kernel checks again, in the environment of
the module's imports, the declarations of the module that the function and the constants of the
module named like its certificates depend on, the proofs of theorems included (`replayClosure`):
a declaration that the module adds without the kernel's check, as under
`set_option debug.skipKernelTC true`, cannot certify a function. A function whose decision reaches
a limit of Lean (`maxRecDepth`, `maxHeartbeats`: a runtime exception, which `try`/`catch` in
`CoreM` and `MetaM` does not catch, passed on by `Context.run` as `runtimeException?`) is not
certified in the phase `X (runtime exception)` with the exception's message in its reason and, with
`--blockers`, one blocker of the class `runtimeException` (`runtimeRejection`,
`withRuntimeException`); the other functions of the module keep their verdicts.

The record phase runs in the environment after certify's own compilation of the module
(`recordDeclaration`, `compileControlled`, below), the bridge phase in the module's environment
(`bridgeRecorded`), as does `constructorCounts`, which
reads the source types of the parameters, and the recording is added to a
second environment, which imports the module's imports and `Tactic.Codegen.Certify` and has
`<Module>` as its main module (`certifyingEnvironment`), where the kernel checks the certificate (`addRecorded`,
`certifyRecorded`). Certify imports this second environment once, after the module's imports and
before the first command of the module elaborates, so the .olean files it is read from are read
before any code of the module runs. The module therefore need not import the certifying
machinery, and the C file that the bridge compares with the recording is the module's own. Before
`certifyRecorded`, the definition of `f` and the constants it uses that the
second environment lacks are added to it, each checked by the kernel
(`missingDependencies`), since the statement of `f.codegen.total` names `f`; when `f` uses a
constant of the module under a name the second environment has for another constant, `f` is not
certified, since the copy of `f` would name the other constant, and `f.codegen.total` is
accepted only when the `f` of the second environment and the constants it uses agree with the
module's (`constantDisagreement`). Both checks are one comparison (`originDisagreement`): a
constant both import from the same module agrees, and so does the same declaration, whether a
copy made for an earlier function or, for a module of Init or Std that the second environment
imports itself, the constant it imports from the module;
the line of a function with `f.codegen.total` lists it after
`f.codegen.returns`, with its scope in brackets (`TotalScope.text`: the runtime interfaces and the
representations of the arguments and of the result), and its JSON object has the fields `total`,
`level3Scope` (`TotalScope.toJson`) and `totalReason`, and the field `returnsValue`: the name of
`f.codegen.returnsValue` (`Certified.returnsValue?`: at every argument, the result of the
function as the Lean definition applied, from `f.codegen.total`; printed on the line `returns the
Lean definition applied` of the plain report), or null. When the module
has constants named like those the certification of `f` adds (`certificateOwner?`:
`f.codegen.s` for every generated suffix `s`, `record`, `refines`, `returns`, `total` and
`residual` among them, and the callee constants of the call route), for example by
`certify_codegen f`, `record_codegen f` or by hand, `checkCertificate` accepts them only if
each is the constant generated afresh under its name (one that certify added, not a constant of
the module copied as a dependency, `decideFunction`), every constant they depend on agrees
with the generated constants and their axioms pass the audit; otherwise `f` is not certified.
Every definition and opaque constant of the module is listed as a function (one named
`codegen` or `A.codegen` too), except matchers and their splitters, auxiliary
recursors and `noConfusion` constructions, constants whose name is internal without its
private prefix and macro scopes and that have neither an impure LCNF declaration in the module nor
declaration ranges, which Lean records for the declarations of the source (`isReported`), and the constants that the certification of a function of the module generates
under their names, the same declarations (`sameCopy`; the sections shared among the functions of
the module up to the sharing, `sharedAgrees`): a private function (one without code
too), a function whose name starts with an underscore (one with `@[implemented_by]` or without
code too), one that a macro defines under a
hygienic name, an initialization function, named or not, and a definition named like a
certificate that certification does not generate are listed. A definition under a name that the
certification of its function generates, but a different declaration, and a constant named like a
certificate of a name that is not a function of the module, and that is not listed, get an
entry under their own name, not certified, so `--strict` fails on them too. A definition that
Lean declares under the anonymous name, as it does for a name that ends in `_hyg`, is not
certified: the certificates of a function are named after it.

The report ends with the trusted base: the axioms of the certifying theorems, of
the definitions and theorems of the module, certified or not, and of the `@[csimp]` theorems of
the module or whose replaced constants the module's definitions use, among the entries of the
environment after the last command, where certify compiles the module again (`moduleAxioms`), the
`@[csimp]` theorems of the module among those entries that are axioms, depend on an axiom other
than `propext`, `Classical.choice` and `Quot.sound` or that the kernel rejects when certify checks
them again (`untrustedCsimp`), the
external C functions the module's functions call, directly or through the
module's other functions (`calleesOf`), as `symbol (declaration)`, then the functions of `lean.h`
that their C calls, as `symbol (lean.h)`, read off the typed C of the transparent emitter
(`headerCallsOf`), and apart the functions of `lean.h` that only the module initializer for them
calls (`initializerExterns`) and the functions with `@[extern]` whose symbols are functions of
`lean.h` that the lowered C file defines by their table body, `UIntHeaderClight.definitions`
(`tableBodies`, `ToClight.headerBodies`; for a function with `@[extern]` itself, its symbol when
it is one of the table, `tableSymbols`), and the `dec` wrappers of the comparisons that the
lowered C file defines by their bodies (`natCompareBodies`, `ToClight.natCompareBodies`), whose
calls of the adapted `lean_is_scalar`, of the slow paths such as `lean_nat_big_eq` or
`lean_int_big_lt`, and for the `Int` orders of `lean_unbox` (through `lean_scalar_to_int`) are
among the external C functions (`natCompareExterns`), the `ofNat` conversions `lean_uint8_of_nat`
to `lean_usize_of_nat` and `lean_int8_of_nat` to `lean_isize_of_nat` and the `ofInt` conversions
`lean_int8_of_int` to `lean_isize_of_int` that the lowered C file defines by their bodies
(`ofNatBodies`, `ToClight.ofNatBodies`, `ToClight.intOfNatBodies`, `ToClight.ofIntBodies`, with
`lean_scalar_to_int64` for the `ofInt` conversions), whose calls of the adapted `lean_is_scalar`,
of `lean_unbox` and of the slow paths such as `lean_uint8_of_big_nat` and `lean_int8_of_big_int`
are among the external C functions (`ofNatExterns`), the `Int` arithmetic `lean_int_neg`,
`lean_int_add`, `lean_int_sub` and `lean_int_mul` and the conversions `lean_int8_to_int` to
`lean_int32_to_int` that the lowered C file defines by their bodies (`ofNatBodies`,
`ToClight.intArithBodies`, `ToClight.toIntBodies`, with `lean_scalar_to_int64` and
`lean_int64_to_int`),
whose calls of the adapted `lean_is_scalar`, of `lean_unbox`, of the slow paths such as
`lean_int_big_add` and of `lean_big_int64_to_int` are among the external C functions
(`ofNatExterns`),
and the internal helpers that the lowered
C file defines for the once cells of the module, the once reads `lean_obj_once`,
`lean_uint8_once` to `lean_usize_once`, `lean_float32_once` and `lean_float_once` (`onceBodies`,
`ToClight.onceDefinitions`, `lean.h` lines 3516-3584), whose cold paths alone call
`lean_obj_once_cold`, `lean_uint8_once_cold` to `lean_usize_once_cold`, `lean_float32_once_cold`
and `lean_float_once_cold`, which stay among the external C functions with that note;
the functions on
whose C the emitter fails,
whose calls of `lean.h` are then
not listed; and the functions of other modules they call, whose bodies are not followed; for a function with `@[implemented_by]`, which Lean's
compiler replaces with its implementation, those of the implementation
(`implementationCallees`).
The functions certified on the contract route of the validator (the fragment `contract`, whose
theorem is `EndToEnd.ContractCallRefines`, `EndToEnd.ContractOnceCallRefines` at once reads, or
`EndToEnd.ContractModuleCallRefines` for a module with members) are listed apart, with their
claim: level 1 under the contract scope, for the runtime
`EndToEnd.contractRuntime`, assuming the lean.h externals of
`Contract.layerRegistry` (`lean_unbox`, `lean_big_size_t_to_int`, `lean_nat_big_eq`,
`lean_nat_big_lt`, `lean_nat_big_le`, `lean_int_big_eq`, `lean_int_big_lt` and `lean_int_big_le`)
meet their contracts; those at once reads are listed again, under the premise that the once cells
read are warm.

A function whose residual `f.codegen.residual` certify leaves open (the validator route leaves
holes in its body, or the call route a callee whose derivation fails) is decided again when the
module closes that residual with `certify_codegen f by tac`: certify runs no tactic of the
module, but closes the residual it generates with the proof the module's command left in its
certificates (`moduleResidualProof?`, `closeWithModuleProof`). That proof must have the type of
the generated residual, the constants of the module it uses are compared with the generated
certificates or copied, each checked by the kernel (`copyProofDependencies`), and the kernel
checks the proof again in the theorem the residual closes, whose axioms pass the audit.

certify accepts compiler data only from its own compilation of the module (`compileControlled`).
After the last command, Lean's compiler of certify's
binary, with its built-in passes and constant folders, compiles again the declarations that each
call of Lean's compiler through `Lean.compileDeclsRef` received while the module elaborated, in the
order the calls began, a call nested in another left to it (`recordingCompiler`), in the
environment after the last command, whose constants and attributes are the module's final ones
(each call under those of their `@[csimp]` entries, reducibility statuses, specialization tags and
cache entries that were in force where it began, `callEnvironment`), with the compiler data of the
module's imports alone (`withImportedCompilerData`, `withBuiltinCompiler`).
certify records each function in the environment after this compilation,
and certifies it only when each impure LCNF declaration that this recording reads, its own and
those of the declarations of the module its code uses, is the module's impure LCNF declaration
under that name, compared by `==`, structurally (`moduleDifference?`, phase R, the reason saying
`is not the one that certify compiles from the module's final definitions`); the bridge then
checks the recording against the module's environment: its preparation, its answers to the
emitter's queries and the C of its real emitter (`bridgeRecorded`). Compiler data that a command
wrote, or that a compilation in another environment or of other definitions computed, is never
read: a declaration compiled under local or scoped `@[csimp]` entries or attributes that the module
removed or added later, by `Lean.Compiler.LCNF.main` itself, with a pass whose code was replaced,
or in another environment, or written by a command, is certified only when it is the declaration
that certify's compilation produces. A function that the module's environment
records and certify's compilation does not is not certified either
(`ControlledCompilation.failure`). Neither is a function whose recording has, under the name of
a constant of the module, its own name included, a declaration that is not the compilation of that
constant's definition by the call of certify's compilation that received it, as Lean's compiler
stores the reduced declaration of `victim` under `victim._redArg` whatever constant has that name
(`Origin.own`, the reason saying `is not known to be the compilation of the definition of the
constant`), or the declaration of a constant
of an imported module that the module compiled again.
Neither is any function of the module that Lean's compiler compiled when a call of the compiler,
while the module elaborated, ran with passes other than Lean's built-in ones
(`passesCustomized?`; the reason starts with `compiler passes customized`).
The code of the module and of its imports runs in certify's process, and the check assumes that it
leaves certify's own code as it is; the second line of the plain report says so
(`threatModelLine`, `docs/TRUST.md`, "Untrusted modules").

The output is one line per function, in name order, or a JSON object with
`--json`. The plain output prints names by `nameText`, different for different names and on one
line, and the reasons with control characters escaped (`printable`); the JSON object of a name
has the list of its components too (`nameComponents`). The line and the JSON object of a function
list the `@[csimp]` theorems of the module in force where certify compiled it again: those of the
environment after the last command that were in force where the module's call of Lean's compiler
began (`csimpAtCall`). A function the validator route leaves with holes in the
witness of its body is not certified in the phase `G (residual)`; its line ends with the
statement of `f.codegen.residual`, and its JSON object has the field
`residual` with the name, the statement, the witness and the first node of each
body under a hole. With `--timings`, each function that the record phase accepts also
gets the number of nodes of its impure LCNF body and the cost of every step
(`StepCost`): wall-clock milliseconds, heartbeats, the kernel's share of both,
and the size of the declarations the step adds; in the plain output as a line
`costs: ...` after the function's line, in JSON as the fields `nodes` and
`costs`; and the standard error gets a line `certify: elaborated <Module> in <ms> ms` after
the elaboration of the module, followed by a line `certify: compiled <Module> again from its final
definitions in <ms> ms` with the time of `compileControlled`, and a line
`certify: <f> in <ms> ms` after each function, as they finish, so that a run stopped by a time limit
shows where its time went. Without it the output does not depend on timings, so it can be compared
with expected copies.

With `--ground`, certify decides the functions with the option `codegen.ground` set, under which
phase S runs the ground route on a simple ground declaration without `[init]`
(`groundRejection`), and each function gets what the route says of it (`groundStatus`): in JSON
the field `"ground": {"status": <status>, "reason": <reason>}`, and in the plain output the line
`  ground: <status>: <reason>` after the function's line. The status is `checked` when the route
checks `f.codegen.ground` with the kernel, `exists` when the environment where certify decides
`f` has `f.codegen.ground`, `failed` when the route fails, each with the sentence of the reason that says so, and `notRun`
for a function on which the route does not run.

The report states its trust policy after the trusted base (`TrustPolicy`): the names of the
trusted base beyond `propext`, `Classical.choice` and `Quot.sound`, the other trusted axioms and
the trusted `@[csimp]` theorems of the module, in JSON as the field
`"trustPolicy": {"standardOnly": <bool>, "extra": [<names>]}` and in the plain output as the line
`trust policy: ...`. The exit code is 2 when the module does not elaborate; otherwise 0, or, with
`--strict`, 1 when some function the report lists is not certified or some name of the trust
policy's `extra` is not admitted by an argument `--allow-axiom <name>` (repeatable; the name as
`toString` or `nameText` prints it). An `--allow-axiom` argument that admits none of `extra` gets a
line on the standard error.

With `--blockers`, a diagnostic that no verdict reads (`Blockers`), the JSON object of each
function gets the field `blockers`: the nodes of its impure LCNF body, and of the bodies of the
declarations of the module that the module route would take as its members, that the module route
has no case for, each as `{"body": <declaration>, "class": <class>, "node": <text>}`
(`Blockers.blockers?`), or `null` when the module has no impure LCNF body of the function. When
the claim of the ground route at the initial memory of the program fails and the function is
certified by the claim from every caller world that places its statics
(`Certified.groundFallback?`), `blockers` gets the object
`{"body": <function>, "class": "groundInitial", "node": <error>}` with the first 600 characters of
the error (`withGroundFallback`), so that a fallback is never silent. The report gets the array
`auxiliaries`, one object for each body of the module that the compiler made
(`Blockers.auxiliaryNames`), outside `functions`: its name, its status and its blockers. The status
is `not run` unless `--auxiliaries` is given; then it is the verdict that certify's routes give the
body (`decideFunction`, in an environment that the report does not use further), and `not run` for
a boxed entry, which is not decided (`Blockers.decided`), and when the decision throws. These
decisions can take longer than the decisions of the module's functions themselves, so `--blockers`
does not imply `--auxiliaries`. Under `--timings`, the standard error
gets `certify: auxiliaries of <Module> in <ms> ms`. Without `--blockers` the report has neither
field; the text report is the same with and without it.

After the report, each `--bridge <f> <arguments>` states and proves, from the total
`f.codegen.total` this run generated, the run of the entry program that calls `f` at every
argument `a` to the word of `f a` (`LeanCodegenCertify.entry_runs_of_total`, and
`entry_runs_of_value_total` for a tagged `Nat` result), with `<arguments>` the scalar arguments of
one call, the point at which the Rocq side evaluates `entry_check`. It works in an environment
imported with the certifying environment that does not import the module, and writes the result as
a module (`LeanCodegenCertify.Bridge`). A request for a function without a total at every runtime
interface with scalar arguments and a scalar or tagged `Nat` result is refused with the reason
(`bridgeRefusal?`). The module of an earlier run is removed first (when the removal or the lock of
`<Directory>/.lock` fails, as in a read-only bridge directory without it, certify stops there,
before any check, with exit 1 and the line `certify --bridge: <error>; BridgeCertify.<tag> is not
written`); the module is then written with the bridged requests alone (publication is per
request), and with no bridged request no module is written. A request that is refused or fails
makes the exit code 1.

With `--emit-certificate <Directory>`, before the bridge, certify writes for each `--bridge`
request the equations that the certificates of `f` this run generated prove by `Eq.refl` (the
kernel checks of its route: `Closing.Input.check` on the fragment routes, `BodyModule.validate` on
the validator routes, and the others), the arguments of each as closed terms and the theorem that
the kernel accepts it, with the route of the verdict, with its manifest `<tag>.json`, to
`<Directory>/<tag>.lean`, published only when the run exits 0 and a fresh consumer elaborates it
(`LeanCodegenCertify.Certificate`); a request whose file is not written makes the exit code 1.
The certificates, entry certificates and manifests of the requests that an earlier run left in
`<Directory>` are removed first, with the module of the bridge, each removal tried whether or not
the other succeeds; when this one or the lock of `<Directory>/.lock` fails (a read-only directory
without it), certify stops before any check with the same one line and exit 1.
-/

open Lean Elab
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic.Codegen

namespace LeanCodegenCertify

/-- The options of a run. -/
structure Arguments where
  json : Bool := false
  strict : Bool := false
  timings : Bool := false
  package? : Option String := none
  module : Name := .anonymous
  /-- The names that `--allow-axiom` admits beyond the standard axioms (`TrustPolicy`). -/
  allowed : Array String := #[]
  /-- Whether the functions are decided with the option `codegen.ground` set (`--ground`). -/
  ground : Bool := false
  /-- Whether the JSON report has the blockers of the module route and the auxiliaries
  (`--blockers`). -/
  blockers : Bool := false
  /-- Whether, with `--blockers`, the auxiliaries are decided by certify's routes
  (`--auxiliaries`). -/
  auxiliaries : Bool := false
  /-- The calls whose entry runs `--bridge <f> <arguments>` states (`Bridge`). -/
  bridge : Array Bridge.Request := #[]
  /-- The directory `--bridge` writes its module to (`--bridge-dir`). -/
  bridgeDirectory : System.FilePath := "build/bridge/certify"

/-- Read the command line. -/
def parseArguments : List String → Arguments → Option Arguments
  | [], parsed => if parsed.module.isAnonymous then none else some parsed
  | "--json" :: rest, parsed => parseArguments rest { parsed with json := true }
  | "--strict" :: rest, parsed => parseArguments rest { parsed with strict := true }
  | "--timings" :: rest, parsed => parseArguments rest { parsed with timings := true }
  | "--ground" :: rest, parsed => parseArguments rest { parsed with ground := true }
  | "--blockers" :: rest, parsed => parseArguments rest { parsed with blockers := true }
  | "--auxiliaries" :: rest, parsed => parseArguments rest { parsed with auxiliaries := true }
  | "--package" :: package :: rest, parsed =>
      parseArguments rest { parsed with package? := some package }
  | "--allow-axiom" :: name :: rest, parsed =>
      parseArguments rest { parsed with allowed := parsed.allowed.push name }
  | "--bridge" :: function :: literals :: rest, parsed => do
      let request ← Bridge.Request.parse? function literals
      parseArguments rest { parsed with bridge := parsed.bridge.push request }
  | "--bridge-dir" :: directory :: rest, parsed =>
      parseArguments rest { parsed with bridgeDirectory := directory }
  | name :: rest, parsed =>
      if parsed.module.isAnonymous && !name.startsWith "-" then
        parseArguments rest { parsed with module := name.toName }
      else none

/--
Whether `name` is a function of the module that the report lists, unless it is a constant that
the certification of a function generates (see `run`): a definition or an opaque constant that
is not a matcher, the splitter of a matcher, an
auxiliary recursor or a `noConfusion` construction, and either has a name that is not
internal once its private prefix and macro scopes are erased, or has an impure LCNF
declaration in the module, so that its C code is in the module's C file, or has declaration
ranges, which Lean records for the declarations of the source and not for the constants that
elaboration generates: a private function
(a noncomputable one too), a function whose name starts with an underscore (one with
`@[implemented_by]` or a noncomputable one too), a function a macro
defines under a hygienic name and an initialization function, named or not, are listed, but not
the internal constants that elaboration adds without code, such as `f._sunfold` or the splitter
of a matcher of another module. The origin decides, not the spelling of the name.
-/
def isReported (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
    (!(privateToUserName name).eraseMacroScopes.isInternal ||
      ((Compiler.LCNF.impureExt.getState env).find? name).isSome ||
      (declRangeExt.find? env name).isSome) &&
    !(Meta.isMatcherCore env name) && !isAuxRecursor env name && !isNoConfusion env name &&
    !(match privateToUserName name with
      | .str matcher "splitter" => Meta.isMatcherCore env matcher
      | _ => false) &&
    match info with
    | .defnInfo _ | .opaqueInfo _ => true
    | _ => false

/--
Whether the report prints the character `c` escaped: a control character (C0, delete and C1), a
line or paragraph separator, a mark, embedding or isolate of the bidirectional algorithm, or the
byte order mark, any of which could make a name or a text look like other lines of the report.
-/
def isUnprintable (c : Char) : Bool :=
  c.val < 0x20 || (0x7f ≤ c.val && c.val < 0xa0) || c.val == 0x2028 || c.val == 0x2029 ||
    c.val == 0x200e || c.val == 0x200f || (0x202a ≤ c.val && c.val ≤ 0x202e) ||
    (0x2066 ≤ c.val && c.val ≤ 0x2069) || c.val == 0xfeff

/-- The character `c` as the report prints it: `\u{h}`, `h` its code point in hexadecimal, when
`isUnprintable c`, and `c` otherwise. -/
def charText (c : Char) : String :=
  if isUnprintable c then "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}" else c.toString

/-- The text `text` with each character escaped as `charText` does. -/
def printable (text : String) : String :=
  text.foldl (fun acc c => acc ++ charText c) ""

/-- Whether the name component `s` is an identifier: an identifier start followed by identifier
characters, none of which is `.`, `«`, `»` or a character that `isUnprintable` accepts. -/
def isPlainComponent (s : String) : Bool :=
  match s.toList with
  | c :: rest => isIdFirst c && rest.all isIdRest
  | [] => false

/--
The name `name` as the report prints it, different for different names: its components separated
by `.`, a number in decimal, a string as it is when `isPlainComponent` accepts it and otherwise
between `«` and `»`, with `\` and `»` preceded by `\` and the characters that `isUnprintable`
accepts written as `charText` does; the anonymous name as `[anonymous]`. `Name.toString` prints
the names with macro scopes, the inaccessible names and those whose first component starts with
`#` or `?` without `«»`, so that `«#a».b` and `«#a.b»` both print as `#a.b`.
-/
def nameText : Name → String
  | .anonymous => "[anonymous]"
  | name => ".".intercalate <| name.components.map fun
      | .num _ n => toString n
      | .str _ s =>
          if isPlainComponent s then s else
          "«" ++ s.foldl (fun acc c =>
            acc ++ if c == '\\' || c == '»' then "\\" ++ c.toString else charText c) "" ++ "»"
      | .anonymous => ""

/-- The components of `name` in JSON, a string component as a string and a number as a number. -/
def nameComponents (name : Name) : Json :=
  Json.arr <| name.components.toArray.map fun
    | .num _ n => toJson n
    | .str _ s => toJson s
    | .anonymous => Json.null

/-- The order of the report: by `Name.toString`, and by `nameText` between names that print the
same. -/
def nameLt (left right : Name) : Bool :=
  left.toString < right.toString ||
    (left.toString == right.toString && nameText left < nameText right)

/-- What the ground route says of a function: its status and the sentence of the reason. -/
structure GroundStatus where
  /-- `checked`, `exists`, `failed` or `notRun`. -/
  status : String
  /-- The sentence of the reason that gives the status. -/
  reason : String

/--
What the ground route (`groundRejection`, run with the option `codegen.ground`) says of the
function `name` with the verdict `verdict`, read off the sentence that it adds to the reason of
phase S: `checked` from `the ground route checks ...`, `exists` from `name.codegen.ground exists:
...`, `failed` from `the ground route fails: ...`, each with that sentence up to the end of the
reason (the first of them in the reason when there are several); and `notRun` when the reason has
none of them or the function is certified.
-/
def groundStatus (name : Name) (verdict : Verdict) : GroundStatus :=
  let notRun : GroundStatus := { status := "notRun", reason := "the ground route does not run on \
    the function: it runs in phase S on a simple ground declaration without [init] only" }
  match verdict with
  | .certified _ => notRun
  | .rejected rejection =>
      let sentences := [("exists", s!"{name ++ `codegen ++ `ground} exists: "),
        ("checked", "the ground route checks "), ("failed", "the ground route fails: ")]
      let found := sentences.filterMap fun (status, start) =>
        match rejection.reason.splitOn ("; " ++ start) with
        | before :: rest@(_ :: _) =>
            some (before.length, { status, reason := start ++ ("; " ++ start).intercalate rest })
        | _ => none
      match found.foldl (init := none) fun first? next =>
          match first? with
          | some first => if next.1 < first.1 then some next else first?
          | none => some next with
      | some (_, ground) => ground
      | none => notRun

/-- The verdict of one function, with its name and the functions its code calls. -/
structure Entry where
  name : Name
  verdict : Verdict
  /-- The external C functions the code calls, as `symbol (declaration)`, except those of
  `tableBodies`, `natCompareBodies` and `ofNatBodies`, then the external functions that the
  bodies of `natCompareBodies` call (`natCompareExterns`) and those that the bodies of
  `ofNatBodies` call (`ofNatExterns`), then the functions of `lean.h` the C of its
  function section calls, as `symbol (lean.h)` (`headerCallsOf`), with the cold paths such as
  `lean_obj_once_cold` in place of `onceBodies` (`HeaderCalls.onceDependencies`). -/
  externs : Array String
  /-- The functions of `lean.h` that only the module initializer for the function calls, as
  `symbol (lean.h)`, those of `externs` left out (`headerCallsOf`). -/
  initializerExterns : Array String := #[]
  /-- The functions with `@[extern]` that the code calls whose symbols are functions of `lean.h`
  that the lowered C file defines by their table body (`HeaderCalls.tableBodies`), as
  `symbol (declaration)`, and for a function with `@[extern]`, its symbol when it is one of
  `tableSymbols`, whose body each lowered unit that calls it defines; `externs` leaves them out. -/
  tableBodies : Array String := #[]
  /-- The functions with `@[extern]` that the code calls whose symbols are `dec` wrappers of the
  `Nat` comparisons that the lowered C file defines by their bodies
  (`HeaderCalls.natCompareBodies`), as `symbol (declaration)`; `externs` leaves them out and
  lists the functions their bodies call (`natCompareExterns`). -/
  natCompareBodies : Array String := #[]
  /-- The functions with `@[extern]` that the code calls whose symbols are the `ofNat` and `ofInt`
  conversions of `lean.h` (`lean_uint8_of_nat` to `lean_usize_of_nat`, `lean_int8_of_nat` to
  `lean_isize_of_nat` and `lean_int8_of_int` to `lean_isize_of_int`), `lean_nat_to_int` or the
  `Int` arithmetic (`lean_int_neg`, `lean_int_add`, `lean_int_sub`, `lean_int_mul`) that the
  lowered C file defines by their bodies (`HeaderCalls.ofNatBodies`), as `symbol (declaration)`;
  `externs` leaves them out and lists the functions their bodies call (`ofNatExterns`). -/
  ofNatBodies : Array String := #[]
  /-- The functions of `lean.h` that the C of the function calls and that the lowered C file
  defines as internal helpers for the once cells of the unit (`HeaderCalls.onceBodies`,
  `ToClight.onceDefinitions`), as `symbol (lean.h)`: `lean_obj_once`, `lean_uint8_once` to
  `lean_usize_once`, `lean_float32_once` and `lean_float_once`; `externs` leaves them out and
  lists the functions their bodies call on the cold path, such as `lean_obj_once_cold`
  (`HeaderCalls.onceDependencies`). -/
  onceBodies : Array String := #[]
  /-- The functions of `externs` that only the cold paths of `onceBodies` call
  (`HeaderCalls.onceDependencies`), such as `lean_obj_once_cold`, as `symbol (lean.h)`. -/
  coldPathExterns : Array String := #[]
  /-- Why the transparent emitter does not print the C of the function, when it does not: the
  functions of `lean.h` it calls are not listed. -/
  unlisted? : Option String := none
  /-- The functions of other modules the code calls that are not external. -/
  others : Array Name
  /-- The `@[csimp]` theorems of the module whose entries certify's compilation applied where it
  compiled the function (`ControlledCompilation.csimp`). -/
  csimp : Array Name := #[]
  /-- What the ground route says of the function, with `--ground` (`groundStatus`). -/
  ground? : Option GroundStatus := none
  /-- The premises of the claim of a certified function (`claimPremises`), none for a function
  that is not certified; the JSON report has them only when there are any. -/
  premises : Array String := #[]
  /-- The domains of the source steps of the externs that the code of a certified function calls
  (`Tactic.Header.stepDomains`), none for a function that is not certified: the source model has
  no step of the extern outside its domain, so the claim says nothing about the runs that call it
  there, such as the premise `n.toNat < smallNatBound lean64` of `USize.toNat`. They
  are not premises of the claim's statement; the plain report prints each as a line
  `  domain: ...` under the function, and the JSON report has them in the field `domains` when
  there are any. -/
  domains : Array String := #[]
  /-- The runtime scope of the claim of a certified function (`claimScope`), empty for a function
  that is not certified; the JSON report has it in the field `level1Scope`. -/
  level1Scope : String := ""
  /-- The cold claim of a certified function of the once route, `f.codegen.refines_cold`, with the
  premises of its statement (`claimCold?`), none otherwise; the JSON report has it in the field
  `coldClaim`. -/
  coldClaim? : Option (Name × Array String) := none
  /-- With `--blockers`, the JSON of the blockers of the module route (`Blockers.blockersJson`). -/
  blockers? : Option Json := none

/-- Why `--bridge` refuses a request for `function`, given the entries of this run: none when the
entry of `function` (under its name or, for a private declaration, its name without the private
prefix) is certified with the total `function.codegen.total` at every runtime interface with scalar
arguments and a scalar or tagged `Nat` result (its `TotalScope`: the output `.scalar` or
`.taggedNat`, the word `lean_box(n)` of a `Nat` below `2 ^ 63`), under no premise, and the
transparent emitter prints its C; otherwise the reason: no entry (not decided by this run), a
rejected verdict with its phase and reason, no total (with the verdict's reason, `totalReason?`), a
total of another scope (at a runtime interface of the program, or with arguments or a result in
memory, whose run the entry program of the bridge does not state), the premises of its claim, or
the unlisted calls of `lean.h`. `Bridge.add` also refuses a total whose statement is the premise
`total` neither of `entry_runs_of_total` nor of `entry_runs_of_value_total`
(`Bridge.totalForm`). -/
def bridgeRefusal? (entries : Array Entry) (function : Name) : Option String :=
  let named (entry : Entry) := entry.name == function || privateToUserName entry.name == function
  let total := function ++ `codegen ++ `total
  match entries.find? named with
  | none => some s!"{function} is not a function that this run of certify decided"
  | some entry => match entry.verdict with
    | .rejected rejection =>
        some s!"{function} is not certified: {rejection.phase}: {rejection.reason}"
    | .certified certified =>
        match certified.total?, certified.totalScope? with
        | some _, some scope =>
          if !(scope.runtime matches .every) || scope.inputs.any (· != .scalar) ||
              !(scope.output == .scalar || scope.output == .taggedNat) then
            some s!"{function} has the total {total} at {scope.text}, not at every runtime \
              interface with scalar arguments and a scalar or tagged Nat result"
          else if !entry.premises.isEmpty then
            some s!"{function} is certified under the premises \
              {", ".intercalate entry.premises.toList}"
          else entry.unlisted?.map fun reason =>
            s!"{function} is certified, but the transparent emitter does not print its C: {reason}"
        | _, _ => some s!"{function} is certified without the total {total}\
            {match certified.totalReason? with | some reason => s!": {reason}" | none => ""}"

/-- The blockers `blockers` of the function `name` with the verdict `verdict`, and after them, when
the claim of the ground route falls back to `EndToEnd.GroundCallRefines`
(`Certified.groundFallback?`), one more of the class `groundInitial` whose node is the error of the
claim at the initial memory of the program, so that no fallback is silent. -/
def withGroundFallback (name : Name) (verdict : Verdict) (blockers : Json) : Json :=
  match verdict with
  | .certified { groundFallback? := some reason, .. } =>
      let fallback := Json.mkObj [("body", toString name), ("class", "groundInitial"),
        ("node", reason)]
      match blockers with
      | .arr items => .arr (items.push fallback)
      | _ => .arr #[fallback]
  | _ => blockers

/-- The phase of a function whose decision raised a runtime exception (`runtimeException?`). -/
def runtimePhase : String := "X (runtime exception)"

/-- The first words of the reason of `runtimeRejection name`. -/
def runtimeReasonHead (name : Name) : String :=
  s!"certify reached a limit of Lean while it decided {name}, a runtime exception, which it \
    catches for each function, so that the module's other functions keep their verdicts: "

/-- The rejection of the function `name` whose decision (`decideFunction`) raised the runtime
exception `message` (so that a `maxRecDepth` exception does not end the run and lose the report of
the module): not certified in the phase `runtimePhase`, with `message` in its reason. -/
def runtimeRejection (name : Name) (message : String) : Rejection :=
  { phase := runtimePhase, reason := runtimeReasonHead name ++ message }

/-- The blockers `blockers` of the function `name` with the verdict `verdict`, and after them, when
its decision raised a runtime exception (`runtimeRejection`), one more of the class
`runtimeException` whose node is the first line of the exception's message, so that the report
of blockers names it. -/
def withRuntimeException (name : Name) (verdict : Verdict) (blockers : Json) : Json :=
  match verdict with
  | .rejected { phase, reason, .. } =>
      match (reason.dropPrefix? (runtimeReasonHead name)).map (·.toString) with
      | some message =>
          if phase != runtimePhase then blockers else
          let item := Json.mkObj [("body", toString name), ("class", "runtimeException"),
            ("node", (message.splitOn "\n").headD message)]
          match blockers with
          | .arr items => .arr (items.push item)
          | _ => .arr #[item]
      | none => blockers
  | _ => blockers

/--
One line of the plain report: the names as `nameText` prints them, the reason on one line with the
characters that `isUnprintable` accepts escaped (`printable`), the first line of the error of a
failed attempt at the return theorem (`Certified.returnsReason?`, so that no failure is silent),
and, after the `@[csimp]` theorems of the module active while the function was compiled, when
there are some.
-/
def Entry.line (entry : Entry) : String :=
  let csimp := if entry.csimp.isEmpty then "" else
    s!" (compiled under @[csimp] {", ".intercalate (entry.csimp.toList.map nameText)})"
  let name := nameText entry.name
  match entry.verdict with
  | .certified certified =>
      let returnsAtCalls := match certified.returnsAtCalls? with
        | some returnsAtCalls => s!", {nameText returnsAtCalls}"
        | none => ""
      -- a failed attempt at `f.codegen.returns` (or `f.codegen.returnsAtCalls`), its first line
      let failure := match certified.returnsReason? with
        | some reason =>
          let first := ((reason.splitOn "\n").headD "").trimAscii.toString
          s!" (return theorem failed: {printable first})"
        | none => ""
      s!"certified {name}: {nameText certified.refines}\
        {match certified.returns? with | some returns => s!", {nameText returns}" | none => ""}\
        {match certified.total? with | some total => s!", {nameText total}" | none => ""}\
        {match certified.totalScope? with | some scope => s!" [{scope.text}]" | none => ""}\
        {returnsAtCalls} \
        (fragment {certified.fragment}){failure}{csimp}"
  | .rejected rejection =>
      match (rejection.reason.splitOn "\n").map (printable ·.trimAscii.toString) with
      | [] => s!"not certified {name}: {rejection.phase}{csimp}"
      | first :: rest =>
          s!"not certified {name}: {rejection.phase}: {first}\
            {if rest.isEmpty then "" else " " ++ "; ".intercalate rest}{csimp}"

/-- The term `e` of a premise in short, under the binder names `names` of the statement
(innermost first), to the depth `depth`: a name literal as the name, a string literal quoted, a
numeral, a bound variable as its binder name, `Eq` as `a = b`, the application of a constant as the
last component of its name with its explicit arguments (the last component alone when it has
none), a constant alone as its name, and `_` past the depth or for any other term; parenthesized
when `argument` and an application with arguments shown. -/
partial def premiseTermText (env : Environment) (names : List Name) (depth : Nat)
    (argument : Bool) (e : Expr) : String :=
  let e := e.consumeMData
  let paren (text : String) := if argument then s!"({text})" else text
  let rec explicit : Expr → List Bool
    | .forallE _ _ body info => info.isExplicit :: explicit body
    | _ => []
  if let some name := e.name? then name.toString else
  match e.getAppFn.consumeMData, e.getAppArgs with
  | .bvar index, args =>
      let head := (names[index]?.map toString).getD "_"
      if args.isEmpty then head
      else paren (" ".intercalate
        (head :: (args.map (premiseTermText env names depth true)).toList))
  | .const ``Eq _, #[_, lhs, rhs] =>
      paren s!"{premiseTermText env names depth false lhs} = \
        {premiseTermText env names depth false rhs}"
  | .const head _, args =>
      if args.isEmpty then head.toString
      else if depth == 0 then "_"
      else
        let mask := ((env.find? head).map (explicit ·.type)).getD []
        let shown := (args.toList.zipIdx.filter fun (_, index) => mask[index]?.getD true).map (·.1)
        let last := match head with
          | .str _ last => last
          | _ => head.toString
        if shown.isEmpty then last
        else
          paren (" ".intercalate (last :: shown.map (premiseTermText env names (depth - 1) true)))
  | .lit (.strVal text), #[] => text.quote
  | .lit (.natVal n), #[] => toString n
  | _, _ => "_"

/-- The premises of the cold claim of the once route whose statement is `type`
(`Tactic.Codegen.Once.refinesColdClaim`), read off the statement: the premise
`OnceStatics.ColdOrWarm caller` of its conclusion `OnceColdCallRefines` (the caller world holds
each once cell read cold or warm), then each hypothesis of the statement that no later part of it
depends on, as its binder name and its statement in short (`premiseTermText`, to depth 4). For
the statement of certify these are, at each read of a closed term `c` (the binder names numbered
from 1 when there are two reads or more), `typed: GeneratedValueType (value c) τ` (the value has
the IR type of the read), `initDefined: lookup … = some (function (internal initFunction))` (the
lowered program defines the initializer of `c` as `initFunction`) and `initRefines:
OnceInitRefines program initFunction (value c)`; the value map `value` and the
functions `initFunction` are the variables of the claim. -/
def coldClaimPremises (env : Environment) (type : Expr) : Array String := Id.run do
  let mut premises := #["OnceStatics.ColdOrWarm caller"]
  let mut names : List Name := []
  let mut type := type.consumeMData
  repeat
    match type with
    | .forallE name domain body _ =>
        if !body.hasLooseBVar 0 then
          premises := premises.push s!"{name}: {premiseTermText env names 4 false domain}"
        names := name :: names
        type := body.consumeMData
    | _ => break
  return premises

/-- The JSON of the cost of a step; heartbeats in thousands. -/
def _root_.LeanCodegen.Tactic.Codegen.StepCost.json (cost : StepCost) : Json :=
  Json.mkObj [("step", cost.step), ("milliseconds", cost.milliseconds),
    ("heartbeats", cost.heartbeats), ("kernelMilliseconds", cost.kernel.milliseconds),
    ("kernelHeartbeats", cost.kernel.heartbeats), ("size", cost.size)]

/-- The JSON of one function, with the costs of its steps when `timings`. -/
def Entry.json (timings : Bool) (entry : Entry) : Json :=
  let calls : List (String × Json) := [("externs", toJson entry.externs),
    ("initializerExterns", toJson entry.initializerExterns),
    ("tableBodies", toJson entry.tableBodies)] ++
    (if entry.natCompareBodies.isEmpty then []
      else [("natCompareBodies", toJson entry.natCompareBodies)]) ++
    (if entry.ofNatBodies.isEmpty then []
      else [("ofNatBodies", toJson entry.ofNatBodies)]) ++
    (if entry.onceBodies.isEmpty then []
      else [("onceBodies", toJson entry.onceBodies),
        ("coldPathExterns", toJson entry.coldPathExterns)]) ++
    [("otherModuleCalls", toJson (entry.others.map toString)),
    ("csimp", toJson (entry.csimp.map toString))] ++
    (if entry.premises.isEmpty then [] else [("premises", toJson entry.premises)]) ++
    (if entry.domains.isEmpty then [] else [("domains", toJson entry.domains)]) ++
    (entry.coldClaim?.map fun (cold, premises) => ("coldClaim",
      Json.mkObj [("theorem", toJson cold.toString), ("premises", toJson premises)])).toList ++
    (entry.unlisted?.map fun reason => ("headerCallsUnlisted", toJson reason)).toList ++
    (entry.ground?.map fun ground => ("ground", Json.mkObj [("status", ground.status),
      ("reason", ground.reason)])).toList ++
    (entry.blockers?.map fun blockers => ("blockers", blockers)).toList
  match entry.verdict with
  | .certified certified =>
      let costs : List (String × Json) := if timings then
          [("nodes", certified.nodes),
            ("costs", Json.arr ((#[StepCost.total certified.costs] ++ certified.costs).map
              StepCost.json))]
        else []
      let fields : List (String × Json) := [("name", toString entry.name),
        ("nameComponents", nameComponents entry.name), ("status", "certified"),
        ("fragment", certified.fragment),
        ("level1Scope", entry.level1Scope),
        ("theorems", toJson ((#[certified.refines] ++ certified.returns?.toArray ++
          certified.returnsAtCalls?.toArray).map toString)),
        ("total", toJson (certified.total?.map toString)),
        ("level3Scope", (certified.totalScope?.map TotalScope.toJson).getD Json.null),
        ("totalReason", toJson certified.totalReason?),
        ("returnsValue", toJson (certified.returnsValue?.map toString))]
      Json.mkObj <| fields ++
        (certified.returnsReason?.map fun reason => ("returnsReason", toJson reason)).toList ++
        [("axioms", toJson (certified.axioms.map toString))] ++
        (if certified.kind == .refines then []
          else [("certificate", toJson certified.kind.text)]) ++ costs ++ calls
  | .rejected rejection =>
      let costs : List (String × Json) := if timings && !rejection.costs.isEmpty then
          [("nodes", rejection.nodes),
            ("costs", Json.arr ((#[StepCost.total rejection.costs] ++ rejection.costs).map
              StepCost.json))]
        else []
      let residual : List (String × Json) := match rejection.residual? with
        | some residual =>
            [("residual", Json.mkObj [("name", toString residual.name),
              ("statement", residual.statement), ("witness", residual.witness),
              ("holes", toJson residual.holes)])]
        | none => []
      Json.mkObj <| ([("name", toString entry.name), ("nameComponents", nameComponents entry.name),
        ("status", "not certified"),
        ("phase", rejection.phase), ("reason", rejection.reason)] : List (String × Json)) ++
        residual ++ costs ++ calls

/--
The premises of the claim of the certified function whose refinement theorem is `refines`, in
`env`, the environment where certify proved it, as the report names them: `CountsReady entry`
when the statement of `refines` is `LeanCodegen.EndToEnd.EntryCountedRefines`,
`LeanCodegen.EndToEnd.ModuleEntryCountedRefines`, (at the inline-closure header)
`LeanCodegen.EndToEnd.ModuleEntryCountedRefinesAt` or (with partial applications of functions
that are not members) `LeanCodegen.EndToEnd.ModuleEntryCountedRefinesWith`, the refinements of the
counted route
(`Counted.certify?`), which hold from an entry where the m_rc word of every
object of the source heap encodes its count, a stuck count by a word of the drop band, with no
room for increments asked (`Heap.CountsReady 0`, `Counted.premise`, which the reason for no
`total` states in full), `ParametersShaped entry` and
`HeapBelowNext entry` when it is `ShapedCallRefines` or `ShapedModuleCallRefines`, the
refinements of the shaped route (`Shaped.certify?`), which hold from arguments with the shapes of the parameters that
`f.codegen.shapes` claims, in a heap below its allocation frontier (`Shaped.premises`, which the
reason for no `total` states in full), `GroundStatics.Placed caller` when it is
`GroundCallRefines` at every source address of the statics, the refinement of the ground route
(`Tactic.Codegen.Statics`), which holds from the caller worlds that place the ground statics
`f.codegen.statics` at their reserved blocks, `OnceStatics.Warm caller` when it is
`OnceCallRefines` at every source address, the refinement of the once route
(`Tactic.Codegen.Once`), or `ContractOnceCallRefines`, the refinement of the contract route at
once reads (`Tactic.Codegen.ContractOnce`), which hold from the caller worlds whose once cells of
the closed terms the body reads are filled and whose slots hold the objects (the premise that the
once cells read are warm), and none otherwise. `GroundInitialRefines` and
`GroundStringInitialRefines`, the refinements of the ground route at the initial memory of the
program (the second with the values of the statics), and `GroundConstructorInitialRefines`, at
whose source state the address of each static holds its constructor object, have none: they prove
the placement and a source state in `AllocationStateRelation` with the initial world, and hold
from every such state,
as `CallRefines` holds from every caller state in that relation; `GroundStringInitialRuns`, the
claim of a body that reads a static and returns it, has none either: it also proves the run of
the body, and neither has `GroundConstructorInitialRuns`, at whose source state the address of
each static holds the constructor object of the constructor literal of its declaration, which
also proves the run of a body that selects an arm by the tag of a parameter and returns a static.
The
premise is read from the statement of the theorem, not from the fragment or a route's name; the
claims of the other routes have none. The plain report prints each as a line `  premise: ...`
under the function, and the JSON object of the function has the list `"premises"` when it is not
empty, so that the reports on functions without premises are those before the field.
-/
def claimPremises (env : Environment) (refines : Name) : Array String :=
  match env.find? refines with
  | some info =>
      if [some `LeanCodegen.EndToEnd.EntryCountedRefines,
          some `LeanCodegen.EndToEnd.ModuleEntryCountedRefines,
          some `LeanCodegen.EndToEnd.ModuleEntryCountedRefinesAt,
          some `LeanCodegen.EndToEnd.ModuleEntryCountedRefinesWith].contains
          info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName? then
        #["CountsReady entry"]
      else if [some `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedCallRefines,
          some `LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines].contains
          info.type.consumeMData.getAppFn.constName? then
        #["ParametersShaped entry", "HeapBelowNext entry"]
      else if info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName? ==
          some `LeanCodegen.EndToEnd.GroundCallRefines then
        #["GroundStatics.Placed caller"]
      else if [some `LeanCodegen.EndToEnd.OnceCallRefines,
          some `LeanCodegen.EndToEnd.ContractOnceCallRefines].contains
          info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName? then
        #["OnceStatics.Warm caller"]
      else #[]
  | none => #[]

/-- The cold claim of the certified function whose refinement theorem is `refines`, with the
premises of its statement (`coldClaimPremises`): the theorem `refines_cold` next to it when its
statement is `LeanCodegen.EndToEnd.OnceColdCallRefines` (the once route, at the chain of scalar
once reads of distinct closed terms at the head of the body when no once read follows it,
`Tactic.Codegen.Once.refinesColdClaim`), and none otherwise. -/
def claimCold? (env : Environment) (refines : Name) : Option (Name × Array String) :=
  let cold := refines.getPrefix ++ `refines_cold
  match env.find? cold with
  | some info =>
      if info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName? ==
          some `LeanCodegen.EndToEnd.OnceColdCallRefines then
        some (cold, coldClaimPremises env info.type)
      else none
  | none => none

/-- Whether the claim of the certified function whose refinement theorem is `refines` ties the
values of its ground statics: `GroundStringInitialRefines` or `GroundStringInitialRuns`, at whose
source state the address of each static holds the ground string object of the string its
declaration denotes. -/
def claimTiesStrings (env : Environment) (refines : Name) : Bool :=
  match env.find? refines with
  | some info => [some `LeanCodegen.EndToEnd.GroundStringInitialRefines,
      some `LeanCodegen.EndToEnd.GroundStringInitialRuns].contains
        info.type.consumeMData.getAppFn.constName?
  | none => false

/-- Whether the claim of the certified function whose refinement theorem is `refines` ties the
constructor objects of its ground statics: `GroundConstructorInitialRefines` or
`GroundConstructorInitialRuns`, at whose source state the address of each static holds an
uncounted constructor object with boxed object fields that the block of that address represents
(for the second, the object of the constructor literal of its declaration). -/
def claimTiesConstructors (env : Environment) (refines : Name) : Bool :=
  match env.find? refines with
  | some info => [some `LeanCodegen.EndToEnd.GroundConstructorInitialRefines,
      some `LeanCodegen.EndToEnd.GroundConstructorInitialRuns].contains
        info.type.consumeMData.getAppFn.constName?
  | none => false

/-- Whether the claim of the certified function whose refinement theorem is `refines` identifies
the constructor objects of its ground statics with the constructor literals of their declarations
and proves the run of a body that selects an arm by the tag of a parameter and returns a static:
`GroundConstructorInitialRuns`. -/
def claimRunsCases (env : Environment) (refines : Name) : Bool :=
  match env.find? refines with
  | some info => info.type.consumeMData.getAppFn.constName? ==
      some `LeanCodegen.EndToEnd.GroundConstructorInitialRuns
  | none => false

/-- Whether the claim of the certified function whose refinement theorem is `refines` proves the
run of its body: `GroundStringInitialRuns`, of a body that reads a static and returns it. -/
def claimRunsBody (env : Environment) (refines : Name) : Bool :=
  match env.find? refines with
  | some info => info.type.consumeMData.getAppFn.constName? ==
      some `LeanCodegen.EndToEnd.GroundStringInitialRuns
  | none => false

/--
The runtime scope of the level-(1) claim of the certified function whose principal certificate is
`refines` (`Certified.refines`), read from the statement of the theorem after its leading
binders, not from the fragment or a route's name:
- `every runtime interface`: `EndToEnd.Refines`, which quantifies over the runtime interface, or
  a statement at a runtime interface that the theorem binds (the `Computes` theorem of the call
  route);
- `IsScalarRuntimeLayer.extend without lean_is_scalar`: `EndToEnd.ObjectRefines`, in
  `IsScalarRuntimeLayer.extend base` for every base runtime interface `base` (the object-tag
  route);
- `EndToEnd.dispatcher`: a statement in `clightModel program (dispatcher program)` only:
  `CallRefines`, `ModuleCallRefines`, `EntryCountedRefines`, `ModuleEntryCountedRefines`,
  `OnceCallRefines` and `GroundCallRefines`, or a statement at the runtime interface
  `dispatcher program` (`ModuleCallRefinesAt`, `ModuleEntryCountedRefinesAt`,
  `ModuleEntryCountedRefinesWith`, `ShapedCallRefines`,
  `ShapedModuleCallRefines`, `Computes`);
- `EndToEnd.dispatcher at the initial memory`: `GroundInitialRefines`,
  `GroundStringInitialRefines`, `GroundStringInitialRuns`, `GroundConstructorInitialRefines` and
  `GroundConstructorInitialRuns`, in `EndToEnd.dispatcher` from the initial memory of the program
  (the ground route);
- `EndToEnd.dispatcher with the assumed big-number contracts`: `ContractCallRefines`,
  `ContractOnceCallRefines`, `ContractModuleCallRefines` or `ContractCallRefinesTied` at
  `dispatcher program`, in `ContractLayer.extend (dispatcher program)` under the contracts assumed
  of the big-number functions (the contract route, for a module with members the contract module
  route);
- `generated-main data runtime with the assumed big-number contracts`:
  `HeaderContractCallRefines`, `HeaderContractModuleCallRefines`, `ContractCallRefinesTied` in the
  data runtime layers over `dispatcherBase` at the generated-main projection identifiers, extended
  by the same contracts (the contract route).
Another statement is named by its head constant: `statement <name>`, or `runtime <name>` for a
statement of the list above at another runtime interface, whose head constant is `<name>`.
-/
def claimScope (env : Environment) (refines : Name) : String :=
  match env.find? refines with
  | none => s!"no theorem {refines}"
  | some info =>
      let body := info.type.consumeMData.getForallBody.consumeMData
      let atDispatcher (runtime : Expr) : Bool :=
        runtime.consumeMData.getAppFn.isConstOf ``LeanCodegen.EndToEnd.dispatcher
      let runtimeText (runtime : Expr) : String :=
        if runtime.consumeMData.isBVar then "every runtime interface"
        else if atDispatcher runtime then "EndToEnd.dispatcher"
        else s!"runtime {runtime.consumeMData.getAppFn.constName?.getD Name.anonymous}"
      match body.getAppFn.constName? with
      | none => "statement without a head constant"
      | some name =>
          if name == ``LeanCodegen.EndToEnd.Refines then "every runtime interface"
          else if name == ``LeanCodegen.EndToEnd.ObjectRefines then
            "IsScalarRuntimeLayer.extend without lean_is_scalar"
          else if [``LeanCodegen.EndToEnd.CallRefines, ``LeanCodegen.EndToEnd.ModuleCallRefines,
              ``LeanCodegen.EndToEnd.EntryCountedRefines,
              ``LeanCodegen.EndToEnd.ModuleEntryCountedRefines,
              ``LeanCodegen.EndToEnd.OnceCallRefines,
              ``LeanCodegen.EndToEnd.GroundCallRefines].contains name then
            "EndToEnd.dispatcher"
          else if [``LeanCodegen.EndToEnd.GroundInitialRefines,
              ``LeanCodegen.EndToEnd.GroundStringInitialRefines,
              ``LeanCodegen.EndToEnd.GroundStringInitialRuns,
              ``LeanCodegen.EndToEnd.GroundConstructorInitialRefines,
              ``LeanCodegen.EndToEnd.GroundConstructorInitialRuns].contains name then
            "EndToEnd.dispatcher at the initial memory"
          else if [``LeanCodegen.EndToEnd.ContractCallRefines,
              ``LeanCodegen.EndToEnd.ContractOnceCallRefines,
              ``LeanCodegen.EndToEnd.ContractModuleCallRefines].contains name then
            "EndToEnd.dispatcher with the assumed big-number contracts"
          else if [``LeanCodegen.EndToEnd.HeaderContractCallRefines,
              ``LeanCodegen.EndToEnd.HeaderContractModuleCallRefines].contains name then
            "generated-main data runtime with the assumed big-number contracts"
          else if name == ``LeanCodegen.EndToEnd.ContractCallRefinesTied then
            match body.getAppArgs[1]? with
            | some runtime =>
                if atDispatcher runtime then "EndToEnd.dispatcher with the assumed big-number contracts"
                else s!"statement {name} at {runtimeText runtime}"
            | none => s!"statement {name}"
          else if [``LeanCodegen.EndToEnd.ModuleCallRefinesAt,
              ``LeanCodegen.EndToEnd.ModuleEntryCountedRefinesAt,
              ``LeanCodegen.EndToEnd.ModuleEntryCountedRefinesWith,
              ``LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedCallRefines,
              ``LeanCodegen.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines,
              ``LeanCodegen.Runtime.Header.Inline.Computes].contains name then
            match body.getAppArgs[1]? with
            | some runtime => runtimeText runtime
            | none => s!"statement {name}"
          else s!"statement {name}"

/-- An external function as the report prints it: its C symbol and its declaration. -/
def externText : Name × Option String → String
  | (name, some symbol) => s!"{printable symbol} ({nameText name})"
  | (name, none) => s!"inline C ({nameText name})"

/--
The external C functions that the bodies of the comparison wrappers `decs` call
(`EmitC.NatCompareClight.definitionsIn`), as the report prints them: the adapted
`lean_is_scalar`, then `lean_unbox` when a wrapper is an `Int` order (`lean_scalar_to_int`
calls it), then the slow path of each (`Comparison.big`, such as `lean_int_big_eq`).
-/
def natCompareExterns (decs : Array String) : Array String :=
  let selected := LeanCodegen.EmitC.NatCompareClight.comparisons.filter (decs.contains ·.dec)
  if selected.isEmpty then #[]
  else (s!"{LeanCodegen.EmitC.NatCompareClight.isScalarName} (lean.h, adapted)" ::
    ((if selected.any (·.fastPath.isInt) then
        [s!"{LeanCodegen.EmitC.NatCompareClight.unboxName} (lean.h)"]
      else []) ++
      selected.map fun comparison => s!"{comparison.big} (lean.h)")).toArray

/--
The external C functions that the bodies of the `ofNat` and `ofInt` conversions `symbols`
(`EmitC.OfNatClight.definition`, `EmitC.OfNatClight.intDefinition`,
`EmitC.OfNatClight.ofIntDefinition`, whose `lean_scalar_to_int64` calls `lean_unbox`) call, as the
report prints them: the adapted `lean_is_scalar`, `lean_unbox`, then the slow path of each unsigned
conversion (`OfNatClight.Kind.bigSymbol`, such as `lean_uint8_of_big_nat`), then that of each kind
with a signed one (`OfNatClight.Kind.intBigSymbol`, such as `lean_int8_of_big_int`, the slow path
of both `lean_int8_of_nat` and `lean_int8_of_int`), then for `lean_nat_to_int`
(`EmitC.NatToIntClight.clight1NatToIntFunction`) its big path `lean_big_size_t_to_int`, then for
the `Int` arithmetic (`EmitC.IntArithClight.Kind`, whose `lean_scalar_to_int64` calls
`lean_unbox`) the big path of each (`Kind.bigName`, such as `lean_int_big_add`), and for the `Int`
arithmetic or the conversions `lean_int8_to_int` to `lean_int32_to_int`
(`EmitC.IntArithClight.Signed`) the big path `lean_big_int64_to_int` of their `lean_int64_to_int`.
-/
def ofNatExterns (symbols : Array String) : Array String :=
  let unsigned := LeanCodegen.EmitC.OfNatClight.Kind.all.filter (symbols.contains ·.symbol)
  let signed := LeanCodegen.EmitC.OfNatClight.Kind.all.filter fun kind =>
    symbols.contains kind.intSymbol || symbols.contains kind.ofIntSymbol
  let natToInt := symbols.contains LeanCodegen.EmitC.NatToIntClight.symbol
  let intArith := LeanCodegen.EmitC.IntArithClight.Kind.all.filter (symbols.contains ·.symbol)
  let toInt := LeanCodegen.EmitC.IntArithClight.Signed.all.filter (symbols.contains ·.symbol)
  if unsigned.isEmpty && signed.isEmpty && !natToInt && intArith.isEmpty && toInt.isEmpty then #[]
  else (s!"{LeanCodegen.EmitC.NatCompareClight.isScalarName} (lean.h, adapted)" ::
    s!"{LeanCodegen.EmitC.NatCompareClight.unboxName} (lean.h)" ::
      (unsigned.map fun kind => s!"{kind.bigSymbol} (lean.h)") ++
      (signed.map fun kind => s!"{kind.intBigSymbol} (lean.h)") ++
      (if natToInt then [s!"{LeanCodegen.EmitC.NatToIntClight.bigName} (lean.h)"] else []) ++
      (intArith.map fun kind => s!"{kind.bigName} (lean.h)") ++
      (if intArith.isEmpty && toInt.isEmpty then []
        else [s!"{LeanCodegen.EmitC.IntArithClight.bigInt64ToIntName} (lean.h)"])).toArray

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
  /-- Whether the call began while another recorded call ran: a call through
  `Lean.compileDeclsRef` again, nested in that one. -/
  nested : Bool

/-- The phase, the phase after it, the name and the occurrence of each pass of `passes`. -/
def passKeys (passes : Array Compiler.LCNF.Pass) : Array (Nat × Nat × Name × Nat) :=
  passes.map fun pass => (pass.phase.toNat, pass.phaseOut.toNat, pass.name, pass.occurrence)

/--
How the passes of Lean's compiler in `env` differ from the built-in passes of Lean 4.35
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
begins while another recorded call runs (`depth`, the number of recorded calls running). certify
reads none of the compiler data that the call produces: it compiles the declarations that the call
received again (`compileControlled`).
-/
def recordingCompiler (record : IO.Ref (Array CompiledUnder)) (depth : IO.Ref Nat)
    (compile : Array Name → Options → CoreM Unit) (names : Array Name) (options : Options) :
    CoreM Unit := do
  let nested := (← depth.get) > 0
  record.modify (·.push {
    received := names, options, context := ← read, state := ← get,
    customized? := passesCustomized? (← getEnv), nested })
  depth.modify (· + 1)
  try compile names options
  finally depth.modify (· - 1)

/--
Elaborate the commands of the module after its header, as `IO.processCommands` does, with the
messages of all commands, and compile the module again (`compileControlled`): while the commands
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
  let depth ← IO.mkRef 0
  let compile ← compileDeclsRef.get
  compileDeclsRef.set (recordingCompiler record depth compile)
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
  let controlled ← compileControlled commandState.env snap.elabSnap.resultSnap.get.cmdState.env
    ((calls.filter (!·.nested)).map (·.toRecordedCall))
  let state := { snap.elabSnap.resultSnap.get.cmdState with messages }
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
compilation, one of them has
no origin (`ControlledCompilation.origins`), when one under the name of a constant of the module,
`name` included, is not the compilation of that constant's definition (`Origin.own`), and when one
replaced a declaration that an earlier call stored under its name (`Origin.replaced`): Lean's
compiler names the declarations it derives from a declaration `f` after `f`, whatever constant has
that name, so that the declaration under the name of a constant is then one that the compiler
generated, or one of two. The reason names the declarations that the calls received.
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
header is `header`: the environment of the module's imports and `Tactic.Codegen.Certify`, with the
main module of `header`, so that a constant the module imports is the same constant there; when
the two do not import together, the environment of `Tactic.Codegen.Certify` alone. `run` imports
it once, after the module's imports and before the first command of the module elaborates, so that
no code of the module has run when certify reads these .olean files (`docs/TRUST.md`, "Untrusted
modules").
-/
def certifyingEnvironment (header : EnvironmentHeader) (options : Options) : IO Environment := do
  let certify : Import := { module := `LeanCodegen.Tactic.Codegen.Certify }
  let imports := header.imports
  let imports := if imports.any (·.module == certify.module) then imports
    else imports.push certify
  let env ← try
      enableInitializers
      importModules imports options (loadExts := true)
    catch _ =>
      enableInitializers
      importModules #[certify] options (loadExts := true)
  return env.setMainModule header.mainModule

/--
A constant added to `env` after its imports, other than `name`, whose name without a private
prefix is that of `name`. Lean panics when it adds `name` to an environment with such a constant
(`AsyncConsts.add` in `Lean/Environment.lean`).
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
each inductive type among them, in an order where each follows the constants it uses.
Constructors and recursors are left out: the kernel generates them with their inductive type.
The error `some (c, why)` when `roots` depend on a constant of the module that `env` contains,
which is not the constant of that name of `env` or depends on a constant `c` that is not, with why
(`originDisagreement` with `inCertificates`, the certificates that `env` holds as generated,
the comparison `constantDisagreement` makes too), such as a constant the module defines under a
name of the certifying machinery: a copy in `env` would name the constant of `env`
instead (`Uncopied.disagreement`). The other errors of `Uncopied` when one of them is an axiom or
unsafe, an inductive type of a mutual block, or when there are more than `limit`.

The constants `originDisagreement` has compared are kept apart from those scheduled for the copy:
the comparison of a constant of `env` visits the constants of the module it uses, among them
those that `env` lacks under their names (a matcher of the module that `env` names otherwise),
which a constant to be copied may use too and which must then be copied.
-/
partial def missingDependencies (moduleEnv env : Environment) (roots : List Name)
    (inCertificates : Name → Bool := fun _ => false) (limit : Nat := 4096) :
    Except Uncopied (Array ConstantInfo) :=
  (roots.foldlM (fun state root => visit root state) ({}, {}, #[])).map (·.2.2)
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
      unless type.all.length == 1 do throw (.mutual n)
      let scheduled := type.ctors.foldl (·.insert ·) scheduled
      let mut state := (scheduled, compared, order)
      for m in info.type.getUsedConstants do state ← visit m state
      for c in type.ctors do
        let some ctor := moduleEnv.find? c | throw (.constructor n c)
        for m in ctor.type.getUsedConstants do state ← visit m state
      state := (state.1, state.2.1, state.2.2.push info)
      visit (n ++ `ctorIdx) state
    | _ =>
      let mut state := (scheduled, compared, order)
      for m in info.getUsedConstantsAsSet do state ← visit m state
      return (state.1, state.2.1, state.2.2.push info)

/--
Add `infos` (`missingDependencies`) to the environment, each checked by the kernel, each inductive
type with the layouts of its constructors in the environment `compiled` (`withCtorLayouts`), that
of certify's compilation of the module (`ControlledCompilation.env`). The kernel adds none:
Lean's compiler computes the layouts of a type when it compiles the type
(`Lean.Compiler.LCNF.compileInductives`), which the copy does not do, and reads them from its cache
(`Lean.Compiler.LCNF.getCtorLayout`, for the shaped route `Shaped.ctorLayouts?`).
-/
def addDependencies (moduleEnv compiled : Environment) (infos : Array ConstantInfo) :
    CoreM Unit := do
  for info in infos do
    match info with
    | .defnInfo value => addDecl (.defnDecl value)
    | .thmInfo value => addDecl (.thmDecl value)
    | .opaqueInfo value => addDecl (.opaqueDecl value)
    | .inductInfo value =>
      let ctors ← value.ctors.mapM fun c => do
        let some ctor := moduleEnv.find? c | throwError "{c} is not a constructor"
        return { name := c, type := ctor.type : Constructor }
      addDecl (.inductDecl value.levelParams value.numParams
        [{ name := value.name, type := value.type, ctors }] false)
      modifyEnv (withCtorLayouts compiled · value)
    | _ => throwError "{info.name} is not added"

/--
Add to the current environment, the environment where certify proves the certificates of `name`
after it has generated `name.codegen.residual`, the constants of the module of `moduleEnv` that
`proof`, the proof of that residual in the module (`moduleResidualProof?`), uses and the
environment lacks, each checked by the kernel (`addDependencies`), and add their names to
`copied`. An error when the kernel rejects a copy, when a constant it uses is not the constant of
that name of the environment, the constants under `name.codegen` compared with the certificates
certify has generated (`missingDependencies`), or when a copy would be named like a certificate
(`certificateOwner?`) or beside a constant of the same name up to a private prefix
(`privateHomonym?`).
-/
def copyProofDependencies (moduleEnv compiled : Environment) (copied : IO.Ref NameSet)
    (name : Name) (proof : Expr) : Term.TermElabM Unit := do
  let ns := name ++ `codegen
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
        throwError "the kernel rejects the copy of the constants of the module that the proof \
          of {residual} in the module uses into the environment where certify proves the \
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
check), as `Kernel.Environment.replay` does: inductive types by their whole mutual block, their
constructors and recursors compared with those the kernel generates. `replayed` is the
environment of the module's imports with the constants of the module checked so far, and their
names. The result is `replayed` with the new constants, or the kernel's error, on one line.
-/
def replayClosure (moduleEnv : Environment) (replayed : Kernel.Environment × NameSet)
    (roots : List Name) : IO (Except String (Kernel.Environment × NameSet)) := do
  let closure := localClosure moduleEnv roots replayed.2
  if closure.isEmpty then return .ok replayed
  try
    let env ← Kernel.Environment.replay closure replayed.1
    return .ok (env, closure.fold (init := replayed.2) fun done name _ => done.insert name)
  catch error =>
    return .error (" ".intercalate (((toString error).splitOn "\n").map (·.trimAscii.toString)
      |>.filter (!·.isEmpty)))

/-- The error when the certifying environment was not imported before the module elaborated. -/
def notPreloaded : String :=
  "certify: the certifying environment was not imported before the module elaborated"

/--
The verdict for the function `name` of the module elaborated in `moduleEnv`,
from the record phase in the environment of certify's compilation of the module
(`Provenance.controlled`), the bridge phase, `constructorCounts`, `optionParameter` and
`noTotalReason?` in `moduleEnv`, and
the other phases in the certifying environment `certifying`, which `run` imports before the
module elaborates (`certifyingEnvironment`; `none` is an error: certify never imports it after the
module's code has run). Not certified, in phase R, when certify's compilation
gives no recording of `name` and `moduleEnv` gives one (`ControlledCompilation.failure`), when an
impure LCNF declaration of the recording is that of an imported constant or, under the name of a
constant of the module, is not the compilation of its definition (`Provenance.rejection?`), and
when one is not the module's
(`moduleDifference?`). Not certified when `name` depends on a constant
of the module other than `name` that the certifying environment lacks and that is named like a
certificate (`certificateOwner?`): a copy would take the name of a certificate that certify
generates, or when the certifying environment has a constant whose
name without a private prefix is that of a constant it would copy (`privateHomonym?`). The names of
the constants of the module it copies are
added to `copied`. When the kernel rejects the copy, its error is the reason the result gives for
no `name.codegen.total` of a certified `name` (unless `noTotalReason?` gives one), or is added to
the reason of the rejection. A rejection in `G (residual)` with the residual open when the module
holds a proof of `name.codegen.residual` (`moduleResidualProof?`) is followed by a second
certification from the same environment that closes the residual with that proof
(`closeWithModuleProof`, `copyProofDependencies`), whose result is the verdict. The result carries
the certifying environment with the declarations added.
-/
def generateVerdict (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied : IO.Ref NameSet) (name : Name) :
    IO (Verdict × Option Environment) := do
  let start ← Mark.now
  let controlledEnv := provenance.controlled.env
  let recording ← match (← context.run controlledEnv (recordDeclaration name).run).1 with
    | .ok recording => pure recording
    | .error controlled =>
        match (← context.run moduleEnv (recordDeclaration name).run).1 with
        | .error rejection => return (.rejected rejection, certifying)
        | .ok _ =>
            let reason := provenance.controlled.failure name controlled.reason
            return (.rejected { phase := "R (record)", reason }, certifying)
  if let some reason := provenance.rejection? name recording.localDeclarations then
    return (.rejected { phase := "R (record)", reason }, certifying)
  if let some reason := moduleDifference? moduleEnv name recording.localDeclarations then
    return (.rejected { phase := "R (record)", reason }, certifying)
  let some env := certifying | throw <| IO.userError notPreloaded
  let (added, env) ← context.run env (addRecorded recording).run
  let (recordName, evaluated) ← match added with
    | .ok added => pure added
    | .error rejection => return (.rejected rejection, some env)
  let (recordCost, _) ← context.run env (StepCost.since start "record" [recordName])
  let start ← Mark.now
  if let .error rejection :=
      (← context.run moduleEnv (bridgeRecorded recordName evaluated).run).1 then
    return (.rejected rejection, some env)
  let (bridgeCost, _) ← context.run env (StepCost.since start "bridge" [])
  let (counts, _) ← context.run moduleEnv (constructorCounts name)
  let (option, _) ← context.run moduleEnv (optionParameter name)
  let (noTotal?, _) ← context.run moduleEnv (noTotalReason? name)
  -- The statement of `name.codegen.total` names `name`: its definition and the constants it
  -- uses that the certifying environment lacks are added, each checked by the kernel.
  let (env, copyFailure?) ← match missingDependencies moduleEnv env [name] with
    | .ok infos =>
      if let some info := infos.find? fun info =>
          info.name != name && (certificateOwner? info.name).isSome then
        return (.rejected {
          phase := "V (validation)"
          reason := s!"{name} depends on {info.name}, a constant of the module named like a \
            certificate of {(certificateOwner? info.name).getD .anonymous}, which certify does \
            not copy into the environment where it proves the certificates"
          costs := #[recordCost, bridgeCost] }, some env)
      if let some (info, other) := infos.findSome? fun info =>
          (privateHomonym? env info.name).map (info, ·) then
        let copy := if info.name == name then s!"{name}"
          else s!"{info.name}, a constant of the module that {name} uses,"
        return (.rejected {
          phase := "V (validation)"
          reason := s!"certify cannot copy {copy} into the environment where it proves the \
            certificates, which has {other}, of the same name without a private prefix"
          costs := #[recordCost, bridgeCost] }, some env)
      if infos.isEmpty then pure (env, none) else
      try
        let env := (← context.run env (addDependencies moduleEnv controlledEnv infos)).2
        copied.modify fun names => infos.foldl (fun names info => names.insert info.name) names
        pure (env, none)
      catch error => pure (env, some s!"the kernel rejects the copy of {name}, and of the \
        constants of the module it uses that the environment where certify proves the \
        certificates lacks, into that environment: {error}")
    | .error (.disagreement homonym why) =>
      return (.rejected {
        phase := "R (record)"
        reason := s!"{name} depends on {homonym}, a constant of the module that is not the \
          constant {homonym} of the environment where certify proves the certificates ({why})"
        costs := #[recordCost, bridgeCost] }, some env)
    | .error uncopied => pure (env, some s!"certify does not copy {name}, which the statement of \
        {name ++ `codegen ++ `total} names, into the environment where it proves the \
        certificates: {uncopied.text s!"{name}" (some name)}")
  let first ← context.run env (certifyRecorded name evaluated counts option none noTotal?).run
  -- A residual left open, which the module closes: again, with the module's proof.
  let (certified, env) ← match first.1, moduleResidualProof? moduleEnv name with
    | .error { phase := "G (residual)", residual? := some _, .. }, some proof =>
        let residual := name ++ `codegen ++ `residual
        let close := closeWithModuleProof residual proof
          (copyProofDependencies moduleEnv controlledEnv copied name proof)
        context.run env (certifyRecorded name evaluated counts option (some close) noTotal?).run
    | _, _ => pure first
  -- Why certify did not copy `name` (the kernel's error or `Uncopied.text`), which leaves the
  -- certifying environment without `name`.
  let copyReason? := copyFailure?
  return match certified with
    | .ok certified =>
        let certified := match copyReason?, certified.total?, noTotal? with
          | some reason, none, none => { certified with totalReason? := some reason }
          | _, _, _ => certified
        (.certified { certified with costs := #[recordCost, bridgeCost] ++ certified.costs },
          some env)
    | .error rejection =>
        let reason := match copyReason? with
          | some copy => s!"{rejection.reason}; {copy}"
          | none => rejection.reason
        (.rejected { rejection with
            reason := reason, costs := #[recordCost, bridgeCost] ++ rejection.costs }, some env)

/--
The verdict for the function `name` of the module: `generateVerdict`, not certified when it proves
`name.codegen.total` and the `name` of the certifying environment, which that theorem names, or
a constant it uses, is not the constant of the module (`constantDisagreement`), and, when
the module has the constants `existing` named like constants the certification of `name`
adds (`certificatesOf`), `checkCertificate` on them against the generated
certificate, after checking that each constant it compares them with is one that certify added
to the certifying environment, neither imported nor a constant of the module that it copied
(`copied`). A constant of the module is never accepted by its name alone.

A constant of `existing` that certify copied, as a function decided before `name`, rejects
`name` before `generateVerdict`: the certificates of `name` would be added beside a constant of
the same name up to a private prefix, which Lean does not do (`privateHomonym?`). Every constant
certify copies named like a certificate
is such a function (`generateVerdict` copies no other), so after `generateVerdict` a constant of
`existing` can only be compared with an imported one, and only when the import closure of
`Tactic.Codegen.Certify` has a constant named like a certificate that the module does not import
(Lean rejects a private declaration whose name is that of a public constant the module imports
or declares); in this library that closure has no such constant.
-/
def decideFunction (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied : IO.Ref NameSet) (existing : Array Name)
    (name : Name) : IO (Verdict × Option Environment) := do
  let copiedNames ← copied.get
  if let some certificate := existing.find? copiedNames.contains then
    return (.rejected {
      phase := "V (validation)"
      reason := s!"{privateToUserName certificate} is named like a certificate of {name}, and \
        certify has copied it, a function of the module, into the environment where it proves \
        the certificates" }, certifying)
  let (verdict, env?) ← generateVerdict context moduleEnv provenance certifying copied name
  let verdict ← match verdict, env? with
    | .certified certified, some generated =>
        if certified.total?.isNone then pure verdict else
        match (← context.run moduleEnv
            (constantDisagreement generated (name ++ `codegen) [name] {})).1 with
        | some reason => pure (.rejected {
            phase := "V (validation)"
            reason := s!"{name}.codegen.total is about the {name} of the environment where \
              certify proves the certificates, which is not the {name} of the module: {reason}"
            costs := certified.costs })
        | none => pure verdict
    | _, _ => pure verdict
  if existing.isEmpty then return (verdict, env?)
  let ns := name ++ `codegen
  if let (.certified certified, some generated) := (verdict, env?) then
    let imported? := existing.find? fun certificate =>
      let suffix := certificateSuffix ns certificate
      let target := if suffix == `sections || suffix == `sections_eq ||
          suffix == `sections_render then ns ++ `sections_eq
        else privateToUserName certificate
      generated.contains target && (generated.constants.map₂.find? target).isNone
    if let some certificate := imported? then
      return (.rejected {
        phase := "V (validation)"
        reason := s!"{privateToUserName certificate} is named like a certificate of {name}, and \
          the constant it is compared with in the environment where certify proves the \
          certificates is imported"
        costs := certified.costs }, env?)
  let (checked, _) ← context.run moduleEnv
    (checkCertificate name existing (env?.getD moduleEnv) verdict).run
  return (match checked with
    | .ok certified => .certified certified
    | .error rejection => .rejected rejection, env?)

/--
The constants of the module of `env`, of every kind, named like constants that the
certification of a function `f` adds (`certificateOwner?`), by `f`, in name order.
-/
def certificatesOf (env : Environment) : Std.HashMap Name (Array Name) :=
  let found := env.constants.map₂.foldl (init := ({} : Std.HashMap Name (Array Name)))
    fun acc name _ =>
      match certificateOwner? name with
      | some f => acc.insert f ((acc.getD f #[]).push name)
      | none => acc
  found.map fun _ names => names.qsort fun left right =>
    (privateToUserName left).toString < (privateToUserName right).toString

/--
The axioms that the definitions, opaque constants and theorems of the module depend on, whether
certify certifies them or not, and those of each `@[csimp]` theorem of the module or whose
replaced constant the value of a definition of the module uses, among the entries of the
environment after the last command, of which certify's compilation of the module applies each in
the calls that began where it was in force (`csimpAtCall`): Lean's compiler replaces that constant
in the compiled code whatever the theorem's proof, and an axiom can be a `@[csimp]` theorem. An
axiom of the module that none of them uses is not among them, and neither is a `@[csimp]` theorem
of another module that replaces a constant only in the body of an imported definition that the
compiler inlines. The constants of the module are followed through their types and values, the
constructors of inductive types included; an imported constant contributes the axioms
`collectAxioms` gives for it.
-/
def moduleAxioms : CoreM (Array Name) := do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut used : NameSet := {}
  for (name, info) in env.constants.map₂.toList do
    match info with
    | .defnInfo value =>
        roots := roots.push name
        used := value.value.getUsedConstants.foldl (·.insert ·) used
    | .opaqueInfo value =>
        roots := roots.push name
        used := value.value.getUsedConstants.foldl (·.insert ·) used
    | .thmInfo _ => roots := roots.push name
    | _ => pure ()
  roots := roots.qsort Name.lt
  for entry in csimpEntries env do
    if used.contains entry.fromDeclName || (env.getModuleIdxFor? entry.thmName).isNone then
      roots := roots.push entry.thmName
  let mut pending := roots.toList
  let mut seen : NameSet := {}
  let mut axioms : Array Name := #[]
  repeat
    match pending with
    | [] => break
    | name :: rest =>
      pending := rest
      if seen.contains name then continue
      seen := seen.insert name
      if (env.getModuleIdxFor? name).isSome then
        for axiomName in ← collectAxioms name do
          unless axioms.contains axiomName do axioms := axioms.push axiomName
        continue
      match env.find? name with
      | some (.axiomInfo info) =>
          unless axioms.contains name do axioms := axioms.push name
          pending := info.type.getUsedConstants.toList ++ pending
      | some (.inductInfo info) =>
          pending := info.type.getUsedConstants.toList ++ info.ctors ++ pending
      | some info => pending := info.getUsedConstantsAsSet.toList ++ pending
      | none => pure ()
  return axioms

/--
The `@[csimp]` theorems of the module among `entries`, the entries of the environment after the
last command, of which certify's compilation of the module applies each in the calls that began
where it was in force (`csimpAtCall`), that the trusted base lists, each with the reason:
the kernel rejects it when `replayClosure` checks it again from the declaration the module holds
(`set_option debug.skipKernelTC true` adds a theorem without the kernel's check), or it is an
axiom, or it depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. Lean's
compiler applies the theorem to the code whatever its proof. The result carries `replayed` with
the constants checked.
-/
def untrustedCsimp (context : Context) (moduleEnv : Environment)
    (entries : Array Compiler.CSimp.Entry) (replayed : Kernel.Environment × NameSet) :
    IO (Array (Compiler.CSimp.Entry × String) × (Kernel.Environment × NameSet)) := do
  let mut replayed := replayed
  let mut found := #[]
  for entry in entries do
    if (moduleEnv.getModuleIdxFor? entry.thmName).isSome then continue
    match (← replayClosure moduleEnv replayed [entry.thmName]) with
    | .error message => found := found.push (entry, s!"the kernel rejects it: {message}")
    | .ok next =>
      replayed := next
      if let some (.axiomInfo _) := moduleEnv.find? entry.thmName then
        found := found.push (entry, "an axiom")
        continue
      let (axioms, _) ← context.run moduleEnv (collectAxioms entry.thmName)
      let others := axioms.filter
        fun name => ![``propext, ``Classical.choice, ``Quot.sound].contains name
      unless others.isEmpty do
        found := found.push (entry,
          s!"it depends on the axioms {", ".intercalate (others.toList.map nameText)}")
  return (found, replayed)

/-- A `@[csimp]` theorem of the trusted base as the report prints it, with its reason. -/
def csimpText : Compiler.CSimp.Entry × String → String
  | (entry, reason) => s!"{nameText entry.thmName} (replaces {nameText entry.fromDeclName} by \
      {nameText entry.toDeclName}: {printable reason})"

/--
The end of the chain of `@[implemented_by]` attributes from `name` in `env`: `name` when it has
none, followed while the chain does not come back to a constant already on it.
-/
partial def implementationOf (env : Environment) (name : Name) (visited : NameSet := {}) : Name :=
  match Compiler.getImplementedBy? env name with
  | some next => if visited.contains next || next == name then name
      else implementationOf env next (visited.insert name)
  | none => name

/--
The external C functions and the functions of other modules that the code of the function `f`
of the module calls, as `calleesOf` gives them, through `@[implemented_by]`: Lean's compiler
compiles the implementation instead of `f` (`implementationOf`), so `f` has no impure LCNF
declaration. An external implementation is the external C function; an implementation of
another module, whose body is not followed, is a call into that module; for one of the module,
`calleesOf` of the implementation. A function without `@[implemented_by]` gets `calleesOf f`.
-/
def implementationCallees (f : Name) :
    CoreM (Array (Name × Option String) × Array Name × Except String HeaderCalls) := do
  let env ← getEnv
  let target := implementationOf env f
  if target == f then return ← calleesOf f
  if isExtern env target then return (#[(target, getExternNameFor env `c target)], #[], .ok {})
  if (env.getModuleIdxFor? target).isSome then return (#[], #[target], .ok {})
  calleesOf target

/--
The symbols of the functions of `lean.h` whose bodies `ToClight.headerBodies` adds to a lowered
unit that declares them: those of `EmitC.UIntHeaderClight.definitions` that
`ToClight.headerFunctionNames` does not list.
-/
def tableSymbols : Array String :=
  ((LeanCodegen.EmitC.UIntHeaderClight.definitions.map (·.symbol)).filter
    (!LeanCodegen.EmitC.ToClight.headerFunctionNames.contains ·)).toArray

/-- The elements of the arrays, each once, in their first order. -/
def union {α : Type} [BEq α] (arrays : Array (Array α)) : Array α :=
  arrays.foldl (init := #[]) fun acc array =>
    array.foldl (init := acc) fun acc x => if acc.contains x then acc else acc.push x

/--
The name of the root package of the Lake manifest `lake-manifest.json` of the working directory,
under which `sourceOf` finds the sources of the package's modules, or `none` when there is no
manifest or it names no package.
-/
def manifestPackage? : IO (Option String) := do
  let path : System.FilePath := "lake-manifest.json"
  unless ← path.pathExists do return none
  let some json := (Json.parse (← IO.FS.readFile path)).toOption | return none
  return (json.getObjValAs? String "name").toOption

/--
The second line of the plain report, after `module <Module>`: what certify assumes about the
module it certifies (`docs/TRUST.md`, "Untrusted modules"). The JSON report does not have it.
-/
def threatModelLine : String :=
  "threat model: the module's code ran in this process while the module elaborated, and can stop \
  certify or print lines that look like report lines; certify imported the environment that \
  checks the certificates before that code ran and assumes that the code left the memory of the \
  process, certify's code included, as it was; the kernel checked each certificate in that \
  environment (docs/TRUST.md, \"Untrusted modules\")"

/--
The command line `args` without the options `--emit-certificate <Directory>`, and the directory
of the last one (`runWith`); `parseArguments` reads the rest.
-/
def certificateArguments : List String → List String × Option System.FilePath
  | "--emit-certificate" :: directory :: rest =>
      let (others, last?) := certificateArguments rest
      (others, last? <|> some (System.FilePath.mk directory))
  | argument :: rest =>
      let (others, last?) := certificateArguments rest
      (argument :: others, last?)
  | [] => ([], none)

/-- Certify the functions of the module and print the report; the exit code. With
`certificateDirectory?` (`--emit-certificate`), the certificate data of the `--bridge` requests
are staged in that directory first (`Certificate.emit`), and after the bridge the entry
certificates of the rows of the fragment and of the calls form (`Certificate.emitEntries`, at the
entries of `Bridge.entryPoints`); `main` publishes them (`publish`). -/
def runWith (arguments : Arguments) (certificateDirectory? : Option System.FilePath) :
    IO UInt32 := do
  let some path ← sourceOf arguments.module
    | IO.eprintln s!"certify: no source file for {arguments.module}"; return 2
  initSearchPath (← findSysroot)
  enableInitializers
  let input ← IO.FS.readFile path
  let started ← IO.monoMsNow
  let options := Elab.async.set {} false
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let header : HeaderSyntax := header
  let (env, messages) ← processHeaderCore header.startPos header.imports header.isModule
    options messages inputCtx (mainModule := arguments.module)
    (package? := ← match arguments.package? with
      | some package => pure (some package)
      | none => manifestPackage?)
    (headerStx? := header)
  let context : Context :=
    { fileName := path.toString, fileMap := inputCtx.fileMap,
      options := if arguments.ground then codegen.ground.set options true else options }
  -- The certifying environment is imported here, after the module's imports and before its first
  -- command: code that the module runs while it elaborates comes later, so it cannot change the
  -- .olean files certify checks the certificates with before certify reads them (the threat
  -- model, `docs/TRUST.md`, "Untrusted modules").
  let importStarted ← IO.monoMsNow
  let certifyingEnv ← certifyingEnvironment env.header context.options
  -- The environment of `--bridge` (the module's imports, not the module) is imported here too,
  -- and the one its module is written from (with the module's .olean, `moduleEnvironment`).
  let bridgeEnv ← if arguments.bridge.isEmpty then pure (.error "no --bridge request")
    else Bridge.environment certifyingEnv arguments.module context.options
  let writeEnv ← if arguments.bridge.isEmpty then pure (.error "no --bridge request")
    else Bridge.moduleEnvironment certifyingEnv arguments.module context.options
  let importMs := (← IO.monoMsNow) - importStarted
  let elaborated ← elaborateCommands inputCtx parserState (Command.mkState env messages options)
  let messages := elaborated.state.messages
  if messages.hasErrors then
    for message in messages.toList do
      if message.severity == .error then IO.eprintln (← message.toString)
    IO.eprintln s!"certify: {arguments.module} does not elaborate"
    return 2
  let moduleEnv := elaborated.state.env
  if arguments.timings then
    IO.eprintln s!"certify: elaborated {arguments.module} in \
      {(← IO.monoMsNow) - started - importMs} ms"
    IO.eprintln s!"certify: compiled {arguments.module} again from its final definitions in \
      {elaborated.controlled.milliseconds} ms"
  let certificates := certificatesOf moduleEnv
  let functions := (moduleEnv.constants.map₂.foldl (init := #[]) fun acc name info =>
    if isReported moduleEnv name info then acc.push name else acc).qsort nameLt
  -- The functions by their names without a private prefix, as `certificateOwner?` gives them.
  let owners : Std.HashMap Name Name :=
    functions.foldl (init := {}) fun acc name => acc.insert (privateToUserName name) name
  -- The functions named like certificates come last: one that the certification of its function
  -- generates, the same declaration (`sameCopy`, or `sharedAgrees` for the sections), is not
  -- listed (`generated`, `sections`); one under a name that certification generates, but a
  -- different declaration, gets an entry, not certified.
  let (named, plain) := functions.partition fun name => (certificateOwner? name).isSome
  let mut generated : NameSet := {}
  -- The constants `f.codegen.sections` of the module, with `f.codegen` and their suffix, when the
  -- certification of `f` generates the sections it shares among the functions of the module:
  -- they are compared up to the sharing (`sharedAgrees`).
  let mut sections : Std.HashMap Name (Name × Name) := {}
  let mut certifying : Option Environment := some certifyingEnv
  -- The constants of the module that certify copies into the certifying environment.
  let copied ← IO.mkRef ({} : NameSet)
  -- The environment of the module's imports, where the kernel checks again the constants of the
  -- module that each certified function and its certificates in the module depend on.
  let mut replayed : Kernel.Environment × NameSet := (env.toKernelEnv, {})
  let (moduleAxiomNames, _) ← context.run moduleEnv moduleAxioms
  -- Where the impure LCNF declarations of the module come from (`Provenance.rejection?`).
  let provenance : Provenance := {
    controlled := elaborated.controlled
    importedFrom := fun name => (moduleEnv.getModuleIdxFor? name).bind
      (moduleEnv.header.moduleNames[·.toNat]?) }
  -- The `@[csimp]` theorems of the module in force after its last command.
  let moduleCsimp := (csimpEntries moduleEnv).toArray.filterMap fun entry =>
    if (moduleEnv.getModuleIdxFor? entry.thmName).isNone then some entry.thmName else none
  let controlledImpure := Compiler.LCNF.impureExt.getState elaborated.controlled.env
  let mut entries : Array Entry := #[]
  for name in plain ++ named do
    -- Lean gives the anonymous name to a definition declared under a name that ends in `_hyg`.
    if name.isAnonymous then
      entries := entries.push { name, externs := #[], others := #[], verdict := .rejected {
        phase := "R (record)"
        reason := "the declaration has the anonymous name, which Lean gives to a definition \
          declared under a name that ends in `_hyg`; the certificates of a function are named \
          after it"
        costs := #[] } }
      continue
    if generated.contains name then
      if let (some generatedInfo, some info) :=
          ((certifying.bind (·.find? name)), moduleEnv.find? name) then
        if sameCopy info generatedInfo then continue
      -- Certify generates a different constant under this name: it is rejected as such.
      entries := entries.push { name, externs := #[], others := #[], verdict := .rejected {
        phase := "V (validation)"
        reason := s!"{name} is named like a certificate, and certify generates a different \
          constant under that name"
        costs := #[] } }
      continue
    if let some (ns, suffix) := sections.get? name then
      if let (some generatedEnv, some info) := (certifying, moduleEnv.find? name) then
        if let some sectionsEq := generatedEnv.find? (ns ++ `sections_eq) then
          if sharedAgrees moduleEnv generatedEnv ns suffix info sectionsEq then continue
      entries := entries.push { name, externs := #[], others := #[], verdict := .rejected {
        phase := "V (validation)"
        reason := s!"{name} is named like the sections of a certificate, and they are not the \
          sections certify generates"
        costs := #[] } }
      continue
    let functionStarted ← IO.monoMsNow
    let ((externs, others, header), _) ← context.run moduleEnv (implementationCallees name)
    let existing := certificates.getD (privateToUserName name) #[]
    let before := existing.filter fun certificate => certifying.any (·.contains certificate)
    let ns := name ++ `codegen
    let sectionsBefore := certifying.any (·.contains (ns ++ `sections_eq))
    -- A runtime exception of the decision rejects `name` alone: the constants that the
    -- attempt copied are not in `certifying`, which stays the environment before it.
    let copiedBefore ← copied.get
    let (verdict, env) ← try
        decideFunction context moduleEnv provenance certifying copied existing name
      catch error =>
        let some message := runtimeException? error | throw error
        copied.set copiedBefore
        pure (.rejected (runtimeRejection name message), certifying)
    certifying := env
    for certificate in existing do
      let suffix := certificateSuffix ns certificate
      if suffix == `sections then
        if !sectionsBefore && env.any (·.contains (ns ++ `sections_eq)) then
          sections := sections.insert certificate (ns, suffix)
      else if !before.contains certificate && !(← copied.get).contains certificate &&
          env.any (·.contains certificate) then
        generated := generated.insert certificate
    let mut verdict := verdict
    if let .certified certified := verdict then
      match (← replayClosure moduleEnv replayed (name :: existing.toList)) with
      | .ok next => replayed := next
      | .error message =>
          verdict := .rejected {
            phase := "V (validation)"
            reason := s!"the kernel rejects a constant of the module that {name} or its \
              certificates in the module depend on, checked again from the declaration the \
              module holds: {message}"
            costs := certified.costs }
    let compiled := (Compiler.LCNF.impureExt.getState moduleEnv).contains name
    -- A call of the compiler ran with passes other than Lean's built-in ones. certify's own
    -- compilation runs the built-in passes, so the rejection is a policy, not the boundary.
    if let some customized := elaborated.customized? then
      if compiled then
        verdict := .rejected {
          phase := "R (record)"
          reason := s!"compiler passes customized: {customized}, while the module elaborated; \
            certify's own compilation runs Lean's built-in passes, and certify keeps rejecting \
            the functions of a module that customizes the pass list as a policy"
          costs := match verdict with
            | .certified certified => certified.costs
            | .rejected rejection => rejection.costs }
    let csimp := match controlledImpure.contains name,
        elaborated.controlled.csimp.get? ((Compiler.isUnsafeRecName? name).getD name) with
      | true, some applied => moduleCsimp.filter applied.contains
      | _, _ => #[]
    let symbols := externs.filterMap (·.2)
    let headerTexts (calls : Array String) :=
      (calls.filter (!symbols.contains ·)).map fun symbol => s!"{printable symbol} (lean.h)"
    let (sectionTexts, initializerTexts, tableBodies, natBodies, ofNatBodies) := match header with
      | .ok calls => (headerTexts calls.functionSection, headerTexts calls.initializer,
          calls.tableBodies, calls.natCompareBodies, calls.ofNatBodies)
      | .error _ => (#[], #[], #[], #[], #[])
    -- The once reads that the lowering defines, such as `lean_obj_once`, are internal,
    -- and the externals their cold paths call, such as `lean_obj_once_cold`, are among
    -- `sectionTexts`.
    let (onceTexts, coldTexts) := match header with
      | .ok calls => (calls.onceBodies.map (s!"{printable ·} (lean.h)"),
          (headerTexts calls.onceDependencies).filter
            fun text => sectionTexts.contains text || initializerTexts.contains text)
      | .error _ => (#[], #[])
    -- The C function of an `@[extern]` function (or implementation) that is a function of the
    -- table: each lowered unit that calls it defines its body (`ToClight.headerBodies`).
    let tableBodies := if isExtern moduleEnv (implementationOf moduleEnv name) then tableSymbols
      else tableBodies
    let (defined, external) := externs.partition fun (_, symbol?) =>
      symbol?.any tableBodies.contains
    -- The comparison wrappers that the lowering defines by their bodies: their externals are
    -- the adapted `lean_is_scalar` and the slow paths (`Comparison.big`) that the bodies call.
    let (natDefined, external) := external.partition fun (_, symbol?) =>
      symbol?.any natBodies.contains
    let natExterns := (natCompareExterns (natDefined.filterMap (·.2))).filter
      (!sectionTexts.contains ·)
    -- The `ofNat` conversions that the lowering defines by their bodies: their externals are the
    -- adapted `lean_is_scalar`, `lean_unbox` and the slow paths (`Kind.bigSymbol`).
    let (ofNatDefined, external) := external.partition fun (_, symbol?) =>
      symbol?.any ofNatBodies.contains
    let ofNatTexts := (ofNatExterns (ofNatDefined.filterMap (·.2))).filter
      fun text => !sectionTexts.contains text && !natExterns.contains text
    let unlisted? := match header with
      | .ok _ => none
      | .error reason => some reason
    let mut domains : Array String := #[]
    if let (.certified _, some env) := (verdict, certifying) then
      domains := (← context.run env
        (LeanCodegen.Tactic.Header.stepDomains (externs.map (·.1)))).1
    entries := entries.push
      { name, verdict, externs := external.map externText ++ natExterns ++ ofNatTexts ++
          sectionTexts,
        initializerExterns := initializerTexts, tableBodies := defined.map externText,
        natCompareBodies := natDefined.map externText,
        ofNatBodies := ofNatDefined.map externText, onceBodies := onceTexts,
        coldPathExterns := coldTexts, unlisted?,
        others, csimp, domains, premises := match verdict, certifying with
          | .certified certified, some env => claimPremises env certified.refines
          | _, _ => #[]
        level1Scope := match verdict, certifying with
          | .certified certified, some env => claimScope env certified.refines
          | _, _ => ""
        coldClaim? := match verdict, certifying with
          | .certified certified, some env => claimCold? env certified.refines
          | _, _ => none }
    if arguments.timings then
      IO.eprintln s!"certify: {name} in {(← IO.monoMsNow) - functionStarted} ms"
      (← IO.getStderr).flush
  -- A constant named like a certificate of a name that is not a function of the module, and that
  -- is not itself listed, gets an entry under its own name, so that it counts for `--strict`.
  for (owner, names) in certificates.toList do
    if owners.contains owner then continue
    for name in names do
      if owners.contains (privateToUserName name) then continue
      entries := entries.push { name, externs := #[], others := #[], verdict := .rejected {
        phase := "V (validation)"
        reason := s!"{name} is named like a certificate of {owner}, which is not a function of \
          the module"
        costs := #[] } }
  entries := entries.qsort (nameLt ·.name ·.name)
  if arguments.ground then
    entries := entries.map fun entry =>
      { entry with ground? := groundStatus entry.name entry.verdict }
  -- With `--blockers`, the blockers of the module route and the auxiliaries (`Blockers`), after
  -- every verdict of the report: the decisions on the auxiliaries change none of them.
  let mut auxiliaries : Array Json := #[]
  if arguments.blockers then
    let auxiliariesStarted ← IO.monoMsNow
    let some headerEnv := certifying | throw <| IO.userError notPreloaded
    let scope := Blockers.Scope.of moduleEnv headerEnv controlledImpure
    entries := entries.map fun entry =>
      { entry with blockers? := some (withRuntimeException entry.name entry.verdict
          (withGroundFallback entry.name entry.verdict
            (Blockers.blockersJson (Blockers.blockers? scope entry.name)))) }
    let auxiliaryCopied ← IO.mkRef (← copied.get)
    for name in Blockers.auxiliaryNames controlledImpure functions do
      let started ← IO.monoMsNow
      let verdict : List (String × Json) ← if !arguments.auxiliaries then
          pure [("status", "not run"), ("reason", "not decided (`--auxiliaries` decides it)")]
        else if !Blockers.decided name then
          pure [("status", "not run"), ("reason", "a boxed entry, not decided")]
        else
          try
            let (verdict, _) ← decideFunction context moduleEnv provenance certifying
              auxiliaryCopied #[] name
            pure <| match verdict with
              | .certified certified =>
                  [("status", "certified"), ("fragment", certified.fragment)]
              | .rejected rejection =>
                  [("status", "not certified"), ("phase", rejection.phase),
                    ("reason", rejection.reason)]
          catch error => pure [("status", "not run"), ("reason", toString error)]
      auxiliaries := auxiliaries.push <| Json.mkObj <|
        ([("name", toString name), ("nameComponents", nameComponents name)] :
          List (String × Json)) ++ verdict ++
          [("blockers", Blockers.blockersJson (Blockers.blockers? scope name))]
      if arguments.timings then
        IO.eprintln s!"certify: auxiliary {name} in {(← IO.monoMsNow) - started} ms"
        (← IO.getStderr).flush
    if arguments.timings then
      IO.eprintln s!"certify: auxiliaries of {arguments.module} in \
        {(← IO.monoMsNow) - auxiliariesStarted} ms"
  let (csimp, _) ← untrustedCsimp context moduleEnv (csimpEntries moduleEnv).toArray replayed
  let axioms := union <| entries.map (fun entry =>
    match entry.verdict with
    | .certified certified => certified.axioms
    | .rejected _ => #[]) |>.push moduleAxiomNames
  let externs := union (entries.map (·.externs))
  let initializerExterns := (union (entries.map (·.initializerExterns))).filter
    (!externs.contains ·)
  let tableBodies := (union (entries.map (·.tableBodies))).filter (!externs.contains ·)
  let natCompareBodies := (union (entries.map (·.natCompareBodies))).filter (!externs.contains ·)
  let ofNatBodies := (union (entries.map (·.ofNatBodies))).filter (!externs.contains ·)
  let onceBodies := union (entries.map (·.onceBodies))
  let coldPathExterns := (union (entries.map (·.coldPathExterns))).filter
    (externs ++ initializerExterns).contains
  let others := union (entries.map (·.others))
  let certifiedCount := (entries.filter fun entry =>
    match entry.verdict with | .certified _ => true | .rejected _ => false).size
  let rejectedCount := entries.size - certifiedCount
  let policy := TrustPolicy.ofTrustedBase axioms (csimp.map (·.1.thmName))
  let listText (texts : List String) := if texts.isEmpty then "none" else ", ".intercalate texts
  if arguments.json then
    IO.println <| Json.compress <| Json.mkObj <| ([
      ("module", toString arguments.module),
      ("functions", Json.arr (entries.map (·.json arguments.timings))),
      ("trusted", Json.mkObj ([("axioms", toJson (axioms.map toString)),
        ("externs", toJson externs),
        ("initializerExterns", toJson initializerExterns),
        ("tableBodies", toJson tableBodies)] ++
        (if natCompareBodies.isEmpty then []
          else [("natCompareBodies", toJson natCompareBodies)]) ++
        (if ofNatBodies.isEmpty then []
          else [("ofNatBodies", toJson ofNatBodies)]) ++
        (if onceBodies.isEmpty then []
          else [("onceBodies", toJson onceBodies), ("coldPathExterns", toJson coldPathExterns)]) ++
        [("csimp", Json.arr (csimp.map fun (entry, reason) => Json.mkObj [
          ("name", toString entry.thmName), ("nameComponents", nameComponents entry.thmName),
          ("replaces", toString entry.fromDeclName), ("by", toString entry.toDeclName),
          ("reason", reason)])),
        ("otherModuleCalls", toJson (others.map toString))])),
      ("trustPolicy", policy.json),
      ("certified", certifiedCount), ("notCertified", rejectedCount)] : List (String × Json)) ++
      (if arguments.blockers then [("auxiliaries", Json.arr auxiliaries)] else [])
  else
    IO.println s!"module {nameText arguments.module}"
    IO.println threatModelLine
    for entry in entries do
      IO.println entry.line
      for premise in entry.premises do
        IO.println s!"  premise: {premise}"
      for domain in entry.domains do
        IO.println s!"  domain: {domain}"
      if let some (cold, premises) := entry.coldClaim? then
        IO.println s!"  cold claim: {nameText cold} (OnceColdCallRefines)"
        for premise in premises do
          IO.println s!"    cold premise: {premise}"
      -- `f.codegen.returnsValue` (`Certified.returnsValue?`): at every argument, the call returns the
      -- Lean definition applied, with or without `f.codegen.returns` (whose result is that of the LCNF
      -- interpreter when it is not the Lean definition applied)
      if let .certified { returnsValue? := some value, .. } := entry.verdict then
        IO.println s!"  returns the Lean definition applied: {nameText value}"
      if let some ground := entry.ground? then
        IO.println s!"  ground: {ground.status}: \
          {" ".intercalate ((ground.reason.splitOn "\n").map (printable ·.trimAscii.toString))}"
      if arguments.timings then
        match entry.verdict with
        | .certified certified => IO.println s!"  costs: {certified.costText}"
        | .rejected rejection =>
            unless rejection.costs.isEmpty do
              IO.println s!"  costs: {StepCost.report rejection.nodes rejection.costs}"
    IO.println s!"trusted axioms: {listText (axioms.toList.map nameText)}"
    IO.println s!"trusted external C functions: {listText externs.toList}"
    IO.println s!"trusted external C functions of the module initializer: \
      {listText initializerExterns.toList}"
    IO.println s!"lean.h functions defined by their table body: {listText tableBodies.toList}"
    unless natCompareBodies.isEmpty do
      IO.println s!"lean.h comparison wrappers defined by their bodies \
        (`EmitC.NatCompareClight`, lean.h:1734-1778, 1871-1877, 2077-2128), whose calls of the \
        adapted lean_is_scalar, of lean_unbox and of the slow paths are among the trusted external \
        C functions: {listText natCompareBodies.toList}"
    -- The `ofInt` conversions `lean_int8_of_int` to `lean_isize_of_int` apart from the `ofNat`
    -- ones.
    let (ofIntBodies, ofNatBodies) := ofNatBodies.partition fun text =>
      LeanCodegen.EmitC.OfNatClight.Kind.all.any fun kind => text.startsWith s!"{kind.ofIntSymbol} "
    -- `lean_nat_to_int`, the C function of `Int.ofNat`, apart from the conversions.
    let (natToIntBodies, ofNatBodies) := ofNatBodies.partition
      (·.startsWith s!"{LeanCodegen.EmitC.NatToIntClight.symbol} ")
    -- The `Int` arithmetic `lean_int_neg` to `lean_int_mul` (`EmitC.IntArithClight.Kind`) and
    -- `lean_int8_to_int` to `lean_int32_to_int` (`EmitC.IntArithClight.Signed`) apart from the
    -- conversions.
    let (intArithBodies, ofNatBodies) := ofNatBodies.partition fun text =>
      (LeanCodegen.EmitC.IntArithClight.Kind.all.any fun kind => text.startsWith s!"{kind.symbol} ") ||
        LeanCodegen.EmitC.IntArithClight.Signed.all.any fun signed =>
          text.startsWith s!"{signed.symbol} "
    unless ofNatBodies.isEmpty do
      IO.println s!"lean.h ofNat conversions defined by their bodies (`EmitC.OfNatClight`, \
        lean.h:2154, 2192, 2229, 2267, 2313, 2382, 2523, 2663, 2803, 2945), whose calls of the \
        adapted lean_is_scalar, of lean_unbox and of the slow paths are among the trusted \
        external C functions: {listText ofNatBodies.toList}"
    unless ofIntBodies.isEmpty do
      IO.println s!"lean.h ofInt conversions defined by their bodies (`EmitC.OfNatClight`, \
        lean.h:2370, 2511, 2651, 2791, 2933, with lean_scalar_to_int64 at lean.h:1863), whose \
        calls of the adapted lean_is_scalar, of lean_unbox and of the slow paths are among the \
        trusted external C functions: {listText ofIntBodies.toList}"
    unless natToIntBodies.isEmpty do
      IO.println s!"lean.h lean_nat_to_int defined by its body (`EmitC.NatToIntClight`, \
        lean.h:1879-1889), whose calls of the adapted lean_is_scalar, of lean_unbox and of \
        lean_big_size_t_to_int are among the trusted external C functions: \
        {listText natToIntBodies.toList}"
    unless intArithBodies.isEmpty do
      -- The lines of `lean_int8_to_int` to `lean_int32_to_int` only when the unit defines one.
      let toIntLines :=
        if intArithBodies.any fun text => LeanCodegen.EmitC.IntArithClight.Signed.all.any
            fun signed => text.startsWith s!"{signed.symbol} " then
          "lean_int8_to_int to lean_int32_to_int at lean.h:2394, 2535 and 2675, "
        else ""
      IO.println s!"lean.h Int arithmetic defined by its bodies (`EmitC.IntArithClight`, \
        lean.h:1891-1897, 1906-1928, {toIntLines}with lean_scalar_to_int64 at lean.h:1863 and \
        lean_int64_to_int at lean.h:1856), whose calls of the adapted lean_is_scalar, of \
        lean_unbox, of the slow paths and of lean_big_int64_to_int are among the trusted external \
        C functions: {listText intArithBodies.toList}"
    unless onceBodies.isEmpty do
      -- `lean_obj_once` at lines 3516-3521, the integer once reads at lines 3525-3566 and the
      -- floating once reads `lean_float32_once` and `lean_float_once` at lines 3570-3584
      let floatOnce := [LeanCodegen.EmitC.OnceHeaderClight.ScalarOnceKind.float32, .float].map
        fun kind => s!"{kind.onceName} (lean.h)"
      let onceLines := if onceBodies.all (· == s!"{LeanCodegen.EmitC.OnceHeaderClight.onceName} \
        (lean.h)") then "3516-3521"
        else if onceBodies.any (floatOnce.contains ·) then "3516-3584" else "3516-3566"
      IO.println s!"lean.h functions defined by their bodies as internal helpers of the lowered \
        program for its once cells (`EmitC.OnceHeaderClight`, lean.h:{onceLines}): \
        {listText onceBodies.toList}; among the trusted external C functions, reached only on \
        their cold path (a once cell not yet filled): {listText coldPathExterns.toList}"
    -- The contract route: its claim is level 1 under the contract scope, its own sub-column.
    let contracted := entries.filter fun entry => match entry.verdict with
      | .certified certified => certified.fragment == "contract"
      | .rejected _ => false
    let contractExterns :=
      LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.layerRegistry.map (·.spec.name)
    unless contracted.isEmpty do
      IO.println s!"certified at level 1 under the contract scope (fragment contract; the runtime \
        `EndToEnd.contractRuntime`, at every entry world and entry heap, from every call world \
        that extends the entry world where the ghost `MpzGhost.withWord` of the entry heap reads \
        each MPZ object of the source heap (`MpzTied`), assuming the lean.h externals \
        {listText contractExterns} meet their contracts in `LeanCodegen.Runtime.Contract`): \
        {listText (contracted.toList.map (nameText ·.name))}"
    -- The contract route at once reads: also under the premise `OnceStatics.Warm caller`
    -- (`ContractOnceCallRefines`).
    let contractWarm := contracted.filter (·.premises.contains "OnceStatics.Warm caller")
    unless contractWarm.isEmpty do
      IO.println s!"of these, certified under the premise that the once cells read are warm \
        (OnceStatics.Warm caller; fragment contract; from the caller worlds whose once cell of \
        each closed term the body reads through its once read is filled, its state word 1, and \
        whose slot holds the stored value): \
        {listText (contractWarm.toList.map (nameText ·.name))}"
    -- The ground route: its claim is level 1 at the initial memory of the program with the
    -- values of the statics and the run of the body (`GroundStringInitialRuns`,
    -- `claimRunsBody`), with the values (`GroundStringInitialRefines`, `claimTiesStrings`), with
    -- the constructor literals and the run of a cases body (`GroundConstructorInitialRuns`,
    -- `claimRunsCases`), with the constructor objects (`GroundConstructorInitialRefines`,
    -- `claimTiesConstructors`) or
    -- without them (`GroundInitialRefines`), with no premise, or level 1 under the premise
    -- `GroundStatics.Placed caller` (`GroundCallRefines`).
    let grounded := entries.filter fun entry => match entry.verdict with
      | .certified certified => certified.fragment == "ground"
      | .rejected _ => false
    let tiesStrings (entry : Entry) : Bool := match entry.verdict, certifying with
      | .certified certified, some env => claimTiesStrings env certified.refines
      | _, _ => false
    let runsBody (entry : Entry) : Bool := match entry.verdict, certifying with
      | .certified certified, some env => claimRunsBody env certified.refines
      | _, _ => false
    let tiesConstructors (entry : Entry) : Bool := match entry.verdict, certifying with
      | .certified certified, some env => claimTiesConstructors env certified.refines
      | _, _ => false
    let runsCases (entry : Entry) : Bool := match entry.verdict, certifying with
      | .certified certified, some env => claimRunsCases env certified.refines
      | _, _ => false
    let groundedRuns := grounded.filter fun entry => entry.premises.isEmpty && runsBody entry
    let groundedStrings := grounded.filter fun entry =>
      entry.premises.isEmpty && tiesStrings entry && !runsBody entry
    let groundedCases := grounded.filter fun entry => entry.premises.isEmpty && runsCases entry
    let groundedConstructors := grounded.filter fun entry =>
      entry.premises.isEmpty && tiesConstructors entry && !runsCases entry
    let groundedInitial := grounded.filter fun entry =>
      entry.premises.isEmpty && !tiesStrings entry && !tiesConstructors entry
    let groundedPlaced := grounded.filter (·.premises.contains "GroundStatics.Placed caller")
    unless groundedRuns.isEmpty do
      IO.println s!"certified at level 1 at the initial memory of f.codegen.program with the \
        values of the statics and the run of the body (fragment ground; the ground statics \
        f.codegen.statics are placed in the initial memory, from the source state that holds at \
        the address of each static the ground string object of the String that its declaration \
        in f.codegen.record denotes, whose bytes (StringObject.bytes) the initial memory holds \
        at the block of that address and every Clight run from it over a runtime whose external \
        calls preserve the read-only blocks keeps (RunsKeepBytes), for every argument of the \
        parameter types and all Clight argument values related to it and cast to the parameter \
        types, the function returns a value related to the address of the static its body reads \
        and returns): \
        {listText (groundedRuns.toList.map (nameText ·.name))}"
    unless groundedStrings.isEmpty do
      IO.println s!"certified at level 1 at the initial memory of f.codegen.program with the \
        values of the statics (fragment ground; the ground statics f.codegen.statics are placed \
        in the initial memory, from every source state in AllocationStateRelation with the \
        initial world, one of which holds at the address of each static the ground string object \
        of the String that its declaration in f.codegen.record denotes, whose bytes \
        (StringObject.bytes) the initial memory holds at the block of that address and every \
        Clight run from it over a runtime whose external calls preserve the read-only blocks \
        keeps (RunsKeepBytes)): \
        {listText (groundedStrings.toList.map (nameText ·.name))}"
    unless groundedCases.isEmpty do
      IO.println s!"certified at level 1 at the initial memory of f.codegen.program with the \
        constructor literals of the statics and the run of the body (fragment ground; the ground \
        statics f.codegen.statics are placed in the initial memory, from every source state in \
        AllocationStateRelation with the initial world, one of which holds at the address of \
        each static the uncounted constructor object of the tag and the boxed payloads of the \
        constructor that its declaration in f.codegen.record returns (constructorLiteral?), \
        which represents it in the initial memory at the block of that address and in the final \
        memory of every Clight run from it over a runtime whose external calls preserve the \
        read-only blocks (RunsKeepConstructor), and on immediate arguments of the parameter types \
        whose selecting argument has the tag of an arm that reads a static and returns it \
        (casesReturn?), the function returns the pointer to the block of the address of that \
        static, which represents its object in the final memory): \
        {listText (groundedCases.toList.map (nameText ·.name))}"
    unless groundedConstructors.isEmpty do
      IO.println s!"certified at level 1 at the initial memory of f.codegen.program with the \
        constructor objects of the statics (fragment ground; the ground statics f.codegen.statics \
        are placed in the initial memory, from every source state in AllocationStateRelation with \
        the initial world, one of which holds at the address of each static the uncounted \
        constructor object with the tag and the boxed object fields of the constructor static \
        (const lean_ctor_object, m_rc = 0, m_cs_sz) that its pointer global points to, which \
        represents it in the initial memory at the block of that address): \
        {listText (groundedConstructors.toList.map (nameText ·.name))}"
    unless groundedInitial.isEmpty do
      IO.println s!"certified at level 1 at the initial memory of f.codegen.program (fragment \
        ground; the ground statics f.codegen.statics are placed in the initial memory, from \
        every source state in AllocationStateRelation with the initial world, one of which holds \
        an uncounted object at the address of each static): \
        {listText (groundedInitial.toList.map (nameText ·.name))}"
    unless groundedPlaced.isEmpty do
      IO.println s!"certified at level 1 under the premise GroundStatics.Placed caller (fragment \
        ground; from the caller worlds that place the ground statics f.codegen.statics at their \
        reserved blocks): {listText (groundedPlaced.toList.map (nameText ·.name))}"
    -- The once route: its claim is level 1 under the premise `OnceStatics.Warm caller`
    -- (`OnceCallRefines`), that the once cells the body reads are warm.
    let onceWarm := entries.filter fun entry =>
      entry.premises.contains "OnceStatics.Warm caller" &&
        !contractWarm.any (·.name == entry.name)
    unless onceWarm.isEmpty do
      IO.println s!"certified at level 1 under the premise that the once cells read are warm \
        (OnceStatics.Warm caller; fragment once; from the caller worlds whose once cell of each \
        closed term the body reads through its once read is filled, its state word 1, and whose \
        slot holds the stored value): {listText (onceWarm.toList.map (nameText ·.name))}"
    -- The cold claim of the once route: `OnceColdCallRefines` under the premises of its
    -- statement (`coldClaimPremises`, printed under each function), at the scalar once reads.
    let onceCold := entries.filter (·.coldClaim?.isSome)
    unless onceCold.isEmpty do
      IO.println s!"also certified at level 1 from a cold or warm once cell under the premises \
        of its statement printed under each function: at each read, the value has the IR type of \
        the read, the lowered program defines its initializer and the initializer refines the \
        value (OnceInitRefines; OnceStatics.ColdOrWarm caller; fragment once; \
        f.codegen.refines_cold, at the scalar once reads lean_uint8_once to lean_float_once at \
        the head of the body, not lean_obj_once): \
        {listText (onceCold.toList.map (nameText ·.name))}"
    let restricted := entries.filter (!·.domains.isEmpty)
    unless restricted.isEmpty do
      IO.println s!"certified only on the domains of the source steps of the externs they call, \
        printed under each function as domain: (the source model has no step of such an extern \
        outside its domain, so the claim says nothing about the runs that call it there): \
        {listText (restricted.toList.map (nameText ·.name))}"
    let unlisted := entries.filter (·.unlisted?.isSome)
    unless unlisted.isEmpty do
      IO.println s!"functions whose calls of lean.h are not listed, the transparent emitter \
        failing on their C: {listText (unlisted.toList.map (nameText ·.name))}"
    IO.println s!"trusted @[csimp] theorems of the module: {listText (csimp.toList.map csimpText)}"
    IO.println s!"calls into other modules, bodies not followed: \
      {listText (others.toList.map nameText)}"
    IO.println (policy.line nameText)
    IO.println s!"summary: {certifiedCount} certified, {rejectedCount} not certified"
  if !arguments.bridge.isEmpty then
    let some env := certifying | throw <| IO.userError notPreloaded
    -- A private function is requested without its `_private` prefix: its certificates are
    -- named after the constant that this run decided (`Bridge.Request.constant`), the function
    -- of that name, or else the one whose name without the prefix it is.
    let requests := arguments.bridge.map fun request =>
      match entries.find? (·.name == request.function) <|>
          entries.find? (privateToUserName ·.name == request.function) with
      | some entry => { request with constant := entry.name }
      | none => request
    let routeOf (request : Bridge.Request) : Option String :=
      match entries.find? (·.name == request.constant) with
      | some { verdict := .certified certified, .. } => some certified.fragment
      | _ => none
    let closureOf (request : Bridge.Request) := localClosure env (Bridge.roots #[request]) {}
    -- `--emit-certificate`: the certificate data of each request, from the certifying
    -- environment, staged before the bridge and published by `main` when the run exits 0.
    let emitFailed ← match certificateDirectory? with
      | some directory =>
          Certificate.emit context env moduleEnv arguments.module requests routeOf closureOf
            directory
      | none => pure 0
    let code ← Bridge.run context bridgeEnv writeEnv closureOf
      (bridgeRefusal? entries ·.function) arguments.module requests
      arguments.bridgeDirectory
    if code != 0 then return code
    if emitFailed != 0 then return 1
    -- the entry certificates of the rows of the fragment and of the calls
    -- form, at the bridge's entries, staged after the bridge and published
    -- with the certificates
    if let some directory := certificateDirectory? then
      let entryFailed ← Certificate.emitEntries context env moduleEnv arguments.module requests
        routeOf closureOf (← Bridge.entryPoints.get) directory
      if entryFailed != 0 then return 1
  for name in arguments.allowed do
    unless policy.extra.any fun extra => name == toString extra || name == nameText extra do
      IO.eprintln s!"certify: --allow-axiom {name}: not a name of the trusted base beyond \
        propext, Classical.choice and Quot.sound"
  let unadmitted := policy.unadmitted nameText arguments.allowed
  if arguments.strict && !unadmitted.isEmpty then
    IO.eprintln s!"certify: --strict: no --allow-axiom admits \
      {", ".intercalate (unadmitted.toList.map nameText)} of the trusted base"
  return if arguments.strict && (rejectedCount > 0 || !unadmitted.isEmpty) then 1 else 0

/-- Certify the functions of the module and print the report; the exit code (`runWith` without
`--emit-certificate`). -/
def run (arguments : Arguments) : IO UInt32 :=
  runWith arguments none

end LeanCodegenCertify

/--
The entry point of `lake exe certify`; with `--compcert`, the exporter of
`LeanCodegenCertify.CompCert`.
-/
def main (args : List String) : IO UInt32 := do
  if let "--compcert" :: rest := args then
    match LeanCodegenCertify.CompCert.parseArguments rest {} with
    | some arguments => return ← LeanCodegenCertify.CompCert.run arguments
    | none => IO.eprintln LeanCodegenCertify.CompCert.usage; return 2
  let (args, certificateDirectory?) := LeanCodegenCertify.certificateArguments args
  match LeanCodegenCertify.parseArguments args {} with
  | some arguments =>
      -- `--bridge`: the outputs of earlier runs (the bridge module, and with `--emit-certificate`
      -- the certificates of the requests) are removed before anything else, so that no failure of
      -- this run (before the bridge starts or in it) leaves them in place. Both removals are tried,
      -- so that a failure at one directory leaves no earlier output at the other; a failure of
      -- either or of its lock (for example in a read-only directory without `.lock`) is the one
      -- failure line of the bridge, exit 1, before any check.
      unless arguments.bridge.isEmpty do
        let mut errors : Array String := #[]
        try LeanCodegenCertify.Bridge.invalidate arguments.bridgeDirectory arguments.module
        catch error => errors := errors.push (toString error)
        if let some directory := certificateDirectory? then
          try LeanCodegenCertify.Certificate.invalidate directory arguments.bridge
          catch error => errors := errors.push (toString error)
        unless errors.isEmpty do
          return ← LeanCodegenCertify.Bridge.notWritten
            (LeanCodegenCertify.Bridge.moduleOf arguments.module)
            ("; ".intercalate errors.toList.eraseDups)
      match certificateDirectory? with
      | none => LeanCodegenCertify.run arguments
      | some directory =>
          -- the certificates are published only when the run exits 0; a failure retracts only
          -- this run's publications (`retract`)
          let code ← try LeanCodegenCertify.runWith arguments certificateDirectory?
            catch error =>
              LeanCodegenCertify.Certificate.retract directory arguments.bridge; throw error
          LeanCodegenCertify.Certificate.publish directory arguments.module arguments.bridge code
  | none =>
      IO.eprintln "usage: lake exe certify [--json] [--strict] [--allow-axiom <name>]... \
        [--timings] [--ground] [--blockers] [--auxiliaries] [--bridge <f> <arguments>]... \
        [--bridge-dir <Directory>] [--emit-certificate <Directory>] [--package <Package>] \
        <Module>"
      return 2
