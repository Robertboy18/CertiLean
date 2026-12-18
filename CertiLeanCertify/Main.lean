/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Header.Domain
import CertiLeanCertify.Blockers
import CertiLeanCertify.Claim
import CertiLeanCertify.Controlled
import CertiLeanCertify.Extern
import CertiLeanCertify.Residual
import CertiLeanCertify.Statement
import CertiLeanCertify.TrustPolicy

/-!
# `lake exe certify`

`lake exe certify [--json] [--statements] [--strict] [--timings] [--ground] [--ground-batch <n>] [--blockers]
[--auxiliaries] [--package <Package>] <Module>`
elaborates
the source of the module `<Module>` (found under the working directory, then `tests/`, then the
toolchain's `src/lean/`) with the module's own imports, as a module of the Lake package
`<Package>` when given. Only local sources default to the root package of the Lake manifest `lake-manifest.json` of the working directory, when there
is one (`manifestPackage?`; Lake elaborates a module of a package with the package set, which the
compiler's C symbol names depend on, and the `#guard_msgs` of a test that prints them), then
decides each function of the module: a function is
*certified* when the kernel checks the theorem `f.certified.refines` generated
for its current recording (on the call route, the closure route and the header route its
`Computes` theorem `f.certified.computes`, which is not a refinement of the recorded LCNF body: the
JSON report gives it the field `"certificate": "computes"`; at a level-(3) header row its
level-(3) theorem `f.certified.total` alone, with `"certificate": "total"`; `Certified.kind`), and
*not certified* otherwise, with the phase and
the reason. A function is certified only when the kernel checks again, in the environment of
the module's imports, the declarations of the module that the function and the constants of the
module named like its certificates depend on, the proofs of theorems included (`replayClosure`):
a declaration that the module adds without the kernel's check, as under
`set_option debug.skipKernelTC true`, cannot certify a function. A function whose decision reaches
a limit of Lean (`maxRecDepth`, `maxHeartbeats`: a runtime exception, which `try`/`catch` in
`CoreM` and `MetaM` does not catch, passed on by `Context.run` as `runtimeException?`) is not
certified in the phase `X (runtime exception)` with the exception's message in its reason and, with
`--blockers`, one blocker of the class `runtimeException` (`runtimeRejection`,
`withRuntimeException`); the other functions of the module keep their verdicts
(at `deepPlus`; `inf` (the once route at a filtered input), which reached the limit in an
earlier version, is now certified).

The record phase runs in the environment after certify's own compilation of the module
(`recordDeclaration`, `compileControlled`, below), the bridge phase in the module's environment
(`bridgeRecorded`), as does `constructorCounts`, which
reads the source types of the parameters, and the recording is added to a
second environment, which imports the module's imports and `Tactic.Certify.Certify` and has
`<Module>` as its main module (`certifyingEnvironment`), where the kernel checks the certificate (`addRecorded`,
`certifyRecorded`). Certify imports this second environment once, after the module's imports and
before the first command of the module elaborates, so the .olean files it is read from are read
before any code of the module runs. The module therefore need not import the certifying
machinery, and the C file that the bridge compares with the recording is the module's own. Before
`certifyRecorded`, the definition of `f` and the constants it uses that the
second environment lacks are added to it, each checked by the kernel
(`missingDependencies`), since the statement of `f.certified.total` names `f`; when `f` uses a
constant of the module under a name the second environment has for another constant, `f` is not
certified, since the copy of `f` would name the other constant, and `f.certified.total` is
accepted only when the `f` of the second environment and the constants it uses agree with the
module's (`constantDisagreement`). Both checks are one comparison (`originDisagreement`): a
constant both import from the same module agrees, and so does the same declaration, whether a
copy made for an earlier function or, for a module of Init or Std that the second environment
imports itself, the constant it imports from the module;
the line of a function with `f.certified.total` lists it after
`f.certified.returns`, with its scope in brackets (`TotalScope.text`: the runtime interfaces and the
representations of the arguments and of the result), and its JSON object has the fields `total`,
`level3Scope` (`TotalScope.toJson`) and `totalReason`, and the field `returnsValue`: the name of
`f.certified.returnsValue` (`Certified.returnsValue?`: at every argument, the result of the
function as the Lean definition applied, from `f.certified.total`; printed on the line `returns the
Lean definition applied` of the plain report), or null. When the module
has constants named like those the certification of `f` adds (`certificateOwner?`:
`f.certified.s` for every generated suffix `s`, `record`, `refines`, `returns`, `total` and
`residual` among them, and the callee constants of the call route), for example by
`certilean f`, `certilean_record f` or by hand, `checkCertificate` accepts them only if
each is the constant generated afresh under its name (one that certify added, not a constant of
the module copied as a dependency, `decideFunction`), every constant they depend on agrees
with the generated constants and their axioms pass the audit; otherwise `f` is not certified.
Every definition and opaque constant of the module is listed as a function (one named
`certified` or `A.certified` too), except matchers, splitters without a separately compiled alias of
a matcher in the same module, auxiliary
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
it is one of the table, `tableSymbols`) of the certified functions, and on a line of its own those
of the functions that are not certified (`rejectedBindings`), and the `dec` wrappers of the
comparisons that the lowered C file defines by their bodies (`natCompareBodies`,
`ToClight.natCompareBodies`), whose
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

A function whose residual `f.certified.residual` certify leaves open (the validator route leaves
holes in its body, or the call route a callee whose derivation fails) is decided again when the
module closes that residual with `certilean f by tac`: certify runs no tactic of the
module, but closes the residual it generates with the proof the module's command left in its
certificates (`moduleResidualProof?`, `closeWithModuleProof`). That proof must have the type of
the generated residual, the constants of the module it uses are compared with the generated
certificates or copied, each checked by the kernel (`copyProofDependencies`), and the kernel
checks the proof again in the theorem the residual closes, whose axioms pass the audit.

certify accepts compiler data only from its own compilation of the module (`compileControlled`). After the last command, Lean's compiler of certify's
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
constant`), or the declaration of a constant of an imported module that the module compiled again.
Neither is any function of the module that Lean's compiler compiled when a call of the compiler,
while the module elaborated, ran with passes other than Lean's built-in ones
(`passesCustomized?`; the reason starts with `compiler passes customized`).
The code of the module and of its imports runs in certify's process, and the check assumes that it
leaves certify's own code as it is; the second line of the plain report says so
(`threatModelLine`, "Untrusted modules").

The output is one line per function, in name order, or a JSON object with
`--json`. With `--statements`, the JSON also records each certified theorem's role, elaborated
type and axiom dependencies from the certifying environment. Equality of these type trees does
not compare the definitions their constants denote. The plain output prints names by `nameText`,
different for different names and on one line, and the reasons with control characters escaped
(`printable`); the JSON object of a name
has the list of its components too (`nameComponents`). The line and the JSON object of a function
list the `@[csimp]` theorems of the module in force where certify compiled it again: those of the
environment after the last command that were in force where the module's call of Lean's compiler
began (`csimpAtCall`). A function the validator route leaves with holes in the
witness of its body is not certified in the phase `G (residual)`; its line ends with the
statement of `f.certified.residual`, and its JSON object has the field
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

The ground route runs on a simple ground declaration without `[init]` first: it certifies the
declaration with `f.certified.groundRefines` (`groundVerdict?`, fragment `groundConstant`) when the
route adds it, and the summary lists these declarations. With `--ground`, certify decides the
functions with the option `certified.ground` set, under which phase S rejects the others with what the
route says (`groundRejection`), and each function gets what the route says of it (`groundStatus`):
in JSON the field `"ground": {"status": <status>, "reason": <reason>}`, and in the plain output the
line `  ground: <status>: <reason>` after the function's line. The status is `certified` when the
route certifies the function, `checked` when the route checks `f.certified.ground` with the kernel and
phase S rejects the function, `exists` when the environment where certify decides `f` has
`f.certified.ground`, `failed` when the route fails, each with the sentence of the reason that says
so, and `notRun` for a function on which the route does not run.

With `--ground-batch <n>`, before it decides the functions, certify runs the ground route on
batches of the simple ground declarations of the module, each batch at most `n` declarations with
the local declarations they use (`batchGround`): the kernel then evaluates the pipeline once per batch instead of once
per declaration, and each declaration of a batch that the route certifies is certified from the
`f.certified.groundRefines` of the batch (`groundVerdict?`), whose statement is about the program of
the batch's recording. A batch that fails leaves the environment as before, and its declarations
are decided alone. With `--timings` the standard error gets a line
`certify: ground batch of <k> (<d> declarations): <c> certified in <ms> ms` for each batch.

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
a boxed entry, which is not decided (`Blockers.decided`), and when the decision throws. On
`Std.Data.DTreeMap.Internal.Operations` these decisions took 531 s, more than the 470 s of its 108
functions, so the corpus run passes `--blockers` alone. Under `--timings`, the standard error
gets `certify: auxiliaries of <Module> in <ms> ms`. Without `--blockers` the report has neither
field; the text report is the same with and without it.

-/

open Lean Elab
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- The options of a run. -/
structure Arguments where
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
  0, the default, runs it on each declaration alone. -/
  groundBatch : Nat := 0

/-- Read the command line. -/
def parseArguments : List String → Arguments → Option Arguments
  | [], parsed => if parsed.module.isAnonymous then none else some parsed
  | "--json" :: rest, parsed => parseArguments rest { parsed with json := true }
  | "--statements" :: rest, parsed => parseArguments rest { parsed with json := true, statements := true }
  | "--strict" :: rest, parsed => parseArguments rest { parsed with strict := true }
  | "--timings" :: rest, parsed => parseArguments rest { parsed with timings := true }
  | "--ground" :: rest, parsed => parseArguments rest { parsed with ground := true }
  | "--blockers" :: rest, parsed => parseArguments rest { parsed with blockers := true }
  | "--auxiliaries" :: rest, parsed => parseArguments rest { parsed with auxiliaries := true }
  | "--ground-batch" :: size :: rest, parsed =>
      size.toNat?.bind fun size => parseArguments rest { parsed with groundBatch := size }
  | "--package" :: package :: rest, parsed =>
      parseArguments rest { parsed with package? := some package }
  | "--allow-axiom" :: name :: rest, parsed =>
      parseArguments rest { parsed with allowed := parsed.allowed.push name }
  | name :: rest, parsed =>
      if parsed.module.isAnonymous && !name.startsWith "-" then
        parseArguments rest { parsed with module := name.toName }
      else none

/-- A splitter realized for an imported matcher is not a function of this module. A splitter
that Lean compiles as a separate alias of a local matcher is: its recording has its own C
symbol, whether the matcher is public or private. -/
private def reportSplitter (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  match name with
  | .str parent "splitter" => Id.run do
    let publicParent := privateToUserName parent
    unless Meta.isMatcherCore env parent || Meta.isMatcherCore env publicParent do return true
    let .defnInfo definition := info | return false
    let .const matcher _ := definition.value | return false
    return (matcher == parent || matcher == publicParent) && Meta.isMatcherCore env matcher &&
      env.constants.map₂.contains matcher && env.constants.map₂.contains name &&
      (Compiler.LCNF.impureExt.getState env).contains name
  | _ => true

/--
Whether `name` is a function of the module that the report lists, unless it is a constant that
the certification of a function generates (see `run`): a definition or an opaque constant that
is not a matcher, a splitter excluded by `reportSplitter`, an
auxiliary recursor or a `noConfusion` construction, and either has a name that is not
internal once its private prefix and macro scopes are erased, or has an impure LCNF
declaration in the module, so that its C code is in the module's C file, or has declaration
ranges, which Lean records for the declarations of the source and not for the constants that
elaboration generates: a private function
(a noncomputable one too), a function whose name starts with an underscore (one with
`@[implemented_by]` or a noncomputable one too), a function a macro
defines under a hygienic name and an initialization function, named or not, are listed, but not
the internal constants that elaboration adds without code, such as `f._sunfold` or the splitter
of a matcher of another module. A recognized constructor index is listed once, under its safe
name, with the recording root of the implementation. The origin decides, not the spelling.
-/
def isReported (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
    specName env name == name &&
    (!(privateToUserName name).eraseMacroScopes.isInternal ||
      ((Compiler.LCNF.impureExt.getState env).find? name).isSome ||
      (declRangeExt.find? env name).isSome || (ctorIdxImplementation? env name).isSome) &&
    !(Meta.isMatcherCore env name) && !isAuxRecursor env name && !isNoConfusion env name &&
    reportSplitter env name info &&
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
What the ground route (`groundRejection`, run with the option `certified.ground`) says of the
function `name` with the verdict `verdict`, read off the sentence that it adds to the reason of
phase S: `checked` from `the ground route checks ...`, `exists` from `name.certified.ground exists:
...`, `failed` from `the ground route fails: ...`, each with that sentence up to the end of the
reason (the first of them in the reason when there are several); `certified` when the ground
route certifies the function (the fragment `groundConstantFragment`); and `notRun` when the reason
has none of them or another route certifies the function.
-/
def groundStatus (name : Name) (verdict : Verdict) : GroundStatus :=
  let notRun : GroundStatus := { status := "notRun", reason := "the ground route does not run on \
    the function: it runs in phase S on a simple ground declaration without [init] only" }
  match verdict with
  | .certified certified =>
      if certified.fragment == groundConstantFragment then
        { status := "certified", reason := s!"the ground route certifies {name} with \
            {certified.refines}: in the initial memory of the program, its global points to a \
            static object graph that represents the value that every run of its body in the \
            closed source semantics of the recording returns" }
      else notRun
  | .rejected rejection =>
      let sentences := [("exists", s!"{name ++ `certified ++ `ground} exists: "),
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
  /-- The physical recording root when the compiler implements this safe definition separately. -/
  implementation? : Option Name := none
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
  /-- How the C text of a certified function was compared with Lean's emitter
  (`BridgeComparison.ofVerdict?`), none for a function that is not certified: `exact` with
  `emitCForDecls`; `adapted` when the bridge phase compared its recording with Lean's emitter on
  its sections alone, with the declarations of the closed terms whose chains it leaves out adapted
  (`Recording.isCut`, `declareCut (emitSection ...)`), so that its C text is that of an adapted
  file, not of the module's C file; `header` for a function of the header route, which certifies
  the lean.h body of its header row before the record and bridge phases (`headerVerdict?`). The
  plain report prints the line `  bridge: adapted (...)` under an adapted function, and the JSON
  report has the field `"bridge": "adapted"` or `"bridge": "header"`; a certified function without
  the field was compared with `emitCForDecls` exactly. -/
  bridge? : Option BridgeComparison := none
  /-- Whether certify classifies the statement of the claim of a certified function
  (`claimForm?`): when it does not, `premises` is empty although the statement may have premises,
  and the report says that the claim is unclassified (`claimLines`, `claimFields`). -/
  classified : Bool := true
  /-- The runtime scope of the claim of a certified function (`claimScope`), empty for a function
  that is not certified; the JSON report has it in the field `level1Scope`. -/
  level1Scope : String := ""
  /-- The reached memories of the claim of a certified function and its premises at any other
  memory (`claimReached?`), none for a claim that is not from the reached memories: the plain
  report prints them as the lines `  reached: ...` and `  other memories: ...` (`reachedLines`),
  the JSON report as the fields `reachedScope` and `otherMemoryPremises` (`reachedFields`). -/
  reachedMemories? : Option ReachedMemories := none
  /-- The claim from the memories reached from the initial memory of a certified function, named
  after its source claim `n` as `n_reached` (`claimTheorem`), when its certification generated one
  (`generatedNames`); none otherwise.
  The plain report names it after the source claim and the JSON report lists it in the field
  `theorems`. -/
  reached? : Option Name := none
  /-- The cold claim of a certified function of the once route, `f.certified.refines_cold`, with the
  last component of the name of its head and the premises of its statement (`claimCold?`), none
  otherwise; the JSON report has the theorem and the premises in the field `coldClaim`. -/
  coldClaim? : Option (Name × String × Array String) := none
  /-- The claim from the initial memory of the program of a certified function of the once route,
  `f.certified.refines_initial`, with the premises of its statement (`claimOnceInitial?`), none
  otherwise; the JSON report has it in the field `initialClaim`. -/
  initialClaim? : Option (Name × Array String) := none
  /-- With `--blockers`, the JSON of the blockers of the module route (`Blockers.blockersJson`). -/
  blockers? : Option Json := none
  /-- The header row of a function certified by the header route (fragment `header`,
  `headerRoute?`): its C function, its theorem, and whether its statement has the premise
  `System.Platform.numBits = 64` (`hasPlatformPremise`), and whether it is a level-(3) row
  (`@[header_total]`, `totalRowOf?`), whose theorem is the certificate total; none otherwise. -/
  headerRow? : Option (String × Name × Bool × Bool) := none
  statements? : Option (Array Json) := none
  /-- The layouts of the claimed locals of the claim of a certified function of the covered route
  with reset blocks (`claimLayouts`), empty otherwise; the plain report prints them under the
  function (`layoutLines`) and the JSON report has them in the field `layouts`
  (`layoutFields`). -/
  layouts : Array (Name × List CertiLean.Simulation.Concrete.Heap.ConstructorLayout) := #[]
  /-- The layouts of the parameters of a certified function whose claim places its arguments by a
  heap image (`imageClaim`, `parameterLayouts`), empty otherwise; the plain report prints them
  under the function (`parameterLines`) and the JSON report has them in the field
  `parameterLayouts` (`parameterFields`). -/
  parameterLayouts :
    Array (Name × List CertiLean.Simulation.Concrete.Heap.ConstructorLayout) := #[]

/-- The blockers `blockers` of the function `name` with the verdict `verdict`, and after them, when
the claim of the ground route falls back to `EndToEnd.GroundCallRefines`,
`EndToEnd.StaticCallRefines` or `EndToEnd.StaticCallRefinesAt`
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
exception `message` (a `maxRecDepth` exception would otherwise end the run and lose the report of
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

/-- Decorate the blockers of the emitted implementation with the safe entry's verdict. -/
def Entry.reportBlockers (entry : Entry) (scope : Blockers.Scope) : Json :=
  withRuntimeException entry.name entry.verdict (withGroundFallback entry.name entry.verdict
    (Blockers.blockersJson (Blockers.blockers? scope (entry.implementation?.getD entry.name))))

/-- A recognized implementation already has a report row under its safe name. -/
def unreportedAuxiliaries (env : Environment) (scope : Blockers.Scope) (functions : Array Name) : Array Name :=
  Blockers.auxiliaryNames scope.declarations (functions ++ functions.filterMap (ctorIdxImplementation? env))

/--
One line of the plain report: the names as `nameText` prints them (the total once when it is the
principal certificate, kind `total`), the reason on one line with the
characters that `isUnprintable` accepts escaped (`printable`), the first line of the error of a
failed attempt at the return theorem (`Certified.returnsReason?`, so that no failure is silent),
and, after the `@[csimp]` theorems of the module active while the function was compiled, when
there are some.
-/
def Entry.line (entry : Entry) : String :=
  let headerText : Option (String × Name × Bool × Bool) → String
    | some (symbol, row, platform, total) =>
        let premise := if platform then
          "; under System.Platform.numBits = 64, for 64-bit targets only" else ""
        let certificate := if total then
            "total by the level-(3) header row, arguments and result represented by relations,"
          else "computes by the header row"
        s!"; certificate {certificate} {nameText row}; \
          trusted: {headerTrusted symbol}{premise}"
    | none => ""
  let csimp := if entry.csimp.isEmpty then "" else
    s!" (compiled under @[csimp] {", ".intercalate (entry.csimp.toList.map nameText)})"
  let name := nameText entry.name
  match entry.verdict with
  | .certified certified =>
      let returnsAtCalls := match certified.returnsAtCalls? with
        | some returnsAtCalls => s!", {nameText returnsAtCalls}"
        | none => ""
      -- a failed attempt at `f.certified.returns` (or `f.certified.returnsAtCalls`), its first line
      let failure := match certified.returnsReason? with
        | some reason =>
          let first := ((reason.splitOn "\n").headD "").trimAscii.toString
          s!" (return theorem failed: {printable first})"
        | none => ""
      s!"certified {name}: {nameText certified.refines}\
        {match entry.reached? with | some reached => s!", {nameText reached}" | none => ""}\
        {match certified.returns? with | some returns => s!", {nameText returns}" | none => ""}\
        {match certified.total? with
          | some total => if total == certified.refines then "" else s!", {nameText total}"
          | none => ""}\
        {match certified.totalScope? with | some scope => s!" [{scope.text}]" | none => ""}\
        {returnsAtCalls} \
        (fragment {certified.fragment}{headerText entry.headerRow?}){failure}{csimp}"
  | .rejected rejection =>
      match (rejection.reason.splitOn "\n").map (printable ·.trimAscii.toString) with
      | [] => s!"not certified {name}: {rejection.phase}{csimp}"
      | first :: rest =>
          s!"not certified {name}: {rejection.phase}: {first}\
            {if rest.isEmpty then "" else " " ++ "; ".intercalate rest}{csimp}"

/-- The JSON of the cost of a step; heartbeats in thousands. -/
def _root_.CertiLean.Tactic.Certify.StepCost.json (cost : StepCost) : Json :=
  Json.mkObj [("step", cost.step), ("milliseconds", cost.milliseconds),
    ("heartbeats", cost.heartbeats), ("kernelMilliseconds", cost.kernel.milliseconds),
    ("kernelHeartbeats", cost.kernel.heartbeats), ("size", cost.size)]

/-- The JSON of one function, with the costs of its steps when `timings`. -/
def Entry.json (timings : Bool) (entry : Entry) : Json :=
  let calls : List (String × Json) :=
    (entry.statements?.toList.flatMap fun rows =>
      [("statements", Json.arr rows)] ++
      (entry.reached?.map fun reached => ("reachedTheorem", Json.mkObj
        [("nameComponents", nameComponents reached), ("name", toJson reached.toString)])).toList) ++
    [("externs", toJson entry.externs),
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
    (entry.implementation?.map fun code => ("implementationNameComponents", nameComponents code)).toList ++
    claimFields entry.premises entry.domains entry.bridge? entry.classified ++
    layoutFields entry.layouts ++ parameterFields entry.parameterLayouts ++
    (entry.coldClaim?.map fun (cold, _, premises) => ("coldClaim",
      Json.mkObj [("theorem", toJson cold.toString), ("premises", toJson premises)])).toList ++
    (entry.initialClaim?.map fun (initial, premises) => ("initialClaim",
      Json.mkObj [("theorem", toJson initial.toString), ("premises", toJson premises)])).toList ++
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
        ("theorems", toJson ((#[certified.refines] ++ entry.reached?.toArray ++
          certified.returns?.toArray ++ certified.returnsAtCalls?.toArray).map toString)),
        ("total", toJson (certified.total?.map toString)),
        ("level3Scope", (certified.totalScope?.map TotalScope.toJson).getD Json.null),
        ("totalReason", toJson certified.totalReason?),
        ("returnsValue", toJson (certified.returnsValue?.map toString))]
      Json.mkObj <| fields ++
        (certified.returnsReason?.map fun reason => ("returnsReason", toJson reason)).toList ++
        reachedFields entry.reachedMemories? ++
        [("axioms", toJson (certified.axioms.map toString))] ++
        (if certified.kind == .refines then []
          else [("certificate", toJson certified.kind.text)]) ++
        (entry.headerRow?.map fun (symbol, row, platform, total) => ("headerRow", Json.mkObj
          ([("symbol", toJson symbol), ("theorem", toJson row.toString),
            ("platformPremise", toJson platform)] ++
            (if total then [("total", toJson true)] else []) ++ [
            ("trusted", toJson (headerTrusted symbol))]))).toList ++
        costs ++ calls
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

/-- An external function as the report prints it: its C symbol and its declaration. -/
def externText : Name × Option String → String
  | (name, some symbol) => s!"{printable symbol} ({nameText name})"
  | (name, none) => s!"inline C ({nameText name})"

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
header is `header`: the environment of the module's imports and `Tactic.Certify.Certify`, with the
main module of `header`, so that a constant the module imports is the same constant there; when
the two do not import together, the environment of `Tactic.Certify.Certify` alone. `run` imports
it once, after the module's imports and before the first command of the module elaborates, so that
no code of the module has run when certify reads these .olean files ("Untrusted modules").
-/
def certifyingEnvironment (header : EnvironmentHeader) (options : Options) : IO Environment := do
  let certify : Import := { module := `CertiLean.Tactic.Certify.Certify }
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
the comparison of a constant of `env` can visit constants of the module that `env` lacks under
their names (a matcher of the module that `env` names otherwise), which a constant to be copied
may use too and which must then be copied.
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
after it has generated `name.certified.residual`, the constants of the module of `moduleEnv` that
`proof`, the proof of that residual in the module (`moduleResidualProof?`), uses and the
environment lacks, each checked by the kernel (`addDependencies`), and add their names to
`copied`. An error when the kernel rejects a copy, when a constant it uses is not the constant of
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
  unless present do addDecl (.defnDecl value)
  if (Compiler.getImplementedBy? env spec).isNone then setImplementedBy spec code
  match matchingCodeName source (← getEnv) spec with
  | .error reason => throwError "{reason}"
  | .ok checked => unless checked == code do throwError "the copy of {spec} does not select {code}"
  return !present

/--
The verdict for the function `name` of the module elaborated in `moduleEnv`: for an `@[extern]`
function, that of the header route (`headerVerdict?`); otherwise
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
generates, or when the certifying environment has a constant whose name without a private prefix is
that of a constant it would copy (`privateHomonym?`). The names of the constants of the module it
copies are added to `copied`, and `name` is added to `adapted` when the bridge phase compares its
recording with the adapted text (`Recording.isCut`). Only the header route certifies before the
bridge phase (`BridgeComparison.header`). When the kernel rejects the copy, its error is the reason the result gives for
no `name.certified.total` of a certified `name` (unless `noTotalReason?` gives one), or is added to
the reason of the rejection. A rejection in `G (residual)` with the residual open when the module
holds a proof of `name.certified.residual` (`moduleResidualProof?`) is followed by a second
certification from the same environment that closes the residual with that proof
(`closeWithModuleProof`, `copyProofDependencies`), whose result is the verdict. The result carries
the certifying environment with the declarations added.
-/
def generateVerdict (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied : IO.Ref NameSet) (adapted : IO.Ref NameSet)
    (name : Name) :
    IO (Verdict × Option Environment) := do
  if let some verdict ← headerVerdict? context moduleEnv certifying name then return verdict
  let start ← Mark.now
  let controlledEnv := provenance.controlled.env
  let code ← match matchingCodeName moduleEnv controlledEnv name with
    | .ok code => pure code
    | .error reason => return (.rejected { phase := "R (record)", reason }, certifying)
  let recording ← match (← context.run controlledEnv (recordDeclaration code).run).1 with
    | .ok recording => pure recording
    | .error controlled =>
        match (← context.run moduleEnv (recordDeclaration code).run).1 with
        | .error rejection => return (.rejected rejection, certifying)
        | .ok _ =>
            let reason := provenance.controlled.failure code controlled.reason
            return (.rejected { phase := "R (record)", reason }, certifying)
  if let some reason := provenance.rejection? code recording.localDeclarations then
    return (.rejected { phase := "R (record)", reason }, certifying)
  if let some reason := moduleDifference? moduleEnv code recording.localDeclarations then
    return (.rejected { phase := "R (record)", reason }, certifying)
  let some env := certifying | throw <| IO.userError notPreloaded
  let (added, env) ← context.run env (addRecorded recording (name ++ `certified ++ `record)).run
  let (recordName, evaluated) ← match added with
    | .ok added => pure added
    | .error rejection => return (.rejected rejection, some env)
  let (recordCost, _) ← context.run env (StepCost.since start "record" [recordName])
  let start ← Mark.now
  if let .error rejection :=
      (← context.run moduleEnv (bridgeRecorded recordName evaluated).run).1 then
    return (.rejected rejection, some env)
  let (bridgeCost, _) ← context.run env (StepCost.since start "bridge" [])
  if evaluated.isCut then adapted.modify (·.insert name)
  let (counts, _) ← context.run moduleEnv (constructorCounts code)
  let (option, _) ← context.run moduleEnv (optionParameter code)
  let (noTotal?, _) ← context.run moduleEnv (noTotalReason? name)
  -- The statement of `name.certified.total` names `name`: its definition and the constants it
  -- uses that the certifying environment lacks are added, each checked by the kernel.
  let (env, copyFailure?, recordOnly) ← match missingDependencies moduleEnv env [name] with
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
      if infos.isEmpty then pure (env, none, false) else
      try
        let env := (← context.run env (addDependencies moduleEnv controlledEnv infos)).2
        copied.modify fun names => infos.foldl (fun names info => names.insert info.name) names
        pure (env, none, false)
      catch error =>
        if code != name && (runtimeException? error).isSome then throw error
        let collision ← if code == name then pure false else
          byteIndexCopyCollision moduleEnv controlledEnv env name.getPrefix infos context.options error
        pure (env, some s!"the kernel rejects the copy of {name}, and of the \
          constants of the module it uses that the environment where certify proves the \
          certificates lacks, into that environment: {error}", collision)
    | .error (.disagreement homonym why) =>
      return (.rejected {
        phase := "R (record)"
        reason := s!"{name} depends on {homonym}, a constant of the module that is not the \
          constant {homonym} of the environment where certify proves the certificates ({why})"
        costs := #[recordCost, bridgeCost] }, some env)
    | .error uncopied =>
      let recordOnly := match uncopied with
        | .mutual domain => mutualByteIndexRecording moduleEnv controlledEnv env name code domain
        | _ => false
      pure (env, some s!"certify does not copy {name}, which the statement of \
        {name ++ `certified ++ `total} names, into the environment where it proves the \
        certificates: {uncopied.text s!"{name}" (some name)}", recordOnly)
  let env ← if code == name then pure env else do
    if let some reason := copyFailure? then
      if recordOnly then
        let (result, generated) ← context.run env (byteIndexRecordRoute name code).run
        match result with
        | .ok certified => return (.certified { certified with
            totalReason? := some reason
            costs := #[recordCost, bridgeCost] ++ certified.costs }, some generated)
        | .error rejection => return (.rejected { rejection with
            reason := s!"{rejection.reason}; {reason}"
            costs := #[recordCost, bridgeCost] ++ rejection.costs }, some env)
      return (.rejected { phase := "V (validation)", reason, costs := #[recordCost, bridgeCost] }, some env)
    try
      let (added, env) ← context.run env (attachCtorIdx moduleEnv name code)
      if added then copied.modify (·.insert code)
      pure env
    catch error =>
      return (.rejected { phase := "V (validation)", reason := s!"{error}", costs := #[recordCost, bridgeCost] }, some env)
  let first ← context.run env (certifyRecorded code evaluated counts option none noTotal?).run
  -- A residual left open, which the module closes: again, with the module's proof.
  let (certified, env) ← match first.1, moduleResidualProof? moduleEnv name with
    | .error { phase := "G (residual)", residual? := some _, .. }, some proof =>
        let residual := name ++ `certified ++ `residual
        let close := closeWithModuleProof residual proof
          (copyProofDependencies moduleEnv controlledEnv copied name proof)
        context.run env (certifyRecorded code evaluated counts option (some close) noTotal?).run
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
`name.certified.total` and the `name` of the certifying environment, which that theorem names, or
a constant it uses, is not the constant of the module (`constantDisagreement`), and, when
the module has the constants `existing` named like constants the certification of `name`
adds (`certificatesOf`), `checkCertificate` on them against the generated
certificate, after checking that each constant it compares them with is one that certify added
to the certifying environment, neither imported nor a constant of the module that it copied
(`copied`). A constant of the module is never accepted by its name alone.

A constant of `existing` that certify copied, as a function decided before `name`, rejects
`name` before `generateVerdict`: the certificates of `name` would be added beside a constant of
the same name up to a private prefix, which Lean does not do (`privateHomonym?`). Every constant
certify copies named like a certificate is such a function (`generateVerdict` copies no other), so
after `generateVerdict` a constant of `existing` can only be compared with an imported one, and
only when the import closure of `Tactic.Certify.Certify` has a constant named like a certificate
that the module does not import (Lean rejects a private declaration whose name is that of a public
constant the module imports or declares); that closure has none today.
-/
def decideFunction (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied : IO.Ref NameSet) (adapted : IO.Ref NameSet)
    (existing : Array Name) (name : Name) : IO (Verdict × Option Environment) := do
  let copiedNames ← copied.get
  if let some certificate := existing.find? copiedNames.contains then
    return (.rejected {
      phase := "V (validation)"
      reason := s!"{privateToUserName certificate} is named like a certificate of {name}, and \
        certify has copied it, a function of the module, into the environment where it proves \
        the certificates" }, certifying)
  let (verdict, env?) ← generateVerdict context moduleEnv provenance certifying copied adapted
    name
  let verdict ← match verdict, env? with
    | .certified certified, some generated =>
        if certified.total?.isNone then pure verdict else
        match (← context.run moduleEnv
            (constantDisagreement generated (name ++ `certified) [name] {})).1 with
        | some reason => pure (.rejected {
            phase := "V (validation)"
            reason := s!"{name}.certified.total is about the {name} of the environment where \
              certify proves the certificates, which is not the {name} of the module: {reason}"
            costs := certified.costs })
        | none => pure verdict
    | _, _ => pure verdict
  if existing.isEmpty then return (verdict, env?)
  let ns := name ++ `certified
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
module it certifies ("Untrusted modules"). The JSON report does not have it.
-/
def threatModelLine : String :=
  "threat model: the module's code ran in this process while the module elaborated, and can stop \
  certify or print lines that look like report lines; certify imported the environment that \
  checks the certificates before that code ran and assumes that the code left the memory of the \
  process, certify's code included, as it was; the kernel checked each certificate in that \
  environment (docs/TRUST.md, \"Untrusted modules\")"

/--
The batches of `batchGround`: greedily, from the candidate with the most declarations, each batch
adds the candidate whose declarations add the fewest to those of the batch while they stay at most
`cap`. `candidates` are names with the local declarations they use (themselves included); only
batches of two or more names are kept.
-/
def groundBatches (cap : Nat) (candidates : Array (Name × Std.HashSet Name)) :
    Array (Array Name) := Id.run do
  let mut left := candidates.qsort fun a b => a.2.size > b.2.size
  let mut batches := #[]
  for _ in [0:candidates.size] do
    let some (x, first) := left[0]? | break
    left := left.eraseIdxIfInBounds 0
    let mut declarations := first
    let mut members := #[x]
    for _ in [0:left.size] do
      let mut best : Option (Nat × Nat) := none
      for h : i in [0:left.size] do
        let growth := left[i].2.fold (init := 0) fun n d =>
          if declarations.contains d then n else n + 1
        if declarations.size + growth ≤ cap && best.all (growth < ·.2) then
          best := some (i, growth)
      let some (i, _) := best | break
      let some (y, more) := left[i]? | break
      left := left.eraseIdxIfInBounds i
      declarations := more.fold (·.insert ·) declarations
      members := members.push y
    if members.size > 1 then batches := batches.push members
  return batches

/--
With `--ground-batch <cap>`: the ground route on batches of the simple ground declarations without
`[init]` among `functions` (`groundBatches`, at most `cap` declarations each, the declarations
without constants of the module named like their certificates), in `env`, the certifying
environment, before the functions are decided. For each batch, as `generateVerdict` does for one
declaration: the recording of certify's compilation of the module (`groundBatchRecording`),
rejected when one of its declarations comes from an import (`Provenance.rejection?`) or differs
from the module's (`moduleDifference?`); the copy of the batch's declarations and the constants of
the module they use (`missingDependencies`, `addDependencies`); the recording constant
(`groundBatchRecordName`) and the bridge check on its value in the module's environment
(`bridgeRecorded`); then `groundBatch`. A batch that fails at any step leaves the environment and
`copied` as before. The functions are then decided one by one as without batches, and
`groundVerdict?` certifies a declaration of a certified batch from its `groundRefines`.
-/
def batchGround (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certificates : Std.HashMap Name (Array Name)) (copied : IO.Ref NameSet) (cap : Nat)
    (timings : Bool) (functions : Array Name) (env : Environment) : IO Environment := do
  let controlledEnv := provenance.controlled.env
  let emitEnv := CertiLean.EmitC.Resolve.EmitEnvironment.ofEnvironment controlledEnv
  let mut candidates : Array (Name × Std.HashSet Name) := #[]
  for name in functions do
    unless CertiLean.EmitC.Resolve.declarationMode emitEnv true name == .simpleGround &&
        !emitEnv.hasInitAttr name &&
        (certificates.getD (privateToUserName name) #[]).isEmpty do continue
    let .ok ((used, _), _) ← (context.run controlledEnv
        (Compiler.LCNF.collectUsedDecls #[name])).toBaseIO | continue
    let closure := used.foldl (fun closure d => closure.insert d.name) ({name} : Std.HashSet Name)
    if closure.size ≤ cap then candidates := candidates.push (name, closure)
  let mut env := env
  for targets in groundBatches cap candidates do
    let start ← IO.monoMsNow
    let .ok (recording, _) ← (context.run controlledEnv (groundBatchRecording targets)).toBaseIO
      | continue
    if targets.any fun x => (provenance.rejection? x recording.localDeclarations).isSome ||
        (moduleDifference? moduleEnv x recording.localDeclarations).isSome then continue
    let .ok infos := missingDependencies moduleEnv env targets.toList | continue
    if infos.any fun info => (certificateOwner? info.name).isSome ||
        (privateHomonym? env info.name).isSome then continue
    let copiedBefore ← copied.get
    let recordName := groundBatchRecordName targets[0]!
    let attempt : IO (Option (Array Name × Environment)) := do
      let copiedEnv := (← context.run env (addDependencies moduleEnv controlledEnv infos)).2
      copied.modify fun names => infos.foldl (fun names info => names.insert info.name) names
      let (evaluated, recordedEnv) ← context.run copiedEnv do
        let name ← withOptions (maxRecDepth.set · recordingRecDepth)
          (addRecordingConstant recording recordName)
        evalRecording name
      if let .error _ := (← context.run moduleEnv (bridgeRecorded recordName evaluated).run).1 then
        return none
      match ← context.run recordedEnv (groundBatch recordName evaluated targets) with
      | (.ok certified, batchEnv) =>
          return if certified.isEmpty then none else some (certified, batchEnv)
      | (.error _, _) => return none
    let result ← try attempt catch _ => pure none
    let certified ← match result with
      | some (certified, batchEnv) => env := batchEnv; pure certified.size
      | none => copied.set copiedBefore; pure 0
    if timings then
      IO.eprintln s!"certify: ground batch of {targets.size} ({recording.localDeclarations.size} \
        declarations): {certified} certified in {(← IO.monoMsNow) - start} ms"
  return env

/-- Certify the functions of the module and print the report; the exit code. -/
def run (arguments : Arguments) : IO UInt32 := do
  let sysroot ← findSysroot
  let localPath ← sourceOf arguments.module
  let some path ← (match localPath with
      | some path => pure (some path)
      | none => sourceOf arguments.module [sysroot / "src" / "lean"])
    | IO.eprintln s!"certify: no source file for {arguments.module}"; return 2
  initSearchPath sysroot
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
      | none => if localPath.isSome then manifestPackage? else pure none)
    (headerStx? := header)
  let context : Context :=
    { fileName := path.toString, fileMap := inputCtx.fileMap,
      options := if arguments.ground then certified.ground.set options true else options }
  -- The certifying environment is imported here, after the module's imports and before its first
  -- command: code that the module runs while it elaborates comes later, so it cannot change the
  -- .olean files certify checks the certificates with before certify reads them (the threat
  -- model, "Untrusted modules").
  let importStarted ← IO.monoMsNow
  let certifyingEnv ← certifyingEnvironment env.header context.options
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
  -- The constants `f.certified.sections` of the module, with `f.certified` and their suffix, when the
  -- certification of `f` generates the sections it shares among the functions of the module:
  -- they are compared up to the sharing (`sharedAgrees`).
  let mut sections : Std.HashMap Name (Name × Name) := {}
  let mut certifying : Option Environment := some certifyingEnv
  -- The constants of the module that certify copies into the certifying environment.
  let copied ← IO.mkRef ({} : NameSet)
  -- The functions whose recording the bridge phase compares with the adapted text.
  let adapted ← IO.mkRef ({} : NameSet)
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
  if arguments.groundBatch > 0 then
    if let some env := certifying then
      certifying := some (← batchGround context moduleEnv provenance certificates copied
        arguments.groundBatch arguments.timings plain env)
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
    let ns := name ++ `certified
    let sectionsBefore := certifying.any (·.contains (ns ++ `sections_eq))
    -- A runtime exception of the decision rejects `name` alone: the constants that the
    -- attempt copied are not in `certifying`, which stays the environment before it.
    let copiedBefore ← copied.get
    let (verdict, env) ← try
        decideFunction context moduleEnv provenance certifying copied adapted existing name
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
    let code := codeName moduleEnv name
    if let .certified certified := verdict then
      let roots := if code == name then [name] else [name, code]
      match (← replayClosure moduleEnv replayed (roots ++ existing.toList)) with
      | .ok next => replayed := next
      | .error message =>
          verdict := .rejected {
            phase := "V (validation)"
            reason := s!"the kernel rejects a constant of the module that {name} or its \
              certificates in the module depend on, checked again from the declaration the \
              module holds: {message}"
            costs := certified.costs }
    let compiled := (Compiler.LCNF.impureExt.getState moduleEnv).contains code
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
    let csimp := match controlledImpure.contains code,
        elaborated.controlled.csimp.get? ((Compiler.isUnsafeRecName? code).getD code) with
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
    let mut headerRow? : Option (String × Name × Bool × Bool) := none
    if let (.certified certified, some env) := (verdict, certifying) then
      if certified.fragment == headerFragment then
        let row? := match (← context.run env (headerRowOf? name)).1 with
          | some (symbol, row) => some (symbol, row, false)
          | none => none
        let row? := row? <|> ((← context.run env (totalRowOf? name)).1.map
          fun (symbol, row) => (symbol, row, true))
        if let some (symbol, row, total) := row? then
          let platform := (← context.run env (do hasPlatformPremise (← getConstInfo row).type)).1
          headerRow? := some (symbol, row, platform, total)
    let mut imageParameters := #[]
    if let (.certified certified, some env) := (verdict, certifying) then
      if imageClaim env certified.refines then
        imageParameters := (← context.run env (parameterLayouts name)).1
    let mut domains : Array String := #[]
    if let (.certified certified, some env) := (verdict, certifying) then
      domains := (← context.run env
        (CertiLean.Tactic.Header.stepDomains (externs.map (·.1)))).1
      -- The array route: the restrictions of the source steps of its `Array` calls.
      if claimArray env certified.refines then
        domains := domains ++ (← context.run env (arrayDomains (externs.map (·.1)))).1
    let (reached?, premises, classified, level1Scope, reachedMemories?, coldClaim?, initialClaim?) :=
      match verdict, certifying with
      | .certified certified, some env =>
        let selected := claimTheorem env certified.refines
          (some (generatedNames name certified.kernelHeartbeats))
        let ((premises?, scope), memories) := claimReportWithReached env selected
        (if selected == certified.refines then none else some selected, premises?.getD #[],
          premises?.isSome, scope, memories, claimCold? env certified.refines,
          claimOnceInitial? env certified.refines)
      | _, _ => (none, #[], true, "", none, none, none)
    let statements? ← if arguments.statements then do
      match verdict with
      | .rejected _ => pure none
      | .certified certified =>
        let some env := certifying | throw <| IO.userError s!"{name}: no certifying environment"
        let roles := [(certified.kind.text, certified.refines)] ++
          reached?.toList.map ("reached", ·) ++
          certified.returns?.toList.map ("returns", ·) ++
          certified.returnsAtCalls?.toList.map ("returnsAtCalls", ·) ++
          certified.returnsValue?.toList.map ("returnsValue", ·) ++
          certified.total?.toList.map ("total", ·) ++
          coldClaim?.toList.map (fun row => ("cold", row.1)) ++
          initialClaim?.toList.map (fun row => ("initial", row.1)) ++
          headerRow?.toList.map (fun row => ("headerRow", row.2.1))
        let (rows, _) ← context.run env <| roles.eraseDups.toArray.mapM fun (role, thm) =>
          liftM (Statement.observe role thm)
        pure (some rows)
    else pure none
    entries := entries.push
      { name, implementation? := if code == name then none else some code,
        verdict, externs := external.map externText ++ natExterns ++ ofNatTexts ++
          sectionTexts,
        initializerExterns := initializerTexts, tableBodies := defined.map externText,
        natCompareBodies := natDefined.map externText,
        ofNatBodies := ofNatDefined.map externText, onceBodies := onceTexts,
        coldPathExterns := coldTexts, unlisted?,
        bridge? := BridgeComparison.ofVerdict? verdict ((← adapted.get).contains name),
        others, csimp, domains, premises, classified, level1Scope, reachedMemories?, reached?, coldClaim?, initialClaim?
        headerRow?, statements?
        layouts := match verdict, certifying with
          | .certified certified, some env => claimLayouts env certified.refines
          | _, _ => #[]
        parameterLayouts := imageParameters }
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
    entries := entries.map fun entry => { entry with blockers? := some (entry.reportBlockers scope) }
    let auxiliaryCopied ← IO.mkRef (← copied.get)
    for name in unreportedAuxiliaries moduleEnv scope functions do
      let started ← IO.monoMsNow
      let verdict : List (String × Json) ← if !arguments.auxiliaries then
          pure [("status", "not run"), ("reason", "not decided (`--auxiliaries` decides it)")]
        else if !Blockers.decided name then
          pure [("status", "not run"), ("reason", "a boxed entry, not decided")]
        else
          try
            let (verdict, _) ← decideFunction context moduleEnv provenance certifying
              auxiliaryCopied (← IO.mkRef {}) #[] name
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
  -- The table functions of the certified functions; those of the functions that are not
  -- certified, an `@[extern]` function's own C function included, are listed apart.
  let (certifiedEntries, rejectedEntries) := entries.partition fun entry =>
    match entry.verdict with | .certified _ => true | .rejected _ => false
  let tableBodies := (union (certifiedEntries.map (·.tableBodies))).filter (!externs.contains ·)
  let rejectedBindings := (union (rejectedEntries.map (·.tableBodies))).filter
    (!(externs ++ tableBodies).contains ·)
  let natCompareBodies := (union (entries.map (·.natCompareBodies))).filter (!externs.contains ·)
  let ofNatBodies := (union (entries.map (·.ofNatBodies))).filter (!externs.contains ·)
  let onceBodies := union (entries.map (·.onceBodies))
  let coldPathExterns := (union (entries.map (·.coldPathExterns))).filter
    (externs ++ initializerExterns).contains
  let others := union (entries.map (·.others))
  let certifiedCount := certifiedEntries.size
  let rejectedCount := rejectedEntries.size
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
        (if rejectedBindings.isEmpty then []
          else [("rejectedBindings", toJson rejectedBindings)]) ++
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
      (if arguments.statements then [("statementSchema", toJson 1)] else []) ++
      (if arguments.blockers then [("auxiliaries", Json.arr auxiliaries)] else [])
  else
    IO.println s!"module {nameText arguments.module}"
    IO.println threatModelLine
    for entry in entries do
      IO.println entry.line
      for line in claimLines entry.premises entry.domains entry.bridge? entry.classified ++
          initialLines entry.level1Scope ++ reachedLines entry.reachedMemories? ++
          layoutLines entry.layouts ++ parameterLines entry.parameterLayouts do
        IO.println line
      if let some (cold, head, premises) := entry.coldClaim? then
        IO.println s!"  cold claim: {nameText cold} ({head})"
        for premise in premises do
          IO.println s!"    cold premise: {premise}"
      if let some (initial, premises) := entry.initialClaim? then
        IO.println s!"  initial claim: {nameText initial} (OnceInitialRefines)"
        for premise in premises do
          IO.println s!"    initial premise: {premise}"
      -- `f.certified.returnsValue` (`Certified.returnsValue?`): at every argument, the call returns the
      -- Lean definition applied, with or without `f.certified.returns` (whose result is that of the LCNF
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
    unless rejectedBindings.isEmpty do
      IO.println s!"lean.h table functions of functions not certified: \
        {listText rejectedBindings.toList}"
    unless natCompareBodies.isEmpty do
      IO.println s!"lean.h comparison wrappers defined by their bodies \
        (`EmitC.NatCompareClight`), whose calls of the \
        adapted lean_is_scalar, of lean_unbox and of the slow paths are among the trusted external \
        C functions: {listText natCompareBodies.toList}"
    -- The `ofInt` conversions `lean_int8_of_int` to `lean_isize_of_int` apart from the `ofNat`
    -- ones.
    let (ofIntBodies, ofNatBodies) := ofNatBodies.partition fun text =>
      CertiLean.EmitC.OfNatClight.Kind.all.any fun kind => text.startsWith s!"{kind.ofIntSymbol} "
    -- `lean_nat_to_int`, the C function of `Int.ofNat`, apart from the conversions.
    let (natToIntBodies, ofNatBodies) := ofNatBodies.partition
      (·.startsWith s!"{CertiLean.EmitC.NatToIntClight.symbol} ")
    -- The `Int` arithmetic `lean_int_neg` to `lean_int_mul` and the quotients `lean_int_div` and
    -- `lean_int_ediv` (`EmitC.IntArithClight.Kind`) and
    -- `lean_int8_to_int` to `lean_int32_to_int` (`EmitC.IntArithClight.Signed`) apart from the
    -- conversions.
    let (intArithBodies, ofNatBodies) := ofNatBodies.partition fun text =>
      (CertiLean.EmitC.IntArithClight.Kind.all.any fun kind => text.startsWith s!"{kind.symbol} ") ||
        CertiLean.EmitC.IntArithClight.Signed.all.any fun signed =>
          text.startsWith s!"{signed.symbol} "
    unless ofNatBodies.isEmpty do
      IO.println s!"lean.h ofNat conversions defined by their bodies (`EmitC.OfNatClight`), whose calls \
        of the adapted lean_is_scalar, of lean_unbox and of the slow paths are among the trusted \
        external C functions: {listText ofNatBodies.toList}"
    unless ofIntBodies.isEmpty do
      IO.println s!"lean.h ofInt conversions defined by their bodies (`EmitC.OfNatClight`, \
        with lean_scalar_to_int64), whose \
        calls of the adapted lean_is_scalar, of lean_unbox and of the slow paths are among the \
        trusted external C functions: {listText ofIntBodies.toList}"
    unless natToIntBodies.isEmpty do
      IO.println s!"lean.h lean_nat_to_int defined by its body (`EmitC.NatToIntClight`), \
        whose calls of the adapted lean_is_scalar, of lean_unbox and of \
        lean_big_size_t_to_int are among the trusted external C functions: \
        {listText natToIntBodies.toList}"
    unless intArithBodies.isEmpty do
      let divisionHelper :=
        if intArithBodies.any fun text => CertiLean.EmitC.IntArithClight.Kind.all.any
            fun kind => kind.callsScalarToInt && text.startsWith s!"{kind.symbol} " then
          "lean_scalar_to_int, "
        else ""
      IO.println s!"lean.h Int arithmetic defined by its bodies (`EmitC.IntArithClight`, \
        with {divisionHelper}lean_scalar_to_int64 and lean_int64_to_int), whose calls of the adapted \
        lean_is_scalar, of lean_unbox, of the slow paths and of lean_big_int64_to_int are among the trusted external \
        C functions: {listText intArithBodies.toList}"
    unless onceBodies.isEmpty do
      IO.println s!"lean.h functions defined by their bodies as internal helpers of the lowered \
        program for its once cells (`EmitC.OnceHeaderClight`): \
        {listText onceBodies.toList}; among the trusted external C functions, reached only on \
        their cold path (a once cell not yet filled): {listText coldPathExterns.toList}"
    -- The contract route: its claim is level 1 under the contract scope, its own sub-column.
    let contracted := entries.filter fun entry => match entry.verdict with
      | .certified certified => certified.fragment == "contract"
      | .rejected _ => false
    let contractExterns :=
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.layerRegistry.map (·.spec.name)
    unless contracted.isEmpty do
      IO.println s!"certified at level 1 under the contract scope (fragment contract; the runtime \
        `EndToEnd.contractRuntime`, at every entry world and entry heap, from every call world \
        that extends the entry world where the ghost `MpzGhost.withWord` of the entry heap reads \
        each MPZ object of the source heap (`MpzTied`), assuming the lean.h externals \
        {listText contractExterns} meet their contracts in `CertiLean.Runtime.Contract`): \
        {listText (contracted.toList.map (nameText ·.name))}"
    -- The contract route at calls of `Nat.add` or `Nat.sub`: also under the contracts of the
    -- slow paths of the Nat arithmetic of `lean.h` (`NatArithCallRefines`, and
    -- `HeaderNatArithCallRefines` at the inline-closure header, and with the calls of the table of
    -- the exported Nat runtime functions `Closing.Input.CountedDropsNatCallModuleCallRefines`),
    -- one line for each.
    let natArithExterns :=
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.family.entries.map
        (·.spec.name)
    for (scope, runtime) in [(natArithScope,
          "`EndToEnd.natArithRuntime`, the contract layer over `NatArithRun.extend`"),
        (headerNatArithScope, "`EndToEnd.headerNatArithRuntime`, the contract layer over \
          `NatArithRun.extend` of the generated-main data runtime"),
        (natArithCallScope, "the contract layer over `NatExternal.extend`, which adds the \
          contracts of the exported Nat runtime functions in `Contract.NatCall.family`, trusted \
          (docs/TRUST.md)")] do
      let natArithContracted := contracted.filter (withoutReached ·.level1Scope == scope)
      unless natArithContracted.isEmpty do
        IO.println s!"of these, certified also assuming the lean.h externals \
          {listText natArithExterns} meet their contracts in `Contract.NatArith.family` (the \
          runtime {runtime}): {listText (natArithContracted.toList.map (nameText ·.name))}"
    -- The contract route at once reads: also under the premise `OnceStatics.Warm caller`
    -- (`ContractOnceCallRefines`).
    let contractWarm := contracted.filter (·.premises.contains "OnceStatics.Warm caller")
    unless contractWarm.isEmpty do
      IO.println s!"of these, certified under the premise that the once cells read are warm \
        (OnceStatics.Warm caller; fragment contract; from the caller worlds whose once cell of \
        each closed term the body reads through its once read is filled, its state word 1, and \
        whose slot holds the stored value): \
        {listText (contractWarm.toList.map (nameText ·.name))}"
    -- The contract route at once reads from the initial memory with the value of each
    -- initializer stored: no premise (`ContractOnceClosedCellRuns`,
    -- `f.certified.refines_initial_closed`).
    let contractClosed := contracted.filter fun entry => match entry.verdict with
      | .certified certified => match certified.refines with
        | .str _ "refines_initial_closed" => true
        | _ => false
      | .rejected _ => false
    unless contractClosed.isEmpty do
      IO.println s!"of these, certified from the initial memory of the program with no premise, \
        with the value that the initializer of each once cell read returns stored in the cell \
        (ContractOnceClosedCellRuns; fragment contract; f.certified.refines_initial_closed: \
        f.certified.refines at those values, with the initializer of each closed term certified by \
        the call route, OnceInitRefines): \
        {listText (contractClosed.toList.map (nameText ·.name))}"
    -- The ground route: its claim is level 1 at the initial memory of the program with the
    -- values of the statics and the run of the body (`GroundStringInitialRuns`,
    -- `claimRunsBody`), with the values (`GroundStringInitialRefines`, `claimTiesStrings`), with
    -- the constructor literals and the run of a cases body (`GroundConstructorInitialRuns`,
    -- `claimRunsCases`), with the constructor objects (`GroundConstructorInitialRefines`,
    -- `claimTiesConstructors`), with the objects of statics whose constructor fields may be the
    -- addresses of other statics (`GroundValueConstructorInitialRuns`, `claimTiesValues`) or
    -- without them (`GroundInitialRefines`, `claimInitial`), with no premise, or level 1 under the
    -- premise `GroundStatics.Placed caller` (`GroundCallRefines`), under the premise
    -- `StaticValues.Placed caller` (`StaticCallRefines`) or under the premise
    -- `StaticValues.PlacedAt caller` (`StaticCallRefinesAt`). Each class is read from the head of
    -- the statement; a function of the ground route in none of them has its own line.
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
    let tiesValues (entry : Entry) : Bool := match entry.verdict, certifying with
      | .certified certified, some env => claimTiesValues env certified.refines
      | _, _ => false
    let groundedRuns := grounded.filter fun entry => entry.premises.isEmpty && runsBody entry
    let groundedStrings := grounded.filter fun entry =>
      entry.premises.isEmpty && tiesStrings entry && !runsBody entry
    let groundedCases := entries.filter fun entry => entry.premises.isEmpty && runsCases entry
    let groundedConstructors := grounded.filter fun entry =>
      entry.premises.isEmpty && tiesConstructors entry && !runsCases entry
    let groundedNested := grounded.filter fun entry => entry.premises.isEmpty && tiesValues entry
    let groundedInitial := grounded.filter fun entry => match entry.verdict, certifying with
      | .certified certified, some env => claimInitial env certified.refines
      | _, _ => false
    let groundedPlaced := grounded.filter (·.premises.contains "GroundStatics.Placed caller")
    let groundedValues := grounded.filter (·.premises.contains "StaticValues.Placed caller")
    let groundedValuesAt := grounded.filter (·.premises.contains "StaticValues.PlacedAt caller")
    let groundedOther := grounded.filter fun entry =>
      ![groundedRuns, groundedStrings, groundedCases, groundedConstructors, groundedNested,
        groundedInitial, groundedPlaced, groundedValues, groundedValuesAt].any
          (·.any (·.name == entry.name))
    unless groundedRuns.isEmpty do
      IO.println s!"certified at level 1 at the initial memory of f.certified.program with the \
        values of the statics and the run of the body (fragment ground; the ground statics \
        f.certified.statics are placed in the initial memory, from the source state that holds at \
        the address of each static the ground string object of the String that its declaration \
        in f.certified.record denotes, whose bytes (StringObject.bytes) the initial memory holds \
        at the block of that address and every Clight run from it over a runtime whose external \
        calls preserve the read-only blocks keeps (RunsKeepBytes), for every argument of the \
        parameter types and all Clight argument values related to it and cast to the parameter \
        types, the function returns a value related to the address of the static its body reads \
        and returns): \
        {listText (groundedRuns.toList.map (nameText ·.name))}"
    unless groundedStrings.isEmpty do
      IO.println s!"certified at level 1 at the initial memory of f.certified.program with the \
        values of the statics (fragment ground; the ground statics f.certified.statics are placed \
        in the initial memory, from every source state in AllocationStateRelation with the \
        initial world, one of which holds at the address of each static the ground string object \
        of the String that its declaration in f.certified.record denotes, whose bytes \
        (StringObject.bytes) the initial memory holds at the block of that address and every \
        Clight run from it over a runtime whose external calls preserve the read-only blocks \
        keeps (RunsKeepBytes)): \
        {listText (groundedStrings.toList.map (nameText ·.name))}"
    unless groundedCases.isEmpty do
      let fragments := (groundedCases.toList.filterMap fun entry => match entry.verdict with
        | .certified certified => some certified.fragment
        | .rejected _ => none).eraseDups.mergeSort
      let routes := match fragments with
        | [fragment] => s!"fragment {fragment}"
        | _ => s!"fragments {listText fragments}"
      IO.println s!"certified at level 1 at the initial memory of f.certified.program with the \
        constructor literals of the statics and the run of the body ({routes}; the ground \
        statics f.certified.statics are placed in the initial memory, from every source state in \
        AllocationStateRelation with the initial world, one of which holds at the address of \
        each static the uncounted constructor object of the tag and the boxed payloads of the \
        constructor that its declaration in f.certified.record returns (constructorLiteral?), \
        which represents it in the initial memory at the block of that address and in the final \
        memory of every Clight run from it over a runtime whose external calls preserve the \
        read-only blocks (RunsKeepConstructor), and on immediate arguments of the parameter types \
        whose selecting argument has the tag of an arm that reads a static and returns it \
        (casesReturn?), the function returns the pointer to the block of the address of that \
        static, which represents its object in the final memory): \
        {listText (groundedCases.toList.map (nameText ·.name))}"
    unless groundedConstructors.isEmpty do
      IO.println s!"certified at level 1 at the initial memory of f.certified.program with the \
        constructor objects of the statics (fragment ground; the ground statics f.certified.statics \
        are placed in the initial memory, from every source state in AllocationStateRelation with \
        the initial world, one of which holds at the address of each static the uncounted \
        constructor object with the tag and the boxed object fields of the constructor static \
        (const lean_ctor_object, m_rc = 0, m_cs_sz) that its pointer global points to, which \
        represents it in the initial memory at the block of that address): \
        {listText (groundedConstructors.toList.map (nameText ·.name))}"
    unless groundedNested.isEmpty do
      IO.println s!"certified at level 1 at the initial memory of f.certified.program with the \
        objects of the statics, whose constructor fields may be the addresses of other statics \
        (fragment ground; the ground statics f.certified.statics are placed in the initial memory, \
        from the source state that holds at the address of each static the ground string object \
        of the String or the constructor object of the constructor static that its declaration in \
        f.certified.record denotes, whose fields are boxed scalars and the addresses of other \
        statics of the table, which the block of that address represents in the initial memory \
        and in the final memory of every Clight run from it over a runtime whose external calls \
        preserve the read-only blocks (RunsKeepConstructorIn); at a body that selects an arm by \
        the tag of a parameter and returns a static, the function returns the pointer to the block \
        of the address of that static): {listText (groundedNested.toList.map (nameText ·.name))}"
    unless groundedInitial.isEmpty do
      IO.println s!"certified at level 1 at the initial memory of f.certified.program (fragment \
        ground; the ground statics f.certified.statics are placed in the initial memory, from \
        every source state in AllocationStateRelation with the initial world, one of which holds \
        an uncounted object at the address of each static): \
        {listText (groundedInitial.toList.map (nameText ·.name))}"
    unless groundedPlaced.isEmpty do
      IO.println s!"certified at level 1 under the premise GroundStatics.Placed caller (fragment \
        ground; from the caller worlds that place the ground statics f.certified.statics at their \
        reserved blocks): {listText (groundedPlaced.toList.map (nameText ·.name))}"
    unless groundedValues.isEmpty do
      IO.println s!"certified at level 1 under the premise StaticValues.Placed caller (fragment \
        ground; for every source value of each static of f.certified.statics, a tagged scalar or a \
        heap address, from the caller worlds whose global of each static holds the word related \
        to its value): {listText (groundedValues.toList.map (nameText ·.name))}"
    unless groundedValuesAt.isEmpty do
      IO.println s!"certified at level 1 under the premise StaticValues.PlacedAt caller (fragment \
        ground; for every source value of each static of f.certified.statics, from the caller worlds \
        whose global of each static holds, at the chunk of its value, a value related to it of the \
        IR type of the signature of its name, a word of a lean_object * global or a C scalar; the \
        claim does not state that the initial memory places them): \
        {listText (groundedValuesAt.toList.map (nameText ·.name))}"
    unless groundedOther.isEmpty do
      IO.println s!"certified (fragment ground) with a claim whose statement this summary does not \
        classify; the lines under each function list the premises certify reads from it: \
        {listText (groundedOther.toList.map (nameText ·.name))}"
    -- The ground route on a simple ground declaration (`groundVerdict?`): its claim is on the
    -- initial memory of the program and every run of the body (`ToClight.GroundRefines`).
    let groundConstants := entries.filter fun entry => match entry.verdict with
      | .certified certified => certified.fragment == groundConstantFragment
      | .rejected _ => false
    unless groundConstants.isEmpty do
      IO.println s!"certified at the initial memory of the program reconstructed from the \
        recording (fragment groundConstant; ToClight.GroundRefines: the pointer global of each \
        points to a static object graph that represents a ground value, and every run of its body \
        in the closed source semantics of the recording returns a value that is that ground value \
        in its final heap): {listText (groundConstants.toList.map (nameText ·.name))}"
    -- The once route: its claim is level 1 under the premise `OnceStatics.Warm caller`
    -- (`OnceCallRefines`), that the once cells the body reads are warm.
    let onceWarm := entries.filter fun entry =>
      entry.premises.contains "OnceStatics.Warm caller" &&
        !entry.premises.contains "CountsReady entry" &&
        !entry.premises.contains "StaticValues.Placed caller" &&
        !entry.premises.contains "StaticValues.PlacedAt caller" &&
        !contractWarm.any (·.name == entry.name)
    -- The once route at a body with nonpersistent increments: under the premises
    -- `StaticValues.PlacedAt caller`, `OnceStatics.Warm caller` and `CountsReady entry`
    -- (`WarmCountedRefines`).
    let onceCounted := entries.filter fun entry =>
      entry.premises.contains "OnceStatics.Warm caller" &&
        entry.premises.contains "CountsReady entry"
    -- The once route at a body that also reads ground statics: under both premises
    -- (`WarmCallRefines` at `StaticValues.Placed caller ∧ OnceStatics.Warm caller`, or at
    -- `StaticValues.PlacedAt caller ∧ OnceStatics.Warm caller` at statics of a scalar IR type).
    let onceStatic := entries.filter fun entry =>
      entry.premises.contains "OnceStatics.Warm caller" &&
        entry.premises.contains "StaticValues.Placed caller"
    let onceStaticAt := entries.filter fun entry =>
      entry.premises.contains "OnceStatics.Warm caller" &&
        entry.premises.contains "StaticValues.PlacedAt caller" &&
        !entry.premises.contains "CountsReady entry"
    unless onceWarm.isEmpty do
      IO.println s!"certified at level 1 under the premise that the once cells read are warm \
        (OnceStatics.Warm caller; fragment once; from the caller worlds whose once cell of each \
        closed term the body reads through its once read is filled, its state word 1, and whose \
        slot holds the stored value): {listText (onceWarm.toList.map (nameText ·.name))}"
    unless onceCounted.isEmpty do
      IO.println s!"certified at level 1 under the premises that the once cells read are warm and \
        the counts are ready (OnceStatics.Warm caller and CountsReady entry; fragment once; from \
        the caller worlds whose once cell of each closed term the body reads through its once read \
        is filled, its state word 1, whose slot holds the stored value, and whose memory holds the \
        count of each object of the source heap at its m_rc field): \
        {listText (onceCounted.toList.map (nameText ·.name))}"
    unless onceStatic.isEmpty do
      IO.println s!"certified at level 1 under the premises that the statics are placed and the \
        once cells read are warm (StaticValues.Placed caller and OnceStatics.Warm caller; fragment \
        once; from the caller worlds whose global of each static of f.certified.statics holds the \
        word related to its value and whose once cell of each closed term the body reads through \
        its once read is filled, its state word 1, and whose slot holds the stored value): \
        {listText (onceStatic.toList.map (nameText ·.name))}"
    unless onceStaticAt.isEmpty do
      IO.println s!"certified at level 1 under the premises that the statics are placed at their \
        signatures and the once cells read are warm (StaticValues.PlacedAt caller and \
        OnceStatics.Warm caller; fragment once; from the caller worlds whose global of each static \
        of f.certified.statics holds, at the chunk of its value, a value related to it of the IR type \
        of the signature of its name and whose once cell of each closed term the body reads through \
        its once read is filled, its state word 1, and whose slot holds the stored value): \
        {listText (onceStaticAt.toList.map (nameText ·.name))}"
    -- The cold claim of the once route: `OnceColdCallRefines` under the premises of its
    -- statement (`coldClaimPremises`, printed under each function), at the scalar once reads.
    let onceCold := entries.filter fun entry =>
      entry.coldClaim?.any (·.2.1 == "OnceColdCallRefines")
    unless onceCold.isEmpty do
      IO.println s!"also certified at level 1 from a cold or warm once cell under the premises \
        of its statement printed under each function: at each read, the value has the IR type of \
        the read, the lowered program defines its initializer and the initializer refines the \
        value (OnceInitRefines; OnceStatics.ColdOrWarm caller; fragment once; \
        f.certified.refines_cold, at the scalar once reads lean_uint8_once to lean_float_once at \
        the head of the body, not lean_obj_once): \
        {listText (onceCold.toList.map (nameText ·.name))}"
    -- The cold claim of the once route at an object once read: `OnceCellsCallRefines` under the
    -- premises of its statement (printed under each function).
    let objectCold := entries.filter fun entry =>
      entry.coldClaim?.any (·.2.1 == "OnceCellsCallRefines")
    unless objectCold.isEmpty do
      IO.println s!"also certified at level 1 from a cold or warm once cell under the premises \
        of its statement printed under each function: at the object once read lean_obj_once at \
        the head of the body, the value is an object of the IR type of the read, the lowered \
        program defines its initializer and the initializer refines its source run in the \
        source model of the once cells (ObjectInitRefines; OnceStatics.ColdOrWarm caller; \
        fragment once; f.certified.refines_cold, OnceCellsCallRefines): \
        {listText (objectCold.toList.map (nameText ·.name))}"
    -- The claim of the once route from the initial memory of the program: `OnceInitialRefines`
    -- under the premises of its statement (printed under each function), with no caller premise.
    let onceInitial := entries.filter (·.initialClaim?.isSome)
    unless onceInitial.isEmpty do
      IO.println s!"also certified at level 1 from the initial memory of the program, where the \
        once cells read are cold or warm (with no premise on the caller world), under the \
        premises of its statement printed under each function: at each read, the value has the \
        IR type of the read, the lowered program defines its initializer and the initializer \
        refines the value (OnceInitRefines; fragment once; f.certified.refines_initial, after \
        f.certified.refines_cold, by the kernel's check OnceStatics.cellsDefinedCheck of the \
        cells): {listText (onceInitial.toList.map (nameText ·.name))}"
    -- The claim of the once route from the initial memory of the program with every premise
    -- discharged: the principal theorem `f.certified.refines_initial_closed` (of a function of the
    -- contract route, the line `contractClosed`).
    let onceClosed := entries.filter fun entry => match entry.verdict with
      | .certified certified => certified.fragment != "contract" && match certified.refines with
        | .str _ "refines_initial_closed" => true
        | _ => false
      | .rejected _ => false
    unless onceClosed.isEmpty do
      IO.println s!"certified at level 1 from the initial memory of the program with no premise \
        (fragment once; f.certified.refines_initial_closed: f.certified.refines_initial at the Lean \
        meaning of each closed term read, with its premises discharged by the call route on the \
        initializer of each closed term; at an object once read, f.certified.refines_cold_closed at \
        every stored object, OnceObjectInitialRefines): \
        {listText (onceClosed.toList.map (nameText ·.name))}"
    -- Every certified function with premises that no line above lists, so that no certified
    -- function drops out of the summary: the lines under each function list its premises.
    let listed := contracted ++ grounded ++ groundConstants ++ onceWarm ++ onceCounted ++
      onceStatic ++ onceStaticAt ++ onceClosed
    let unlistedPremises := entries.filter fun entry => match entry.verdict with
      | .certified _ => !entry.premises.isEmpty && !listed.any (·.name == entry.name)
      | .rejected _ => false
    unless unlistedPremises.isEmpty do
      IO.println s!"certified at level 1 under the premises of their claims, which the lines under \
        each function list and no line above classifies: \
        {listText (unlistedPremises.toList.map (nameText ·.name))}"
    let adaptedEntries := entries.filter (·.bridge? == some .adapted)
    unless adaptedEntries.isEmpty do
      IO.println s!"certified with the C text of an adapted file, which the bridge phase compares \
        with Lean's emitter on the sections alone, not with emitCForDecls (the recording leaves \
        closed-term chains out; every other certified function outside the header route, \
        fragment header, is compared with emitCForDecls exactly): \
        {listText (adaptedEntries.toList.map (nameText ·.name))}"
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
  for name in arguments.allowed do
    unless policy.extra.any fun extra => name == toString extra || name == nameText extra do
      IO.eprintln s!"certify: --allow-axiom {name}: not a name of the trusted base beyond \
        propext, Classical.choice and Quot.sound"
  let unadmitted := policy.unadmitted nameText arguments.allowed
  if arguments.strict && !unadmitted.isEmpty then
    IO.eprintln s!"certify: --strict: no --allow-axiom admits \
      {", ".intercalate (unadmitted.toList.map nameText)} of the trusted base"
  return if arguments.strict && (rejectedCount > 0 || !unadmitted.isEmpty) then 1 else 0

end CertiLeanCertify

/-- The entry point of `lake exe certify`. -/
def main (args : List String) : IO UInt32 := do
  match CertiLeanCertify.parseArguments args {} with
  | some arguments => CertiLeanCertify.run arguments
  | none =>
      IO.eprintln "usage: lake exe certify [--json] [--statements] [--strict] [--allow-axiom <name>]... \
        [--timings] [--ground] [--ground-batch <n>] [--blockers] [--auxiliaries] \
        [--package <Package>] <Module>"
      return 2
