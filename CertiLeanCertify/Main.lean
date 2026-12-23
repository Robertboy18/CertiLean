/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide
import CertiLean.Tactic.Header.Domain
import CertiLeanCertify.Blockers
import CertiLeanCertify.Claim
import CertiLeanCertify.Controlled
import CertiLeanCertify.Extern
import CertiLeanCertify.PublicationRetries
import CertiLeanCertify.Residual
import CertiLeanCertify.Statement
import CertiLeanCertify.TrustPolicy
import CertiLeanCertify.Report
import CertiLeanCertify.Selection

/-!
# `lake exe certify`

`lake exe certify [--json] [--statements] [--strict] [--timings] [--ground] [--ground-batch <n>] [--blockers]
[--functions FILE | --shard I/N] [--auxiliaries] [--linked-heartbeats <n>] [--cells-heartbeats <n>] [--package <Package>] <Module>`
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
the reason. When a last pass of the decision (`Verdict.Last`, the counted route among them) gives a
reason too, the JSON object of the function has the field `lastPasses`: the name, the phase and the
reason of each of these passes, with `"linked": true` when the functions of other modules were
linked for it.
A function is certified only when the kernel checks again, in the environment of
the module's imports, the declarations of the module that the function and the constants of the
module named like its certificates depend on, the proofs of theorems included (`replayClosure`):
a declaration that the module adds without the kernel's check, as under
`set_option debug.skipKernelTC true`, cannot certify a function. A function whose decision reaches
a limit of Lean (`maxRecDepth`, `maxHeartbeats`, raised by the elaborator or by the kernel
and recognized by `decisionLimit?`) is not
certified in the phase `X (runtime exception)` with the exception's message in its reason and, with
`--blockers`, one blocker of the class `runtimeException` (`runtimeRejection`,
`withRuntimeException`); the other functions of the module keep their verdicts
(at `deepPlus`; `inf` (the once route at a filtered input), which reached the limit in an
earlier version, is now certified).

**Functions of other modules.** A rejected function whose code calls compiled functions of other
modules that are not external (`Entry.others`) is decided again, from the environment before its
first decision, with those functions linked into its C file: `generateVerdict` links them
(`Decide.linkCallees`, which compiles each one from the mono-phase declaration that its module
stores, read in the module's imports at the private level, which `run` reads before the module's
first command (`linkSource`), where it has its body also when the module of the callee is a module
of the module system, by the passes after `saveMono`, reading the closed terms of its module as its
module's IR does) into certify's own compilation of the module and into the module's environment,
and rejects when the two link different functions; the provenance checks of the record phase
(`Provenance.rejection?`, `moduleDifference?`) then range over the declarations of the module alone.
A conditional once reader also gets a second decision when a forwarder or the leaf of a
publication chain has a missing imported helper, or when its publication order reads constants of
other modules. When there are several imports, link just
the helper requested by this proof. Keep the link only if the proof includes publication.
Each step of the second decision runs under a limit of heartbeats (`--linked-heartbeats <n>`, in
thousands, default 300000, 0 for no limit), which counts the kernel's checks of the step with the
rest of its work: a check of certify's does not start once the limit is spent, has a sixth of what
is left of it for its steps and at least 1,000 steps, as the kernel allocates three to five small
objects a step, and is followed by a check of the limit. A step that reaches the limit ends the
second decision. The steps of the second decision of a publication share one allowance from its
start, with their kernel checks and the attempts that fail and are dropped (the forms that
`kernel_eval` tries after a split that does not fit too): twice that limit (`retryLimit`), or
less when less is left of the budget of heartbeats that the retries of publications of one module share
(`--publication-budget <n>`, in thousands, default 9000000, 0 for no limit). A retry runs only while
the module has spent less than the budget, or from a reserve of a third of the budget once it is
spent, when the function reads fewer declarations of the module than every function whose retry
failed (`Retries.allowance?`), and a retry that spends its allowance ends. The limit is checked
where the elaboration checks it and after each check of certify's, and Lean's own realizations of
constants are outside it, so a retry can spend more than its allowance, by no fixed bound
(`publicationBudget`); a function whose retry did keeps its first verdict. The standard error gets
the heartbeats spent, those of the kernel's checks included, of each retry (under `--timings`) and
of the module, and the retries not run. The second verdict is kept only when it certifies (under
`--timings`, the standard error gets `certify: <f> with the linked functions of other modules:
<phase>: <reason>` when it rejects), and the JSON object of the function then lists the linked
functions and constants in the field `linkedCallees` and its bridge comparison is `linked`
(`BridgeComparison.linked`): its certificates are about the C file of the function with the bodies
of the linked functions, which certify certifies as functions of that file,
as it does the functions of the module that the function calls. No check compares those bodies with
the C code that the modules of the callees compiled (an `.olean` stores no impure body), so such a
certificate says nothing about the object code of those modules.

A certified function that reads once cells also gets the claim from its filled once cells when the
counted route states it (`Tactic.Certify.withFilledCells`). That step has an account of its own: its
heartbeats count neither in the costs of the function nor toward `--linked-heartbeats` or
`--publication-budget`, so the verdict of the decision and its cost are those without the step. Its
limit (`--cells-heartbeats <n>`, in thousands, default 4000000, 0 for no limit but the one of the
decision) is never above the limit of the decision, and a step past it adds no claim. The
certificates that the module stores are compared after the step with the generated ones
(`checkCertificate`): a stored claim that the step does not add, as under a lower limit than the one
the module was elaborated with, rejects the function. Under `--timings` the standard error gets the
sum of these steps for the module, those before a rejection included (`ownAccountHeartbeats`).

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
Lean definition applied` of the plain report), or null. The optional `warmTotal` field names
a total-correctness theorem from a shared initialized memory on the tagged arithmetic domain.
The ordinary `total` field keeps its original scope. When the module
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
certified: the certificates of a function are named after it. A function with `@[implemented_by]`
and no `@[extern]`, for which Lean's compiler emits no code and runs the code of the end of the
chain of its target, gets the entry of that end with the level-(1) claims of its refinement and no
return, total or warm-total theorem, or the rejection of that end (`replaceImplemented`); when the
report has no entry of that end, it is not certified (`replacedReason`).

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
`lean_isize_to_int` that the lowered C file defines by their bodies (`ofNatBodies`,
`ToClight.intArithBodies`, `ToClight.toIntBodies`, with `lean_scalar_to_int64` and
`lean_int64_to_int`),
whose calls of the adapted `lean_is_scalar`, of `lean_unbox`, of the slow paths such as
`lean_int_big_add` and of `lean_big_int64_to_int` are among the external C functions
(`ofNatExterns`),
and the internal helpers that the lowered
C file defines for the once cells of the module, the once reads `lean_obj_once`,
`lean_uint8_once` to `lean_usize_once`, `lean_float32_once` and `lean_float_once` (`onceBodies`,
`ToClight.onceDefinitions`, `lean.h` lines 3821-3889), whose cold paths alone call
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
`costs`, and apart from the total the cost of the step for the claim from the filled once cells
(`Certified.cells?`, in JSON the field `cellsCost`; the field `cellsHeartbeats`, and a line after a
rejection, give the heartbeats of all such steps); and the standard error gets a line
`certify: elaborated <Module> in <ms> ms` after the elaboration of the module, followed by a line
`certify: compiled <Module> again from its final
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

Before it decides the functions, certify runs the ground route on batches of the simple ground
declarations of the module, each batch at most `n` declarations with the local declarations they
use (`--ground-batch <n>`, 256 by default; `--ground-batch 0` runs the route on each declaration
alone) (`batchGround`): the kernel then evaluates the pipeline once per batch instead of once
per declaration, a batch that fails is tried again as its two halves, and each declaration of a
batch that the route certifies is certified from the `f.certified.groundRefines` of the batch
(`groundVerdict?`), whose statement is about the program of the batch's recording. A batch that
fails leaves the environment as before, and the declarations that no batch certifies are decided
alone. With `--timings` the standard error gets a line
`certify: ground batch of <k> (<d> declarations): <c> certified in <ms> ms` for each batch, with
`; split` after it when the failed batch is tried again as its halves.

`--functions FILE` selects one function name per line (unknown or ambiguous names are errors).
`--shard I/N` selects rows I, I+N, … in one-based report order. The two options are exclusive.
Each run checks the whole module and its trust policy. With `--blockers`, each includes the full
auxiliary list. Counts and `--strict` concern the selected rows and the module's trust policy.
The driver also decides the targets of selected functions with `@[implemented_by]`. In a module
with certificate names, only the decisions tell which declarations are separate rows, so the
selection there takes place after deciding all functions. Each shard has its own linked publication
budget (`--publication-budget`, default 9000000). A retry that a whole run skips may succeed in
a shard. Compare runs with the same partition.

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
  selection : Selection String := .all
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
  (`retryLimit`, `publicationBudget`).
  -/
  linkedHeartbeats : Nat := 300000
  /-- The heartbeats, in thousands, that the linked retries of the publications of certified
  functions share in one module (`--publication-budget <n>`; 0 is no limit). A retry runs only while
  the module has spent less, or, for a function that reads fewer declarations of the module than
  every one whose retry failed, from a reserve of a third of the budget (`Retries.allowance?`), and
  all its steps share one allowance from its start, at most `retryLimit` of `linkedHeartbeats` and at most
  what is left (`Context.start`, `certified.sharedHeartbeats`): the kernel's checks count toward it,
  those of the attempts that fail and are dropped included (and the forms that `kernel_eval` tries
  after a split that does not fit), each check of certify's has a share of what is left of it for
  its steps and is followed by a check of it, as for `linkedHeartbeats`, and an optional attempt has
  a share of what is left (`boundedHeartbeats`). The limit is checked where the elaboration checks
  it and after each check, so a retry can pass its allowance by the work after its last check, by a
  check that allocates more than `EndToEnd.kernelHeartbeatsPerStep` a step or has its 1,000 steps
  when less is left, and by a check that Lean makes itself. No fixed bound holds for any of them,
  and Lean's realizations of constants are not counted (`linkedHeartbeats`). A retry that is not
  run or that spends its allowance or more keeps the function's first verdict.
  The module counts all the heartbeats of a retry, its checks included (`allHeartbeats`), so by this
  count it passes this budget and its reserve by at most what its last retry spent over its
  allowance. One retry over a push tree of 27 cells took about 350,000 (172 s). At that rate the
  default is about 4,400 s of one core and its reserve about 1,500 s more, which is an estimate, not
  a bound on time. -/
  publicationBudget : Nat := 9000000
  /-- The limit of heartbeats, in thousands, of the step that adds the claim from the filled once cells
  of a function to its verdict (`--cells-heartbeats <n>`), when given; else the default of the option
  `certified.cellsHeartbeats`, which it sets (0: no limit but the one of the decision). -/
  cellsHeartbeats? : Option Nat := none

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
  | "--functions" :: file :: rest, parsed =>
      (Selection.parse? parsed.selection "--functions" file).bind fun selection =>
        parseArguments rest { parsed with selection }
  | "--shard" :: part :: rest, parsed =>
      (Selection.parse? parsed.selection "--shard" part).bind fun selection =>
        parseArguments rest { parsed with selection }
  | "--ground-batch" :: size :: rest, parsed =>
      size.toNat?.bind fun size => parseArguments rest { parsed with groundBatch := size }
  | "--linked-heartbeats" :: limit :: rest, parsed =>
      limit.toNat?.bind fun limit => parseArguments rest { parsed with linkedHeartbeats := limit }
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
  /-- Whether the call began while another recorded call ran: a call through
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
Add `infos` (`missingDependencies`) to the environment, each checked by the kernel (`addDeclSync`:
under a limit the check counts toward it and stays within it), each inductive type with the layouts
of its constructors in the environment `compiled` (`withCtorLayouts`), that of certify's
compilation of the module (`ControlledCompilation.env`). The kernel adds none:
Lean's compiler computes the layouts of a type when it compiles the type
(`Lean.Compiler.LCNF.compileInductives`), which the copy does not do, and reads them from its cache
(`Lean.Compiler.LCNF.getCtorLayout`, for the shaped route `Shaped.ctorLayouts?`).
-/
def addDependencies (moduleEnv compiled : Environment) (infos : Array ConstantInfo) :
    CoreM Unit := do
  for info in infos do
    match info with
    | .defnInfo value => addDeclSync (.defnDecl value)
    | .thmInfo value => addDeclSync (.thmDecl value)
    | .opaqueInfo value => addDeclSync (.opaqueDecl value)
    | .inductInfo value =>
      let ctors ← value.ctors.mapM fun c => do
        let some ctor := moduleEnv.find? c | throwError "{c} is not a constructor"
        return { name := c, type := ctor.type : Constructor }
      addDeclSync (.inductDecl value.levelParams value.numParams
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
  unless present do addDeclSync (.defnDecl value)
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
(`closeWithModuleProof`, `copyProofDependencies`), whose result is the verdict. Both run at the
stage `stage` of the last passes (`certifyRecordedWithMembers`); at `.passes` the certification is
the passes alone, with that proof when the module has one. At `.whole` the passes of the first
certification would run before the second, so certify decides at `.old` and, after the whole old
verdict rejected `name`, at `.passes` (`decideLast`). The result carries the certifying environment
with the declarations added.
-/
def generateVerdict (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied : IO.Ref NameSet) (adapted : IO.Ref NameSet)
    (name : Name) (linking : Option (IO.Ref (Array Name) × Environment × Option Name) := none)
    (stage : Verdict.Last.Stage) (limit : Nat := Once.maxDeclarations) :
    IO (Verdict × Option Environment) := do
  if let some verdict ← headerVerdict? context moduleEnv certifying name then return verdict
  let start ← Mark.now
  let code ← match matchingCodeName moduleEnv provenance.controlled.env name with
    | .ok code => pure code
    | .error reason => return (.rejected { phase := "R (record)", reason }, certifying)
  -- With `linking`, the compiled functions of other modules that `code` calls are linked into
  -- the controlled compilation and into the module's environment (`Decide.linkCallees`); their
  -- declarations are not the module's, so the provenance checks below leave them out.
  let linkedEnvs : Environment × Environment × Array Name ← match linking with
    | none => pure (provenance.controlled.env, moduleEnv, #[])
    | some (linkedRef, source, helper?) =>
        -- Retry both environments with exactly the same requested bodies. Linking
        -- unrelated imports makes the kernel recheck a larger translation unit.
        let link : CoreM (Array CertiLean.Tactic.Decide.Linked × Array (Name × String)) := do
          if let some helper := helper? then
            match ← CertiLean.Tactic.Decide.linkCallee helper (some source) true with
            | .ok linked => return (#[linked], #[])
            | .error why => return (#[], #[(helper, why)])
          CertiLean.Tactic.Decide.linkCallees code (source? := source) (closedTerms := true)
        let ((linked, unlinked), controlledEnv) ← context.run provenance.controlled.env
          link
        if linked.isEmpty then
          let reason := if unlinked.isEmpty then
              s!"{code} calls no function of another module that certify links"
            else s!"certify links no function of another module that {code} calls: \
              {"; ".intercalate (unlinked.toList.map fun (g, why) => s!"{g}: {why}")}"
          return (.rejected { phase := "R (record)", reason }, certifying)
        let ((linkedHere, _), moduleEnv) ←
          context.run moduleEnv link
        unless linkedHere.map (·.callee) == linked.map (·.callee) do
          let reason := s!"certify links other functions of other modules for {code} in the \
            module's environment than in its controlled compilation"
          return (.rejected { phase := "R (record)", reason }, certifying)
        linkedRef.set (linked.map (·.callee))
        pure (controlledEnv, moduleEnv, linked.foldl (init := #[]) (· ++ ·.declarations))
  let (controlledEnv, moduleEnv, linkedNames) := linkedEnvs
  let recording ← match (← context.run controlledEnv (recordDeclaration code limit).run).1 with
    | .ok recording => pure recording
    | .error controlled =>
        match (← context.run moduleEnv (recordDeclaration code limit).run).1 with
        | .error rejection => return (.rejected rejection, certifying)
        | .ok _ =>
            let reason := provenance.controlled.failure code controlled.reason
            return (.rejected { phase := "R (record)", reason }, certifying)
  let own := recording.localDeclarations.filter (!linkedNames.contains ·.name)
  if let some reason := provenance.rejection? code own then
    return (.rejected { phase := "R (record)", reason }, certifying)
  if let some reason := moduleDifference? moduleEnv code own then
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
  -- Recover the compiler's closed values from the controlled compilation only.
  -- These guide term reconstruction. The kernel still checks the initializer
  -- and the equation relating the reconstructed term to the source function.
  let env ← own.foldlM (init := env) fun target d => do
    unless isClosedTermName controlledEnv d.name do return target
    if (← context.run target (Compiler.LCNF.getMonoDecl? d.name)).1.isSome then return target
    let some mono := (← context.run controlledEnv (Compiler.LCNF.getMonoDecl? d.name)).1
      | return target
    return Compiler.LCNF.saveMonoDeclCore target mono
  let close? := (moduleResidualProof? moduleEnv name).map fun proof =>
    closeWithModuleProof (name ++ `certified ++ `residual) proof
      (copyProofDependencies moduleEnv controlledEnv copied name proof)
  let run (close? : Option (MVarId → Term.TermElabM Bool)) :=
    context.run env (certifyRecorded code evaluated counts option close? noTotal? stage).run
  let (certified, env) ← match stage, close? with
    | .passes _, _ => run close?
    | _, none => run none
    | _, some close => do
      -- A residual left open, which the module closes: again, with the module's proof.
      let first ← run none
      let .error { phase := "G (residual)", residual? := some _, .. } := first.1 | pure first
      run (some close)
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
    (existing : Array Name) (name : Name)
    (linking : Option (IO.Ref (Array Name) × Environment × Option Name) := none)
    (stage : Verdict.Last.Stage) (limit : Nat := Once.maxDeclarations) :
    IO (Verdict × Option Environment) := do
  let copiedNames ← copied.get
  if let some certificate := existing.find? copiedNames.contains then
    return (.rejected {
      phase := "V (validation)"
      reason := s!"{privateToUserName certificate} is named like a certificate of {name}, and \
        certify has copied it, a function of the module, into the environment where it proves \
        the certificates" }, certifying)
  let (verdict, env?) ← generateVerdict context moduleEnv provenance certifying copied adapted
    name linking stage limit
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
With `--ground-batch <cap>` (256 by default, `Arguments.groundBatch`): the ground route on batches
of the simple ground declarations without `[init]` among `functions` (`groundBatches`, at most
`cap` declarations each, the declarations without constants of the module named like their
certificates), in `env`, the certifying
environment, before the functions are decided. For each batch, as `generateVerdict` does for one
declaration: the recording of certify's compilation of the module (`groundBatchRecording`),
rejected when one of its declarations comes from an import (`Provenance.rejection?`) or differs
from the module's (`moduleDifference?`); the copy of the batch's declarations and the constants of
the module they use (`missingDependencies`, `addDependencies`); the recording constant
(`groundBatchRecordName`) and the bridge check on its value in the module's environment
(`bridgeRecorded`); then `groundBatch`. A batch that fails at any step leaves the environment and
`copied` as before, and a failed batch of four names or more is tried again as its two halves (a
declaration that fails the route's checks then leaves the others of its batch in batches). The
functions are then decided one by one as without batches, and `groundVerdict?` certifies a
declaration of a certified batch from its `groundRefines`.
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
  let mut work := (groundBatches cap candidates).toList
  -- Each failed batch of `k ≥ 4` names gives two batches of fewer names, so the loop ends after at
  -- most `2 * candidates.size` batches.
  for _ in [0:2 * candidates.size + 1] do
    let targets :: rest := work | break
    work := rest
    let start ← IO.monoMsNow
    let size ← IO.mkRef 0
    let attempt : IO (Option (Array Name × Environment)) := do
      let .ok (recording, _) ← (context.run controlledEnv (groundBatchRecording targets)).toBaseIO
        | return none
      size.set recording.localDeclarations.size
      if targets.any fun x => (provenance.rejection? x recording.localDeclarations).isSome ||
          (moduleDifference? moduleEnv x recording.localDeclarations).isSome then return none
      let .ok infos := missingDependencies moduleEnv env targets.toList | return none
      if infos.any fun info => (certificateOwner? info.name).isSome ||
          (privateHomonym? env info.name).isSome then return none
      let recordName := groundBatchRecordName targets[0]!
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
    let copiedBefore ← copied.get
    let result ← try attempt catch _ => pure none
    let certified ← match result with
      | some (certified, batchEnv) => env := batchEnv; pure certified.size
      | none =>
          copied.set copiedBefore
          if 4 ≤ targets.size then
            work := targets.extract 0 (targets.size / 2) ::
              targets.extract (targets.size / 2) targets.size :: work
          pure 0
    if timings then
      IO.eprintln s!"certify: ground batch of {targets.size} ({← size.get} declarations): \
        {certified} certified in \
        {(← IO.monoMsNow) - start} ms{if certified == 0 && 4 ≤ targets.size then "; split" else ""}"
  return env

/-- Recognize limits at the boundary of one decision. Lean's `CoreM.toIO` renders kernel
exceptions as ordinary user errors, without the runtime tag. Match the exact diagnostics from
the running kernel so all other errors (including invalid declarations) still propagate. -/
private def decisionLimit? (error : IO.Error) : IO (Option String) := do
  if let some message := runtimeException? error then return some message
  let .userError text := error | return none
  return if (← kernelLimitMessages).contains text then some text else none

/-- The verdict of `name` with the last passes (`certifyRecordedWithMembers`) after its whole old
verdict: `old seen`, the decision of `name` at `.old seen` with every fallback of the caller after
it (the rerun with the module's proof of the residual in `generateVerdict`, and for a function of
the report the linked retry); only
when that verdict is a rejection and `seen` marks a pass whose test holds, `decideFunction` at
`.passes seen` from `certifying` with the names copied and adapted before `old`, in its own
heartbeats (`Context.run`). When these passes reject `name` too and the linked retry of `old` marked
the pass `counted` or `applied` in its second list, these two alone decide `name` with the functions
of other modules linked (`linking?`: the context of a linked retry and the environment it links
from). The result is the first verdict that certifies `name`, with its linked functions, else that
of `old` with the names `old` copied and adapted and with the reasons of the passes
(`Rejection.passes`), of those with linked functions too (`PassRejection.linked`). So a function
that `old` certifies keeps its verdict, and every route of `old` runs before any pass. With
`timings`, the passes it decides `name` at. -/
private def decideLast (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied adapted : IO.Ref NameSet) (existing : Array Name)
    (name : Name) (timings : Bool) (linking? : Option (Context × Environment))
    (old : Verdict.Last.Seen → Verdict.Last.Seen → IO (Verdict × Option Environment × Array Name)) :
    IO (Verdict × Option Environment × Array Name) := do
  let copiedBefore ← copied.get
  let seen ← IO.mkRef []
  let linkedSeen ← IO.mkRef []
  let (verdict, env, linked) ← old seen linkedSeen
  let .rejected first := verdict | return (verdict, env, linked)
  linkedSeen.modify (·.filter fun (pass, _) => pass == .counted || pass == .applied)
  let copiedAfter ← copied.get
  let adaptedAfter ← adapted.get
  let linkedRef ← IO.mkRef (#[] : Array Name)
  let mut tried := first.passes
  let attempts := (context, none, seen) :: (linking?.map fun (retry, source) =>
    (retry, some (linkedRef, source, none), linkedSeen)).toList
  for (context, linking, seen) in attempts do
    let marks ← seen.get
    let passes := ((marks.filter (·.holds)).map (·.1.text)).eraseDups
    if passes.isEmpty then
      tried := tried ++ (Verdict.Last.untaken marks).map ({ · with linked := linking.isSome })
      continue
    if timings then
      IO.eprintln s!"certify: {name} decided again at the last passes {passes}\
        {if linking.isSome then " with the linked functions of other modules" else ""}"
    copied.set copiedBefore
    adapted.modify (·.erase name)
    let passed ← try
        Except.ok <$> decideFunction context moduleEnv provenance certifying copied adapted existing
          name linking (.passes seen)
      catch error =>
        let some limit ← decisionLimit? error | throw error
        pure (.error limit)
    -- The passes together, when no pass gave a reason of its own.
    let together (phase reason : String) : PassRejection :=
      { pass := ", ".intercalate passes, phase, reason }
    let rejected ← match passed with
      | .ok (.certified c, passedEnv) => return (.certified c, passedEnv, ← linkedRef.get)
      | .ok (.rejected why, _) =>
        pure (if why.passes.isEmpty then #[together why.phase why.reason] else why.passes)
      | .error limit => pure #[together runtimePhase limit]
    tried := tried ++ rejected.map ({ · with linked := linking.isSome })
    copied.set copiedAfter
    adapted.set adaptedAfter
  return (.rejected { first with passes := tried }, env, linked)

/-- Certify the functions of the module and print the report; the exit code. -/
def run (arguments : Arguments) : IO UInt32 := do
  let some selection ← arguments.selection.read | return 2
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
  let decisionOptions := if arguments.ground then certified.ground.set options true else options
  let decisionOptions := arguments.cellsHeartbeats?.elim decisionOptions
    (certified.cellsHeartbeats.set decisionOptions)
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
    { fileName := path.toString, fileMap := inputCtx.fileMap, options := decisionOptions }
  -- The certifying environment is imported here, after the module's imports and before its first
  -- command: code that the module runs while it elaborates comes later, so it cannot change the
  -- .olean files certify checks the certificates with before certify reads them (the threat
  -- model, "Untrusted modules").
  let importStarted ← IO.monoMsNow
  let certifyingEnv ← certifyingEnvironment env.header context.options
  -- The module's imports at the private level, with their `.ir` data, where the mono-phase
  -- declarations of the functions of other modules have their bodies (`Decide.linkCallee`): for
  -- the same reason read here, before the module's first command, and the only environment that
  -- the functions of other modules are linked from. The certifying environment imports them at
  -- that level when it imports them at all; so do the imports of a module that is not a module of
  -- the module system (`env`).
  let linkSource ← if header.imports.all (certifyingEnv.getModuleIdx? ·.module |>.isSome) then
      pure certifyingEnv
    else if !header.isModule then pure env else
    try
      importModules header.imports options (loadExts := true) (level := .private)
    catch error =>
      if arguments.timings then
        IO.eprintln s!"certify: the imports of {arguments.module} at the private level: {error}"
      pure env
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
  -- A pre-existing certificate may suppress a generated row or add an orphan below.
  -- In that case only the final entries give the positions in the report.
  let early := certificates.isEmpty
  let some selected ← (if early then selection else .all).resolve functions | return 2
  let inputs := match selection with
    | .all => functions
    | _ => if early then Selection.inputs moduleEnv functions selected else functions
  let (named, plain) := inputs.partition fun name => (certificateOwner? name).isSome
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
  -- The linked publication retries of the module (`publicationBudget`).
  let publications ← IO.mkRef ({} : Retries)
  -- The heartbeats so far of the steps for the claims from filled once cells: an account of its
  -- own, which no budget counts, whatever becomes of the verdict after such a step.
  let cellsStart ← ownAccountHeartbeats.get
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
    -- The decision without the last passes, which marks them in `seen`, its linked retry, which
    -- marks them in `linkedSeen`, and the passes only after both rejected `name` (`decideLast`).
    let cellsBefore ← ownAccountHeartbeats.get
    let (verdict, env, linked) ← decideLast context moduleEnv provenance certifying copied adapted
        existing name arguments.timings
        (some ({ context with maxHeartbeats := arguments.linkedHeartbeats * 1000 }, linkSource))
        fun seen linkedSeen => do
      let (verdict, env) ← try
          decideFunction context moduleEnv provenance certifying copied adapted existing name none
            (.old seen)
        catch error =>
          let some message ← decisionLimit? error | throw error
          copied.set copiedBefore
          pure (.rejected (runtimeRejection name message), certifying)
      -- A publication chain may also reference unrelated imports. Retry when its
      -- missing helper or the constants it reads are available, and keep only a proof of
      -- actual publication.
      let publication := match verdict with
        | .rejected _ => false
        | .certified c => c.publicationHelper?.any (others.contains ·) ||
            c.publicationImports.any (others.contains ·)
      let size ← if publication then
          pure (← context.run moduleEnv (Compiler.LCNF.collectUsedDecls #[name])).1.1.size
        else pure 0
      let left? := (← publications.get).allowance? arguments.publicationBudget size
      let left := left?.getD 0
      let fits := arguments.publicationBudget == 0 || left?.isSome
      if publication && !fits then
        publications.modify (·.skip)
        if arguments.timings then
          IO.eprintln s!"certify: {name} keeps its first verdict: the publication budget is spent"
      let tryLink := match verdict with
        -- An extern may resolve to a Lean body under its exported C symbol, even when
        -- the caller has no ordinary callee in another module.
        | .rejected _ => !others.isEmpty || !externs.isEmpty
        | .certified _ => publication && fits
      let helper? := match verdict with
        | .certified c => if others.size > 1 then c.publicationHelper? else none
        | .rejected _ => none
      -- The linked constants and their closed terms count toward the recording; a publication
      -- retry keeps the chains of the closed terms that its proof runs, and its larger
      -- evaluation gets `retryLimit` heartbeats, which all its steps share (`Context.start`).
      let step := 1000 * arguments.linkedHeartbeats
      let (limit, heartbeats) := match verdict with
        | .certified _ => (Once.maxLinkedDeclarations,
            if arguments.publicationBudget == 0 then retryLimit step
            else if step == 0 then left
            else min (retryLimit step) left)
        | .rejected _ => (Once.maxDeclarations, step)
      let acceptLink (c : Certified) := match verdict with
        | .rejected _ => true
        | .certified _ => c.refines == ns ++ `refines_published_static ||
            c.refines == ns ++ `refines_published_tagged || c.refines == ns ++ `refines_published_array ||
            c.refines == ns ++ `refines_published_chain
      let linkedRef ← IO.mkRef (#[] : Array Name)
      if !tryLink then pure (verdict, env, #[]) else do
          let copiedAfter ← copied.get
          let adaptedAfter ← adapted.get
          copied.set copiedBefore
          adapted.modify (·.erase name)
          if arguments.timings then
            if let some helper := helper? then
              IO.eprintln s!"certify: {name} retrying publication with {helper}"
          let retryStarted ← IO.getNumHeartbeats
          let retryAll ← allHeartbeats
          let retry : Context := { context with
            maxHeartbeats := heartbeats
            start := if publication then some retryStarted else none }
          let second ← try
              some <$> decideFunction retry moduleEnv
                provenance certifying copied adapted existing name (some (linkedRef, linkSource, helper?))
                (.old linkedSeen) limit
            catch error =>
              let some reason ← decisionLimit? error | throw error
              if arguments.timings then IO.eprintln s!"certify: {name} linked retry reached a limit: {reason}"
              pure none
          -- The limit is checked where the elaboration checks it and after each kernel check, so a
          -- retry can pass its allowance by the work after its last check: the result of a
          -- publication's retry that spent its allowance or more is dropped, as one stopped there.
          let used := (← allHeartbeats) - retryAll
          let over := publication && heartbeats != 0 && used ≥ heartbeats
          if publication then
            if arguments.timings then
              IO.eprintln s!"certify: {name} linked retry spent {used / 1000} of its \
                {heartbeats / 1000} thousand heartbeats{if over && second.isSome then
                  ", over: its result is dropped" else ""}"
          let second := if over then none else second
          let accepted := second.filter fun (result, _) => match result with
            | .certified c => acceptLink c
            | .rejected _ => false
          if publication then publications.modify (·.add size used accepted.isSome)
          match accepted with
          | some (result, linkedEnv) => pure (result, linkedEnv, ← linkedRef.get)
          | none =>
              if arguments.timings then
                if let some (.certified c, _) := second then
                  IO.eprintln s!"certify: {name} retained local claim after linked retry proved {c.refines}"
                if let some (.rejected { phase, reason, .. }, _) := second then
                  IO.eprintln s!"certify: {name} with the linked functions of other modules: \
                    {phase}: {reason}"
              copied.set copiedAfter
              adapted.set adaptedAfter
              pure (verdict, env, #[])
    let cellsHeartbeats := ((← ownAccountHeartbeats.get) - cellsBefore) / 1000
    -- The theorems that the certification of `name` added, whatever the step that added them.
    let copiedNames ← copied.get
    let added := match certifying, env with
      | some before, some after => addedTheorems before after copiedNames
      | _, _ => #[]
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
    let headerRow? : Option HeaderRow ← match verdict, certifying with
      | .certified certified, some env =>
        if certified.fragment == headerFragment then
          Prod.fst <$> context.run env (CertiLean.Tactic.Certify.headerRow? name)
        else pure none
      | _, _ => pure none
    -- A claim about an inline body has the body defined and the functions that it calls external.
    let (defined, external, contractTexts) := match headerRow? with
      | some row =>
          if row.kind == CertificateKind.refines then
            (externs, #[], row.contracts.toArray.map headerText)
          else (defined, external, #[])
      | none => (defined, external, #[])
    let claim? ← match verdict, certifying with
      | .certified certified, some env =>
        pure (some (← context.run env (reportedClaim name certified.refines added)).1)
      | _, _ => pure none
    -- The report puts the claim at any memory first when the memories of the principal claim of the
    -- decision cannot hold what the function takes (`reportedClaim`).
    if let (.certified certified, some claim) := (verdict, claim?) then
      verdict := .certified { certified with refines := claim.principal }
    let mut imageParameters := #[]
    if let (.certified certified, some env) := (verdict, certifying) then
      if imageClaim env certified.refines then
        imageParameters := (← context.run env (parameterLayouts name)).1
    let mut domains : Array String := #[]
    if let (.certified certified, some env) := (verdict, certifying) then
      -- The claim of an inline body may state a step of its own instead of the step `Prim`.
      let primitive := !headerRow?.any (·.kind == CertificateKind.refines) ||
        (env.find? certified.refines).any
          (·.type.getUsedConstants.contains ``CertiLean.Source.Model.Prim)
      if primitive then
        domains := (← context.run env
          (CertiLean.Tactic.Header.stepDomains (externs.map (·.1)))).1
      -- The restrictions of the source steps of the runtime tables that the claim names, and of the
      -- step of the row of an inline body.
      domains := domains ++
        (← context.run env (claimDomains certified.refines (externs.map (·.1)))).1 ++
        (← context.run env (rowDomains certified.refines name)).1
    let argumentDomains := (claim?.map (·.domains)).getD #[]
    domains := domains ++ argumentDomains.map (·.text)
    let (reached?, trees?, premises, classified, level1Scope, reachedMemories?, coldClaim?,
        initialClaim?, reachedInitial?, reported?) :=
      match verdict, certifying, claim? with
      | .certified certified, some env, some claim =>
        (claim.beside?, claimTrees? certified.refines added, claim.premises?.getD #[],
          claim.premises?.isSome, claim.scope, claim.memories?, claimCold? env certified.refines,
          claimOnceInitial? env certified.refines,
          claimReachedInitial? env certified.refines (some added), some (env, claim.reported))
      | _, _, _ => (none, none, #[], true, "", none, none, none, none, none)
    -- Only report a warm total proved during this certification. A declaration with
    -- the same suffix in an imported module does not establish this claim.
    let warmTotal? := match verdict, certifying with
      | .certified certified, some env => Id.run do
        let theoremName := name ++ `certified.total_warm
        unless added.contains theoremName do return none
        let some (.thmInfo info) := env.find? theoremName | return none
        unless info.type.isAppOfArity ``Scale.WarmTotal 9 do return none
        return some theoremName
      | _, _ => none
    -- The claims beside the principal one (`besideClaims`).
    let besides := (claim?.map (·.others)).getD []
    -- The claims that the verdict lists, with their roles in the report.
    let roles : List (String × Name) := match verdict with
      | .rejected _ => []
      | .certified certified =>
        [(certified.kind.text, certified.refines)] ++
          reached?.toList.map ("reached", ·) ++
          (claimFilled? certified.refines added).toList.map ("filled", ·) ++
          trees?.toList.map ("trees", ·) ++
          certified.returns?.toList.map ("returns", ·) ++
          certified.returnsAtCalls?.toList.map ("returnsAtCalls", ·) ++
          certified.returnsValue?.toList.map ("returnsValue", ·) ++
          certified.total?.toList.map ("total", ·) ++
          warmTotal?.toList.map ("warmTotal", ·) ++
          coldClaim?.toList.map (fun row => ("cold", row.1)) ++
          initialClaim?.toList.map (fun row => ("initial", row.1)) ++
          reachedInitial?.toList.map (fun row => ("reachedInitial", row.1)) ++
          headerRow?.toList.map (fun row => ("headerRow", row.row))
    -- The premises of the claims that the verdict lists whose premises `premises` does not give
    -- (`listedRoles`), and of those beside the principal claim, with the initializers that run by
    -- the hypothesis of a claim from filled cells, and the memories of the claims that no other
    -- line gives.
    let (listed, runs, scopes) := match reported? with
      | some (env, reported) =>
          let claims := listedRoles (roles ++ besides) reported
          let unread := listedRoles (reached?.toList.map ("reached", ·) ++ besides) reported
          (listedPremises env claims, listedRuns env claims, listedScopes env unread)
      | none => (#[], #[], #[])
    if let some (env, _) := reported? then
      domains := domains ++ defaultArmDomains env ((roles ++ besides).map (·.2))
    -- What the listed claims assume about the runs of the functions of closures.
    let closuresRun ← match verdict, certifying with
      | .certified _, some env =>
        pure (← context.run env (closureRunRows (roles ++ besides) (reported?.map (·.2)))).1
      | _, _ => pure #[]
    let statements? ← if arguments.statements then do
      match verdict with
      | .rejected _ => pure none
      | .certified _ =>
        let some env := certifying | throw <| IO.userError s!"{name}: no certifying environment"
        -- The claim with releases of owned objects of any kind (`ReleasedRoute.beside`), which is
        -- beside the principal claim when the other claims of its route hold too.
        let released := ns ++ `released
        let listed := roles ++ besides ++
          if added.contains released then [("released", released)] else []
        let (rows, _) ← context.run env <| listed.eraseDups.toArray.mapM fun (role, thm) =>
          liftM (Statement.observe role thm)
        pure (some rows)
    else pure none
    entries := entries.push
      { name, implementation? := if code == name then none else some code,
        verdict, externs := external.map externText ++ contractTexts ++ natExterns ++ ofNatTexts ++
          sectionTexts,
        initializerExterns := initializerTexts, tableBodies := defined.map externText,
        natCompareBodies := natDefined.map externText,
        ofNatBodies := ofNatDefined.map externText, onceBodies := onceTexts,
        coldPathExterns := coldTexts, unlisted?,
        bridge? := BridgeComparison.ofVerdict? verdict ((← adapted.get).contains name)
          (linked := !linked.isEmpty),
        others, linked, csimp, cellsHeartbeats, domains, argumentDomains, premises, classified,
        level1Scope, reachedMemories?, filledClaim? := reported?.bind fun (env, claim) =>
          if fromFilledCells env claim then some (claim, initializersRun env claim) else none,
        staticClaim? := (reported?.map (·.2)).filter (· == ns ++ `refines_initial_statics),
        closuresRun,
        reached?, trees?, coldClaim?, initialClaim?,
        -- The assumptions of every claim that the verdict lists and of every theorem that the
        -- certification added (`addedTheorems`: the claims and facts of nested certificates and
        -- initializers and the grafted claims of a second decision included).
        assumptions := match verdict, certifying with
          | .certified _, some env => claimAssumptions env (roles.map (·.2) ++ added.toList)
          | _, _ => #[],
        reachedInitial?, listedPremises := listed, warmTotal?, headerRow?, statements?
        listedRuns := runs, listedScopes := scopes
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
  let { spent, ran, skipped, .. } ← publications.get
  if ran + skipped > 0 then
    IO.eprintln s!"certify: {arguments.module}: {ran} linked publication retries in \
      {spent / 1000} thousand heartbeats (budget {arguments.publicationBudget}), {skipped} not run"
  if arguments.timings then
    let cells := ((← ownAccountHeartbeats.get) - cellsStart) / 1000
    IO.eprintln s!"certify: {arguments.module}: {cells} thousand heartbeats for the claims from \
      filled once cells, which no cost and no budget above counts"
  if arguments.ground then
    entries := entries.map fun entry =>
      { entry with ground? := groundStatus entry.name entry.verdict }
  -- A function with `@[implemented_by]` gets the level-(1) claims of its target's entry.
  entries := replaceImplemented moduleEnv entries
  unless selection matches .all do
    let some keep ← (if early then pure (some selected) else selection.resolve (entries.map (·.name)))
      | return 2
    entries := entries.filter (keep ·.name)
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
            -- As a function of the module, without linked functions: the passes after the whole old
            -- verdict.
            let adapted ← IO.mkRef {}
            let (verdict, _, _) ← decideLast context moduleEnv provenance certifying
              auxiliaryCopied adapted #[] name arguments.timings none fun seen _ => do
                let (verdict, env) ← decideFunction context moduleEnv provenance certifying
                  auxiliaryCopied adapted #[] name none (.old seen (cells := false))
                pure (verdict, env, #[])
            pure <| match verdict with
              | .certified certified =>
                  [("status", "certified"), ("fragment", certified.fragment)]
              | .rejected rejection =>
                  ([("status", "not certified"), ("phase", rejection.phase),
                    ("reason", rejection.reason)] : List (String × Json)) ++ passesFields rejection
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
      (match selection with
       | .shard i n => [("shard", toJson s!"{i}/{n}")]
       | .functions _ => [("selection", toJson "functions")]
       | .all => []) ++
      (if arguments.statements then [("statementSchema", toJson 1)] else []) ++
      (if arguments.blockers then [("auxiliaries", Json.arr auxiliaries)] else [])
  else
    IO.println s!"module {nameText arguments.module}"
    match selection with
    | .shard i n => IO.println s!"shard {i}/{n}"
    | .functions _ => IO.println "selected functions"
    | .all => pure ()
    IO.println threatModelLine
    for entry in entries do
      IO.println entry.line
      for line in entry.claimText do IO.println line
      if let some (cold, head, premises) := entry.coldClaim? then
        IO.println s!"  cold claim: {nameText cold} ({head})"
        for premise in premises do
          IO.println s!"    cold premise: {premise}"
      if let some (initial, premises) := entry.initialClaim? then
        IO.println s!"  initial claim: {nameText initial} (OnceInitialRefines)"
        for premise in premises do
          IO.println s!"    initial premise: {premise}"
      if let some (initial, premises, scope) := entry.reachedInitial? then
        IO.println s!"  initial-memory claim: {nameText initial} ({scope})"
        for premise in premises do
          IO.println s!"    initial-memory premise: {premise}"
      for line in entry.listedLines do IO.println line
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
            unless entry.cellsHeartbeats == 0 do
              IO.println s!"  apart from the costs, the claim from its filled once cells: \
                {entry.cellsHeartbeats} thousand heartbeats"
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
    -- the signed conversions `lean_int8_to_int` to `lean_isize_to_int`
    -- (`EmitC.IntArithClight.ToInt`) apart from the conversions.
    let (intArithBodies, ofNatBodies) := ofNatBodies.partition fun text =>
      (CertiLean.EmitC.IntArithClight.Kind.all.any fun kind => text.startsWith s!"{kind.symbol} ") ||
        CertiLean.EmitC.IntArithClight.ToInt.all.any fun conversion =>
          text.startsWith s!"{conversion.symbol} "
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
    -- The claim from the filled once cells: its hypothesis is the terminating source runs of their
    -- initializers (`initializersRun`), on any route whose verdict it is added to.
    let (filled, premised) := (entries.filter (·.filledClaim?.isSome)).partition (·.premises.isEmpty)
    let (filledCells, evaluatedCells) := filled.partition (·.filledClaim?.any (!·.2.isEmpty))
    unless filledCells.isEmpty do
      IO.println s!"certified at level 1 for the terminating source runs of the initializers of the \
        once cells read, with no premise on the caller memory or on the arguments \
        (f.certified.refines_initial_cells, EndToEnd.CountedFilledCellRuns, and \
        EndToEnd.FilledCellRuns for a module that builds closures; the line initializers run under \
        each function lists the cells; certify does not show that these runs terminate): \
        {listText (filledCells.toList.map (nameText ·.name))}"
    -- The same claim with the initializers evaluated, so without that hypothesis.
    unless evaluatedCells.isEmpty do
      IO.println s!"certified at level 1 from the once cells that their initializers fill, with no \
        premise on the caller memory or on the arguments and with one source run of the initializers \
        from the initial memory of the program (f.certified.refines_initial_cells, \
        EndToEnd.CountedEvaluatedCellRuns, and EndToEnd.EvaluatedCellRuns for a module that builds \
        closures): \
        {listText (evaluatedCells.toList.map (nameText ·.name))}"
    -- A module that applies closures keeps the premise of its claim on the closures of other functions.
    unless premised.isEmpty do
      IO.println s!"certified at level 1 from the once cells that their initializers fill, with no \
        premise on the caller memory and under the premises listed under each function \
        (f.certified.refines_initial_cells, EndToEnd.FilledCellRuns and EndToEnd.EvaluatedCellRuns; \
        the line initializers run, when there is one, lists the cells whose initializers run by \
        hypothesis): {listText (premised.toList.map (nameText ·.name))}"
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
    -- function drops out of the summary: the lines under each function list its premises. A claim
    -- from the reached memories counts with the premises at the other memories
    -- (`reachedMemories?`), also when its own premises are empty.
    let listed := contracted ++ grounded ++ groundConstants ++ onceWarm ++ onceCounted ++
      onceStatic ++ onceStaticAt ++ onceClosed
    let unlistedPremises := entries.filter fun entry => match entry.verdict with
      | .certified _ =>
        (!entry.premises.isEmpty || entry.reachedMemories?.isSome) &&
          !listed.any (·.name == entry.name)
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
        fragment header, and outside the linked ones below is compared with emitCForDecls \
        exactly): {listText (adaptedEntries.toList.map (nameText ·.name))}"
    let linkedEntries := entries.filter fun entry => entry.bridge? matches some (.linked _)
    unless linkedEntries.isEmpty do
      IO.println s!"certified with the C text of a constructed file, the module's C file with the \
        bodies of the linked functions of other modules that certify recompiled from the \
        mono-phase declarations that their modules store (bridge: linked under each function): \
        the certificates say nothing about the module's C file linked with the object code of \
        those modules: {listText (linkedEntries.toList.map (nameText ·.name))}"
    let defaultArms := entries.filter (·.domains.contains defaultArmDomain)
    unless defaultArms.isEmpty do
      IO.println s!"certified with a `cases` on an object that has a default arm, taken only on \
        tags below 2^32, printed under each function as domain: cases default arm (no inductive \
        type has more constructors, so the claim leaves out no value of a Lean type): \
        {defaultArms.size}: {listText (defaultArms.toList.map (nameText ·.name))}"
    let restricted := entries.filter (·.domains.any (· != defaultArmDomain))
    unless restricted.isEmpty do
      IO.println s!"certified only on the domains printed under each function as domain: (the \
        source model has no step of an extern outside its domain, and the memories of a claim with \
        the domain reachedNumbers or reachedValues cannot hold every argument, so the claim says \
        nothing about the runs outside them): \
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
        [--functions FILE | --shard I/N] [--publication-budget <n>] \
        [--linked-heartbeats <n>] [--cells-heartbeats <n>] [--package <Package>] <Module>"
      return 2
