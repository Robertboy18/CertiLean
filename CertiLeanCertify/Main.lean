/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLeanCertify.Claim.Commands
public import CertiLeanCertify.Claim.Generalize
public import CertiLeanCertify.LinkedPass
public import CertiLeanCertify.Preparation
public import CertiLeanCertify.TrustedBase

/-!
# `lake exe certify`

`lake exe certify [--json] [--statements] [--strict] [--timings] [--world] [--members] [--ground] [--ground-batch <n>]
[--blockers] [--functions FILE | --shard I/N] [--auxiliaries] [--linked-heartbeats <n>] [--cells-heartbeats <n>]
[--kernel-heartbeats <n>] [--package <Package>] <Module>`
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
JSON report gives it the field `"certificate": "computes"`; at a Lean source → C header row its
Lean source → C theorem `f.certified.total` alone, with `"certificate": "total"`; `Certified.kind`), and
*not certified* otherwise, with the phase and
the reason. When a last pass of the decision (`Verdict.Last`, the counted route among them) gives a
reason too, the JSON object of the function has the field `lastPasses`: the name, the phase and the
reason of each of these passes, with `"linked": true` when the functions of other modules were
linked for it and `"timedOut": true` when a limit of heartbeats stopped it, and the same for every
further attempt after such a limit (`passesFields`). Every other error that a decision went on after is
in the field `dropped` (`Entry.dropped`), for a certified function too.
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
modules that are not external (`Entry.others`), itself or through a closed term, is decided again,
from the environment before its first decision, with those functions linked into its C file:
`generateVerdict` links them (`Decide.linkCallees`, which compiles each one from the mono-phase
declaration that its module stores, read in the module's imports at the private level, which `run`
reads before the module's first command (`linkSource`), where it has its body also when the module
of the callee is a module of the module system, by the passes after `saveMono`, reading the closed
terms of its module as its module's IR does) into certify's own compilation of the module and into
the module's environment, and rejects when the two link different functions; the provenance checks
of the record phase (`Provenance.rejection?`, `moduleDifference?`) then range over the declarations
of the module alone. A conditional reader also gets a second decision when a publication needs an
imported helper or a constant of another module. An initializer can read an import even when the
reader has no publication order. In that case try the imports for the initializer proof alone. If a
publication asks for one helper, link just that helper. A publication proof becomes the principal
claim. Keep an evaluated initializer proof only when it removes premises of the caller and retains the
argument coverage. In both cases (`adoptLinked`) the claims of the local certificate that would be
lost, or that say less with the bodies of the linked functions, then stay beside the linked ones under
`f.certified.unlinked`. This check also applies when the counted pass first proves
a conditional reader after the earlier routes failed, and its linked pass can evaluate the missing
initializers. A function that only the second decision certifies is recorded with the initializers
of its closed terms while the recording has at most `Once.maxDeclarations` declarations, and in the
retry of a publication up to `publicationDeclarations`. When its claim still needs them and the
counted route can fill its cells (`CountedRoute.fills`), the same routes decide it once more with up
to `Once.maxLinkedDeclarations` declarations, under the allowance of a publication's retry. That
certificate is kept when it has fewer premises, and it keeps the claims of the one before. The
module has a budget for these decisions, as large as that of the publications (see below) and apart
from it. Each step of the second decision runs under a limit of heartbeats
(`--linked-heartbeats <n>`, in thousands, default 300000, 0 for no limit), which counts the kernel's
checks of the step with the rest of its work: a check of certify's does not start once the limit is
spent, has a sixth of what is left of it for its steps and at least 1,000 steps, as the kernel
allocates about two to 6.5 small objects a step, and is followed by a check of the limit. A step that
reaches the limit ends the second decision. By default a large recording gets more in the last
passes: 800 thousand for each node of its bodies and 4,000 thousand for each declaration, at most
4,000,000 thousand (`allowance`, `Context.forSize`). The linked passes keep the initializers of
closed terms up to `Once.maxLinkedDeclarations` declarations. When a limit of heartbeats still stops
the linked counted pass (`PassRejection.timedOut`), certify tries this pass again on its own. The
same recording gets twice the default limit, which all steps of the attempt share with their kernel
checks, unless it had as much before. Then, when the recording has initializers of closed terms, the
function is recorded without them, each step under the limit for this smaller recording, and at
least twice the default. Its claim then has a premise on the closed terms. A recording that has more
than `Once.maxDeclarations` declarations with these initializers, or that fails with them, gets that
last attempt after any rejection. Supplying `--linked-heartbeats` disables the limit by size and
these attempts. One kernel check has a ceiling besides, in every decision: 200,000 thousand steps
(`--kernel-heartbeats <n>`, in thousands, 0 for no ceiling), because the memory of the kernel
follows its largest check. The constants of the module that certify checks again (`replayClosure`)
have it too. A check that reaches it counts as stopped by a limit of heartbeats, and the reason says
which limit it was, the ceiling or a share of what was left. The steps of the second decision of a publication share one allowance
from its start, with their kernel checks and the attempts that fail and are dropped (the forms that
`kernel_eval` tries after a split that does not fit too): twice that limit (`retryLimit`), by
default the limit by size when that is more, or less when less is left of the budget of heartbeats
that the retries of publications of one module share (`--publication-budget <n>`, in thousands,
default 9000000, 0 for no limit). A retry runs only while the module has spent less than the budget,
or from a reserve of a third of the budget once it is spent, when the function reads fewer
declarations of the module than every function whose retry failed (`Retries.allowance?`), and a
retry that spends its allowance ends. The limit is checked where the elaboration checks it and after
each check of certify's, and Lean's own realizations of constants are outside it, so a retry can
spend more than its allowance, by no fixed bound (`publicationBudget`). A certificate that it
finished is compared and kept like any other, since its work is done. The comparison has the limit
of the retry on its own. The standard error gets the heartbeats spent, those of the kernel's checks
included, of each retry (under `--timings`) and of the module, and the retries not run. The second
verdict is kept only when it certifies (under `--timings`, the standard error gets
`certify: <f> with the linked functions of other modules: <phase>: <reason>` when it rejects), and
the JSON object of the function then lists the linked functions and constants in the field
`linkedCallees` and its bridge comparison is `linked` (`BridgeComparison.linked`): its certificates
are about the C file of the function with the bodies of the linked functions, which certify
certifies as functions of that file, as it does the functions of the module that the function calls.
No check compares those bodies with the C code that the modules of the callees compiled (an `.olean`
stores no impure body), so such a certificate says nothing about the object code of those modules.
The field `unlinkedCallees` lists the functions of other modules that the retry did not link, each
with the reason, also when it rejects; a function that keeps its local verdict has no such field.
When there is no room for the functions that only the initializers of closed terms call, the retry
links none of them and records the function without these initializers (`Decide.Links.cut`), also
when it links nothing.

A conditional verdict also gets the counted claims when available. A reader of once cells gets
the claim from its filled cells when the counted route states it (`Tactic.Certify.withFilledCells`).
That step has an account of its own: its
heartbeats count neither in the costs of the function nor toward `--linked-heartbeats` or
`--publication-budget`, so the verdict of the decision and its cost are those without the step. Its
limit (`--cells-heartbeats <n>`, in thousands, default 4000000, 0 for no limit but the one of the
decision) is never above the limit of the decision, and a step past it adds no claim. The source runs
of the initializers in it have that limit too, counted from their own start. The
certificates that the module stores are compared after the step with the generated ones
(`checkCertificate`): a stored claim that the step does not add, as under a lower limit than the one
the module was elaborated with, rejects the function. Under `--timings` the standard error gets the
sum of these steps for the module, those before a rejection included (`ownAccountHeartbeats`).

The record phase runs in the environment after certify's own compilation of the module
(`recordDeclaration`, `compileControlled`, below), the bridge phase in the module's environment
(`bridgeRecorded`), as does `constructorCounts`, which
reads the source types of the parameters, and the recording is added to a
second environment, which imports the module's imports, `Tactic.Certify.Certify` and
`Tactic.Certify.Route.Everywhere` and has
`<Module>` as its main module (`certifyingEnvironment`), where the kernel checks the certificate (`addRecorded`,
`certifyRecorded`). Certify imports this second environment once, after the module's imports and
before the first command of the module elaborates, so the .olean files it is read from are read
before any code of the module runs. The module therefore need not import the certifying
machinery, and the C file that the bridge compares with the recording is the module's own. Before
`certifyRecorded`, the definition of `f` and the constants it uses that the
second environment lacks are added to it, each checked by the kernel
(`missingDependencies`), since the statement of `f.certified.total` names `f`, with the unfold
equation of each definition by recursion, which the proof of that theorem uses for a loop; when `f`
uses a constant of the module under a name the second environment has for another constant, `f` is not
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
The constants of claims over worlds, which `certilean_world f` and `certilean_everywhere f` add after
the certificate of `f`, are compared in the same way with those that the two commands generate after
certify's certificate (`checkCommands`). When one of the commands decided `f` without `certilean f`, its
certificate is by the counted route for a module that applies closures. For a function that applies
none it is not certify's, and `f` is not certified then.
Every definition and opaque constant of the module is listed as a function (one named
`certified` or `A.certified` too), except matchers, splitters without their own code or without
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
chain of its target, gets the entry of that end with the compiler IR → C claims of its refinement and no
theorem about the definition of that end (`definitionRoles`), or the rejection of that end (`replaceImplemented`);
when the report has no entry of that end, it is not certified (`replacedReason`).

The report ends with the trusted base: the axioms of the certifying theorems, of
the definitions and theorems of the module, certified or not, and of the `@[csimp]` theorems of
the module or whose replaced constants the module's definitions use, among the entries of the
environment after the last command, where certify compiles the module again (`moduleAxioms`), the
`@[csimp]` theorems of the module among those entries that are axioms, depend on an axiom other
than `propext`, `Classical.choice` and `Quot.sound` or that do not pass the kernel when certify checks
them again (`untrustedCsimp`), the
external C functions the module's functions call, directly or through the
module's other functions (`calleesOf`), as `symbol (declaration)`, then the functions of `lean.h`
that their C calls, as `symbol (lean.h)`, read off the typed C of the transparent emitter
(`headerCallsOf`), for a certified function those of the C file of its certificate, in which linked
functions of other modules have their bodies and the initializers of closed terms that its recording
leaves out have none (`recordedCallees`), and apart the functions of `lean.h` that only
the module initializer for them calls (`initializerExterns`) and the functions with `@[extern]`
whose symbols are functions of `lean.h` that the lowered C file defines by their table body,
`UIntHeaderClight.definitions` (`tableBodies`, `ToClight.headerBodies`; for a function with
`@[extern]` itself, its symbol when it is one of the table, `tableSymbols`) of the certified
functions, and on a line of its own those of the functions that are not certified
(`rejectedBindings`), and the `dec` wrappers of the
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
the functions on whose C the emitter fails, whose calls of `lean.h` are then not listed; and the
functions of other modules they call, whose bodies are followed only when they are linked, so that
a linked function is listed only when a claim about the file without its body stays beside the
others (`keepsLocal`); for a function with `@[implemented_by]`, which Lean's compiler replaces with
its implementation, those of
the implementation (`implementationCallees`).
The functions certified on the contract route of the validator (the fragment `contract`, whose
theorem is `EndToEnd.ContractCallRefines`, `EndToEnd.ContractOnceCallRefines` at once reads, or
`EndToEnd.ContractModuleCallRefines` for a module with members) are listed apart, with their
claim: compiler IR → C refinement under the contract scope, for the runtime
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
and the size of the declarations the step adds, without the checks that an earlier
decision of the function made (`work` has them); in the plain output as a line
`costs: ...` after the function's line, in JSON as the fields `nodes` and
`costs`, and apart from the total the cost of the additional counted claims
(`Certified.cells?`, in JSON the field `cellsCost`; the field `cellsHeartbeats`, and a line after a
rejection, give the heartbeats of all such steps); and the standard error gets a line
`certify: elaborated <Module> in <ms> ms` after the elaboration of the module, followed by a line
`certify: compiled <Module> again from its final
definitions in <ms> ms` with the time of `compileControlled`, and a line
`certify: <f> in <ms> ms` after each function, as they finish, so that a run stopped by a time limit
shows where its time went. The JSON object of each function then also has the field `work`, all of
the milliseconds and heartbeats behind that line (`Work`): those of every decision that certify ran
for the function, kept or not, and those of the parts outside them, such as the comparison of two
certificates and the claims of the report. Without `--timings` the output does not depend on
timings, so it can be compared with expected copies.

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
The JSON report of a shard has its numbers in the field `shard` and, in `allFunctions`, the number of
the functions of the whole module with a digest of their names (`Selection.roster`), which must be the
same in all shards that are joined.
A compiler body explicitly selected by name gets an ordinary function row, including the linked
retry when applicable. Each run checks the whole module and its trust policy. With `--blockers`,
the auxiliary list includes all bodies without a function row in the unfiltered inventory.
Counts and `--strict` concern the selected rows and the module's trust policy.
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

When a claim of an entry assumes that the calls of closures refine (`closuresRun`), certify adds the
claim `worlds` (`WorldsClaim`), from the counted proof of the entry or, when it has none, from a
second certificate by the counted route. It has no such assumption: it is about the callers whose
closures belong to certified functions of the program, for every program that contains the C file of
the function, with `lean_uint64_to_nat` of `lean.h` when a literal of the module calls it. Its field
`callbacks` is `certified` when the certificate also certifies every function that the module
partially applies, so that the claim holds for every closed set of certified functions, the empty one
included. Else it names the functions that such a set has to have (`EveryWorldClaim`). The other
claims of the entry stay listed with their assumption. When the counted route does not take the
function, there is no such field and a line on the standard error gives the reason. With `--timings`
the standard error gets `certify: <f> claim over all worlds in <n> ms`, the part of the time of
`<f>` that this claim takes.

A function that applies no closures has no such assumption, so certify does not look for its claim
`worlds`. But the claim of another function can need it in every world, and then its theorem
`member` counts. With `--members` certify adds the claim `worlds` to every certified function.

When an entry has a counted proof and callable members, certify attempts a `localWorld`
claim for calls among the model-callable members of the entry’s own program.
The listed claim `localWorldReached` specializes it to complete placements with the
program's resolved code pointers. With a checked static plan, `localWorldStatic`
also covers its initial memory. `localWorldGraph` and `localWorldHeld` discharge
callbacks of that world on finite caller graphs and held heaps respectively.
These claims keep the ordinary verdict and its open callback hypotheses intact.
None extends to calls of arbitrary foreign code.

With `--world`, certify also attempts one counted proof for the module, including boxed
entries and compiler helpers. A function with a closure hypothesis gets a separate claim
over the model-callable members of that program when the proof succeeds.
For a table-free program, `closureWorldGraph` covers finite caller graphs with
callbacks from the shared program. With tables, `closureWorldReached` keeps the
table requirements at complete caller placements. A checked static plan gives
`closureWorldStatic` from the plan's initial memory and its placements. Membership does
not predict which function Lean partially applies. The JSON object `closureWorld` gives
the claim, world, members, scope and separate premises, including the shared tables even
when only another member reads closed terms. With `--statements` the role `closureWorld`
records the theorem in the world environment. The trusted call lists cover ordinary
entries only and can omit runtime calls of additional members.
In `notAdded` the step `shared world` means that there is no claim `closureWorld`. A step that
only adds one of the other three claims has a longer name, and `closureWorld` stays when it fails.
`adapted` records whether the bridge compared adapted declarations. The original claim
and its closure hypothesis stay unchanged. Selection restricts the report only.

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

public meta section

open Lean Elab
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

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
bridge phase (`BridgeComparison.header`). When the kernel does not accept the copy, its error is the reason the result gives for
no `name.certified.total` of a certified `name` (unless `noTotalReason?` gives one), or is added to
the reason of the rejection. A rejection in `G (residual)` with the residual open when the module
holds a proof of `name.certified.residual` (`moduleResidualProof?`) is followed by a second
certification from the same environment that closes the residual with that proof
(`closeWithModuleProof`, `copyProofDependencies`), whose result is the verdict. Both run at the
stage `stage` of the last passes (`certifyRecordedWithMembers`); at `.passes` the certification is
the passes alone, with that proof when the module has one. At `.whole` the passes of the first
certification would run before the second, so certify decides at `.old` and, after the whole old
verdict rejected `name`, at `.passes` (`decideLast`). The recording keeps the initializers of closed
terms up to `limit` declarations. The decision ends in phase R when `worthwhile` does not hold of
it, which costs no proof. The result carries the certifying environment with the declarations added.
-/
def generateVerdict (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied : IO.Ref NameSet) (adapted : IO.Ref NameSet)
    (name : Name) (linking : Option (IO.Ref LinkReport × Environment × Option Name) := none)
    (stage : Verdict.Last.Stage) (limit : Nat := Once.maxDeclarations)
    (worthwhile : Name → Recording → Bool := fun _ _ => true) :
    IO (Verdict × Option Environment) := do
  if let some verdict ← headerVerdict? context moduleEnv certifying name then return verdict
  let start ← Mark.now
  let code ← match matchingCodeName moduleEnv provenance.controlled.env name with
    | .ok code => pure code
    | .error reason => return (.rejected { phase := "R (record)", reason }, certifying)
  -- With `linking`, the compiled functions of other modules that `code` calls are linked into
  -- the controlled compilation and into the module's environment (`Decide.linkCallees`); their
  -- declarations are not the module's, so the provenance checks below leave them out.
  let linkedEnvs : Environment × Environment × Array Name × Bool ← match linking with
    | none => pure (provenance.controlled.env, moduleEnv, #[], false)
    | some (linkedRef, source, helper?) =>
        -- Retry both environments with exactly the same requested bodies. Linking
        -- unrelated imports makes the kernel recheck a larger translation unit.
        let link : CoreM CertiLean.Tactic.Decide.Links := do
          if let some helper := helper? then
            match ← CertiLean.Tactic.Decide.linkCallee helper (some source) true with
            | .ok linked => return { linked := #[linked] }
            | .error why => return { unlinked := #[(helper, why)] }
          -- A linked callee outside the initializers of closed terms is a declaration of the
          -- recording, so more links than the largest recording has declarations are of no use.
          CertiLean.Tactic.Decide.linkRecorded code Once.maxLinkedDeclarations source true limit
        linkedRef.set { kept := limit }
        let (links, controlledEnv) ← context.run provenance.controlled.env link
        let unlinked := links.unlinked
        linkedRef.set { linked := links.linked.map (·.callee), unlinked, kept := limit }
        -- Without a link the recording is the same as before, unless it has to leave the
        -- initializers of closed terms out, or a larger `limit` keeps some that the first one left
        -- out. The second is of use only when the counted route can fill their cells.
        let more : Term.TermElabM Bool := do
          if limit ≤ Once.maxDeclarations then return false
          let .ok recording ← (recordDeclaration code limit).run | return false
          if recording.isCut then
            -- The linker rolled back every initializer helper. Retain the cut
            -- so the larger retry can try the chain before giving up on it.
            linkedRef.modify ({ · with cut := true })
            return false
          return Once.maxDeclarations < recording.declarationNames.size &&
            CountedRoute.fills code recording
        -- Inspect the unlinked recording only if the linker supplied no
        -- replacement. A monadic bind in the condition would run it every time.
        let useful ← if links.linked.isEmpty && !links.cut then
            Prod.fst <$> context.run provenance.controlled.env more
          else pure true
        unless useful do
          unless (← linkedRef.get).cut do linkedRef.set { unlinked }
          let reason := if unlinked.isEmpty then
              s!"{code} calls no function of another module that certify links"
            else s!"certify links no function of another module that {code} calls: \
              {"; ".intercalate (unlinked.toList.map fun (g, why) => s!"{g}: {why}")}"
          return (.rejected { phase := "R (record)", reason }, certifying)
        let (here, moduleEnv) ← context.run moduleEnv link
        unless here.linked.map (·.callee) == links.linked.map (·.callee) && here.cut == links.cut do
          let reason := s!"certify links other functions of other modules for {code} in the \
            module's environment than in its controlled compilation"
          return (.rejected { phase := "R (record)", reason }, certifying)
        linkedRef.modify ({ · with module? := some moduleEnv })
        pure (controlledEnv, moduleEnv, links.linked.foldl (init := #[]) (· ++ ·.declarations),
          links.cut)
  let (controlledEnv, moduleEnv, linkedNames, withoutChains) := linkedEnvs
  let record := (recordDeclaration code limit withoutChains).run
  let recording ← match (← context.run controlledEnv record).1 with
    | .ok recording => pure recording
    | .error controlled =>
        match (← context.run moduleEnv record).1 with
        | .error rejection => return (.rejected rejection, certifying)
        | .ok _ =>
            let reason := provenance.controlled.failure code controlled.reason
            return (.rejected { phase := "R (record)", reason }, certifying)
  -- The caller asks for a recording without the initializers of closed terms after one with them.
  if limit == 0 && !recording.isCut then
    return (.rejected { phase := "R (record)", reason := s!"{code} runs no initializer of a closed \
      term, so there is none to leave out" }, certifying)
  unless worthwhile code recording do
    return (.rejected { phase := "R (record)", reason := s!"no route closes the claim of {code} at \
      this recording" }, certifying)
  let context := context.forSize (recordedNodes recording) recording.localDeclarations.size
  if let some (linkedRef, _) := linking then
    linkedRef.modify ({ · with
      limit := context.maxHeartbeats
      declarations := recording.declarationNames.size
      cut := recording.isCut })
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
        pure (env, some s!"the kernel does not accept the copy of {name}, and of the \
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
    context.run env <| Assumed.withPrefix (name ++ `certified)
      (certifyRecorded code evaluated counts option close? noTotal? stage
        (retryConditional name)).run fun base result => do
      let .ok checked := result | return result
      return .ok (← generalizeClaims base (name ++ `certified) checked)
  let (certified, env) ← match stage, close? with
    | .passes .., _ => run close?
    | _, none => run none
    | _, some close => do
      -- A residual left open, which the module closes: again, with the module's proof.
      let first ← run none
      let .error why@{ phase := "G (residual)", residual? := some _, .. } := first.1 | pure first
      noteDropped (.mkSimple "decision without the module's proof of the residual") why.summary
      run (some close)
  -- Why certify did not copy `name` (the kernel's error or `Uncopied.text`), which leaves the
  -- certifying environment without `name`.
  let copyReason? := copyFailure?
  match certified with
    | .ok certified =>
        let certified := match copyReason?, certified.total?, noTotal? with
          | some reason, none, none => { certified with totalReason? := some reason }
          | _, _, _ => certified
        let costs := #[recordCost, bridgeCost] ++ (← context.explainCosts certified.costs)
        return (.certified { certified with costs }, some env)
    | .error rejection => do
        let rejection ← context.explain rejection
        let reason := match copyReason? with
          | some copy => s!"{rejection.reason}; {copy}"
          | none => rejection.reason
        return (.rejected { rejection with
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
    (linking : Option (IO.Ref LinkReport × Environment × Option Name) := none)
    (stage : Verdict.Last.Stage) (limit : Nat := Once.maxDeclarations)
    (worthwhile : Name → Recording → Bool := fun _ _ => true) :
    IO (Verdict × Option Environment) := do
  let copiedNames ← copied.get
  if let some certificate := existing.find? copiedNames.contains then
    return (.rejected {
      phase := "V (validation)"
      reason := s!"{privateToUserName certificate} is named like a certificate of {name}, and \
        certify has copied it, a function of the module, into the environment where it proves \
        the certificates" }, certifying)
  let (verdict, env?) ← generateVerdict context moduleEnv provenance certifying copied adapted
    name linking stage limit worthwhile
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
    -- No record: every function of a batch that fails gets a decision of its own, with its own errors.
    let result ← try attempt catch error =>
      if timings then IO.eprintln s!"certify: ground batch: {error}"
      pure none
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

/-- Linking the body of a closure can prove its calls at every nesting depth. Keep
every earlier claim under its own name. Require the extra claim chosen by the report
to assume only the runs of argument closures. -/
private def addLinkedClosures (function : Name) (first second : Certified)
    (before original : Environment) (firstCopies secondCopies : NameSet) :
    Term.TermElabM (Except String Certified) := do
  let env ← getEnv
  let added := addedTheorems before env secondCopies
  let (next, roles) ← listedClaims function second added
  let (old, listed) ← withEnv original <|
    listedClaims function first (addedTheorems before original firstCopies)
  unless first.refines == second.refines && added.contains second.refines &&
      added.contains next.reported && !original.contains next.reported do
    return .error s!"no additional claim beside {first.refines}"
  let lost ← lostClaims function before original listed roles added
  unless lost.isEmpty do return .error s!"missing original claims: {lost}"
  unless next.domains.all old.domains.contains && next.premises? == some #[nestedClosuresPremise] &&
      (initializersRun env next.reported).isEmpty && (claimAssumptions env added.toList).isEmpty do
    return .error s!"the linked claim has another requirement at {next.reported}"
  let some info := env.find? next.reported | return .error s!"missing {next.reported}"
  unless (← closureRuns? info.type).any fun runs => runs.arguments && runs.built? == some #[] do
    return .error s!"unproved calls of built closures at {next.reported}"
  return .ok (← inPlaceOf function first second)

/-- The verdict of `name` with the last passes (`certifyRecordedWithMembers`) after its whole old
verdict: `old seen`, the decision of `name` at `.old seen` with every fallback of the caller after
it (the rerun with the module's proof of the residual in `generateVerdict`, and for a function of
the report the linked retry); only
when that verdict is a rejection and `seen` marks a pass whose test holds, `decideFunction` at
`.passes seen` from `certifying` with the names copied and adapted before `old`, in its own
heartbeats (`Context.run`). When these passes reject `name` too and the linked retry of `old` marked
the pass `counted` or `applied` in its second list, these two alone decide `name` with the functions
of other modules linked (`linking?`: the context, source and publication budget of a linked
retry). When a limit of heartbeats stopped the pass `counted` there, that pass alone decides `name`
again, as `furtherAttempts` says, and each of these attempts keeps its reasons (`tryFurther`). A
local proof that needs warm cells can also improve by linking
the counted pass, subject to the same budget and preservation check as a publication. A local
claim that needs the runs of built closures can gain another claim from both linked passes,
with every earlier claim kept (`addLinkedClosures`). A certificate
of the linked retry of `old` that needs them can improve by the same decision with more
initializers (`improveLinked`), on a budget of its own (`LinkedPass.improvements`), and so can a
local one when the linked decision that should close it left them out. The result is
the first certification, with any such improvement and its linked functions, else that of `old` with
the names `old` copied and adapted and with the reasons of the passes (`Rejection.passes`), of those
with linked functions too (`PassRejection.linked`). So a function that `old` certifies keeps its
verdict, and every route of `old` runs before any pass. With `timings`, the passes it decides `name`
at. `work` gets each decision, with what became of its certificate. -/
private def decideLast (context : Context) (moduleEnv : Environment) (provenance : Provenance)
    (certifying : Option Environment) (copied adapted : IO.Ref NameSet) (existing : Array Name)
    (name : Name) (timings : Bool) (work : Ledger)
    (linking? : Option LinkedPass)
    (old : Verdict.Last.Seen → Verdict.Last.Seen → IO (Verdict × Option Environment × LinkReport)) :
    IO (Verdict × Option Environment × LinkReport) := do
  let copiedBefore ← copied.get
  let seen ← IO.mkRef []
  let linkedSeen ← IO.mkRef []
  let (verdict, env, linked) ← old seen linkedSeen
  -- A cut, skipped or interrupted publication can leave no pass marked. The larger recording
  -- must still pass `CountedRoute.fills` before any proof work starts.
  let untried := linked.deferred || (linked.cut && linked.declarations == 0)
  let linkedRef ← IO.mkRef ({} : LinkReport)
  -- The old linked attempt already established that this counted pass is
  -- applicable. Only spend its allowance on a reader with unproved
  -- initialization. Its proof runs the chains of the closed terms, so the
  -- recording keeps them up to the limit of a publication, and of a linked one in
  -- a `further` decision. The routes that gave `c` (the `passes` or the old ones)
  -- decide the larger recording. Restore both sets of names whenever the first
  -- proof wins, and say what the other one recorded.
  let closeReader (c : Certified) (original : Environment) (passes linked further : Bool) :
      IO (Except Recorded (Certified × Environment)) := do
    let some link := linking? | return .error {}
    let link := if further then { link with publications := link.improvements } else link
    let some before := certifying | return .error {}
    let seen ← linkedSeen.get
    let marks := seen.filter fun mark => mark.1 == .counted && mark.holds
    let warm := needsInitialization original name c.refines
    -- A local application can leave out the body of a closure with imported callees.
    -- Both linked passes must have passed their checks in the earlier decision.
    let built := !warm && passes && !linked && !further && !marks.isEmpty &&
      !original.contains (name ++ `certified.refines_graph) &&
      seen.any (fun mark => mark.1 == .applied && mark.holds) &&
      (original.find? c.refines).any fun info => (leadingBinders info.type).any fun (_, type) =>
        type.isAppOf ``CertiLean.EndToEnd.Closing.BuiltClosuresRun
    if !built && (!warm || marks.isEmpty && (passes || !untried)) then return .error {}
    let some (size, retry) ← link.retry? context moduleEnv name timings | return .error {}
    let localCopies ← copied.get
    let localAdapted ← adapted.get
    let start ← allHeartbeats
    let stage ← if built then pure (.passes linkedSeen true)
      else if passes then pure (.passes (← IO.mkRef marks)) else .old <$> IO.mkRef []
    let worthwhile := if further then CountedRoute.fills else fun _ _ => true
    let attempt : IO (Option (Certified × Environment)) := do
      copied.set copiedBefore
      adapted.set (localAdapted.erase name)
      let (.certified candidate, some next) ←
        work.decide (if further then "larger linked reader" else "linked reader") <|
          decideFunction retry moduleEnv provenance
            certifying copied adapted existing name (some (linkedRef, link.source, none))
            stage (if further then Once.maxLinkedDeclarations else publicationDeclarations)
            worthwhile
        | return none
      let newCopies ← copied.get
      let comparing := retry.comparing (← linkedRef.get).limit
      let adopt := if built then addLinkedClosures
        else if linked then improveLinked else adoptLinked
      work.enter "comparison"
      match ← comparing.run next (adopt name c candidate before original localCopies newCopies) with
      | (.error why, _) =>
        work.drop why
        if timings then
          IO.eprintln s!"certify: {name} keeps its {if linked then "first linked" else "local"} \
            claim: {why}"
        return none
      | (.ok adopted, next) =>
        copied.set (keptCopies next localCopies newCopies)
        return some (adopted, next)
    let found ← try attempt catch error =>
      let some reason ← decisionLimit? error | throw error
      noteDropped (.mkSimple "certificate of the linked reader") reason
      pure none
    let used := (← allHeartbeats) - start
    link.publications.modify (·.add size used found.isSome)
    if timings then
      let what := if further then "larger linked recording" else "linked counted reader"
      let limit := (retry.comparing (← linkedRef.get).limit).maxHeartbeats
      IO.eprintln s!"certify: {name} {what} spent {used / 1000} of its \
        {limit / 1000} thousand heartbeats, kept {found.isSome}"
    if let some better := found then
      work.keep (beside := keepsLocal better.1)
      return .ok better
    copied.set localCopies
    adapted.set localAdapted
    let last := (← linkedRef.get).toRecorded
    linkedRef.set {}
    return .error last
  if let (.certified c, some original) := (verdict, env) then
    if linked.deferred || linked.improvable then
      -- A local certificate has the report of a retry that gave none, without its declarations.
      if let .ok (better, next) ← closeReader c original false (linked.declarations != 0) true then
        return (.certified better, some next, ← linkedRef.get)
  let .rejected first := verdict | return (verdict, env, linked)
  linkedSeen.modify (·.filter fun (pass, _) => pass == .counted || pass == .applied)
  let copiedAfter ← copied.get
  let adaptedAfter ← adapted.get
  let mut tried := first.passes
  let attempts := (context, none, Once.maxDeclarations, seen) :: (linking?.map fun link =>
    (link.context, some (linkedRef, link.source, none), Once.maxLinkedDeclarations,
      linkedSeen)).toList
  for (context, linking, most, seen) in attempts do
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
    let started ← allHeartbeats
    let passed ← try
        work.decide (if linking.isSome then "linked last passes" else "last passes") <|
          decideFunction context moduleEnv provenance certifying copied adapted existing name linking
            (.passes seen) most
      catch error =>
        let some reason ← decisionLimit? error | throw error
        pure (.rejected { phase := runtimePhase, reason, timedOut := isTimeout error }, none)
    if timings && linking.isSome then
      IO.eprintln s!"certify: {name} spent {((← allHeartbeats) - started) / 1000} thousand \
        heartbeats in these passes, with a limit of {(← linkedRef.get).limit / 1000} for each"
    let mut rejected ← match passed with
      | (.certified c, passedEnv) =>
        work.keep
        if let (none, some original) := (linking, passedEnv) then
          let mut closed ← closeReader c original true false false
          if let .error last := closed then
            if last.improvable then closed ← closeReader c original true false true
          if let .ok (better, next) := closed then
            return (.certified better, some next, ← linkedRef.get)
        return (.certified c, passedEnv, ← linkedRef.get)
      | (.rejected why, _) =>
        -- The passes together, when no pass gave a reason of its own.
        pure <| passReasons (", ".intercalate passes) why
    -- A pass that a limit of heartbeats stopped can certify under a larger one, or on a smaller
    -- recording. These attempts are for the counted pass alone. All steps of one at the same
    -- recording share a limit. Without the initializers each step has the limit, as in the pass
    -- itself when it records the function without them.
    if context.most?.isSome && passes.contains Verdict.Last.counted.text then
      let onlyCounted ← IO.mkRef (marks.filter (·.1 == .counted))
      let recorded := (← linkedRef.get).toRecorded
      let allowance := retryLimit context.maxHeartbeats
      let attempt (kept : Nat) :
          IO (Except Rejection (Certified × Option Environment × LinkReport)) := do
        copied.set copiedBefore
        adapted.set (adaptedAfter.erase name)
        linkedRef.set {}
        let now ← IO.getNumHeartbeats
        let retry := { context with
          maxHeartbeats := allowance
          start := if kept == 0 then none else some now
          most? := if kept == 0 then context.most? else none }
        let (result, next) ← try
            work.decide (attemptText kept) <|
              decideFunction retry moduleEnv provenance certifying copied adapted existing name
                linking (.passes onlyCounted) kept
          catch error =>
            let some reason ← decisionLimit? error | throw error
            pure (.rejected { phase := runtimePhase, reason, timedOut := isTimeout error }, none)
        let report ← linkedRef.get
        -- No limit is set when the function runs no initializer that could be left out.
        if timings && report.limit != 0 then
          IO.eprintln s!"certify: {name} decided again at the linked counted pass alone{
            if kept == 0 then ", without the initializers of closed terms" else ""}, with a limit \
            of {report.limit / 1000} thousand heartbeats"
        return match result with
          | .certified c => .ok (c, next, report)
          | .rejected why => .error why
      match ← tryFurther allowance recorded rejected attempt with
      | .ok (c, next, report) =>
        work.keep
        return (.certified c, next, report)
      | .error reasons => rejected := reasons
    tried := tried ++ rejected.map ({ · with linked := linking.isSome })
    copied.set copiedAfter
    adapted.set adaptedAfter
  return (.rejected { first with passes := tried }, env, linked)

/-- Extend only this entry's checked environment. A secondary counted claim may
have been grafted under a fresh name. Only consider proofs added by this decision. The second result
has the claims that failed, each with its error (`Entry.failedClaims`). -/
private def checkLocalWorld? (context : Context) (env : Environment) (code ns : Name)
    (added : Array Name) (adapted : Bool) :
    IO (Option (ClosureWorldDomain × Environment) × Array (String × String)) := do
  let (some source, _) ← context.run env (closureClaim? ns added) | return (none, #[])
  let dest := ns ++ `localWorld
  -- Check the same module terms at the depth used to generate the counted proof.
  let context := { context with options := maxRecDepth.set context.options recordingRecDepth }
  try
    let (functions, checked) ← context.run env (RouteWorld.localClaims code dest source)
    if functions.isEmpty then return (none, #[])
    let statics := ns ++ `refines_initial_statics
    let mut (checked, failed) := (checked, #[])
    if source == ns ++ `refines && added.contains statics then
      try
        checked := (← context.run checked (RouteWorld.staticClaim dest statics)).2
      catch error => failed := failed.push ("local world over statics", oneLine error)
    for (suffix, graph) in [(`refines_built, false), (`refines_graph, true)] do
      let caller := ns ++ suffix
      if added.contains caller then
        try
          checked := (← context.run checked (RouteWorld.callerClaim dest caller graph)).2
        catch error => failed := failed.push (s!"local world for {suffix}", oneLine error)
    unless checked.contains (dest ++ `graph_runs) do
      try
        checked := (← context.run checked (RouteWorld.graphOfWorld dest
          (dest ++ `refines_world) (dest ++ `graph_runs))).2
      catch error => failed := failed.push ("local world over caller graphs", oneLine error)
    return (some ({ claim := dest ++ `refines_world, world := dest ++ `world, functions, adapted },
      checked), failed)
  catch error => return (none, #[("local world", oneLine error)])

/-- Only include a specialization proved in the branch of this entry. -/
private def localRuns (before checked : Environment) (domain : ClosureWorldDomain) :
    List (String × Name) :=
  let ns := domain.world.getPrefix
  [("localWorldReached", ns ++ `program_runs)] ++
    [("localWorldStatic", `static_runs), ("localWorldGraph", `graph_runs),
      ("localWorldHeld", `held_runs)].filterMap fun (role, suffix) =>
        let name := ns ++ suffix
        if !before.contains name && checked.contains name then some (role, name) else none

/-- The placement condition and resolved symbols of an additional world claim. -/
private def localScope (domain : ClosureWorldDomain) (row : ListedClaim) : String :=
  let memory := if ["localWorldStatic", "closureWorldStatic"].contains row.role then
    staticObjectsScope else
    if ["localWorldGraph", "localWorldHeld", "closureWorldGraph"].contains row.role then
      ", " ++ (row.reading.scope.dropSuffix ".").toString
    else
      ", only at CompleteFrom memories reached from initial worlds with statics by reserved \
      stores, closure placements and constructor placements with all scalar and size_t fields set"
  s!"Only closures of {domain.world}, using codePointerMap for program symbols and \
    any fallback elsewhere. Same nested runtime as {domain.claim}{memory}."

/-- The rows of the claims `claims` of `function` that `env` has over the world `domain` of closures, each
under its role. -/
private def worldRows (context : Context) (env : Environment) (domain : ClosureWorldDomain)
    (function : Name) (claims : List (String × Name)) : IO (Array ListedClaim) := do
  let (rows, _) ← context.run env do listClaims function (← takenBy function) claims
  return rows.map fun row => { row with scope? := some (localScope domain row) }

/-- The entry `entry` with the claims `roles` that `env` has over the shared world `domain` of its module,
each under its role: their statements and their rows (`worldRows`). -/
private def withWorldClaims (context : Context) (env : Environment) (domain : ClosureWorldDomain)
    (roles : List (String × Name)) (entry : Entry) : IO Entry := do
  let rows ← worldRows context env domain entry.name roles
  let statements? ← entry.statements?.mapM fun rows => do
    let (more, _) ← context.run env <| roles.toArray.mapM fun (label, theoremName) =>
      liftM (Statement.observe label theoremName)
    return rows ++ more
  return { entry with statements?, listed := entry.listed ++ rows }

/-- The entry `entry` with the claim of its function over the shared world `domain` of its module, whose
certificates are under `ns` in `env`, and with what follows from that claim at the memories of callers
(`RouteWorld.sharedCaller`, `RouteWorld.sharedStatic`). Each of these two steps can fail, at a limit of
heartbeats for instance. The entry then keeps the claim and what the other step added, and its
`failedClaims` name the step that failed. The second step needs only the claim and the statics of the
module, so it also runs after a failure of the first one. It does not run when the first one has the claim
at every caller graph. The step `shared world` is that of the claim itself
(`Entry.withoutSharedWorld`). -/
def withSharedClaims (context : Context) (env : Environment) (ns : Name)
    (domain : ClosureWorldDomain) (entry : Entry) : IO Entry := do
  let entry := { entry with closureWorld? := some domain }
  let failed (entry : Entry) (step : String) (error : IO.Error) : Entry :=
    { entry with failedClaims := entry.failedClaims.push (step, oneLine error) }
  let (role?, env, entry) ← try
      let (role, env) ← context.run env (RouteWorld.sharedCaller ns domain.claim)
      pure (some role.1, env, ← withWorldClaims context env domain [role] entry)
    catch error =>
      pure (none, env, failed entry "shared world over caller graphs or reached memories" error)
  unless role?.all (· == "closureWorldReached") do return entry
  try
    let (some role, env) ← context.run env (RouteWorld.sharedStatic ns domain.claim)
      | return entry
    withWorldClaims context env domain [role] entry
  catch error => return failed entry "shared world over statics" error

/-- Run the shared proof in a fresh branch of the certifying environment. The other verdicts
keep their own programs and assumptions even when the shared proof succeeds. -/
def moduleWorld (context : Context) (moduleEnv certifying : Environment)
    (provenance : Provenance) (entries : Array Entry) : IO (Array Entry) := do
  let controlled := provenance.controlled.env
  let roots := ((Compiler.LCNF.impureExt.getState controlled).toArray.filterMap fun (name, d) =>
    if d.params.isEmpty || isExtern controlled name ||
        (Compiler.getImplementedBy? controlled name).isSome
      then none else some name).qsort Name.lt
  let some first := roots[0]? | return entries
  let run {α : Type} (env : Environment) (action : DecisionM α) : IO (α × Environment) := do
    let (result, env) ← context.run env action.run
    match result with
    | .ok value => return (value, env)
    | .error r => throw <| IO.userError s!"{r.phase}: {r.reason}"
  let (recording, _) ← run controlled (recordDeclarationWithRoots first roots.toList.tail)
  let own := recording.localDeclarations
  if let some reason := provenance.rejection? first own <|> moduleDifference? moduleEnv first own then
    throw <| IO.userError reason
  let ((f, members), _) ← run controlled (RouteWorld.select recording roots.toList)
  let ns := certileanNamespace certifying f
  let ((recordName, evaluated), env) ← run certifying (addRecorded recording (ns ++ `record))
  discard <| run moduleEnv (bridgeRecorded recordName evaluated)
  let ((functions, claims), worldEnv) ← run env (RouteWorld.certifyWorld f evaluated members)
  entries.mapM fun entry => do
    let .certified _ := entry.verdict | return entry
    if entry.closuresRun.isEmpty then return entry
    let .ok code := matchingCodeName moduleEnv controlled entry.name | return entry
    let some claim := claims.lookup code | return entry
    let statements? ← entry.statements?.mapM fun rows => do
      let (row, _) ← context.run worldEnv <| liftM (Statement.observe "closureWorld" claim)
      return rows.push row
    let domain : ClosureWorldDomain :=
      { claim, world := ns ++ `world, functions, adapted := evaluated.isCut }
    withSharedClaims context worldEnv ns domain { entry with statements? }

/-- The revision of the checkout containing certify. Detached checkouts work too.
When run outside a checkout the report can be read alone but cannot establish a common build. -/
private def checkoutRevision : IO (Option String) := do
  try
    let some dir := (← IO.appPath).parent | return none
    let result ← IO.Process.output { cmd := "git", args := #["-C", dir.toString, "rev-parse", "--verify", "HEAD"] }
    return if result.exitCode == 0 then some result.stdout.trimAscii.toString else none
  -- No record: Git metadata is optional. A missing revision prevents joining reports across runs.
  catch _ => return none

/-- Compare recordings across runs by their emitted bytes. As with the shard roster,
this digest detects accidental differences and is not an authentication check. -/
private def cDigest (text : String) : String :=
  toString (text.toUTF8.foldl (init := (0xcbf29ce484222325 : UInt64)) fun h b =>
    (h ^^^ b.toUInt64) * 0x100000001b3)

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
  let decisionOptions := certified.callerHeaps.set decisionOptions true
  let decisionOptions := arguments.cellsHeartbeats?.elim decisionOptions
    (certified.cellsHeartbeats.set decisionOptions)
  let decisionOptions := Lean.maxHeartbeats.set decisionOptions arguments.kernelHeartbeats
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let header : HeaderSyntax := header
  let (env, messages) ← processHeaderCore header.startPos header.imports header.isModule
    commandLineOptions messages inputCtx (mainModule := arguments.module)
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
  -- Load the world theorems before executing any command of the input. The additional proof
  -- needs only the recorded program. Keep its names out of the ordinary certifying environment.
  let worldEnv? ← if arguments.world then do
      let imports : Array Import := #[{ module := `CertiLean.Tactic.Certify.Certify },
        { module := `CertiLean.EndToEnd.Closing.Closure.World }]
      enableInitializers
      let worldEnv ← importModules imports options (loadExts := true)
      pure (some (worldEnv.setMainModule env.header.mainModule))
    else pure none
  let importMs := (← IO.monoMsNow) - importStarted
  let elaborated ← elaborateCommands inputCtx parserState
    (Command.mkState env messages commandLineOptions)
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
  let controlledImpure := Compiler.LCNF.impureExt.getState elaborated.controlled.env
  let functions := match selection with
    | .functions requested =>
        let scope := Blockers.Scope.of moduleEnv certifyingEnv controlledImpure
        Selection.withHelpers requested moduleEnv scope functions
    | _ => functions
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
  -- The constants of claims over worlds in the module that `checkCommands` accepted.
  let mut compared : NameSet := {}
  -- The constants `f.certified.sections` of the module, with `f.certified` and their suffix, when the
  -- certification of `f` generates the sections it shares among the functions of the module:
  -- they are compared up to the sharing (`sharedAgrees`). Those of a second decision are below
  -- `f.certified.again` (`certificateScope`).
  let mut sections : Std.HashMap Name (Name × Name) := {}
  let mut certifying : Option Environment := some certifyingEnv
  -- The constants of the module that certify copies into the certifying environment.
  let copied ← IO.mkRef ({} : NameSet)
  -- The functions whose recording the bridge phase compares with the adapted text.
  let adapted ← IO.mkRef ({} : NameSet)
  -- The environment of the module's imports, where the kernel checks again the constants of the
  -- module that each certified function and its certificates in the module depend on.
  let mut replayed : Kernel.Environment × NameSet := (env.toKernelEnv, {})
  let (moduleAxiomNames, _) ← context.run moduleEnv (moduleAxioms linkSource)
  -- Where the impure LCNF declarations of the module come from (`Provenance.rejection?`).
  let provenance : Provenance := {
    controlled := elaborated.controlled
    importedFrom := fun name => (moduleEnv.getModuleIdxFor? name).bind
      (moduleEnv.header.moduleNames[·.toNat]?) }
  -- The `@[csimp]` theorems of the module in force after its last command.
  let moduleCsimp := (csimpEntries moduleEnv).toArray.filterMap fun entry =>
    if (moduleEnv.getModuleIdxFor? entry.thmName).isNone then some entry.thmName else none
  if arguments.groundBatch > 0 then
    if let some env := certifying then
      certifying := some (← batchGround context moduleEnv provenance certificates copied
        arguments.groundBatch arguments.timings plain env)
  let mut entries : Array Entry := #[]
  -- The linked publication retries of the module, and the further decisions of its linked
  -- certificates, each with the budget `publicationBudget`.
  let publications ← IO.mkRef ({} : Retries)
  let improvements ← IO.mkRef ({} : Retries)
  -- The heartbeats so far of the steps for additional counted claims: an account of its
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
    if compared.contains name then continue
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
    collectDropped
    let work ← Ledger.start "callees"
    let ((externs, others, header), _) ← context.run moduleEnv (implementationCallees name)
    work.enter "choice"
    let ns := name ++ `certified
    let (commands, existing) := (certificates.getD (privateToUserName name) #[]).partition
      (ofWorldClaim ns)
    let before := existing.filter fun certificate => certifying.any (·.contains certificate)
    let sectionsBefore := [ns, ns ++ `again].filter fun scope =>
      certifying.any (·.contains (scope ++ `sections_eq))
    -- A runtime exception of the decision rejects `name` alone: the constants that the
    -- attempt copied are not in `certifying`, which stays the environment before it.
    let copiedBefore ← copied.get
    -- The decision without the last passes, which marks them in `seen`, its linked retry, which
    -- marks them in `linkedSeen`, and the passes only after both rejected `name` (`decideLast`).
    let cellsBefore ← ownAccountHeartbeats.get
    let step := { context with
      maxHeartbeats := 1000 * arguments.linkedHeartbeats
      most? := if arguments.explicitLinkedLimit then none else some maxAllowance }
    let link : LinkedPass :=
      ⟨step, linkSource, publications, improvements, arguments.publicationBudget⟩
    -- All these decisions start from `certifying`, so the kernel checks what they have in common once.
    let (verdict, env, { linked, unlinked, module?, .. }) ← reusingChecks <| decideLast context moduleEnv
        provenance certifying copied adapted existing name arguments.timings work (some link)
        fun seen linkedSeen => do
      let (verdict, env) ← try
          work.decide "first" <|
            decideFunction context moduleEnv provenance certifying copied adapted existing name
              none (.old seen)
        catch error =>
          let some message ← decisionLimit? error | throw error
          copied.set copiedBefore
          pure (.rejected (runtimeRejection name message), certifying)
      if verdict matches .certified _ then work.keep
      -- A publication chain may also reference unrelated imports. Retry when its
      -- missing helper or the constants it reads are available. A linked
      -- initializer proof can establish the read even without publication.
      let requested := match verdict with
        | .rejected _ => false
        | .certified c => c.publicationHelper?.any (others.contains ·) ||
            c.publicationImports.any (others.contains ·)
      let publication := requested || match verdict, env with
        | .certified c, some localEnv =>
          -- The reader itself need not call another module, since its closed terms can. With
          -- nothing to link the retry ends at once.
          c.total?.isNone && needsInitialization localEnv name c.refines
        | _, _ => false
      let allowance? ← if publication then link.retry? context moduleEnv name arguments.timings
        else pure none
      let tryLink := match verdict with
        -- An extern may resolve to a Lean body under its exported C symbol, and a closed term
        -- may call another module, even when the caller has no ordinary callee there.
        | .rejected _ => true
        | .certified _ => allowance?.isSome
      let helper? := match verdict with
        | .certified c => if others.size > 1 then c.publicationHelper? else none
        | .rejected _ => none
      -- The linked constants and their closed terms count toward the recording; a publication
      -- retry keeps the chains of the closed terms that its proof runs, and its larger
      -- evaluation gets the limit of `LinkedPass.retry?`, which all its steps share.
      let limit := if publication then publicationDeclarations else Once.maxDeclarations
      let (size, retry) := allowance?.getD (0, step)
      -- A publication theorem that the local decision asked for becomes the principal claim, whatever
      -- the premises of the local one.
      let publishes (c : Certified) := requested && [`refines_published_static, `refines_published_tagged,
        `refines_published_array, `refines_published_chain].any (c.refines == ns ++ ·)
      let linkedRef ← IO.mkRef ({} : LinkReport)
      if !tryLink then pure (verdict, env, { deferred := publication }) else do
          let copiedAfter ← copied.get
          let adaptedAfter ← adapted.get
          copied.set copiedBefore
          adapted.modify (·.erase name)
          if arguments.timings then
            if let some helper := helper? then
              IO.eprintln s!"certify: {name} retrying publication with {helper}"
          let retryAll ← allHeartbeats
          let (second, stopped) ← try
              let result ← work.decide "linked retry" (decideFunction retry moduleEnv
                provenance certifying copied adapted existing name (some (linkedRef, linkSource, helper?))
                (.old linkedSeen) limit)
              let stopped := match result.1 with
                | .rejected why => why.timedOut
                | .certified _ => false
              pure (some result, stopped)
            catch error =>
              let some reason ← decisionLimit? error | throw error
              if arguments.timings then IO.eprintln s!"certify: {name} linked retry reached a limit: {reason}"
              pure (none, isTimeout error)
          let comparing := retry.comparing (← linkedRef.get).limit
          -- A reader can keep its original principal theorem and discharge
          -- its last premise via an additional checked initializer theorem.
          -- The comparison has the limit of the retry on its own (`Context.comparing`).
          work.enter "comparison"
          let adopted : Except String (Verdict × Option Environment) ←
            match verdict, env, second, certifying with
            | .certified first, some original, some (.certified c, some next), some before => do
                let secondCopies ← copied.get
                try
                  let (adopted, next) ← comparing.run next
                    (adoptLinked name first c before original copiedAfter secondCopies (publishes c))
                  copied.set (keptCopies next copiedAfter secondCopies)
                  pure (adopted.map fun c => (.certified c, some next))
                catch error =>
                  let some reason ← decisionLimit? error | throw error
                  pure (.error reason)
            | .rejected _, _, some (.certified c, next), _ => pure (.ok (.certified c, next))
            | _, _, some (.certified _, _), _ => pure (.error "no certificate to compare")
            | _, _, _, _ => pure (.error "the retry gave no certificate")
          -- The limit is checked where the elaboration checks it and after each kernel check, so a
          -- retry can pass its allowance by the work after its last check. A certificate that it
          -- finished counts all the same, and the budget of the module has all of its work.
          let used := (← allHeartbeats) - retryAll
          let accepted := adopted.toOption
          if publication then
            if arguments.timings then
              IO.eprintln s!"certify: {name} linked retry spent {used / 1000} of its \
                {comparing.maxHeartbeats / 1000} thousand heartbeats, kept {accepted.isSome}"
            publications.modify (·.add size used accepted.isSome)
          work.enter "choice"
          match accepted with
          | some (result, linkedEnv) =>
              if let .certified c := result then work.keep (beside := keepsLocal c)
              pure (result, linkedEnv, ← linkedRef.get)
          | none =>
              if let (some (.certified _, _), .error why) := (second, adopted) then work.drop why
              if arguments.timings then
                if let (some (.certified c, _), .error why) := (second, adopted) then
                  IO.eprintln s!"certify: {name} retained local claim after linked retry proved \
                    {c.refines}: {why}"
                if let some (.rejected { phase, reason, .. }, _) := second then
                  IO.eprintln s!"certify: {name} with the linked functions of other modules: \
                    {phase}: {reason}"
              copied.set copiedAfter
              adapted.set adaptedAfter
              let tried ← linkedRef.get
              let unlinked := match verdict with
                | .rejected _ => tried.unlinked
                | .certified _ => #[]
              -- The last reader can receive just a fraction of its allowance. Give it
              -- the same initializer check as a skipped reader only if more is available.
              let deferred ← if publication && stopped then
                  pure <| (← improvements.get).canResume arguments.publicationBudget size
                    step.maxHeartbeats comparing.maxHeartbeats
                else pure false
              pure (verdict, env, { unlinked, deferred, kept := tried.kept, cut := tried.cut })
    let cellsHeartbeats := ((← ownAccountHeartbeats.get) - cellsBefore) / 1000
    work.enter "claims"
    -- The theorems that the certification of `name` added, whatever the step that added them.
    let copiedNames ← copied.get
    let added := match certifying, env with
      | some before, some after => addedTheorems before after copiedNames
      | _, _ => #[]
    certifying := env
    for certificate in existing do
      let (scope, last) := certificateScope ns (certificateSuffix ns certificate)
      if last == `sections then
        if !sectionsBefore.contains scope && env.any (·.contains (scope ++ `sections_eq)) then
          sections := sections.insert certificate (scope, last)
      else if !before.contains certificate && !(← copied.get).contains certificate &&
          env.any (·.contains certificate) then
        generated := generated.insert certificate
    let code := codeName moduleEnv name
    let mut verdict ← checkCommands context moduleEnv env name code commands verdict
    if verdict matches .certified _ then compared := commands.foldl (·.insert ·) compared
    if let .certified certified := verdict then
      work.enter "module constants"
      let roots := if code == name then [name] else [name, code]
      match (← replayClosure context.ceiling moduleEnv replayed
          (roots ++ (existing ++ commands).toList)) with
      | .ok next => replayed := next
      | .error failure =>
          verdict := .rejected {
            phase := "V (validation)"
            reason := failure.text s!"a constant of the module that {name} or its certificates in \
              the module depend on, checked again from the declaration the module holds"
            timedOut := failure.timedOut
            costs := certified.costs }
      work.enter "claims"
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
    -- The calls of a certificate are those of the C file of its recording. Linked functions have
    -- their bodies there, so what these call is trusted too, and the steps of these calls can have
    -- domains of their own. The initializers that the recording leaves out are not in the file.
    -- Without either the file has the module's code. The local claims beside those with linked
    -- functions are about that code, so then its calls stay in the lists, with those of every
    -- initializer, which is never less than their file has.
    let ofModule := (externs, others, header)
    -- Linked certificates can describe a different C file for each root. Reuse
    -- their evaluated recording for the digest and the external call list.
    let ((externs, others, header), cDigest?) ← match verdict, certifying with
      | .certified certified, some accepted => do
        let localFile := linked.isEmpty && !(← adapted.get).contains name
        let key := ns ++ `record
        if localFile && (!arguments.json || !accepted.contains key) then pure (ofModule, none)
        else
          let (recording, _) ← context.run accepted (evalRecording key)
          let digest := if arguments.json then recording.output.toOption.map cDigest else none
          if localFile then pure (ofModule, digest)
          else
            let (calls, _) ← context.run (module?.getD moduleEnv) (recordedCallees name recording)
            pure ((if keepsLocal certified then joinCallees ofModule calls else calls), digest)
      | _, _ => pure (ofModule, none)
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
      | .certified certified, some env => Prod.fst <$> context.run env (certifiedRow? name certified)
      | _, _ => pure none
    -- A claim about an inline body has the body defined and the functions that it calls external.
    let (defined, external, contractTexts) := match headerRow? with
      | some row =>
          if row.kind == CertificateKind.refines then
            (externs, #[], row.contracts.toArray.map headerText)
          else (defined, external, #[])
      | none => (defined, external, #[])
    -- The claims of the row, read in the environment of the certificate.
    let claims? ← match verdict, certifying with
      | .certified certified, some env => do
        let (claims, _) ← context.run env (rowClaims name certified added (headerRow?.map (·.row)))
        pure (some (env, claims))
      | _, _ => pure none
    -- The report puts the claim at any memory first when the memories of the principal claim of the
    -- decision cannot hold what the function takes (`reportedClaim`).
    if let (.certified certified, some (_, claims)) := (verdict, claims?) then
      verdict := .certified { certified with refines := claims.claim.principal }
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
    let (reached?, trees?, coldClaim?, initialClaim?, reachedInitial?) := match verdict, claims? with
      | .certified certified, some (env, claims) =>
        (claims.claim.beside?, claimTrees? certified.refines added, claimCold? env certified.refines,
          claimOnceInitial? env certified.refines,
          claimReachedInitial? env certified.refines (some added))
      | _, _ => (none, none, none, none, none)
    let warmTotal? := claims?.bind fun (env, _) => claimWarmTotal? env name added
    let roles := claims?.elim [] (·.2.roles)
    let headerRow? := headerRow?.map fun row => certifying.elim row (row.ofClaims · roles)
    -- What the listed claims assume about the runs of the functions of closures.
    let closuresRun ← match claims? with
      | some (env, claims) =>
        pure (← context.run env (closureRunRows roles (some claims.claim.reported))).1
      | none => pure #[]
    -- With `--members` also a function without closures: another one can need it in its worlds.
    let inWorlds := (verdict matches .certified _) && (arguments.members || !closuresRun.isEmpty)
    let (worlds?, failedClaims) ← if !inWorlds then pure (none, #[]) else do
      let some env := certifying | pure (none, #[])
      work.enter "claim over all worlds"
      let started ← IO.monoMsNow
      let worlds ← worldsClaim? context env code ns added
      if arguments.timings then
        IO.eprintln s!"certify: {name} claim over all worlds in {(← IO.monoMsNow) - started} ms"
      pure <| match worlds with
        | .ok worlds => (some worlds, #[])
        | .error reason => (none, #[("claim over all worlds", reason)])
    let (localWorld?, failedLocal) ← if closuresRun.isEmpty then pure (none, #[]) else do
      let some env := certifying | pure (none, #[])
      work.enter "local world"
      checkLocalWorld? context env code ns added ((← adapted.get).contains name)
    work.enter "claims"
    let ofWorld ← match localWorld?, certifying with
      | some (domain, checked), some env =>
        worldRows context checked domain name (localRuns env checked domain)
      | _, _ => pure #[]
    let statements? ← if arguments.statements then do
      match verdict with
      | .rejected _ => pure none
      | .certified _ =>
        let some env := certifying | throw <| IO.userError s!"{name}: no certifying environment"
        work.enter "statements"
        let listed := roles ++ (claimReleased? name added).toList.map ("released", ·)
        let (rows, _) ← context.run env <| listed.eraseDups.toArray.mapM fun (role, thm) =>
          liftM (Statement.observe role thm)
        let observed (roles : List (String × Name)) (checked : Environment) :=
          return (← context.run checked <| roles.toArray.mapM fun (role, thm) =>
            liftM (Statement.observe role thm)).1
        let mut rows := rows
        if let some (worlds, checked) := worlds? then
          rows := rows ++ (← observed worlds.roles checked)
        if let some (domain, checked) := localWorld? then
          rows := rows ++ (← observed (("localWorld", domain.claim) :: localRuns env checked domain)
            checked)
        work.enter "claims"
        pure (some rows)
    else pure none
    let dropped := DroppedStep.ofList ns verdict certifying (← takeDropped)
    let entry : Entry :=
      { name, cDigest?, implementation? := if code == name then none else some code, dropped,
        verdict, externs := external.map externText ++ contractTexts ++ natExterns ++ ofNatTexts ++
          sectionTexts,
        initializerExterns := initializerTexts, tableBodies := defined.map externText,
        natCompareBodies := natDefined.map externText,
        ofNatBodies := ofNatDefined.map externText, onceBodies := onceTexts,
        coldPathExterns := coldTexts, unlisted?,
        bridge? := BridgeComparison.ofVerdict? verdict ((← adapted.get).contains name)
          (linked := !linked.isEmpty),
        others, linked, unlinked, csimp, cellsHeartbeats, domains
        closuresRun, worlds? := worlds?.map Prod.fst, localWorld? := localWorld?.map Prod.fst,
        failedClaims := failedClaims ++ failedLocal
        reached?, trees?, coldClaim?, initialClaim?
        -- Those of every claim that the verdict lists and of every other theorem that the
        -- certification added (`addedTheorems`: the claims and facts of nested certificates and
        -- initializers and the grafted claims of a second decision included). `Entry.withFront` takes
        -- those of the claim in front out.
        otherAssumptions := claims?.elim #[] fun (env, _) =>
          assumingClaims env (roles.map (·.2) ++ added.toList)
        codeFront? := claims?.bind (·.2.codeFront?)
        listed := claims?.elim #[] (·.2.listed) ++ ofWorld
        reachedInitial?, warmTotal?, headerRow?, statements?
        layouts := match verdict, certifying with
          | .certified certified, some env => claimLayouts env certified.refines
          | _, _ => #[]
        parameterLayouts := imageParameters }
    let entry := claims?.elim entry fun (_, claims) => entry.withFront claims.claim.reported claims.front
    let work ← work.finish
    entries := entries.push { entry with work? := some work }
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
  for (what, retries) in [("linked publication retries", publications),
      ("further decisions of linked certificates", improvements)] do
    let { spent, ran, skipped, .. } ← retries.get
    if ran + skipped > 0 then
      IO.eprintln s!"certify: {arguments.module}: {ran} {what} in {spent / 1000} thousand \
        heartbeats (budget {arguments.publicationBudget}), {skipped} not run"
  if arguments.timings then
    let cells := ((← ownAccountHeartbeats.get) - cellsStart) / 1000
    IO.eprintln s!"certify: {arguments.module}: {cells} thousand heartbeats for additional \
      counted claims, which no cost and no budget above counts"
  if arguments.ground then
    entries := entries.map fun entry =>
      { entry with ground? := groundStatus entry.name entry.verdict }
  if let some worldEnv := worldEnv?.filter (fun _ => entries.any (!·.closuresRun.isEmpty)) then
    let start ← IO.monoMsNow
    try
      entries ← moduleWorld context moduleEnv worldEnv provenance entries
    catch error =>
      entries := entries.map (·.withoutSharedWorld (oneLine error))
    if arguments.timings then
      IO.eprintln s!"certify: closure world of {arguments.module} in {(← IO.monoMsNow) - start} ms"
  -- A function with `@[implemented_by]` gets the compiler IR → C claims of its target's entry.
  entries := replaceImplemented moduleEnv entries
  -- The functions of all rows, those of the other shards too.
  let listed := if early then functions else entries.map (·.name)
  unless selection matches .all do
    let some keep ← (if early then pure (some selected) else selection.resolve listed)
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
      let work ← Ledger.start "choice"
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
              auxiliaryCopied adapted #[] name arguments.timings work none fun seen _ => do
                let (verdict, env) ← work.decide "first" <|
                  decideFunction context moduleEnv provenance certifying
                    auxiliaryCopied adapted #[] name none (.old seen (cells := false))
                if verdict matches .certified _ then work.keep
                pure (verdict, env, {})
            let account := (← work.finish).json
            pure <| (match verdict with
              | .certified certified =>
                  [("status", "certified"), ("fragment", certified.fragment)]
              | .rejected rejection =>
                  ([("status", "not certified"), ("phase", rejection.phase),
                    ("reason", rejection.reason)] : List (String × Json)) ++
                    passesFields rejection) ++
              if arguments.timings then [("work", account)] else []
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
  let (csimp, _) ← untrustedCsimp context moduleEnv linkSource (csimpEntries moduleEnv).toArray
    replayed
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
  let policy := TrustPolicy.ofTrustedBase axioms (csimp.map (·.entry.thmName))
  let listText (texts : List String) := if texts.isEmpty then "none" else ", ".intercalate texts
  let hasWorld := entries.any fun e => e.closureWorld?.isSome || e.localWorld?.isSome
  let callScope := "Trusted call lists cover ordinary entries only. Additional closure world calls are excluded."
  if arguments.json then
    let revision ← checkoutRevision
    IO.println <| Json.compress <| Json.mkObj <| ([
      ("module", toString arguments.module),
      ("commit", toJson revision), ("leanVersion", Lean.versionString),
      ("worldPremises", toJson (WorldsClaim.common.push typedTermsPremise)),
      ("worldDomains", toJson #[WorldsClaim.callers, WorldsClaim.applications, WorldsClaim.callbacks,
        defaultArmDomain]),
      ("functions", Json.arr (entries.map (·.json arguments.timings))),
      ("trusted", Json.mkObj ([("axioms", toJson (axioms.map toString)),
        ("externs", toJson externs),
        ("initializerExterns", toJson initializerExterns),
        ("tableBodies", toJson tableBodies)] ++
        (if hasWorld then [("callScope", toJson callScope)] else []) ++
        (if rejectedBindings.isEmpty then []
          else [("rejectedBindings", toJson rejectedBindings)]) ++
        (if natCompareBodies.isEmpty then []
          else [("natCompareBodies", toJson natCompareBodies)]) ++
        (if ofNatBodies.isEmpty then []
          else [("ofNatBodies", toJson ofNatBodies)]) ++
        (if onceBodies.isEmpty then []
          else [("onceBodies", toJson onceBodies), ("coldPathExterns", toJson coldPathExterns)]) ++
        [("csimp", Json.arr (csimp.map fun { entry, reason, timedOut } => Json.mkObj <|
          ([("name", toString entry.thmName), ("nameComponents", nameComponents entry.thmName),
            ("replaces", toString entry.fromDeclName), ("by", toString entry.toDeclName),
            ("reason", reason)] : List (String × Json)) ++
          (if timedOut then [("timedOut", toJson true)] else []))),
        ("otherModuleCalls", toJson (others.map toString))])),
      ("trustPolicy", policy.json),
      ("certified", certifiedCount), ("notCertified", rejectedCount)] : List (String × Json)) ++
      (match selection with
       | .shard i n => [("shard", toJson s!"{i}/{n}"), ("allFunctions", Selection.roster listed)]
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
      for line in entry.listedLines ++ entry.notAddedLines do IO.println line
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
              IO.println s!"  apart from the costs, additional counted claims: \
                {entry.cellsHeartbeats} thousand heartbeats"
    if hasWorld then IO.println callScope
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
    -- The contract route: its claim is compiler IR → C refinement under the contract scope, its own sub-column.
    let contracted := entries.filter fun entry => match entry.verdict with
      | .certified certified => certified.fragment == "contract"
      | .rejected _ => false
    let contractExterns :=
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.layerRegistry.map (·.spec.name)
    unless contracted.isEmpty do
      IO.println s!"certified compiler IR → C refinement under the contract scope (fragment contract; the runtime \
        `EndToEnd.contractRuntime`, at every entry world and entry heap, from every call world \
        that extends the entry world where the ghost `MpzGhost.withWord` of the entry heap reads \
        each MPZ object of the source heap (`MpzTied`), assuming the lean.h externals \
        {listText contractExterns} meet their contracts in `CertiLean.Simulation.Contract`): \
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
    let contractWarm := contracted.filter (·.premises.contains warmPremise)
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
      IO.println s!"certified compiler IR → C refinement for the terminating source runs of the initializers of the \
        once cells read, with no premise on the caller memory or on the arguments \
        (f.certified.refines_initial_cells, EndToEnd.CountedFilledCellRuns, and \
        EndToEnd.FilledCellRuns for a module that builds closures; the line initializers run under \
        each function lists the cells; certify does not show that these runs terminate): \
        {listText (filledCells.toList.map (nameText ·.name))}"
    -- The same claim with the initializers evaluated, so without that hypothesis.
    unless evaluatedCells.isEmpty do
      IO.println s!"certified compiler IR → C refinement from the once cells that their initializers fill, with no \
        premise on the caller memory or on the arguments and with one source run of the initializers \
        from the initial memory of the program (f.certified.refines_initial_cells, \
        EndToEnd.CountedEvaluatedCellRuns, and EndToEnd.EvaluatedCellRuns for a module that builds \
        closures): \
        {listText (evaluatedCells.toList.map (nameText ·.name))}"
    -- A module that applies closures keeps the premise of its claim on the closures of other functions.
    unless premised.isEmpty do
      IO.println s!"certified compiler IR → C refinement from the once cells that their initializers fill, with no \
        premise on the caller memory and under the premises listed under each function \
        (f.certified.refines_initial_cells, EndToEnd.FilledCellRuns and EndToEnd.EvaluatedCellRuns; \
        the line initializers run, when there is one, lists the cells whose initializers run by \
        hypothesis): {listText (premised.toList.map (nameText ·.name))}"
    -- The ground route: its claim is compiler IR → C refinement at the initial memory of the program with the
    -- values of the statics and the run of the body (`GroundStringInitialRuns`,
    -- `claimRunsBody`), with the values (`GroundStringInitialRefines`, `claimTiesStrings`), with
    -- the constructor literals and the run of a cases body (`GroundConstructorInitialRuns`,
    -- `claimRunsCases`), with the constructor objects (`GroundConstructorInitialRefines`,
    -- `claimTiesConstructors`), with the objects of statics whose constructor fields may be the
    -- addresses of other statics (`GroundValueConstructorInitialRuns`, `claimTiesValues`) or
    -- without them (`GroundInitialRefines`, `claimInitial`), with no premise, or compiler IR → C refinement under the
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
    let groundedCallers := grounded.filter fun entry => match entry.verdict, certifying with
      | .certified certified, some env => (env.find? certified.refines).any fun info =>
          info.type.consumeMData.isAppOf ``CertiLean.EndToEnd.GroundCallerRefines
      | _, _ => false
    let groundedPlaced := grounded.filter (·.premises.contains placedPremise)
    let groundedValues := grounded.filter (·.premises.contains "StaticValues.Placed caller")
    let groundedValuesAt := grounded.filter (·.premises.contains placedAtPremise)
    let groundedOther := grounded.filter fun entry =>
      ![groundedRuns, groundedStrings, groundedCases, groundedConstructors, groundedNested,
        groundedInitial, groundedCallers, groundedPlaced, groundedValues, groundedValuesAt].any
          (·.any (·.name == entry.name))
    unless groundedRuns.isEmpty do
      IO.println s!"certified compiler IR → C refinement at the initial memory of f.certified.program with the \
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
      IO.println s!"certified compiler IR → C refinement at the initial memory of f.certified.program with the \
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
      IO.println s!"certified compiler IR → C refinement at the initial memory of f.certified.program with the \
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
      IO.println s!"certified compiler IR → C refinement at the initial memory of f.certified.program with the \
        constructor objects of the statics (fragment ground; the ground statics f.certified.statics \
        are placed in the initial memory, from every source state in AllocationStateRelation with \
        the initial world, one of which holds at the address of each static the uncounted \
        constructor object with the tag and the boxed object fields of the constructor static \
        (const lean_ctor_object, m_rc = 0, m_cs_sz) that its pointer global points to, which \
        represents it in the initial memory at the block of that address): \
        {listText (groundedConstructors.toList.map (nameText ·.name))}"
    unless groundedNested.isEmpty do
      IO.println s!"certified compiler IR → C refinement at the initial memory of f.certified.program with the \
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
      IO.println s!"certified compiler IR → C refinement at the initial memory of f.certified.program (fragment \
        ground; the ground statics f.certified.statics are placed in the initial memory, from \
        every source state in AllocationStateRelation with the initial world, one of which holds \
        an uncounted object at the address of each static): \
        {listText (groundedInitial.toList.map (nameText ·.name))}"
    unless groundedCallers.isEmpty do
      IO.println s!"certified compiler IR → C refinement after caller allocations preserving the initialized \
        blocks (fragment ground, with the startup claim in f.certified.refines): \
        {listText (groundedCallers.toList.map (nameText ·.name))}"
    unless groundedPlaced.isEmpty do
      IO.println s!"certified compiler IR → C refinement under the premise GroundStatics.Placed caller (fragment \
        ground; from the caller worlds that place the ground statics f.certified.statics at their \
        reserved blocks): {listText (groundedPlaced.toList.map (nameText ·.name))}"
    unless groundedValues.isEmpty do
      IO.println s!"certified compiler IR → C refinement under the premise StaticValues.Placed caller (fragment \
        ground; for every source value of each static of f.certified.statics, a tagged scalar or a \
        heap address, from the caller worlds whose global of each static holds the word related \
        to its value): {listText (groundedValues.toList.map (nameText ·.name))}"
    unless groundedValuesAt.isEmpty do
      IO.println s!"certified compiler IR → C refinement under the premise StaticValues.PlacedAt caller (fragment \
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
    -- The once route: its claim is compiler IR → C refinement under the premise `OnceStatics.Warm caller`
    -- (`OnceCallRefines`), that the once cells the body reads are warm.
    let onceWarm := entries.filter fun entry =>
      entry.premises.contains warmPremise &&
        !entry.premises.contains "CountsReady entry" &&
        !entry.premises.contains "StaticValues.Placed caller" &&
        !entry.premises.contains placedAtPremise &&
        !contractWarm.any (·.name == entry.name)
    -- The once route at a body with nonpersistent increments: under the premises
    -- `StaticValues.PlacedAt caller`, `OnceStatics.Warm caller` and `CountsReady entry`
    -- (`WarmCountedRefines`).
    let onceCounted := entries.filter fun entry =>
      entry.premises.contains warmPremise &&
        entry.premises.contains "CountsReady entry"
    -- The once route at a body that also reads ground statics: under both premises
    -- (`WarmCallRefines` at `StaticValues.Placed caller ∧ OnceStatics.Warm caller`, or at
    -- `StaticValues.PlacedAt caller ∧ OnceStatics.Warm caller` at statics of a scalar IR type).
    let onceStatic := entries.filter fun entry =>
      entry.premises.contains warmPremise &&
        entry.premises.contains "StaticValues.Placed caller"
    let onceStaticAt := entries.filter fun entry =>
      entry.premises.contains warmPremise &&
        entry.premises.contains placedAtPremise &&
        !entry.premises.contains "CountsReady entry"
    unless onceWarm.isEmpty do
      IO.println s!"certified compiler IR → C refinement under the premise that the once cells read are warm \
        (OnceStatics.Warm caller; fragment once; from the caller worlds whose once cell of each \
        closed term the body reads through its once read is filled, its state word 1, and whose \
        slot holds the stored value): {listText (onceWarm.toList.map (nameText ·.name))}"
    unless onceCounted.isEmpty do
      IO.println s!"certified compiler IR → C refinement under the premises that the once cells read are warm and \
        the counts are ready (OnceStatics.Warm caller and CountsReady entry; fragment once; from \
        the caller worlds whose once cell of each closed term the body reads through its once read \
        is filled, its state word 1, whose slot holds the stored value, and whose memory holds the \
        count of each object of the source heap at its m_rc field): \
        {listText (onceCounted.toList.map (nameText ·.name))}"
    unless onceStatic.isEmpty do
      IO.println s!"certified compiler IR → C refinement under the premises that the statics are placed and the \
        once cells read are warm (StaticValues.Placed caller and OnceStatics.Warm caller; fragment \
        once; from the caller worlds whose global of each static of f.certified.statics holds the \
        word related to its value and whose once cell of each closed term the body reads through \
        its once read is filled, its state word 1, and whose slot holds the stored value): \
        {listText (onceStatic.toList.map (nameText ·.name))}"
    unless onceStaticAt.isEmpty do
      IO.println s!"certified compiler IR → C refinement under the premises that the statics are placed at their \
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
      IO.println s!"also certified compiler IR → C refinement from a cold or warm once cell under the premises \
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
      IO.println s!"also certified compiler IR → C refinement from a cold or warm once cell under the premises \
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
      IO.println s!"also certified compiler IR → C refinement from the initial memory of the program, where the \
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
      IO.println s!"certified compiler IR → C refinement from the initial memory of the program with no premise \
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
      IO.println s!"certified compiler IR → C refinement under the premises of their claims, which the lines under \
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
    let defaultArms := entries.filter fun entry => entry.domains.contains defaultArmDomain ||
      entry.listed.any (·.reading.tagsBounded)
    unless defaultArms.isEmpty do
      IO.println s!"certified with a `cases` on an object that has a default arm, taken only on \
        tags below 2^32, printed under each function, or under one of its claims, as domain: cases \
        default arm (no inductive type has more constructors, so the claim leaves out no value of a \
        Lean type): \
        {defaultArms.size}: {listText (defaultArms.toList.map (nameText ·.name))}"
    let unpaired := entries.filter (·.locksKept? == some false)
    unless (entries.filter (·.locksKept?.isSome)).isEmpty do
      let paired := entries.filter (·.locksKept? == some true)
      IO.println s!"certified with calls that take or give back locks, printed under each function as domain: the lock \
        protocol (a condition on the run: the source step of a lock call does not ask for it): {paired.size} with a \
        theorem that the lock calls of this module keep it in every run that returns: \
        {listText (paired.toList.map (nameText ·.name))}; \
        {unpaired.size} for runs that keep it: {listText (unpaired.toList.map (nameText ·.name))}"
    let apartDomains := #[defaultArmDomain, lockDomain true, lockDomain false]
    let restricted := entries.filter (·.domains.any (!apartDomains.contains ·))
    unless restricted.isEmpty do
      IO.println s!"certified only on the domains printed under each function as domain: (the \
        source model has no step of an extern outside its domain, and a claim with the domain \
        reachedNumbers or reachedValues does not cover every argument, so it says nothing about the \
        runs outside them): \
        {listText (restricted.toList.map (nameText ·.name))}"
    let unlisted := entries.filter (·.unlisted?.isSome)
    unless unlisted.isEmpty do
      IO.println s!"functions whose calls of lean.h are not listed, the transparent emitter \
        failing on their C: {listText (unlisted.toList.map (nameText ·.name))}"
    IO.println s!"trusted @[csimp] theorems of the module: {listText (csimp.toList.map (·.text))}"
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
