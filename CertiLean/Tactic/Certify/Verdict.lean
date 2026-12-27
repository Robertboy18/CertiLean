/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Verdict.Attempts
public import CertiLean.Tactic.Certify.Verdict.Body
public import CertiLean.Tactic.Certify.Verdict.BodyClaim
public import CertiLean.Tactic.Certify.Verdict.Evaluation
public import CertiLean.Tactic.Certify.Verdict.FragmentClaims
public import CertiLean.Tactic.Certify.Verdict.Instantiation
public import CertiLean.Tactic.Certify.Verdict.JoinCalls
public import CertiLean.Tactic.Certify.Verdict.Kept
public import CertiLean.Tactic.Certify.Verdict.Principal
public import CertiLean.Tactic.Certify.Verdict.Selection
public import CertiLean.Tactic.Certify.Verdict.Totals
public import CertiLean.Tactic.Certify.Verdict.Word

/-!
# The certification decision for one declaration

`certifyDeclaration f` (`Tactic.Certify.Declaration`) decides whether the C code Lean's emitter
produces for the declaration `f` of the current module is certified by the closing theorem of
`EndToEnd.Closing`, and adds the theorems that certify it. It runs the phases of AUTOMATION_PLAN
5.3, K to A in `certifyRecordedCostingWithRoots` (this module):

* R (record): the kind of `f` (extern, `implemented_by` or without an impure LCNF
  declaration are reported), and `f.certified.record` unless it exists; a recording with a body whose
  chain of `let`s is longer than `Size.maxChain` (700) is rejected as too large before any `addDecl`;
  a recursive `f` is decided on its body as any other, and a `partial def`, a
  `partial_fixpoint` definition or an `unsafe` definition gets no `f.certified.total` and no call
  route (`noTotalReason?`);
* B (bridge): `checkBridge` on the recording;
* K (kernel evaluation): `f.certified.evaluation` with `evaluation_eq`,
  `valid`, `f.certified.sections` with `sections_eq` (the sections of the
  evaluation, a projection of it), `sections_render` (their rendering is the
  initialization text of the record) and `checks`, which takes the rendering
  from `valid` (`EntryCheck.Render.render_eq_of_valid`, which the kernel does
  not evaluate) and the global-name checks from one kernel test,
  `Evaluation.checks_of_globalsCheck`; when an earlier declaration `g` of the
  module has the same sections, `f.certified.sections_eq` states them as
  `g.certified.sections`, and neither `f.certified.sections` nor
  `f.certified.sections_render` is added;
* S (selection): the fragment of `f`'s body (`Fragment.select`), the first
  LCNF node it rejects, and `f.certified.ready`, which the kernel checks from
  `Closing.Input.check` by `Eq.refl true`, run on the input with the
  evaluation whose identifiers are given by their digits
  (`Closing.Input.of_check_of_evaluation_eq`);
* I (instantiation): `f.certified.input`, `program`, `function`, `params`,
  `code`, `refines` and, when `run` computes a scalar result on every way
  through the body (`resultsOf`), `returns`, each built with `mkAppN` from
  `Closing.Input.refines` and `Closing.Input.returns` (one conjunct for each
  way);
* for a declaration whose only parameter has the source type
  `Option UInt32`, K evaluates under `Config.lp64InlineClosure`, S selects the
  object fragment (`ObjectTagReady.select`: `tag` when every arm is
  straight-line, `field` otherwise) and checks `ObjectTagReady`, and
  `f.certified.ready` comes from `Closing.Input.objectCheck`; I adds
  `f.certified.parameter` and states `refines` and `returns` as `ObjectRefines`,
  with the contract `ObjectTagContract` or `ObjectFieldContract` of the
  fragment, and `ObjectReturns`, from
  `Closing.Input.objectRefines` and `Closing.Input.objectReturns` (one
  conjunct for `none` and one for `some n` for every `n`);
* the validator route, for a declaration with a parameter that is not of a scalar row but whose
  parameters are all scalars of the rows or objects (`Direct.isObjectType`: `obj`, `tobj`,
  `tagged` and the erased `◾`): S requires a body of the fragment `casesLine` after increments and
  `let`s of field projections, of `UInt32` unboxes, of partial applications and of constructors
  (`Closing.ProjectedLineReady`; the route's text is `callee`), and `f.certified.ready` comes from
  `Closing.Input.calleeCheck` (`Closing.Input.of_calleeCheck_of_evaluation_eq`); I adds
  `f.certified.declaration` in place of `params`, then `f.certified.body_ready`, the certificate
  `CalleeBodyReady` of the body over the generated callee `Closing.Input.CalleeReady.callee`, from
  a witness written by the untrusted search of `body_ready` (`Tactic.Body.search`) and ONE kernel
  evaluation of `BodyModule.validate` under the profile `BodyProfile.dispatcher`
  (`BodyModule.validate_sound`), and `refines` states `EndToEnd.CallRefines f.certified.program
  f.certified.function f.certified.declaration f.certified.code` from
  `Closing.Input.CalleeReady.callRefines` (`Closing.Input.CalleeReady.callRefines_linked` with
  the header targets `Calls.lineHeaders`, as on the line route); there is no `returns`;
* the line route of the validator, for a body that the callee route or the plain fragments do
  not take (also the body of a declaration with one `Option UInt32` parameter that the object-tag
  route does not take, whose routes `certifyRecorded` tries again under `Config.lp64`), whose
  parameters are those of the validator route, and that the call route may not
  take (`callsCandidate?`) or does not certify (a rejection then has the call route's
  reason, and so does the missing `total`): S requires a body of `Closing.LineReady` (`let`s of
  literals, erased values, constructor applications, field projections, boxes, unboxes, sharing
  tests and calls of functions that the emitter context resolves with supported signatures;
  `cases` blocks of any type; `inc`, single `dec`, scalar sets of stored scalar types, `return`
  and `unreachable`; the route's text is `line`) whose self calls have one argument per
  parameter, each a variable or an erased value at a parameter of the erased or the void type
  (`Closing.selfCallsCheck`), and `f.certified.ready` comes from
  `Closing.Input.lineCalleeCheck` (`Closing.Input.of_indexedLineChecks`); I is
  that of the validator route over the generated callee `Closing.Input.LineCalleeReady.callee`,
  and `refines` states the same `EndToEnd.CallRefines` from
  `Closing.Input.LineCalleeReady.callRefines`; when the body calls functions of `lean.h` with
  rows of the header table of the source model whose bodies the lowered file defines
  (`Calls.lineHeaders`), they are the call targets of the validator, `f.certified.links` lists
  them with their Clight functions, `body_ready` is over
  `Closing.Input.linkedFunctions f.certified.input f.certified.links` and `refines` comes from
  `Closing.Input.LineCalleeReady.callRefines_linked`; on the module route (`Module.certify`) they
  are call targets after the members, over `Closing.moduleLinkedFunctions`;
* the contract route of the validator, on the callee and line routes without a closing tactic,
  when every hole of the witness with node checks calls a comparison of the contract
  registry (`Contract.contractCallee?`) whose `dec` wrapper the lowered file defines
  (`Calls.contractNodes`) or `Int.ofNat`, whose `lean_nat_to_int` body the lowered file defines
  (`Calls.natToIntNode?`), or, without once reads, `Nat.add` or `Nat.sub`, whose `lean_nat_add`
  or `lean_nat_sub` body the lowered file defines (`Calls.natArithNode?`; then the runtime is
  `EndToEnd.natArithRuntime` over `Closing.Input.contractFunctionsNat` under the profile
  `BodyProfile.natArith`, and `refines` states `EndToEnd.NatArithCallRefines` from
  `Closing.Input.CalleeEntryReady.natArithCallRefines_linked`, compiler IR → C refinement under the contract scope
  and the contracts of `Contract.NatArith.family`; at the inline-closure header
  `EndToEnd.headerNatArithRuntime`, `BodyProfile.headerNatArith` and
  `EndToEnd.HeaderNatArithCallRefines`), or, without once reads and Nat arithmetic, `Int.neg`,
  `Int.add`, `Int.sub` or `Int.mul`, whose `lean_int_neg`, `lean_int_add`, `lean_int_sub` or
  `lean_int_mul` body the lowered file defines (`Calls.intArithNode?`; then the same with
  `EndToEnd.intArithRuntime`, `Closing.Input.contractFunctionsInt`, `BodyProfile.intArith`,
  `EndToEnd.IntArithCallRefines` and `Closing.Input.CalleeEntryReady.intArithCallRefines_linked`
  and the contracts of `Contract.IntArith.family`; at the inline-closure header
  `EndToEnd.headerIntArithRuntime`, `BodyProfile.headerIntArith` and
  `EndToEnd.HeaderIntArithCallRefines`), and the body passes
  `ContractLine.check [] [declaration]`:
  `body_ready` states `CalleeBodyReady` at every entry world and entry heap for the runtime
  `EndToEnd.contractRuntime` over `Closing.Input.contractFunctionsTied`, from one kernel
  evaluation of `BodyModule.validate` under the profile `BodyProfile.contract` with the
  comparisons and `Int.ofNat` as call targets, and `refines` states
  `EndToEnd.ContractCallRefines` (the tied claim `EndToEnd.ContractCallRefinesTied` at
  `dispatcher program`) from `Closing.Input.CalleeEntryReady.contractCallRefines_linked` (claim
  compiler IR → C refinement under the contract scope; the fragment is `contract`); at the once reads of closed terms
  of a body without ground statics that the once route does not take
  (`Tactic.Certify.ContractOnce`), the search has their once targets too, `body_ready` states
  `CalleeBodyReadyWith` at the table `f.certified.cells` of the closed terms read over
  `Closing.Input.contractCellFunctions`, and `refines` states `∀ value, (∀ entry ∈
  f.certified.cells, GeneratedValueType (value entry.1) entry.2.1) →
  EndToEnd.ContractOnceCallRefines …` from
  `Closing.Input.CalleeEntryReady.contractOnceCallRefinesOver_linked`, under the premise that the
  once cells read are warm (`OnceStatics.Warm` of the caller world); a body whose search under the
  contract profile leaves a hole keeps the residual of the body validator (G);
* the array route, for a body whose search leaves holes that are all `let`s of calls of
  `Array.mkEmpty`, `Array.emptyWithCapacity`, `Array.push`, `Array.size`,
  `String.utf8ByteSize`, `String.decEq` or `String.Pos.Raw.get`, the operations of `Source.Model.ArrayOp`
  (`arrayRouteHole`), with no header row, ground static or once read, that passes
  `ContractLine.check [] [declaration]`: the body is
  searched again with node checks under `BodyProfile.array` at a ghost bound for all ghosts,
  `body_ready` states `CalleeBodyReady` at `EndToEnd.arrayRuntime` at every ghost, the
  definitions of the program at the C names of the operations are the externals of the table
  (`ArrayCallees.Externals`, each by kernel reduction), and `refines` states
  `EndToEnd.ArrayCallRefines` from `Closing.Input.CalleeEntryReady.arrayCallRefines`, whose
  program defines no owned read (`ArrayCall.not_ownedDefined`, by kernel reduction) (claim
  compiler IR → C refinement with no `total`; the fragment is `array`); a body of the route whose search under
  `BodyProfile.array` leaves a hole, or whose definitions are not the externals, is rejected in G
  with the reason; a body with increments that passes `ContractLine.checkCounted` instead
  (`ContractHeader.countedLine`), whose holes are such `let`s or increments, or whose program
  defines an owned read (`Array.getInternal`, `Array.uget`, `Array.get!Internal`), is searched at
  `counted = true`, `body_ready` states `CalleeBodyReadyAt … true []` (`BodyModule.validateAt`)
  and `refines` states `EndToEnd.CountedArrayCallRefines` from
  `Closing.Input.CalleeEntryReady.countedArrayCallRefines`; at the inline-closure header
  (`RouteFlags.arrayHeader`) the same under `BodyProfile.headerArray`, with the claims
  `EndToEnd.HeaderArrayCallRefines` and `HeaderCountedArrayCallRefines` (`ArrayHeader.claimProof`);
  where the array route does not apply, a body whose holes belong to one table
  (`Body.ExternTable.ofHoles?`) and that passes `ContractLine.check` is searched
  under that table's profile. The corresponding `Verdict.TableRoute` checks the definitions
  of the program and closes `refines` with `Verdict.tableRefines`;
* G (residual), on the validator route when the search leaves holes in the
  witness (nodes the validator has no case for, or whose check fails under
  `BodyProfile.dispatcher`, such as a field projection, whose case needs the
  projection helpers of the generated main program): I adds
  `f.certified.holes`, the bodies under the holes, and `f.certified.residual :
  Prop`, the obligation `∀ hole ∈ f.certified.holes, CalleeBodyReady … hole`
  over the same program, runtime, primitives and generated callee as
  `body_ready`. Without a closing tactic the declaration is not certified, and
  the rejection carries the residual (`Rejection.residual?`). With a closing
  tactic (`certilean f by tac`), the tactic proves `f.certified.residual`,
  and `body_ready` comes from ONE kernel evaluation of `BodyModule.check` on
  the witness and of its holes (`BodyModule.check_sound_of_holes`); `refines`
  is then the same statement as in the automatic case. When the validator
  certifies the body by itself, I adds the same `f.certified.holes`, `[]`, and
  `f.certified.residual`;
* A (audit): the axioms of every generated theorem are within `propext`, `Classical.choice` and
  `Quot.sound`; then the optional claim under the assumption (`Assumed.add?`), audited alone;
* V (validation), for the executable on a module with constants named like those the
  certification of `f` adds (`certificateOwner?`, any suffix: `record`, `refines`, `returns`,
  `total`, `residual`, ...): `checkCertificate` accepts each only when it is the constant generated
  afresh under its name, every constant they depend on agrees with the generated constants, and
  their axioms pass the same audit; any other constant named like a certificate rejects.

The verdict `certified` names kernel-checked theorems of the environment; a
rejection names its phase and its reason. The command `certilean` calls
`certifyDeclaration`. The executable `certify` runs R and B in the environment
of the module (`recordDeclaration`, `bridgeRecorded`) and the other phases in
an environment that imports `Tactic.Certify.Certify` (`addRecorded`,
`certifyRecorded`), so the module need not import it; `calleesOf` gives the
external C functions and the functions of `lean.h` the module's code calls. A declaration named like a
certificate is never trusted by its name: `certifyDeclaration` rejects it, and
`checkCertificate` compares it with the certificate generated afresh.

The texts and diagnostics of the rejections are in `Tactic.Certify.Diagnostics`;
phase V (`checkCertificate`) is in `Tactic.Certify.Validation`; the helpers that
state `returns` (`resultsOf`, `ReturnPath`) are in `Tactic.Certify.Returns`.

The verdict types, `DecisionM` and the phases R, B and S are in `Tactic.Certify.Decision`;
the call route C is in `Tactic.Certify.Call.Route`; `certifyDeclaration`, `certifyRecorded`, the
names of the certificates (`certificateSuffixes`, `certificateOwner?`) and the functions a
declaration's C calls (`headerCallsOf`, `calleesOf`) are in `Tactic.Certify.Declaration`.

The steps of the validator, contract, array, once, ground and total routes that
`certifyRecordedCostingWithRoots` runs as local closures are definitions of
`Tactic.Certify.Verdict.Steps` (`addResidual`, `bodyAttempt`, `ground`, `once`, `residualPath`,
`arrayAttempt`, `contractAttempt`, `totalAttempt`, `moduleAttempt`, `calleeTotalAttempt`), each over
the values of the decision that it reads.

The route flags of `certifyRecordedCostingWithRoots`, which route may take the body and under which
configuration it is evaluated, are `Tactic.Certify.Verdict.RouteFlags`, computed by
`Tactic.Certify.Verdict.routeFlagsWithRoots` (`Tactic.Certify.Verdict.Routes`); so is phase S on the
compiled evaluation before the kernel steps (`Tactic.Certify.Verdict.selectCompiled`).

The claims `returns` of the object and of the scalar fragment and the cold claim of the join route
with once reads are built by `Tactic.Certify.Verdict.objectReturnsClaim`,
`Tactic.Certify.Verdict.scalarReturnsClaim` and `Tactic.Certify.Verdict.joinColdClaim`
(`Tactic.Certify.Verdict.Claims`). The claims `refines` of the ground and the array route are
added by `Tactic.Certify.Verdict.groundRefines` and `Tactic.Certify.Verdict.arrayRefines`
(`Tactic.Certify.Verdict.Refines`), the declarations of the join route with object `cases` on
parameters by those of `Tactic.Certify.Verdict.JoinShaped`. The closing theorem that the docstring
of the input cites and the readiness theorem of phase S of the selected body are built by
`Tactic.Certify.Verdict.inputClosing` and `Tactic.Certify.Verdict.readyClaim`
(`Tactic.Certify.Verdict.Ready`).
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/--
K to A for the declaration `f`, whose recording `f.certified.record` is a
constant of the environment that evaluates to `recording` and passes the
bridge check: decide whether the C code of `f` is certified, adding the
declarations under `f.certified` that certify it. The environment holds
`EndToEnd.Closing`; it need not hold `f`. `counts` is `constructorCounts f` in
an environment that holds `f`: the constructor counts of the source types of
`f`'s parameters, which give the tags of a `cases` block's default alternative
in `f.certified.returns`. `optionParameter` is `optionParameter f` in that
environment: when it holds, the object-tag path certifies `f` under
`Config.lp64InlineClosure`. When `shaped` holds, `optionParameter` does not, and the body of `f`
in the evaluation under `Config.lp64` is a candidate of the shaped route
(`Shaped.candidate?`, a body of the callee route, whose search has the other definitions that it
reaches as call targets), `taken` is set, `f` is evaluated under
`Config.lp64InlineClosure` and certified by the shaped route (`Shaped.certify?`) or rejected.
`noTotal?` is `noTotalReason? f` in that environment: when it is
`some reason`, `f` takes neither the call route nor a total, and `reason` is the
`totalReason?` of the result. A candidate of the contract module route sets `contractSeen?`, and
without `contractModule` the body is no candidate of that route (`Verdict.routeFlagsWithRoots`); so for
`intInitSeen?` and `intInit` and the readers of a closed small `Int` literal. `spent`
collects the nodes of the impure LCNF
body and the costs of the steps as they finish. On the validator route it adds
`f.certified.holes` and `f.certified.residual` with a closing tactic `closeResidual?`
or without one: when the body validator certifies the body by itself
(`BodyModule.validate_sound`), they are `[]` and `∀ hole ∈ [], …`, as with a
closing tactic when the checked search leaves no hole, so that
`certilean f by tac` and the executable, which runs no tactic of the module, then
add declarations of the same names, the same definitions and theorems of the
same statements. When the call route takes a body that S selects for no other route and does not
certify it, S selects the body for the line route or, at a body with a join point
(`hasJoinPoint`), for the join route with call `let`s, which S leaves to the call route first,
when one of them takes it, `callsFailure` is set to the call route's rejection, and
`totalReason?` is the call route's reason. A callee route body whose search without node checks
leaves holes (`uncheckedHoleRejection?`), with no once read, outside the closure route, and that
the call route may take (`callsCandidate?`), does not stop in G before K: S rejects it with that
reason, and it goes on to K and to the call route; when the call route does not certify it, also
when the call route stops at a resource limit, the rejection is that of G, extended by the call
route's reason. A body that the covered route for
object `cases` takes at the inline-closure header (`CoveredRoute.takesCases`) is left to the other
routes while `casesLast` is unset, which is then set; with `casesLast` set it is taken. So is a
body that the covered route after owned reads takes (`CoveredReadRoute.takesAt true`). A body
of object `cases` that every route above leaves to the run-check route with `cases`
(`RunCheck.certify?`, at the candidate `RunCheck.candidate` with `cases`, which needs no
nonpersistent decrement) sets `runCasesSeen` without `runCases`, and is taken by that route with
`runCases`. So does a body that the tagged call route may take (`TaggedCall.candidate`: it begins
with a call of a member of its module whose body begins with object `cases`), which is taken by
`TaggedCall.certify?` with `runCases` at the inline-closure header. At a last pass `last?`
(`Verdict.Last`: the shaped candidate at `fieldMembers`, the contract module route at the
conversions of the registry, the widened contract route at the reads of the `Array` table, the
counted route with closure applications) the body is decided with that pass; without it, a body that
a pass may take marks it in `seen?` (`Verdict.routeFlagsWithRoots`, `Verdict.contractArrayOr`).
-/
def certifyRecordedCostingWithRoots (shaped : Bool) (taken casesLast : IO.Ref Bool)
    (callsFailure : IO.Ref (Option Rejection)) (runCases : Bool) (runCasesSeen : IO.Ref Bool)
    (spent : IO.Ref (Nat × Array StepCost)) (f : Name)
    (recording : Recording) (counts : List (Option Nat)) (optionParameter : Bool)
    (closeResidual? : Option (MVarId → TermElabM Bool) := none)
    (noTotal? : Option String := none) (contractSeen? : Option (IO.Ref Bool) := none)
    (contractModule : Bool := true) (memberRoots : List Name := []) (intInit : Bool := true)
    (intInitSeen? : Option (IO.Ref Bool) := none) (last? : Option Verdict.Last := none)
    (seen? : Option Verdict.Last.Seen := none) : DecisionM Certified := do
  if !memberRoots.isEmpty && (optionParameter || closeResidual?.isSome) then
    reject "S (selection)" "with_members requires the contract module route without residuals"
  let ns := certileanNamespace (← getEnv) f
  let recordName := ns ++ `record
  -- K
  let object := optionParameter
  -- With `noTotal?`, neither the call route nor a total: the routes of compiler IR → C refinement and partial correctness.
  let candidate? := Verdict.callCandidate? f object (noTotal?.isSome || !memberRoots.isEmpty)
  -- The call route may give the total of a body with erased parameters as well (phase C).
  let totalCandidate? (evaluation : Evaluation) : MetaM (Option Nat) :=
    if noTotal?.isSome then pure none
    else callsTotalCandidate? f object evaluation
  let lineAllowed := Verdict.lineAllowed f candidate?
  -- The shaped route, decided on the evaluation under `Config.lp64` before G: a body of the callee
  -- route whose object `cases` on a parameter is its only node without a case of the validator
  -- (`Shaped.candidate?`) is evaluated under `Config.lp64InlineClosure`, whose header has
  -- `lean_obj_tag`; a module that the covered cases route takes with a known-count decrement
  -- (`CoveredRoute.takesKnownCases`) is no candidate. `object` is the route, `inline` the
  -- configuration.
  let lp64Compiled? := if (shaped || !memberRoots.isEmpty) && !object && closeResidual?.isNone then
      some (evaluate Config.lp64 recording)
    else none
  -- The routes that may take the body (`Verdict.routeFlagsWithRoots`).
  let flags ← Verdict.routeFlagsWithRoots lp64Compiled? f candidate? recording casesLast taken spent object
      lineAllowed runCases contractSeen? contractModule memberRoots intInit intInitSeen? last? seen?
  -- The wrapper route also takes a body in the place of the callee of a wrapper
  -- (`RouteFlags.topCandidate?`).
  let wrapperCandidate? := flags.wrapperCandidate? <|> flags.topCandidate?
  let inline := flags.inline
  let (cfg, configName, _, _, _) := pipelineConfig inline
  let recordE := mkConst recordName
  let evaluationName := ns ++ `evaluation
  let evaluationE := mkConst evaluationName
  -- S runs on the compiled evaluation before the kernel steps when that evaluation succeeds
  -- and its lowered globals pass the tests of `globalsRejection?`, so that a body no route
  -- takes is rejected without the kernel evaluation; otherwise K runs first and reports why.
  let compiled := match lp64Compiled? with
    | some compiled => if inline then evaluate cfg recording else compiled
    | none => evaluate cfg recording
  -- S on the compiled evaluation (`Verdict.selectCompiled`).
  let selected? : Option (Except Rejection BodySelection) ←
    Verdict.selectCompiled spent f recording object compiled configName flags lineAllowed candidate?
      (!memberRoots.isEmpty) closeResidual?.isNone (last? == some .applied)
  let frame : Verdict.Frame :=
    { spent, f, ns, recording, recordE, object, inline, configName, compiled, flags, wrapperCandidate?,
      candidate?, totalCandidate?, lineAllowed, closeResidual?, noTotal?, counts, memberRoots, runCases,
      runCasesSeen, last?, seen?, callsFailure }
  let (selected?, kept) ← Verdict.keptRejections frame selected?
  -- The steps of K before the routes, under the recursion limit `recordingRecDepth` of the
  -- recording they evaluate: under the default limit the kernel stops with deep recursion on
  -- `evaluation_eq` of `Lean.Parser.Tactic.simpArith` (Init.Meta), of 38 declarations. A body that
  -- the once route reads first, or that goes on with holes to the call or the joined module route,
  -- keeps its rejection before K when one of them rejects it (`onceRejection?`, `holeRejection?`,
  -- `joinedRejection?`).
  let (evaluation, filtered, evaluationBits, evaluationBits_eq, costs) ← checkEvaluation spent f
    ns inline compiled (kept.onceRejection? <|> kept.holeRejection? <|>
      kept.joinedRejection? <|> kept.warmRejection? <|> kept.taggedRejection?)
  let evaluated : Verdict.Evaluated :=
    { toFrame := frame, toKept := kept, evaluation, filtered, evaluationBits, evaluationBits_eq,
      evaluationE, validName := ns ++ `valid, checksName := ns ++ `checks }
  if let some certified ← Verdict.word? evaluated costs then return certified
  let mark ← Mark.now
  let (selection, callsReason?) ← match ← Verdict.selection evaluated selected? costs with
    | .inl certified => return certified
    | .inr selection => pure selection
  let progress : Verdict.Progress := { kernelHeartbeats := costs, mark, totalReason? := noTotal? }
  let (selected, progress) ← match ← Verdict.ready evaluated selection progress with
    | .inl certified => return certified
    | .inr selected => pure selected
  let (stated, progress) ← Verdict.instantiate selected progress
  let attempts ← Verdict.attempts stated
  let progress ← match ← attempts.record? stated progress with
    | some progress => pure progress
    | none =>
      if stated.callee then
        let (ready, progress) ← Verdict.bodyReady stated attempts.contractModuleAttempt? progress
        Verdict.bodyClaim stated ready progress
      else if object then Verdict.objectClaim stated progress
      else if stated.joinCalls then Verdict.joinCallsClaim stated progress
      else if stated.joinShaped then Verdict.joinShapedClaim stated progress
      else if stated.joinSteps then Verdict.joinStepsClaim stated progress
      else if stated.joins then Verdict.joinsClaim stated progress
      else Verdict.scalarClaim stated progress
  let (totals, progress) ← Verdict.totals stated attempts callsReason? progress
  Verdict.principal stated attempts totals progress

end CertiLean.Tactic.Certify
