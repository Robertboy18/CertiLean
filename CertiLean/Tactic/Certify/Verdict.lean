/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.OnceInitNested
import CertiLean.Tactic.Certify.ShapedTable
import CertiLean.Tactic.Certify.ShapedReached
import CertiLean.Tactic.Certify.WarmReached
import CertiLean.Tactic.Certify.Verdict.Claims
import CertiLean.Tactic.Certify.Verdict.JoinContract
import CertiLean.Tactic.Certify.Verdict.JoinShaped
import CertiLean.Tactic.Certify.Verdict.Ready
import CertiLean.Tactic.Certify.Verdict.Refines
import CertiLean.Tactic.Certify.Verdict.Routes
import CertiLean.Tactic.Certify.Verdict.Steps

/-!
# The certification decision for one declaration

`certifyDeclaration f` (`Tactic.Certify.Declaration`) decides whether the C code Lean's emitter
produces for the declaration `f` of the current module is certified by the closing theorem of
`EndToEnd.Closing`, and adds the theorems that certify it. It runs the phases of AUTOMATION_PLAN
5.3, K to A in `certifyRecordedCostingWith` (this module):

* R (record): the kind of `f` (extern, `implemented_by` or without an impure LCNF
  declaration are reported), and `f.certified.record` unless it exists; a recording with a body whose
  chain of `let`s is longer than `Size.maxChain` (300) is rejected as too large before any `addDecl`;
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
  evaluation whose identifiers are folded from character lists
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
  `Closing.Input.lineCalleeCheck` (`Closing.Input.of_lineCalleeCheck_of_evaluation_eq`); I is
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
  `Closing.Input.CalleeEntryReady.natArithCallRefines_linked`, level 1 under the contract scope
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
  level 1 under the contract scope; the fragment is `contract`); at the once reads of closed terms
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
  `String.utf8ByteSize`, `String.decEq` or `String.Pos.Raw.get`, the operations of `Source.Model.ArrayOp` (`arrayRouteHole`),
  with no header row, ground static or once read, that passes `ContractLine.check [] [declaration]`: the body is
  searched again with node checks under `BodyProfile.array` at a ghost bound for all ghosts,
  `body_ready` states `CalleeBodyReady` at `EndToEnd.arrayRuntime` at every ghost, the
  definitions of the program at the C names of the operations are the externals of the table
  (`ArrayCallees.Externals`, each by kernel reduction), and `refines` states
  `EndToEnd.ArrayCallRefines` from `Closing.Input.CalleeEntryReady.arrayCallRefines`, whose
  program defines no owned read (`ArrayCall.not_ownedDefined`, by kernel reduction) (claim
  level 1 with no `total`; the fragment is `array`); a body of the route whose search under
  `BodyProfile.array` leaves a hole, or whose definitions are not the externals, is rejected in G
  with the reason; a body with increments that passes `ContractLine.checkCounted` instead
  (`ContractHeader.countedLine`), whose holes are such `let`s or increments, or whose program
  defines an owned read (`Array.getInternal`, `Array.uget`), is searched at
  `counted = true`, `body_ready` states `CalleeBodyReadyAt … true []` (`BodyModule.validateAt`)
  and `refines` states `EndToEnd.CountedArrayCallRefines` from
  `Closing.Input.CalleeEntryReady.countedArrayCallRefines`; at the inline-closure header
  (`RouteFlags.arrayHeader`) the same under `BodyProfile.headerArray`, with the claims
  `EndToEnd.HeaderArrayCallRefines` and `HeaderCountedArrayCallRefines` (`ArrayHeader.claimProof`);
  where the array route does not apply, a body whose holes are all `let`s of calls of the exported
  `Nat` runtime functions (`natRouteHole`) and that passes `ContractLine.check` is searched
  under `BodyProfile.natCall`, the definitions are the externals of `NatExternal.Externals`, and
  `refines` states `EndToEnd.NatCallRefines` from `Closing.Input.CalleeEntryReady.natCallRefines`
  (the same fragment; `Verdict.natRefines`);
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
* A (audit): the axioms of every generated theorem are within
  `propext`, `Classical.choice` and `Quot.sound`;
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
the call route C is in `Tactic.Certify.CallRoute`; `certifyDeclaration`, `certifyRecorded`, the
names of the certificates (`certificateSuffixes`, `certificateOwner?`) and the functions a
declaration's C calls (`headerCallsOf`, `calleesOf`) are in `Tactic.Certify.Declaration`.

The steps of the validator, contract, array, once, ground and total routes that
`certifyRecordedCostingWith` runs as local closures are definitions of
`Tactic.Certify.Verdict.Steps` (`addResidual`, `bodyAttempt`, `ground`, `once`, `residualPath`,
`arrayAttempt`, `contractAttempt`, `totalAttempt`, `moduleAttempt`, `calleeTotalAttempt`), each over
the values of the decision that it reads.

The route flags of `certifyRecordedCostingWith`, which route may take the body and under which
configuration it is evaluated, are `Tactic.Certify.Verdict.RouteFlags`, computed by
`Tactic.Certify.Verdict.routeFlags` (`Tactic.Certify.Verdict.Routes`).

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

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

private def pipelineConfig (inline : Bool) : EndToEnd.Config × Name × Name × Name × Name :=
  if inline then
      (Config.lp64InlineClosure, ``Config.lp64InlineClosure, ``Config.lp64InlineClosureFacts,
        ``lp64InlineClosureReservedNumbers, ``lp64InlineClosureFacts_reservedNumbers)
    else (Config.lp64, ``Config.lp64, ``Config.lp64Facts, ``lp64ReservedNumbers,
      ``lp64Facts_reservedNumbers)

/-- K. Check the recording, rendering, global names and resolved calls before building a
`Closing.Input`. Both the general routes and closed execution use these same kernel checks. -/
def checkEvaluation (spent : IO.Ref (Nat × Array StepCost)) (f ns : Name) (inline : Bool)
    (compiled : Except Evaluation.Error Evaluation) (prior? : Option String := none) :
    DecisionM (Evaluation × Bool × Expr × Expr × Array (String × Nat)) := do
  let push (cost : StepCost) : DecisionM Unit :=
    spent.modify fun (nodes, costs) => (nodes, costs.push cost)
  let recordName := ns ++ `record
  let (_, configName, factsName, reservedName, reservedEqName) := pipelineConfig inline
  let lp64 := mkConst configName
  let facts := mkConst factsName
  let recordE := mkConst recordName
  let evaluationName := ns ++ `evaluation
  let evaluationE := mkConst evaluationName
  let inKernel {α : Type} (action : TermElabM α) : DecisionM α :=
    tryCatchThe Rejection (inPhase "K (kernel evaluation)"
        (withOptions (maxRecDepth.set · recordingRecDepth) action)) fun rejection =>
      match prior? with
      | some reason => do
        trace[CertiLean.kernel] "certilean {f}: K rejects ({rejection.reason}); the \
          rejection before K is kept"
        reject "G (residual)" reason
      | none => throwThe Rejection rejection
  let mut kernelHeartbeats : Array (String × Nat) := #[]
  let mut mark ← Mark.now
  let (_, heartbeats, milliseconds) ← inKernel <|
    addValueReusing none evaluationName (ns ++ `evaluation_eq) (mkConst ``Evaluation)
      (mkApp2 (mkConst ``evaluate) lp64 recordE)
      (some s!"The evaluation of the pipeline under `{configName}` on `{recordName}`, \
        checked by the kernel in `{ns ++ `evaluation_eq}`.") false Quote.quoteSourceIdentifiers
  kernelHeartbeats := kernelHeartbeats.push ("evaluation_eq", heartbeats)
  push (← StepCost.since mark "evaluation_eq"
    [evaluationName, ns ++ `evaluation_eq] { heartbeats, milliseconds })
  mark ← Mark.now
  let validName := ns ++ `valid
  let kernel ← inKernel <|
    addTheorem validName (mkApp3 (mkConst ``Evaluation.Valid) lp64 recordE evaluationE)
      (mkApp4 (mkConst ``evaluate_valid) lp64 recordE evaluationE
        (mkConst (ns ++ `evaluation_eq)))
      s!"The facts of every stage of `{evaluationName}`, the evaluation of the pipeline \
        under `{configName}` on `{recordName}`."
  kernelHeartbeats := kernelHeartbeats.push ("valid", kernel.heartbeats)
  push (← StepCost.since mark "valid" [validName] kernel)
  mark ← Mark.now
  -- The sections of the evaluation, as the constant `sections` that the later declarations
  -- of the module with the same sections share, and their rendering, proved once for it.
  let evaluation ← match compiled with
    | .ok evaluation => pure evaluation
    | .error _ => reject "K (kernel evaluation)" "the compiled evaluation fails"
  let sectionsType := mkConst ``EmitC.Clight.GeneratedSections
  let sectionsLiteral :=
    _root_.ShareCommon.shareCommon' (Quote.quoteSourceIdentifiers (toExpr evaluation.sections))
  let sectionsName ← match ← localDefinition? isSectionsName sectionsType sectionsLiteral with
    | some existing => pure existing
    | none => inKernel do
        let name := ns ++ `sections
        addDecl <| .defnDecl {
          name, levelParams := [], type := sectionsType, value := sectionsLiteral
          hints := .regular 0, safety := .safe }
        modifyEnv (addNoncomputable · name)
        enableRealizationsForConst name
        addDocStringCore name s!"The typed initialization sections of `{evaluationName}`, \
          the evaluation of `{recordName}` (`{ns ++ `sections_eq}`), and of every later \
          declaration of the module with the same sections."
        pure name
  let sectionsE := mkConst sectionsName
  let evaluationSections := mkApp (mkConst ``Evaluation.sections) evaluationE
  let sectionsEqName := ns ++ `sections_eq
  let kernel ← inKernel <|
    addTheorem sectionsEqName (← mkEq evaluationSections sectionsE) (← mkEqRefl sectionsE)
      s!"The sections of `{evaluationName}` are `{sectionsName}`."
  kernelHeartbeats := kernelHeartbeats.push ("sections_eq", kernel.heartbeats)
  push (← StepCost.since mark "sections_eq" [ns ++ `sections, sectionsEqName] kernel)
  mark ← Mark.now
  let render := mkConst ``EmitC.Clight.GeneratedSections.render
  let renderName := sectionsName.getPrefix ++ `sections_render
  let text := mkApp (mkConst ``Recording.initializationText) recordE
  let string := mkConst ``String
  -- `evaluation.sections.render = text` for every valid evaluation, with no evaluation by the
  -- kernel (`EntryCheck.Render.render_eq_of_valid`).
  let renderEq := mkApp4 (mkConst ``CertiLean.EndToEnd.EntryCheck.Render.render_eq_of_valid)
    lp64 recordE evaluationE (mkConst validName)
  unless (← getEnv).contains renderName do
    -- `sections.render = evaluation.sections.render = text`.
    let type ← mkEq (mkApp render sectionsE) text
    let value := mkAppN (mkConst ``Eq.trans [Level.one])
      #[string, mkApp render sectionsE, mkApp render evaluationSections, text,
        mkAppN (mkConst ``Eq.symm [Level.one])
          #[string, mkApp render evaluationSections, mkApp render sectionsE,
            mkAppN (mkConst ``congrArg [Level.one, Level.one])
              #[sectionsType, string, evaluationSections, sectionsE, render,
                mkConst sectionsEqName]],
        renderEq]
    let kernel ← inKernel <| addTheorem renderName type value
      s!"The sections `{sectionsName}` render to the initialization text of `{recordName}` \
        (`EntryCheck.Render.render_eq_of_valid` on `{validName}` and `{sectionsEqName}`)."
    kernelHeartbeats := kernelHeartbeats.push ("sections_render", kernel.heartbeats)
    push (← StepCost.since mark "sections_render" [renderName] kernel)
    mark ← Mark.now
  -- The interpreter runs the first two tests of `Evaluation.globalsCheck` on the evaluation,
  -- so that a program whose lowered globals repeat a name, or take a name of the CompCert
  -- helpers or of the header, is rejected with the names instead of a kernel type error.
  -- A unit that defines the internal `lean_dec` (`ToClight.ofBitVecUnitDefinitions`), which the
  -- LP64 header declares external, fails these tests. Under `Config.lp64` (the Clight1 header)
  -- its input is the `filtered` input against the header without the declarations that the unit
  -- defines (`Closing.Input.ofDefinedChecks`) when the interpreter's
  -- `Evaluation.definedGlobalsTest` passes on the evaluation; the kernel checks the same test on
  -- the evaluation with its identifiers folded from character lists
  -- (`Evaluation.definedChecks_of_definedGlobalsTest_of_eq`).
  let globalsReason? := globalsRejection? evaluation inline configName
  let filtered := globalsReason?.isSome && !inline &&
    (match Config.lp64.header, EmitC.Program.helperDefinitions Config.lp64.context with
      | .ok header, .ok helpers =>
          Evaluation.definedGlobalsTest Config.lp64.context helpers header evaluation
      | _, _ => false)
  if !filtered then
    if let some reason := globalsReason? then
      reject "K (kernel evaluation)" reason
  let checksName := ns ++ `checks
  -- The tests of `checks` and `ready` run on the evaluation with its identifiers folded from
  -- character lists.
  let (evaluationBits, evaluationBits_eq) ←
    Quote.unquoteSourceIdentifiers (← getConstInfo evaluationName).value!
  let kernel ← inKernel do
    if filtered then
      let value := mkAppN (mkConst ``Evaluation.definedChecks_of_definedGlobalsTest_of_eq)
        #[lp64, facts, recordE, evaluationE, evaluationBits, renderEq, evaluationBits_eq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)]
      addTheorem checksName (← inferType value) value
        s!"The checks of `{evaluationName}` that `evaluate` does not compute, against the header \
          of `{configName}` without the declarations that its lowered definitions define \
          (`Evaluation.DefinedChecks`): its sections render to the initialization text of \
          `{recordName}` (`EntryCheck.Render.render_eq_of_valid`), and, from \
          `Evaluation.definedGlobalsTest`, the names \
          of its lowered globals are distinct, the CompCert helpers and the filtered header \
          define none of them, every direct call to a function whose prototype the lowering \
          drops names one of the assembled definitions, and the lowered definitions define no \
          header declaration outside `Closing.definableHeaderNames`."
    else
      addTheorem checksName (mkApp4 (mkConst ``Evaluation.Checks) lp64 facts recordE evaluationE)
        (mkAppN (mkConst ``Evaluation.checks_of_globalsCheck_of_eq)
          #[lp64, facts, mkConst reservedName, recordE, evaluationE, evaluationBits,
            mkConst reservedEqName, renderEq, evaluationBits_eq,
            mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])
        s!"The checks of `{evaluationName}` that `evaluate` does not compute: its sections \
          render to the initialization text of `{recordName}` \
          (`EntryCheck.Render.render_eq_of_valid`), and, from \
          `Evaluation.globalsCheck`, the names of its lowered globals are distinct, the \
          CompCert helpers and the header of `{configName}` define none of them, and every \
          direct call to a function whose prototype the lowering drops names one of the \
          assembled definitions."
  kernelHeartbeats := kernelHeartbeats.push ("checks", kernel.heartbeats)
  push (← StepCost.since mark "checks" [checksName] kernel)
  return (evaluation, filtered, evaluationBits, evaluationBits_eq, kernelHeartbeats)

-- The LCNF compiler takes more than the default heartbeats on this body, and the elaboration of
-- its `do` block nests deeper than the default recursion limit.
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1024 in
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
without `contractModule` the body is no candidate of that route (`Verdict.routeFlags`); so for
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
`TaggedCall.certify?` with `runCases` at the inline-closure header.
-/
def certifyRecordedCostingWithRoots (shaped : Bool) (taken casesLast : IO.Ref Bool)
    (callsFailure : IO.Ref (Option Rejection)) (runCases : Bool) (runCasesSeen : IO.Ref Bool)
    (spent : IO.Ref (Nat × Array StepCost)) (f : Name)
    (recording : Recording) (counts : List (Option Nat)) (optionParameter : Bool)
    (closeResidual? : Option (MVarId → TermElabM Bool) := none)
    (noTotal? : Option String := none) (contractSeen? : Option (IO.Ref Bool) := none)
    (contractModule : Bool := true) (memberRoots : List Name := []) (intInit : Bool := true)
    (intInitSeen? : Option (IO.Ref Bool) := none) :
    DecisionM Certified := do
  if !memberRoots.isEmpty && (optionParameter || closeResidual?.isSome) then
    reject "S (selection)" "with_members requires the contract module route without residuals"
  let push (cost : StepCost) : DecisionM Unit :=
    spent.modify fun (nodes, costs) => (nodes, costs.push cost)
  let ns := certileanNamespace (← getEnv) f
  let recordName := ns ++ `record
  -- K
  let object := optionParameter
  -- With `noTotal?`, neither the call route nor a total: the routes of level (1) and (2).
  let candidate? (evaluation : Evaluation) : MetaM (Option Nat) :=
    if noTotal?.isSome || !memberRoots.isEmpty then pure none
    else callsCandidate? f object evaluation
  -- The call route may give the total of a body with erased parameters as well (phase C).
  let totalCandidate? (evaluation : Evaluation) : MetaM (Option Nat) :=
    if noTotal?.isSome then pure none
    else callsTotalCandidate? f object evaluation
  -- Keep the literal refinement of a folded conditional. Otherwise the call route takes no body
  -- that reaches a definition without a scalar signature (`callsTotal`), where a specialization
  -- has the signature of its key (`Calls.specializationNode`); the line route keeps a body that
  -- reaches a `Char` signature (`charSignature`) or a structure with a scalar field
  -- (`LeanScalar.wrapSignature`).
  let lineAllowed (evaluation : Evaluation) : MetaM Bool := do
    let some index ← candidate? evaluation | return true
    if ← foldedConditional f evaluation then return true
    let some members := Module.members? evaluation index |
      return (← charSignature f) || (← LeanScalar.wrapSignature f)
    members.anyM fun j => do
      let some definition := evaluation.definitions[j]? | return false
      let name := definition.declaration.name
      let parameters := definition.declaration.params.toList
      if ← Calls.specializationNode name parameters then return false
      return ((← scalarSignature? name parameters) matches .error _) ||
        (← charSignature name) || (← LeanScalar.wrapSignature name)
  -- The shaped route, decided on the evaluation under `Config.lp64` before G: a body of the callee
  -- route whose object `cases` on a parameter is its only node without a case of the validator
  -- (`Shaped.candidate?`) is evaluated under `Config.lp64InlineClosure`, whose header has
  -- `lean_obj_tag`; a module that the covered cases route takes with a known-count decrement
  -- (`CoveredRoute.takesKnownCases`) is no candidate. `object` is the route, `inline` the
  -- configuration.
  let lp64Compiled? := if (shaped || !memberRoots.isEmpty) && !object && closeResidual?.isNone then
      some (evaluate Config.lp64 recording)
    else none
  -- The routes that may take the body (`Verdict.routeFlags`).
  let flags ← Verdict.routeFlagsWithRoots lp64Compiled? f candidate? recording casesLast taken spent object
      lineAllowed runCases contractSeen? contractModule memberRoots intInit intInitSeen?
  let shapedCandidate? := flags.shapedCandidate?
  -- The wrapper route also takes a body in the place of the callee of a wrapper
  -- (`RouteFlags.topCandidate?`).
  let wrapperCandidate? := flags.wrapperCandidate? <|> flags.topCandidate?
  let runCalls := flags.runCalls
  let runCandidateWith := flags.runCandidateWith
  let runHeader := flags.runHeader
  let coveredRead := flags.coveredRead
  let coveredHeader := flags.coveredHeader
  let coveredContract := flags.coveredContract
  let contractHeader := flags.contractHeader
  let contractModule? := flags.contractModule?
  let contractModuleHeader := flags.contractModuleHeader
  let natDec := flags.natDec
  let closureHeader := flags.closureHeader
  let onceHeader := flags.onceHeader
  let coveredCases := flags.coveredCases
  let joinDataHeader := flags.joinDataHeader
  let arrayHeader := flags.arrayHeader
  let arrayModuleHeader := flags.arrayModuleHeader
  let countedHeader := flags.countedHeader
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
  -- A body with a call that no route selects goes on to the kernel steps when the call route
  -- may take it (`callsCandidate?`) or the counted route with join points (`CountedJoins`).
  let mut selected? : Option (Except Rejection BodySelection) ← match compiled with
    | .ok evaluation =>
        if (globalsRejection? evaluation inline configName).isNone then
          -- The line route takes no body that the call route may take.
          let line ← lineAllowed evaluation
          -- The join route with call `let`s waits for the call route (`selectBody`).
          let joinCalls := (← candidate? evaluation).isNone
          let attempt : TermElabM (Except Rejection BodySelection) :=
            ExceptT.run (selectBody spent f recording object evaluation line (!memberRoots.isEmpty) joinCalls
              joinDataHeader (joinShaped := flags.joinShaped?.isSome))
          match ← (ExceptT.lift attempt : DecisionM (Except Rejection BodySelection)) with
          | .ok selection =>
            -- A callee route body whose calls the module route may take (`Module.takesCalls`,
            -- with the header targets `Calls.lineHeaders`), the counted route on the module
            -- route (`Counted.takesCalls`) or the counted closure route at its header
            -- (`Counted.takesClosure`), goes through the line route when it passes the line
            -- route's checks.
            let headerNames := ((← Calls.lineHeaders evaluation selection.index
              (mkConst ``Unit.unit)).map fun header => some header.row.function).toArray
            if line && selection.callee && !selection.line && closeResidual?.isNone && (runHeader ||
                coveredHeader ||
                (← Module.takesCalls evaluation selection.index selection.code headerNames) ||
                  (← Counted.takesCalls evaluation selection.index selection.code headerNames) ||
                  (countedHeader && Counted.takesClosure selection.code) ||
                  (countedHeader && Counted.natClosure selection.code)) then
              let lineAttempt : TermElabM (Except Rejection BodySelection) :=
                ExceptT.run (selectBody spent f recording object evaluation line true joinCalls
                  joinDataHeader (joinShaped := flags.joinShaped?.isSome))
              pure (some (← (ExceptT.lift lineAttempt : DecisionM _)))
            else pure (some (.ok selection))
          | .error rejection =>
            if (← candidate? evaluation).isSome ||
                (← CountedJoins.candidate recording evaluation f) then
              pure (some (.error rejection))
            else throwThe Rejection rejection
        else pure none
    | .error _ => pure none
  -- The rejection before K of a body that the once route reads first (the holes that its once
  -- reads leave, or its first read when they leave none), which it keeps when the once route does
  -- not take it (`Tactic.Certify.Once`).
  let mut onceRejection? : Option String := none
  -- The rejection before K of a candidate of the contract module route, which it keeps when the
  -- route does not take it.
  let mut contractModuleRejection? : Option String := none
  -- The rejection in G before K of a callee route body that the call route may take
  -- (`callsCandidate?`, outside the closure route), which goes on to the call route after K and
  -- keeps this rejection when the call route does not take it.
  let mut holeRejection? : Option String := none
  -- The reason why the search without node checks leaves the holes of a callee route body to the
  -- contract or array route (`uncheckedHoleRejection?` at `contract := false`), which the
  -- rejection keeps when the residual of the body stays open after K.
  let mut leftHoleReason? : Option String := none
  -- The rejection in G before K of a body that the call route may not take, whose module the
  -- joined module route with `f` of the line route may take (`JoinedModule.lineCandidate`), which
  -- it keeps when that route does not take it.
  let mut joinedRejection? : Option String := none
  -- The rejection in G before K of a body of the line route that neither the call route nor the
  -- joined module route may take, whose module has a member that reads ground statics or once
  -- cells (`WarmModule.readsAny`), when the search with the tables of the module leaves no hole
  -- in its bodies (`WarmModule.takesBodies`): the warm module route tries it, and the body keeps
  -- this rejection when that route does not take it.
  let mut warmRejection? : Option String := none
  -- The rejection of a callee route body of the line route with holes that begins with a call of
  -- a member of its module whose body begins with object `cases` (`TaggedCall.candidate`), when
  -- no route before it may take the body: the tagged call route tries it, and the body keeps this
  -- rejection when that route does not take it.
  let mut taggedRejection? : Option String := none
  -- The selection of a callee route body with holes whose module has a member that reads ground
  -- statics or once cells (`WarmModule.readsAny`), or that the joined module route with `f` of the
  -- line route may take: when the call route does not take the body, the warm or the joined
  -- module route tries it, and the body keeps the call route's rejection when neither takes it
  -- (`warmFailure`).
  let mut warmSelection? : Option BodySelection := none
  let warmFailure ← IO.mkRef (none : Option Rejection)
  -- G before K, when no tactic closes residuals: a callee route body with a hole of the search
  -- without node checks (`uncheckedHoleRejection?`) or a `pap` of `Counted.papRejection?`. A
  -- shaped candidate whose arms start with field reads (`Shaped.Candidate.scalarReads`) leaves a
  -- hole at each read, which the shaped route's validator takes after K, and so does one whose
  -- arms are counted bodies after field reads (`Shaped.Candidate.countedReads`). A candidate of the
  -- contract route with its own body check (`coveredContract`) goes on to that route, and so
  -- does a wrapper of a member with reset blocks or join points (`RouteFlags.joinsWrapper?`).
  if closeResidual?.isNone && wrapperCandidate?.isNone && !runHeader && !coveredHeader &&
      !shapedCandidate?.any (fun candidate => candidate.scalarReads || candidate.countedReads) &&
      !coveredContract && flags.joinsWrapper?.isNone then
    if let some (.ok selection) := selected? then
      if selection.callee then
        let module := match compiled with
          | .ok evaluation =>
            if selection.line then
              Module.memberBodies? evaluation selection.index
                (Module.callsItself evaluation selection.index)
            else none
          | .error _ => none
        let headerNames ← match compiled with
          | .ok evaluation =>
            pure ((← Calls.lineHeaders evaluation selection.index (mkConst ``Unit.unit)).map
              fun header => some header.row.function).toArray
          | .error _ => pure #[]
        -- The ground statics of the body (`Statics.staticReads`), with or without header calls:
        -- the search reads them next to the header targets `headerNames`.
        let staticNames := match compiled with
          | .ok evaluation => (Statics.staticReads evaluation.functions selection.code).map (·.1)
          | .error _ => #[]
        -- The once route takes the closed terms that a body reads, with or without header calls
        -- and ground statics, in a recording of at most `Once.maxDeclarations` declarations
        -- (`Once.onceReadsWithin`).
        let onceNames := match compiled with
          | .ok evaluation =>
              ((Once.onceReadsWithin recording evaluation.functions selection.code).map
                (·.name)).toArray
          | .error _ => #[]
        -- On the line route, without calls of other definitions and ground statics, the closure
        -- applications at the head of the body are the counted route's
        -- (`Counted.certifyClosure`): the search reads the body after them, with the header
        -- targets.
        let searched := if (selection.line || selection.papLine) && module.isNone &&
            staticNames.isEmpty then
            { selection with code := Counted.closureTail selection.code countedHeader }
          else selection
        -- With calls of other definitions, the closure applications at the head of the body are
        -- the counted route's on the module of the body (`Counted.certifyClosure` with members):
        -- the search reads the body after them, with one call target per member.
        let searched := if selection.line && module.isSome && staticNames.isEmpty then
            { searched with code := Counted.closureTail searched.code countedHeader }
          else searched
        -- At the inline-closure header, the calls of comparisons of the contract registry before
        -- a `cases` block or in its arms are the counted route's (`Counted.contractSearched?`):
        -- the search reads the body after them.
        let searched := if countedHeader && selection.line && staticNames.isEmpty then
            match Counted.contractSearched? selection.code with
            | some code => { searched with code } | none => searched
          else searched
        let outside := match compiled with
          | .ok evaluation => Statics.outsideReason? evaluation.functions
          | .error _ => fun _ => none
        let searchedModule := if staticNames.isEmpty then
            Verdict.closureMemberBodies countedHeader module else module
        if let some reason :=
            (← uncheckedHoleRejection? f searched searchedModule headerNames staticNames outside
              (moduleStaticNames := ArrayModule.memberStatics compiled module)) <|>
            Counted.papRejection? compiled selection.index then
          -- A candidate of the contract module route, whose member bodies call comparisons of the
          -- registry, goes on to the route (`contractModuleRejection?`). A body with once reads
          -- is checked again with the closed terms read as statics, next to its ground statics:
          -- when that check rejects too, the body is rejected with its reason, the holes that
          -- the once reads leave. Otherwise it keeps a rejection when a step of K rejects it or
          -- when the once route does not take it (`onceRejection?`): the reason of the holes of
          -- that check that it leaves to the contract route, or this one when it leaves none.
          if contractModule?.isSome then
            contractModuleRejection? := some reason
          else
            if onceNames.isEmpty then
              -- A body that the call route may take goes on to K and the call route, which takes
              -- calls (and the join points after them) that leave holes in the search. A body
              -- whose module the joined module route with `f` of the line route may take
              -- (`JoinedModule.lineCandidate`) goes on to that route, after the call route when
              -- the call route may take it (`warmSelection?`); so does a body of the line route
              -- whose module has a member that reads ground statics or once cells, to the warm
              -- module route (`warmRejection?` when the call route may not take it, and only when
              -- the search with the tables leaves no hole in the module, `WarmModule.takesBodies`).
              let callsMay ← match compiled with
                | .ok evaluation => pure (closureHeader || (← candidate? evaluation).isSome)
                | .error _ => pure false
              let joinedMay ← JoinedModule.lineCandidate module headerNames searched.code
              let warmMay := match compiled with
                | .ok evaluation => selection.line && WarmModule.readsAny recording evaluation
                    ((Module.members? evaluation selection.index
                      (Module.callsItself evaluation selection.index)).getD [])
                | .error _ => false
              let warmTakes ← match compiled, module with
                | .ok evaluation, some (memberNames, bodies) =>
                    if warmMay && !callsMay && !joinedMay then
                      WarmModule.takesBodies recording evaluation (memberNames ++ headerNames)
                        (searched.code :: bodies)
                    else pure false
                | _, _ => pure false
              let taggedMay := match compiled with
                | .ok evaluation => selection.line &&
                    TaggedCall.candidate evaluation selection.index selection.code
                | .error _ => false
              -- The tagged call route tries the body only when the body is decided again with
              -- `runCases` (`runCasesSeen`); before that, the body keeps its rejection.
              if taggedMay && !runCases then runCasesSeen.set true
              let tagged := taggedMay && runCases
              unless callsMay || joinedMay || warmTakes || tagged do reject "G (residual)" reason
              if !callsMay then
                if joinedMay then joinedRejection? := some reason
                else if warmTakes && !tagged then warmRejection? := some reason
                else taggedRejection? := some reason
              else
                if compiled matches .ok _ && selection.line && (joinedMay || warmMay) then
                  warmSelection? := some selection
                holeRejection? := some reason
                selected? := some (.error { phase := "G (residual)", reason })
            else
              if let some onceReason :=
                  (← uncheckedHoleRejection? f selection module headerNames
                    (staticNames ++ onceNames) outside) <|>
                  Counted.papRejection? compiled selection.index then
                reject "G (residual)" onceReason
              onceRejection? := some ((← uncheckedHoleRejection? f selection module headerNames
                (staticNames ++ onceNames) outside (contract := false)).getD reason)
        else
          leftHoleReason? ← uncheckedHoleRejection? f searched module headerNames staticNames
            outside (contract := false) (reasonOnly := true)
  -- The steps of K before the routes, under the recursion limit `recordingRecDepth` of the
  -- recording they evaluate: under the default limit the kernel stops with deep recursion on
  -- `evaluation_eq` of `Lean.Parser.Tactic.simpArith` (Init.Meta), of 38 declarations. A body that
  -- the once route reads first, or that goes on with holes to the call or the joined module route,
  -- keeps its rejection before K when one of them rejects it (`onceRejection?`, `holeRejection?`,
  -- `joinedRejection?`).
  let (evaluation, filtered, evaluationBits, evaluationBits_eq, costs) ← checkEvaluation spent f
    ns inline compiled (onceRejection? <|> holeRejection? <|> joinedRejection? <|>
      warmRejection? <|> taggedRejection?)
  let mut kernelHeartbeats := costs
  let validName := ns ++ `valid
  let checksName := ns ++ `checks
  -- Whether `refines` is `ContractCallRefines` (the fragment `contract`).
  let mut contractRoute := false
  -- Whether `refines` is `ArrayCallRefines` or `NatCallRefines` (the fragment `array`).
  let mut arrayRoute := false
  -- The ground statics of the ground route (`Tactic.Certify.Statics`; the fragment `ground`).
  let mut groundStatics? : Option (Expr × Array (Name × String) × Option Statics.HeaderCalls) :=
    none
  -- The closed terms that the body of the once route reads, the kernel cost of its claim and the
  -- outcome of the attempt at its cold claim (`Tactic.Certify.Once`; the fragment `once`), with
  -- the ground statics it also reads and whether one of them has a scalar IR type, and whether
  -- its claim is counted (`WarmCountedRefines`).
  let mut onceRead? :
      Option (List Name × KernelCost × Once.ColdOutcome × Option (Name × Bool) × Bool) :=
    none
  let mut mark ← Mark.now
  -- S
  let selection ← match selected? with
    | some (.error rejection) =>
      -- At a filtered input, which the call route does not take, S again with the join route with
      -- call `let`s that S left to the call route before K.
      if filtered && hasJoinPoint f evaluation then
        let attempt : TermElabM (Except Rejection BodySelection) :=
          ExceptT.run (selectBody spent f recording object evaluation (← lineAllowed evaluation)
            (joinData := joinDataHeader))
        match ← (ExceptT.lift attempt : DecisionM (Except Rejection BodySelection)) with
        | .ok joinSelection => pure (.ok joinSelection)
        | .error _ => pure (.error rejection)
      else pure (.error rejection)
    | some selection => pure selection
    | none =>
      let line ← lineAllowed evaluation
      let joinCalls := filtered || (← candidate? evaluation).isNone
      let attempt : TermElabM (Except Rejection BodySelection) :=
        ExceptT.run (selectBody spent f recording object evaluation line (!memberRoots.isEmpty) joinCalls
          joinDataHeader (joinShaped := flags.joinShaped?.isSome))
      (ExceptT.lift attempt : DecisionM (Except Rejection BodySelection))
  -- The reason of a failed call route, which the total of the line route after it reports.
  let mut callsReason? : Option String := none
  let selection ← match selection with
    | .ok selection => pure selection
    | .error rejection => do
      unless memberRoots.isEmpty do throwThe Rejection rejection
      -- C: a body with calls that no route selects, through the call route. The call route
      -- builds the inputs of the callees from `Evaluation.Checks` (`callsInputOf`), so a
      -- `filtered` input keeps the rejection of S.
      if filtered then throwThe Rejection rejection
      -- C: a root of the closure route, by `ClosureRoute.certifyClosure` or its rejection.
      if closureHeader then
        if let some (closureIndex, shape) := ClosureRoute.candidate? evaluation f then
          return ← ClosureRoute.certifyClosure spent f evaluation closureIndex shape recordE
            evaluationE (mkConst validName) (mkConst checksName) kernelHeartbeats rejection
      let some calleeIndex ← candidate? evaluation | return ← (CountedJoins.certify spent f
        recording evaluation inline recordE kernelHeartbeats rejection)
      let env ← getEnv
      let attempt : DecisionM Certified := certifyCalls spent f configName evaluation calleeIndex
        recordE evaluationE (mkConst validName) (mkConst checksName) kernelHeartbeats rejection
        closeResidual?
      -- A callee route body with holes keeps its rejection in G (`holeRejection?`), extended by the
      -- call route's reason, when the call route does not take it, also when the call route stops
      -- at a resource limit (the first line of its message).
      let calls : Except Rejection Certified ← if holeRejection?.isSome then
          (ExceptT.lift (tryCatchRuntimeEx (withCurrHeartbeats attempt.run) fun error => do
            let message := ((← error.toMessageData.toString).splitOn "\n").headD ""
            pure (Except.error
              { rejection with reason := s!"{rejection.reason}\n  calls: stopped: {message}" })) :
            DecisionM _)
        else tryCatchThe Rejection (Except.ok <$> attempt) fun callsRejection =>
          pure (Except.error callsRejection)
      let callsRejection ← match calls with
        | .ok certified => return certified
        | .error callsRejection => pure callsRejection
      if holeRejection?.isSome then
        setEnv env
        let some warmSelection := warmSelection? | throwThe Rejection callsRejection
        warmFailure.set (some callsRejection)
        pure warmSelection
      else
        -- The line route, which `lineAllowed` kept from S because the call route may take
        -- the body, or the join route with call `let`s, which S left to the call route at a body
        -- with a join point, when it takes the body; the call route's rejection otherwise, and as
        -- the rejection of every later phase (`certifyRecordedCosting`).
        if (← lineAllowed evaluation) && !hasJoinPoint f evaluation then
          throwThe Rejection callsRejection
        setEnv env
        let attempt : TermElabM (Except Rejection BodySelection) :=
          ExceptT.run (selectBody spent f recording object evaluation true)
        let .ok lineSelection ← (ExceptT.lift attempt : DecisionM (Except Rejection BodySelection))
          | throwThe Rejection callsRejection
        callsFailure.set (some callsRejection)
        -- `certifyCalls` extends the reason of S by the call route's, or starts with `calls: `.
        callsReason? := some <|
          match callsRejection.reason.dropPrefix? s!"{rejection.reason}\n  calls: " with
          | some rest => rest.toString
          | none => match callsRejection.reason.dropPrefix? "calls: " with
            | some rest => rest.toString
            | none => callsRejection.reason
        pure lineSelection
  let ⟨index, functionEvaluation, code, names, callee, line, fragment, objectFragment,
      fragmentText, papLine⟩ := selection
  -- A body outside the callee route that `selectBody` gives the join route with call `let`s goes
  -- to the join route with object `cases` on parameters at no claim when it calls a comparison of
  -- the contract registry or Nat arithmetic (`RouteFlags.callsJoin`).
  let fragmentText := if flags.callsJoin && fragmentText == "joinCalls" then "joinShaped"
    else fragmentText
  if !memberRoots.isEmpty && !(callee && line) then
    reject "S (selection)" "with_members requires every member on the contract module route"
  let declaration := functionEvaluation.declaration
  let parameters := declaration.params.toList
  -- The join route of `selectBody` (`Closing.Input.JoinsReady`).
  let joins := fragmentText == "joins"
  -- The join route with steps of `selectBody` (`Closing.Input.JoinStepsReady`).
  let joinSteps := fragmentText == "joinSteps"
  -- The join route with call `let`s of `selectBody` (`Closing.joinCallsBodyCheck`).
  let joinCalls := fragmentText == "joinCalls"
  -- The join route with object `cases` on parameters of `selectBody`
  -- (`Closing.Input.JoinShapedReady`).
  let joinShaped := fragmentText == "joinShaped"
  let joinShapedCalls := joinShaped && !flags.coveredJoinsCalls &&
    Verdict.joinShapedCalls code flags.coveredJoins?.isSome
  let fragmentE := Verdict.fragmentExpr fragment
  let objectFragmentE := Verdict.objectFragmentExpr objectFragment
  let closing := Verdict.inputClosing selection object joinDataHeader joinShapedCalls
    (Module.members? evaluation index).isSome shapedCandidate? wrapperCandidate?
  let inputName := ns ++ `input
  let inputE := mkConst inputName
  let inputEnv ← getEnv
  inPhase "S (selection)" do
    let definitions := mkApp (mkConst ``Evaluation.definitions) evaluationE
    let indexLt ← mkDecideProof (← mkLt (mkRawNatLit index) (← mkAppM ``List.length #[definitions]))
    let inputValue ← if filtered then do
        let checksType ← whnfR (← inferType (mkConst checksName))
        let (checksProp, definableProp) := (checksType.getArg! 0, checksType.getArg! 1)
        pure (mkAppN (mkConst ``Closing.Input.ofDefinedChecks)
          #[recordE, evaluationE, mkConst validName,
            mkApp3 (mkConst ``And.left) checksProp definableProp (mkConst checksName),
            mkApp3 (mkConst ``And.right) checksProp definableProp (mkConst checksName),
            mkRawNatLit index, indexLt])
      else pure (mkAppN (mkConst ``Closing.Input.ofChecks)
        #[recordE, evaluationE, mkConst (if inline then ``Bool.true else ``Bool.false),
          mkConst validName, mkConst checksName, mkRawNatLit index, indexLt])
    addDefinition inputName (mkConst ``Closing.Input) inputValue
      s!"The C definition of `{f}` in `{evaluationName}`{if filtered then
          " (the filtered input `Closing.Input.ofDefinedChecks`)" else ""}: the input of the \
        closing theorem `{closing}`."
  push (← StepCost.since mark "input" [inputName])
  mark ← Mark.now
  let readyName := ns ++ `ready
  -- The shape context of the join route with object `cases` on parameters.
  if joinShaped then Verdict.joinShapedShapes f ns flags.joinShaped? flags.joinFields
  let (readyType, readyValue, readyDoc, parts) := Verdict.readyClaim f ns selection object
    joinShapedCalls inputE evaluationBits evaluationBits_eq
  let readyAttempt : TermElabM (Except String KernelCost) := do
    try
      .ok <$> addTheorem readyName readyType readyValue readyDoc
    catch error => return .error (← error.toMessageData.toString)
  let kernel ← match ← readyAttempt with
    | .ok kernel => pure kernel
    | .error kernelError =>
        -- The covered route with reset blocks, in the environment before the input.
        if let some budget := if joinShaped then flags.coveredJoins? else none then
          setEnv inputEnv
          return ← CoveredJoinsRoute.certify spent f evaluation budget (flags.joinShaped?.getD [])
            recordE evaluationE (mkConst validName) (mkConst checksName) evaluationBits
            evaluationBits_eq kernelHeartbeats
            { phase := "S (selection)", reason := s!"joinShaped: {kernelError}" }
        let parts ← falseReadinessParts parts inputE
        if parts.isEmpty then
          reject "S (selection)" s!"the kernel rejects the readiness check: {kernelError}"
        else
          reject "S (selection)" s!"{fragmentText}: {"; ".intercalate parts}"
  kernelHeartbeats := kernelHeartbeats.push ("ready", kernel.heartbeats)
  push (← StepCost.since mark "ready" [readyName] kernel)
  mark ← Mark.now
  -- I
  let program := mkApp (mkConst ``Closing.Input.program) inputE
  let function := mkApp (mkConst ``Closing.Input.function) inputE
  let params := mkApp (mkConst ``Closing.Input.parameters) inputE
  let declarationValue := mkApp (mkConst ``Closing.Input.declaration) inputE
  let body := mkApp (mkConst ``Closing.Input.code) inputE
  let paramsName := ns ++ if callee || joinSteps || joinCalls || joinShaped then `declaration
    else `params
  let (programE, functionE, paramsE, codeE) ← inPhase "I (instantiation)" do
    addDefinition (ns ++ `program) (← inferType program) program
      s!"The CompCert program assembled from the C file of `{recordName}`, with the \
        checked composite environment of the header of `{configName}`."
    addDefinition (ns ++ `function) (← inferType function) function
      s!"The Clight function of the C definition of `{f}`."
    if callee || joinSteps || joinCalls || joinShaped then
      addDefinition paramsName (← inferType declarationValue) declarationValue
        s!"The impure LCNF declaration of `{f}`."
    else
      addDefinition paramsName (← inferType params) params
        s!"The parameters of the impure LCNF declaration of `{f}`."
    addDefinition (ns ++ `code) (← inferType body) body
      s!"The impure LCNF body of `{f}`."
    return (mkConst (ns ++ `program), mkConst (ns ++ `function), mkConst paramsName,
      mkConst (ns ++ `code))
  push (← StepCost.since mark "instantiation"
    [ns ++ `program, ns ++ `function, paramsName, ns ++ `code])
  mark ← Mark.now
  let refinesName := ns ++ `refines
  let returnsName := ns ++ `returns
  let mut returns? := none
  let mut returnsReason? : Option String := none
  let mut returnsKernel : KernelCost := {}
  let totalName := ns ++ `total
  let mut total? : Option Name := none
  let mut totalReason? : Option String := noTotal?
  -- The typed claim of the contract shaped route (`ContractShaped.typedClaim?`) or of the join
  -- route with object `cases` on parameters (`Verdict.joinTyped`), when stated.
  let mut routeTyped? : Option Name := none
  let mut totalScope? : Option TotalScope := none
  let mut totalKernel : KernelCost := {}
  let mut groundFallback? : Option String := none
  -- Whether the joined module route states `refines` (`JoinedModule.attempt?`), for M (below).
  let mut joinedTaken := false
  -- On the callee and line routes, the call targets include the functions of `lean.h` with a
  -- header row (`Calls.lineHeaders`), linked to the functions of the module or of the
  -- declaration (`f.certified.links`).
  let headers ← if callee || joinCalls || joinShapedCalls then
      inPhase "I (instantiation)" (Calls.lineHeaders evaluation index inputE)
    else pure []
  let linksName := ns ++ `links
  let (linksE, linkedE) ← inPhase "I (instantiation)" (Calls.headerLinks headers)
  unless headers.isEmpty do
    inPhase "I (instantiation)" <|
      addDefinition linksName (mkApp (mkConst ``List [0]) Calls.linkType) linksE
        s!"The functions of `lean.h` that the bodies of the C file of `{f}` call, with their \
          Clight functions in the lowered file, whose bodies are those of their rows of the \
          header table or of the narrow conversions (`Header.ExternLink`)."
  -- The module route (`Module.certify`), for a body of the line route with calls of other
  -- functions of the C file evaluated under `Config.lp64` (its members' inputs are; under the
  -- inline-closure header the shaped route takes the calls); the single-declaration route when it
  -- does not take the body. A body that calls itself and no other function of the C file is the
  -- module of its definition alone (`Module.callsItself`).
  let moduleCosts? ← match if memberRoots.isEmpty && callee && line && !inline && !filtered then
      Module.members? evaluation index (Module.callsItself evaluation index) else none with
    | none => pure none
    | some members =>
      let env ← getEnv
      let hooks : Module.Hooks :=
        { addDefinition := fun name type value doc => addDefinition name type value doc
          addTheorem := fun name type value doc =>
            (·.heartbeats) <$> addTheorem name type value doc }
      let context : Module.Context :=
        { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
          checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq,
          headerNames := (headers.map fun header => some header.row.function).toArray,
          headerTargets := fun program functions namesNodup =>
            headers.map (·.target program functions namesNodup),
          links? := if headers.isEmpty then none else
            some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE) }
      let attempt : TermElabM (Option (Array (Name × Nat))) := do
        try
          some <$> Module.certify hooks context
        catch _ =>
          setEnv env
          -- With a member whose body declares a join point, the joined module route with `f` of
          -- the line route (`JoinedModule.certify`).
          if members.any fun j => evaluation.definitions[j]?.any
              (hasJoinPoint ·.declaration.name evaluation) then
            Except.toOption <$> JoinedModule.attempt? hooks context (mkConst readyName) true
          else pure none
      (attempt : DecisionM _)
  if moduleCosts?.isNone then
    if let some reason := joinedRejection? then reject "G (residual)" reason
  -- The self tail module route (`SelfTail.certify`), for a body of the line route whose module
  -- (`Module.members?` with `alone`) has a self call in tail position (`SelfTail.moduleTailCalls`).
  -- Another body with a self call in tail position (`SelfTail.tailCalls`) gets the route's error
  -- (`SelfTail.rejection`) but on the shaped, contract or contract module route (`tailAlone`, or
  -- `tailModule` in a module of several definitions).
  let selfTailMembers := (Module.members? evaluation index true).getD [index]
  let selfTail := callee && line && SelfTail.tailCalls evaluation index
  let selfTailAttempt? ← if memberRoots.isEmpty && moduleCosts?.isNone && callee && line &&
      SelfTail.moduleTailCalls evaluation selfTailMembers && !inline && !filtered then
      some <$> (SelfTail.attempt
        { addDefinition := fun name type value doc => addDefinition name type value doc
          addTheorem := fun name type value doc =>
            (·.heartbeats) <$> addTheorem name type value doc }
        { f, evaluation, members := selfTailMembers,
          recordE, evaluationE, validE := mkConst validName,
          checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq,
          headerNames := (headers.map fun header => some header.row.function).toArray,
          headerTargets := fun program functions namesNodup =>
            headers.map (·.target program functions namesNodup),
          links? := if headers.isEmpty then none else
            some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE) } :
        DecisionM _)
    else pure none
  let moduleCosts? := moduleCosts? <|> selfTailAttempt?.bind Except.toOption
  if moduleCosts?.isNone && selfTail && !(shapedCandidate?.any fun candidate =>
      candidate.tailCode?.isSome || candidate.selfModule) && !coveredContract &&
      !(contractModule?.isSome && (ContractModule.tailAlone evaluation index ||
        ContractModule.tailModule evaluation index)) then
    reject "G (residual)" ((warmRejection? <|> taggedRejection?).getD
      s!"callee: {SelfTail.rejection f selfTailAttempt?}")
  -- The warm module route, then the counted read route (`CountedRead.certifyWarm`), for the
  -- members (`CountedRead.members?`) of a body of the line route or of the line route after partial
  -- applications, whose members read ground statics or closed terms through their once cells: one
  -- table of statics and once cells, from the caller worlds where they are placed and warm.
  let moduleCosts? ← match if memberRoots.isEmpty && moduleCosts?.isNone && callee && !inline && !filtered then
      CountedRead.members? evaluation index line papLine else none with
    | none => pure moduleCosts?
    | some members =>
      let env ← getEnv
      let hooks : Module.Hooks :=
        { addDefinition := fun name type value doc => addDefinition name type value doc
          addTheorem := fun name type value doc =>
            (·.heartbeats) <$> addTheorem name type value doc }
      let attempt : TermElabM (Option (Array (Name × Nat))) := do
        try
          some <$> CountedRead.certifyWarm hooks
            { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
              checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq,
              headerNames := (headers.map fun header => some header.row.function).toArray,
              headerTargets := fun program functions namesNodup =>
                headers.map (·.target program functions namesNodup),
              links? := if headers.isEmpty then none else
                some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE) }
            recording
        catch _ =>
          setEnv env
          pure none
      (attempt : DecisionM _)
  if moduleCosts?.isNone then
    if let some rejection ← warmFailure.get then throwThe Rejection rejection
    if let some reason := warmRejection? then reject "G (residual)" reason
  -- The contract module route (`ContractModule.certify`), for a candidate
  -- (`ContractModule.candidate`) of the line route that the module route does not take, with the
  -- module of the definition alone for a body that calls no other function of the C file and
  -- calls itself, fails the line test, or reads closed terms with comparisons only
  -- (`ContractModule.moduleAlone`). A candidate that the route does not take is rejected with the
  -- route's error, and `certifyRecordedCosting` decides it again without the route.
  let contractModuleAttempt? ← match if callee && line && moduleCosts?.isNone &&
      contractModule?.isSome && closeResidual?.isNone && !filtered && !object then
      Module.membersWithRoots? evaluation index memberRoots
        (ContractModule.moduleAlone evaluation index) else none with
    | none => pure none
    | some members =>
      -- Beside the call route's level-(3) claim at the dispatcher (`natDec`), the kernel checks
      -- the theorems of the route under the limit of the call route (`addCallsTheorem`): under
      -- the default limit, in `lake build`, it stops with deep recursion on `f.certified.body_ready`
      -- of the roots of tests/CertiLeanTest/Decide/NatDecDispatcher.lean.
      let hooks : Module.Hooks :=
        { addDefinition := fun name type value doc => addDefinition name type value doc
          addTheorem := fun name type value doc =>
            (·.heartbeats) <$> if natDec then addCallsTheorem name type value doc
              else addTheorem name type value doc }
      let moduleLinksE := if headers.isEmpty then mkApp (mkConst ``List.nil [0]) Calls.linkType
        else mkConst linksName
      let moduleLinkedE := if headers.isEmpty then Calls.externLinksNil
        else Calls.externLinked headers (mkConst linksName) linkedE
      -- At the once reads of the members (`ContractModule.moduleReads`).
      some <$> (ContractModule.attemptWithRoots memberRoots hooks
        (recorded := recording.internalized.declarations)
        { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
          checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq }
        inline headers moduleLinksE moduleLinkedE (ContractModule.moduleReads recording evaluation
          members) (arrayExternals? := some Verdict.arrayExternals) : DecisionM _)
  let contractModuleCosts? := contractModuleAttempt?.bind Except.toOption
  if !memberRoots.isEmpty && contractModuleCosts?.isNone then
    reject "I (instantiation)" (ContractModule.rejection contractModuleAttempt?
      "with_members: the contract module route did not certify all requested members")
  if let some reason := contractModuleRejection? then
    if contractModuleCosts?.isNone then
      reject "G (residual)" (ContractModule.rejection contractModuleAttempt? reason)
  if contractModuleHeader && contractModuleCosts?.isNone then
    reject "I (instantiation)" (ContractModule.rejection contractModuleAttempt? "contract module: \
      the route does not take the bodies of the module at the inline-closure header")
  -- The counted route (`Counted.certify?`), for a body with nonpersistent increments, on the
  -- module route for a body of the line route with calls of other functions of the C file.
  let counted? : Option Counted.Outcome ←
    if callee && moduleCosts?.isNone && contractModuleCosts?.isNone && closeResidual?.isNone &&
        !filtered && !runHeader && !coveredHeader then
      let headerNames := (headers.map fun header => some header.row.function).toArray
      let headerTargets := fun program functions namesNodup =>
        headers.map (·.target program functions namesNodup)
      let links? := if headers.isEmpty then none else
        some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE)
      (Counted.certify?
        { addDefinition := fun name type value doc => addDefinition name type value doc
          addTheorem := fun name type value doc =>
            (·.heartbeats) <$> addTheorem name type value doc }
        { f, line, papLine, inputE, programE, functionE, paramsE, codeE, readyName,
          bodyReadyName := ns ++ `body_ready, refinesName, headerNames, headerTargets, links?,
          header := countedHeader, scalar := EndToEnd.scalarParameters parameters,
          module? := if line && (!inline || countedHeader) then
              (Module.members? evaluation index countedHeader).map fun members =>
                { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
                  checksE := mkConst checksName, evaluationBits,
                  evaluationBitsEq := evaluationBits_eq, headerNames, headerTargets, links? }
            else none
          papTargetsE? := Counted.papTargetsE? evaluation evaluationE index,
          comparisons? := if line && inline && countedHeader then
              some fun names namesNodup => do
                let nodes ← JoinShaped.comparisonNodes evaluation inputE names
                let (selection, sliced) ← JoinShaped.comparisonSelection nodes
                  (mkApp (mkConst ``Closing.Input.program) inputE) namesNodup
                return (nodes, selection, sliced)
            else none } :
          DecisionM _)
    else pure none
  -- A body of the line route after partial applications is the closure or counted read route's.
  if papLine && moduleCosts?.isNone && counted?.isNone then
    reject "K (kernel evaluation)" "papLine: the closure route of the counted route \
      (`Counted.certifyClosure`) does not take the body, which is of the line route after \
      partial applications"
  -- The run-check route (`RunCheck.certify?`), for its candidate at the inline-closure header.
  let runHooks : Module.Hooks :=
    { addDefinition := fun name type value doc => addDefinition name type value doc
      addTheorem := fun name type value doc => (·.heartbeats) <$> addTheorem name type value doc }
  let runContext : RunCheck.Context :=
    { f, inputE, functionE, declarationE := paramsE, codeE, code, readyName, refinesName,
      statics := Statics.staticReads evaluation.functions code,
      reads := Once.onceReadsWithin recording evaluation.functions code,
      calls := runCalls evaluation,
      module? := (Module.members? evaluation index).map fun members =>
        { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
          checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq } }
  let runRoute (cases : Bool) : DecisionM (Option RunCheck.Outcome) :=
    (RunCheck.certify? runHooks runContext cases : DecisionM _)
  let run? : Option RunCheck.Outcome ←
    if runHeader && callee && line && moduleCosts?.isNone && contractModuleCosts?.isNone then
      runRoute false
    else pure none
  -- The covered route (`CoveredRoute.certify?`), for its candidate at the inline-closure header,
  -- under the recursion limit `recordingRecDepth`: under the default limit the elaboration of the
  -- claim of `fieldOfOwned` (tests/CertiLeanTest/Heap/OwnedCall/Certify.lean) stops.
  let covered? : Option CoveredRoute.Outcome ← if coveredHeader && callee && line then
      (withOptions (maxRecDepth.set · recordingRecDepth) (CoveredRoute.certify?
        ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
        { f, evaluation, members := selfTailMembers, recordE,
          evaluationE, validE := mkConst validName, checksE := mkConst checksName, evaluationBits,
          evaluationBitsEq := evaluationBits_eq } refinesName) : DecisionM _)
    else pure none
  -- The covered route for a wrapper of a member with reset blocks or join points
  -- (`CoveredJoinsWrapperRoute.certify?`), for its candidate at the inline-closure header.
  let covered? : Option CoveredRoute.Outcome ←
    if let (none, some (claims, budget)) := (covered?, flags.joinsWrapper?) then
      if run?.isNone && callee && line then
        (withOptions (maxRecDepth.set · recordingRecDepth) (CoveredJoinsWrapperRoute.certify?
          ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
          { f, evaluation, members := (Module.members? evaluation index).getD [index], recordE,
            evaluationE, validE := mkConst validName, checksE := mkConst checksName,
            evaluationBits, evaluationBitsEq := evaluationBits_eq } refinesName claims budget) :
          DecisionM _)
      else pure none
    else pure covered?
  let covered? ← if covered?.isNone && run?.isNone && coveredRead && callee && line then
      (withOptions (maxRecDepth.set · recordingRecDepth) (CoveredReadRoute.certify?
        ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
        { f, evaluation, members := (Module.members? evaluation index true).getD [index], recordE,
          evaluationE, validE := mkConst validName, checksE := mkConst checksName, evaluationBits,
          evaluationBitsEq := evaluationBits_eq } refinesName) : DecisionM _)
    else pure covered?
  -- The shaped route (`Shaped.certify?`), for a candidate (`Shaped.candidate?`); a candidate it
  -- does not take is rejected, and `certifyRecordedCosting` decides it again under `Config.lp64`.
  -- The environment before the shaped route, for the run-check route below.
  let shapedEnv ← getEnv
  let shaped? : Option Shaped.Outcome ← match shapedCandidate? with
    | some candidate =>
      if callee && moduleCosts?.isNone && contractModuleCosts?.isNone && counted?.isNone then
        let hooks : Module.Hooks :=
          { addDefinition := fun name type value doc => addDefinition name type value doc
            addTheorem := fun name type value doc =>
              (·.heartbeats) <$> addTheorem name type value doc }
        -- With counted members, their claims and calls (`CountedMembers.route?`); the
        -- environment before them, for a body that the route then does not take.
        let routeEnv ← getEnv
        let memberRoute? ← if candidate.countedMembers then (CountedMembers.route? hooks
            { f, evaluation, members := (Module.members? evaluation index).getD [], recordE,
              evaluationE, validE := mkConst validName, checksE := mkConst checksName,
              evaluationBits, evaluationBitsEq := evaluationBits_eq } inputE : DecisionM _)
          else pure none
        -- On the module route, the callees of `f` (`Module.shapedMembers`), with the header
        -- targets and links of the C file.
        let module? := if candidate.countedMembers then none else (Module.members? evaluation
          index candidate.selfModule).map fun members inputE inlineE shaped =>
          Module.shapedMembers hooks
            { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
              checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq,
              headerNames := (headers.map fun header => some header.row.function).toArray,
              headerTargets := fun program functions namesNodup =>
                headers.map (·.target program functions namesNodup),
              links? := if headers.isEmpty then none else
                some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE) }
            inputE inlineE shaped
        let outcome? ← if candidate.countedMembers && memberRoute?.isNone then pure none else
          (ShapedTable.certify? hooks
          { f, line, candidate, inputE, functionE, declarationE := paramsE, codeE, readyName,
            refinesName, module?, memberRoute?,
            headerNames := (headers.map fun header => some header.row.function).toArray,
            headerTargets := fun program functions namesNodup =>
              headers.map (·.target program functions namesNodup),
            links? := if headers.isEmpty then none else
              some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE) } :
          DecisionM _)
        if outcome?.isNone then setEnv routeEnv
        pure outcome?
      else pure none
    | none => pure none
  let shaped? ← if shaped?.isSome || counted?.isSome || run?.isSome || covered?.isSome ||
      contractModuleCosts?.isSome || !(callee && line) then pure shaped? else
    (Wrapper.certify? ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
      wrapperCandidate? { f, evaluation, members := [index], recordE, evaluationE,
                          validE := mkConst validName, checksE := mkConst checksName,
                          evaluationBits, evaluationBitsEq := evaluationBits_eq } : DecisionM _)
  -- The covered route for a body that begins with object `cases` (`CoveredRoute.takesCases`),
  -- when the routes above do not take it: the shaped, counted and run-check candidates among them.
  let covered? ← if covered?.isNone && shaped?.isNone && counted?.isNone && run?.isNone &&
      moduleCosts?.isNone && contractModuleCosts?.isNone && callee && line &&
      CoveredRoute.takesCases evaluation index then
      (withOptions (maxRecDepth.set · recordingRecDepth) (CoveredRoute.certify?
        ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
        { f, evaluation, members := (Module.members? evaluation index true).getD [index], recordE,
          evaluationE, validE := mkConst validName,
          checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq }
        refinesName (cases := true)) : DecisionM _)
    else pure covered?
  -- The run-check route for a body of object `cases` (`RunCheck.certify?` with `cases`) that the
  -- routes above do not take: with `runCases`, in the environment before the shaped route
  -- (without the declarations of a shaped attempt); without it, `runCasesSeen` is set.
  let runCasesCandidate ← if run?.isNone && shaped?.isNone && covered?.isNone &&
      counted?.isNone && callee && line && moduleCosts?.isNone && contractModuleCosts?.isNone &&
      code matches .cases .. then runCandidateWith true
    else pure false
  if runCasesCandidate && !runCases then runCasesSeen.set true
  let run? ← if runCasesCandidate && runCases then (do setEnv shapedEnv; runRoute true)
    else pure run?
  -- The tagged call route (`TaggedCall.certify?`) for a body that begins with a call of a member
  -- of its module whose body begins with object `cases`, which the routes above do not take: with
  -- `runCases`, in the environment before the shaped route; without it, `runCasesSeen` is set.
  let taggedCallCandidate := run?.isNone && shaped?.isNone && covered?.isNone &&
    counted?.isNone && callee && line && moduleCosts?.isNone && contractModuleCosts?.isNone &&
    TaggedCall.candidate evaluation index code
  if taggedCallCandidate && !runCases then runCasesSeen.set true
  let taggedRun? ← if taggedCallCandidate && runCases then (do
      setEnv shapedEnv; (TaggedCall.certify? runHooks runContext : DecisionM _))
    else pure none
  let run? := taggedRun? <|> run?
  if let some reason := taggedRejection? then
    if run?.isNone && moduleCosts?.isNone && contractModuleCosts?.isNone && counted?.isNone &&
        covered?.isNone && shaped?.isNone then
      reject "G (residual)" reason
  if (shapedCandidate?.isSome || wrapperCandidate?.isSome) && shaped?.isNone && covered?.isNone &&
      run?.isNone then
    reject "I (instantiation)" "shaped: the kernel rejects the shaped validator on the body"
  -- A body evaluated under the inline-closure header for the counted route that neither the route
  -- nor the covered route takes is rejected, and `certifyRecordedCosting` decides it again under
  -- `Config.lp64`.
  if countedHeader && counted?.isNone && covered?.isNone && taggedRun?.isNone then
    reject "I (instantiation)" "counted: the kernel rejects the counted validator on the bodies \
      of the module at the inline-closure header"
  -- So is a candidate of the run-check route that the route does not take.
  if runHeader && run?.isNone && covered?.isNone then
    reject "I (instantiation)" "run check: the kernel rejects the run check on the body at the \
      inline-closure header"
  if (coveredHeader || coveredCases) && covered?.isNone then
    reject "I (instantiation)" "covered: the kernel rejects the covered check on the bodies of \
      the module at the inline-closure header"
  -- The array module route (`ArrayModule.certify`), for a module of several declarations of the
  -- line route whose bodies call the operations of `Source.Model.ArrayOp`
  -- (`ArrayModule.candidate`), when no route above takes the body; at the inline-closure header
  -- when `arrayModuleHeader` holds; at header rows over the function map linked with them. The
  -- kernel checks its theorems under the limit `recordingRecDepth`.
  let arrayModuleCosts? ← match if callee && line && (!inline || arrayModuleHeader) && !filtered &&
      moduleCosts?.isNone && contractModuleCosts?.isNone && counted?.isNone && run?.isNone &&
      covered?.isNone && shaped?.isNone then
      Module.members? evaluation index (Module.callsItself evaluation index) else none with
    | some members =>
      if ArrayModule.candidate evaluation members then
        let env ← getEnv
        let hooks : Module.Hooks :=
          { addDefinition := fun name type value doc => addDefinition name type value doc
            addTheorem := fun name type value doc =>
              (·.heartbeats) <$> addTheorem name type value doc }
        let attempt : TermElabM (Option (Array (Name × Nat) × Bool × String × Bool)) := do
          tryFresh (some <$> withOptions (maxRecDepth.set · recordingRecDepth)
              (ArrayModule.certify hooks (ArrayModule.withHeaders
                { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
                  checksE := mkConst checksName, evaluationBits,
                  evaluationBitsEq := evaluationBits_eq } headers linksName linkedE)
                arrayModuleHeader recording.internalized.declarations)) fun error => do
            setEnv env
            trace[Meta.debug] "the array module route: {error.toMessageData}"
            pure none
        (attempt : DecisionM _)
      else pure none
    | none => pure none
  if let some costs := moduleCosts? then
    kernelHeartbeats := kernelHeartbeats ++ costs.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "module" (costs.toList.map (·.1))
      { heartbeats := costs.foldl (· + ·.2) 0 })
    mark ← Mark.now
  else if let some costs := contractModuleCosts? then
    -- The contract module route: `ContractModuleCallRefines`, claim level 1 under the contract
    -- scope (the fragment `contract`).
    kernelHeartbeats := kernelHeartbeats ++ costs.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "contract module" (costs.toList.map (·.1))
      { heartbeats := costs.foldl (· + ·.2) 0 })
    mark ← Mark.now
    contractRoute := true
    if totalReason?.isNone then
      totalReason? := some <|
        ContractModule.totalReason (← getEnv) ns refinesName
  else if let some outcome := counted? then
    kernelHeartbeats := kernelHeartbeats ++ outcome.theorems.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "counted" (outcome.theorems.toList.map (·.1))
      { heartbeats := outcome.theorems.foldl (· + ·.2) 0 })
    mark ← Mark.now
    totalReason? := some s!"the counted route states no total; \
      {Counted.countedName refinesName outcome.theorems} has the premise {outcome.premise}"
  else if let some outcome := run? then
    kernelHeartbeats := kernelHeartbeats ++ outcome.theorems.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "run check" (outcome.theorems.toList.map (·.1))
      { heartbeats := outcome.theorems.foldl (· + ·.2) 0 })
    mark ← Mark.now
    totalReason? := some s!"the run-check route states no total; {refinesName} has the \
      premise {RunCheck.premise outcome.headroom outcome.statics outcome.onces outcome.tagged}"
  else if let some outcome := covered? then
    kernelHeartbeats := kernelHeartbeats ++ outcome.theorems.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "covered" (outcome.theorems.toList.map (·.1))
      { heartbeats := outcome.theorems.foldl (· + ·.2) 0 })
    mark ← Mark.now
    totalReason? := some s!"the covered route states no total; {refinesName} has the premise \
      {outcome.premise}"
  else if let some outcome := shaped? then
    kernelHeartbeats := kernelHeartbeats ++ outcome.theorems.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "shaped" (outcome.theorems.toList.map (·.1))
      { heartbeats := outcome.theorems.foldl (· + ·.2) 0 })
    mark ← Mark.now
    totalReason? := some (outcome.totalReason refinesName)
  else if let some (costs, countedModule, note, staticModule) := arrayModuleCosts? then
    -- The array module route: `ArrayModuleCallRefines`, or `CountedArrayModuleCallRefines` when
    -- it is counted, claim level 1 with no `total` (the fragment `array`).
    kernelHeartbeats := kernelHeartbeats ++ costs.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "array module" (costs.toList.map (·.1))
      { heartbeats := costs.foldl (· + ·.2) 0 })
    mark ← Mark.now
    arrayRoute := true
    totalReason? := some s!"the array module route{if arrayModuleHeader then
        " at the inline-closure header" else ""} states no total; {refinesName} holds at the \
      source model with the `Array` calls under the calls of the module{if countedModule &&
          staticModule then
        s!", the array tie and the counts (`EndToEnd.CountedArrayStaticModuleCallRefines`), with \
          the premise that the caller world places the statics {ns ++ `statics} \
          (StaticValues.PlacedAt)"
        else if countedModule then
        s!", the array tie and the counts (`EndToEnd.{if arrayModuleHeader then "Header" else ""}\
          CountedArrayModuleCallRefines`)"
        else if staticModule then s!" and the array tie (`EndToEnd.ArrayStaticModuleCallRefines`), \
          with the premise that the caller world places the statics {ns ++ `statics} \
          (StaticValues.PlacedAt)"
        else s!" and the array tie (`EndToEnd.{if arrayModuleHeader then "Header" else ""}\
          ArrayModuleCallRefines`)"}, whose `Array.push` steps only in place (count one, \
      size < capacity){note}"
  else if callee then
    let bodyReadyName := ns ++ `body_ready
    let declarations ← inPhase "I (instantiation)" <|
      mkListLit (← inferType paramsE) [paramsE]
    let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) programE
    let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarations
    let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
      (mkConst ``CertiLean.Source.Model.prims) globalsE
    -- The header targets (`headers`) are linked to the declaration's function.
    let functionsE := if headers.isEmpty then mkApp (mkConst ``Closing.Input.functions) inputE
      else mkApp2 (mkConst ``Closing.Input.linkedFunctions) inputE (mkConst linksName)
    let calleeE ← Module.generatedCalleeE line inputE (mkConst readyName) programE runtimeE
    -- At a filtered input, the profile at the header of its certificate (`Module.profileAtInput`).
    let profileE ← Module.profileAtInput inputE
      (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.dispatcher)
        programE globalsE)
    let namesNodupE ← inPhase "I (instantiation)" do
      mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
        #[none, none, none, none, none, none, none, none,
          mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    let moduleE := mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.ofTargets)
      programE functionsE
      (← mkListLit (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget) programE
          functionsE) (headers.map (·.target programE functionsE namesNodupE)))
    -- The ground and once routes take the header targets at the function map of the links alone
    -- (`Statics.HeaderCalls`), as `Closing.Input.CalleeEntryReady.groundLinkedCallRefines` and
    -- `onceCellsLinkedCallRefines` state their claims.
    let headerCalls? : Option Statics.HeaderCalls ← if headers.isEmpty then pure none else
      inPhase "I (instantiation)" do
        let linkedFunctionsE ← Statics.linkedFunctionsExpr (mkConst linksName)
        pure (some { links := mkConst linksName,
                     linked := Calls.externLinked headers (mkConst linksName) linkedE,
                     functions := linkedFunctionsE,
                     targets := headers.map (·.target programE linkedFunctionsE namesNodupE),
                     names := (headers.map fun header => some header.row.function).toArray })
    let context : Body.SearchContext :=
      { profile := profileE, module := moduleE, P := declarations, callee := calleeE,
        targetNames := (headers.map fun header => some header.row.function).toArray,
        checkNodes := false }
    let (witness, holes) ← inPhase "I (instantiation)" ((Body.search context codeE).run #[])
    let readyOf (hole : Expr) : TermElabM Expr :=
      mkAppM ``CompCert.V318.Concrete.Runtime.CalleeBodyReady
        #[mkApp (mkConst ``Closing.Input.programCertificate) inputE, programE, runtimeE,
          mkConst ``EndToEnd.dispatcherIds, declarations, primitivesE, functionsE, calleeE, hole]
    let holesName := ns ++ `holes
    let residualName := ns ++ `residual
    let codeType := mkApp (mkConst ``Code) (mkConst ``Purity.impure)
    -- G: `f.certified.holes`, the bodies under the holes `holes` of the witness, and the residual
    -- `f.certified.residual` over them, whose statement is the result. Both ways of certifying the
    -- body state them, so that with no hole `certilean f by tac` and `certilean f`
    -- add the same declarations.
    let addResidual := Verdict.addResidual holesName codeType ns f readyOf residualName
    let attempt := Verdict.bodyAttempt holes closeResidual? witness profileE moduleE declarations
        calleeE codeE inputE programE runtimeE primitivesE functionsE bodyReadyName ns f
    -- The contract route: the links of its header rows, then the selection of its comparisons,
    -- of its `ofNat` functions and of its `ofInt` functions with their identifiers
    -- (`Closing.ContractSelection`) and its slices (`ContractSelection.Slices`), then the
    -- selection of `lean_nat_to_int`, its identifiers and its slice (`Calls.natToIntSelection`),
    -- in the order of the premises of the claim theorem.
    let mut contractSlices? : Option (Expr × Array Expr) := none
    -- Whether the contract route calls the lowered `lean_nat_to_int` (`Calls.natToIntNode?`).
    let mut contractNatToInt := false
    -- Whether the contract route calls the lowered `lean_nat_add` or `lean_nat_sub`
    -- (`Calls.natArithNode?`): its claim is `EndToEnd.NatArithCallRefines`, or
    -- `EndToEnd.HeaderNatArithCallRefines` at the inline-closure header.
    let mut contractNatArith := false
    -- Whether the contract route calls the lowered `lean_int_neg`, `lean_int_add`, `lean_int_sub`
    -- or `lean_int_mul` (`Calls.intArithNode?`): its claim is `EndToEnd.IntArithCallRefines`, or
    -- `EndToEnd.HeaderIntArithCallRefines` at the inline-closure header.
    let mut contractIntArith := false
    -- Whether the contract route takes the body with its count steps
    -- (`ContractHeader.countedLine`): its claim is `EndToEnd.CountedContractCallRefines`, or
    -- `EndToEnd.CountedNatArithCallRefines` with the Nat arithmetic, or
    -- `EndToEnd.CountedIntArithCallRefines` with the `Int` arithmetic.
    let mut contractCounted := false
    -- With `Int.natAbs` calls (`Calls.callsNatAbs`): `EndToEnd.CountedNatAbsCallRefines`.
    let mut contractNatAbs := false
    -- Whether the contract route takes the body with its own body check: its claim is that of
    -- `Verdict.coveredRefines`.
    let mut contractCovered := false
    -- The table `f.certified.cells` of the contract route at once reads and the closed terms read
    -- (`Tactic.Certify.ContractOnce`).
    let mut contractCells? : Option (Expr × List Name) := none
    -- The reason for no `total` of a shaped body that the contract route takes with its own body
    -- check at once reads or ground statics (`ContractShaped.warmRefines`, `Verdict.warmReason?`).
    let mut contractWarmReason? : Option String := none
    -- The proof of `ArrayCallees.Externals` of the array route.
    let mut arrayExternals? : Option Expr := none
    -- Links, selection arguments, externals of `Verdict.contractArrayAttempt` (fragment `array`).
    let mut contractArray? : Option (Expr × Array Expr × Expr) := none
    -- The proof of `NatExternal.Externals` of the array route with `nat`.
    let mut natExternals? : Option Expr := none
    -- Whether the claim of the array route is counted (`EndToEnd.CountedArrayCallRefines`).
    let mut arrayCounted := false
    let entryReadyE := mkApp2 (mkConst (if line then
        ``Closing.Input.LineCalleeReady.toCalleeEntryReady
      else ``Closing.Input.CalleeReady.toCalleeEntryReady)) inputE (mkConst readyName)
    let calleeBodyE := mkApp2 (mkConst (if line then ``Closing.Input.LineCalleeReady.calleeBody
      else ``Closing.Input.CalleeReady.calleeBody)) inputE (mkConst readyName)
    let kernel ← match ← attempt with
      | .ok kernel =>
          -- The witness has no hole: the same holes and residual as with a closing tactic.
          discard <| inPhase "G (residual)" (addResidual #[] (toString (Body.witnessFormat witness)))
          pure kernel
      | .error kernelError =>
          let checkedContext := { context with checkNodes := true }
          let (checkedWitness, checkedHoles) ←
            inPhase "I (instantiation)" ((Body.search checkedContext codeE).run #[])
          -- The contract route: every hole calls a
          -- comparison of the registry (`Contract.contractCallee?`), the lowered file defines
          -- its `dec` wrapper, and the body passes `ContractLine.check`. The body is then
          -- searched again under `BodyProfile.contract` over
          -- `Closing.Input.contractFunctionsTied` with the comparisons as call targets, at every
          -- entry world and entry heap, and `refines` states `ContractCallRefines` (level 1 under
          -- the contract scope), at `ContractLine.check []`. When a hole calls `Int.ofNat` and the
          -- lowered file defines `lean_nat_to_int` (`Calls.natToIntNode?`), its calls are call
          -- targets too (`contractFunctionsTied` at `intSelected := true`). At once reads
          -- (`cellReads` below) the search has their once targets, at the cells `f.certified.cells`
          -- (`ContractOnce.bodyReady`), and `refines` states `ContractOnceCallRefines`.
          -- The ground route: the body reads ground statics; `f.certified.statics` adds the closed
          -- terms their fields name (`Verdict.closedReads`); `refines` states `GroundCallRefines`.
          let statics := Verdict.closedReads evaluation recording code
          let ground := Verdict.ground ns statics f inputE programE runtimeE declarations
              primitivesE calleeE profileE codeE headerCalls? addResidual bodyReadyName filtered
          -- The ground and once routes are tried at a body with header calls too: they search it
          -- with the header targets at the function map of the links (`headerCalls?`).
          let ground? ← if closeResidual?.isNone && !statics.isEmpty then
              ground else pure none
          -- The once route: the body reads closed terms through their once cells at any `let`
          -- (`Once.onceReadsWithin`), it has no hole at the table `f.certified.cells` of these
          -- cells with no static, and `refines` states `OnceCallRefines` under the premise
          -- `OnceStatics.Warm` of the caller world, with the calls of the header links closed at a
          -- body with header calls. A body that also reads ground statics has no hole at the
          -- statics `f.certified.statics` and the cells, and `refines` states `WarmCallRefines`
          -- under the premises `StaticValues.Placed` (`StaticValues.PlacedAt` at a static of a
          -- scalar IR type) and `OnceStatics.Warm`. When the kernel
          -- rejects its body or its claim, the body keeps its rejection before K
          -- (`onceRejection?`). At a body without ground statics whose once reads are scalar
          -- once reads at its head (`Once.headReads`), it also states `refines_cold`,
          -- `OnceColdCallRefines` under the premise `OnceInitRefines` of each initializer
          -- (`Once.refinesColdClaim`), with the header links of the body, when the kernel accepts
          -- it within the heartbeats left, and keeps the warm claim alone otherwise, with the error
          -- of a failed attempt in the reason (`Once.tryCold`); a body with a once read after its
          -- head keeps the warm claim alone. A body with ground statics, header calls or both
          -- that has nonpersistent increments (`Counted.codeCountedIncs`), and every body at the
          -- inline-closure header (`onceHeader`), is certified at `counted = true`, at its ground
          -- statics and header links too, and its
          -- claim is `WarmCountedRefines`, under `StaticValues.PlacedAt` and `CountsReady 0` of
          -- the caller world too, with no cold claim. Its kernel checks run under the recursion
          -- limit `recordingRecDepth`, as the steps of K (`inKernel`).
          let once := Verdict.once recording evaluation code statics ns f onceHeader inputE
              entryReadyE calleeBodyE programE globalsE runtimeE profileE calleeE declarations
              primitivesE codeE headerCalls? addResidual bodyReadyName filtered functionE paramsE
              refinesName (Once.addNoPremiseClaim spent configName evaluation recordE
                evaluationE (mkConst validName) (mkConst checksName) ns f)
          let once? ← if ground?.isNone && closeResidual?.isNone then once else pure none
          let holes := checkedWitness.holes code
          -- The contract route at once reads (`Tactic.Certify.ContractOnce`): the once reads of a
          -- body without ground statics that the once route does not take, whose once targets the
          -- contract route searches the body with; the holes at them (`ContractOnce.readsCell`)
          -- are no holes of the contract route, at the inline-closure header too
          -- (`HeaderContractOnceCallRefines`, `HeaderIntArithOnceCallRefines`).
          let cellReads := if !statics.isEmpty || once?.isSome then []
            else Once.onceReadsWithin recording evaluation.functions code
          let cellIntArith := !cellReads.isEmpty &&
            CertiLean.EmitC.IntArithClight.Kind.all.any (Calls.callsIntArith · code)
          -- At the inline-closure header the profile of the route takes the projections that the
          -- search with node checks leaves holes at (`BodyProfile.headerContract`).
          let contractHoles := holes.filter fun hole => !ContractOnce.readsCell cellReads hole &&
            !(contractHeader && !cellReads.isEmpty && match hole with
              | .let declaration _ => (declaration.value matches .oproj ..)
              | _ => false)
          -- A body whose rejection before K the once route keeps (`onceRejection?`) keeps it here,
          -- unless its other holes call comparisons of the registry, `Int.ofNat` or the `Int`
          -- arithmetic and it passes `ContractLine.check` or the contract route with its own body
          -- check may take it (`coveredContract`): it is then tried on the contract route at once
          -- reads, and keeps the rejection when that route does not take it. The search
          -- with node checks leaves the hole of a body that calls the `Int` arithmetic after a once
          -- read at the read (`cellIntArith`): such a body is tried too, and so is a body at the
          -- inline-closure header whose only holes are its once reads and projections.
          let keptOnce? := if once?.isNone then onceRejection? else none
          if let some reason := keptOnce? then
            unless !cellReads.isEmpty &&
                (!contractHoles.isEmpty || cellIntArith || contractHeader) &&
                closeResidual?.isNone &&
                contractHoles.all (fun hole =>
                  (Contract.contractCallee? hole <|> Calls.natToIntCallee? hole).isSome ||
                    (Calls.intArithCall? hole).any (·.1.builds)) &&
                (CompCert.V318.Concrete.Runtime.ContractLine.check [] [declaration] code ||
                  coveredContract) do
              reject "G (residual)" reason
          let natToInt? ← tryCatchThe Rejection
            (if closeResidual?.isNone && !checkedHoles.isEmpty then
              inPhase "I (instantiation)"
                (Calls.natToIntNode? evaluation inputE programE namesNodupE inline)
            else pure none)
            fun rejection => match keptOnce? with
              | some reason => reject "G (residual)" reason
              | none => throwThe Rejection rejection
          let natToIntNode? := if Verdict.callsNatToInt code then natToInt? else none
          -- The kinds of the Nat arithmetic of `lean.h` that the holes or the body call (a hole
          -- at a comparison leaves the arms of its `cases` unsearched), with the lowered
          -- functions and slices (`Calls.natArithNode?`), without once reads. `Nat.mod` may
          -- return its first argument after one more reference, so it is a kind only on the
          -- contract route with count steps (`modCounted`).
          let modCounted := !contractHeader && cellReads.isEmpty &&
            CompCert.V318.Concrete.Runtime.ContractLine.checkCounted [] [declaration] code
          let natArithKinds := CertiLean.EmitC.NatArithClight.Kind.all.filter fun kind =>
            (holes.any (fun hole => (Calls.natArithCall? hole).any (·.1 == kind)) ||
              Calls.callsNatArith kind code) &&
            (kind != .mod || modCounted)
          let natArithNodes ← if closeResidual?.isNone && !checkedHoles.isEmpty &&
              cellReads.isEmpty then
              inPhase "I (instantiation)" (natArithKinds.filterMapM
                fun kind => Calls.natArithNode? evaluation inputE namesNodupE inline kind)
            else pure []
          -- The kinds of the `Int` arithmetic that the holes call, or at the inline-closure
          -- header, at once reads or with a hole at a callee of the registry
          -- (`Contract.contractCallee?`, whose arms the search leaves unsearched) the body, with
          -- the lowered functions and slices (`Calls.intArithNode?`), without Nat arithmetic: the
          -- claim has the contracts of one of the families. At once reads the claim is
          -- `EndToEnd.IntArithOnceCallRefines` (`ContractOnce.refinesClaim`).
          let comparisonHole := holes.any fun hole => (Contract.contractCallee? hole).isSome
          let intArithKinds := CertiLean.EmitC.IntArithClight.Kind.all.filter fun kind =>
            (holes.any (fun hole => (Calls.intArithCall? hole).any (·.1 == kind)) ||
              ((contractHeader || cellIntArith || comparisonHole) &&
                Calls.callsIntArith kind code)) &&
            (kind.builds || modCounted)
          let intArithNodes ← if closeResidual?.isNone && !checkedHoles.isEmpty &&
              natArithNodes.isEmpty then
              inPhase "I (instantiation)" (intArithKinds.filterMapM
                fun kind => Calls.intArithNode? evaluation inputE namesNodupE inline kind)
            else pure []
          -- The contract route with count steps (`ContractHeader.countedLine`): at the LP64
          -- header, without once reads, with `Int.ofNat`, the Nat arithmetic or the `Int`
          -- arithmetic or without them, the increments of a body that passes
          -- `ContractLine.checkCounted` are no holes of the contract route. A body that calls
          -- `Nat.mod`, or a remainder of the `Int` arithmetic, or `Int.natAbs` without Nat
          -- arithmetic at the LP64 header, takes it as well.
          let intRemainder := intArithNodes.any (!·.kind.builds)
          let natAbs := modCounted && !inline && natArithNodes.isEmpty && Calls.callsNatAbs holes
          let countedLine := !contractHeader && cellReads.isEmpty &&
            (ContractHeader.countedLine declaration code ||
              natArithNodes.any (·.kind == .mod) || intRemainder || natAbs)
          let contractHoles := if countedLine then
              contractHoles.filter (!ContractHeader.countStep ·)
            else contractHoles
          let holeCallees := contractHoles.mapM fun hole => Contract.contractCallee? hole <|>
            (if natToIntNode?.isSome then Calls.natToIntCallee? hole else none) <|>
            ((Calls.natArithCall? hole).filter fun call =>
              natArithNodes.any (·.kind == call.1)).map (·.2) <|>
            ((Calls.intArithCall? hole).filter fun call =>
              intArithNodes.any (·.kind == call.1)).map (·.2) <|>
            (if natAbs then Calls.natAbsCallee? hole else none)
          -- G: the residual of the body validator, or its proof by the closing tactic.
          let residualPath := Verdict.residualPath checkedHoles closeResidual? kernelError
              addResidual checkedWitness code names leftHoleReason? f residualName profileE moduleE
              declarations calleeE codeE holesName readyOf bodyReadyName ns
          -- The array route: every hole is a `let` of a call of `Array.mkEmpty`,
          -- `Array.emptyWithCapacity`, `Array.push`, `Array.size`, `String.utf8ByteSize`,
          -- `String.decEq` or `String.Pos.Raw.get` (`arrayRouteHole`), the body has no once read
          -- and no header row together with ground statics (`Verdict.arrayAttempt`; at header
          -- rows over the linked function map), passes `ContractLine.check` and
          -- is searched again with node checks under `BodyProfile.array` at every ghost, without
          -- hole, and the definitions of the program at the C names of the operations are the
          -- externals of the table (`ArrayCallees.Externals`, by kernel reduction of each):
          -- `refines` states `ArrayCallRefines`
          -- (`Closing.Input.CalleeEntryReady.arrayCallRefines`). A body of the route that it does
          -- not take is rejected in G with the reason; another keeps the residual of the body
          -- validator. A body with increments that passes `ContractLine.checkCounted`
          -- (`countedLine`), whose holes call the operations or increment, or whose program
          -- defines an owned read (`ArrayCall.OwnedDefined`), is searched at
          -- `counted = true` (`BodyModule.validateAt`), and `refines` states
          -- `CountedArrayCallRefines` (`Closing.Input.CalleeEntryReady.countedArrayCallRefines`).
          -- At the inline-closure header (`arrayHeader`) under `BodyProfile.headerArray`.
          let arrayAttempt := Verdict.arrayAttempt closeResidual? checkedHoles headers evaluation
              recording cellReads contractHeader holes countedLine declaration code inputE programE
              entryReadyE calleeBodyE globalsE namesNodupE context codeE names moduleE declarations
              primitivesE functionsE addResidual bodyReadyName ns f filtered arrayHeader
          let contractArrayTry := Verdict.contractArrayAttempt closeResidual? checkedHoles headers
              statics cellReads contractHeader arrayHeader holes countedLine coveredContract
              declaration code programE evaluation inputE inline namesNodupE natArithNodes
              linksName ns f entryReadyE calleeBodyE addResidual bodyReadyName globalsE
              declarations primitivesE codeE filtered
          -- The array route with `nat` (`Verdict.arrayAttempt`): the holes are calls of the
          -- exported `Nat` runtime functions (`natRouteHole`); `refines` states `NatCallRefines`.
          let natAttempt := Verdict.arrayAttempt closeResidual? checkedHoles headers evaluation
              recording cellReads contractHeader holes countedLine declaration code inputE programE
              entryReadyE calleeBodyE globalsE namesNodupE context codeE names moduleE declarations
              primitivesE functionsE addResidual bodyReadyName ns f filtered (nat := true)
          if let some (staticsE, kernel) := ground? then
            groundStatics? := some (staticsE, statics, headerCalls?)
            pure kernel
          else if let some (names, kernel, claimKernel, cold, staticsName?, counted) := once? then
            onceRead? := some (names, claimKernel, cold, staticsName?, counted)
            pure kernel
          else if closeResidual?.isNone && !checkedHoles.isEmpty &&
              (cellReads.isEmpty || !contractHoles.isEmpty || !intArithNodes.isEmpty ||
                contractHeader) &&
              (contractHeader || holeCallees.isSome) &&
              (CompCert.V318.Concrete.Runtime.ContractLine.check [] [declaration] code ||
                countedLine || coveredContract) then
            -- A body taken at once reads or for its constructors or persistent increments
            -- (`ContractOnce.heapShapes`) keeps the residual of the body validator when the route
            -- does not take it, as before the route took such bodies.
            let newShapes := !cellReads.isEmpty || ContractOnce.heapShapes code || countedLine ||
              coveredContract
            let envBefore ← getEnv
            let contractAttempt := Verdict.contractAttempt natToIntNode? programE evaluation inputE
                inline namesNodupE natArithNodes intArithNodes headers linksName countedLine
                cellReads ns f coveredContract entryReadyE calleeBodyE code addResidual
                bodyReadyName contractHeader globalsE declarations primitivesE codeE filtered
                newShapes natAbs (statics := statics)
            let attempt ← tryCatchThe Rejection contractAttempt fun rejection =>
              if newShapes then pure (.error rejection.reason) else throwThe Rejection rejection
            match attempt with
            | .ok (kernel, linksE, selectionArgs, cellsE?) =>
                contractSlices? := some (linksE, selectionArgs)
                contractCells? := cellsE?.map fun cellsE => (cellsE, cellReads.map (·.name))
                contractRoute := true
                contractNatToInt := natToIntNode?.isSome
                contractNatArith := !natArithNodes.isEmpty
                contractIntArith := !intArithNodes.isEmpty
                contractCounted := countedLine
                contractNatAbs := natAbs
                contractCovered := coveredContract
                if coveredContract then
                  contractWarmReason? :=
                    Verdict.warmReason? ns refinesName selectionArgs (cellReads.map (·.name))
                pure kernel
            | .error reason =>
                setEnv envBefore
                if let some kept := keptOnce? then
                  reject "G (residual)" kept
                match ← contractArrayTry with
                | some (.ok (kernel, linksE, selectionArgs, externalsE)) =>
                    contractArray? := some (linksE, selectionArgs, externalsE); pure kernel
                | _ =>
                    if newShapes then residualPath
                    else reject "S (selection)" (ContractModule.rejection contractModuleAttempt?
                      s!"callee: the contract route: {reason}")
          else
            if let some reason := keptOnce? then
              reject "G (residual)" reason
            match ← arrayAttempt with
            | some (.ok (kernel, externalsE, counted)) =>
                arrayExternals? := some externalsE
                arrayRoute := true
                arrayCounted := counted
                pure kernel
            | some (.error reason) =>
              match ← contractArrayTry with
              | some (.ok (kernel, linksE, selectionArgs, externalsE)) =>
                  contractArray? := some (linksE, selectionArgs, externalsE); pure kernel
              | _ => reject "G (residual)" s!"callee: the array route: {reason}"
            | none =>
              match ← natAttempt with
              | some (.ok (kernel, externalsE, _)) =>
                  natExternals? := some externalsE
                  arrayRoute := true
                  pure kernel
              | some (.error reason) =>
                  reject "G (residual)" s!"callee: the array route with the calls of the \
                    exported `Nat` runtime functions: {reason}"
              | none => residualPath
    kernelHeartbeats := kernelHeartbeats.push ("body_ready", kernel.heartbeats)
    push (← StepCost.since mark "body_ready" [bodyReadyName] kernel)
    mark ← Mark.now
    -- The contract route: `ContractCallRefines`, claim level 1 under the contract scope (the
    -- fragment `contract`, its own sub-column of the scoreboard).
    if let some (staticsE, statics, headerCalls?) := groundStatics? then
      -- The claims at the initial memory of the program or from every caller world that places
      -- the statics (`Verdict.groundRefines`).
      let (kernel, fallback?, reason) ← Verdict.groundRefines evaluation statics headerCalls? ns
        inputE entryReadyE calleeBodyE staticsE bodyReadyName programE functionE paramsE codeE f
        refinesName recordE recording code recordName
      groundFallback? := fallback?
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
      totalReason? := some reason
    else if let some (names, kernel, cold, staticsName?, counted) := onceRead? then
      -- The once route: its claim, `OnceCallRefines`, was added with its body (level 1 under the
      -- premise `OnceStatics.Warm` of the caller world; `WarmCallRefines` under
      -- `StaticValues.Placed` too at the ground statics `staticsName?`, `StaticValues.PlacedAt`
      -- when one has a scalar IR type), and at scalar once reads
      -- at the head of the body the cold claim `refines_cold` with its body
      -- (`OnceColdCallRefines`, under `OnceInitRefines`; `OnceCellsCallRefines` under
      -- `ObjectInitRefines` at an object once read), which reads every cell of `names`; a
      -- failed attempt at the cold claim is reported with its error in the reason.
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
      let mut refinesCold? : Option Name := none
      if let .proved coldKernel := cold then
        refinesCold? := some (ns ++ `refines_cold)
        kernelHeartbeats := kernelHeartbeats.push ("refines_cold", coldKernel.heartbeats)
      totalReason? := some
        (Once.premise refinesName names refinesCold? cold.failure? (staticsName?.map (·.1))
          (staticsName?.any (·.2)) counted (refinesCold?.any (Once.objectCold (← getEnv))))
    else if let some externalsE := arrayExternals? then
      let (kernel, reason) ← Verdict.arrayRefines paramsE arrayCounted arrayHeader inputE
        entryReadyE calleeBodyE programE namesNodupE externalsE bodyReadyName refinesName functionE
        codeE ns f (Verdict.closedReads evaluation recording code) recordE recording
        (if headers.isEmpty then none
          else some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE))
      totalReason? := some reason
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
    else if let some externalsE := natExternals? then
      let (kernel, reason) ← Verdict.natRefines paramsE inputE entryReadyE calleeBodyE programE
        namesNodupE externalsE bodyReadyName refinesName functionE codeE ns f
      totalReason? := some reason
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
    else if let some (linksE, selectionArgs) := contractSlices? then
      let linkedE' := if headers.isEmpty then Calls.externLinksNil
        else Calls.externLinked headers linksE linkedE
      let (claim, claimTheorem) :=
        ContractHeader.claimNames contractHeader contractNatArith contractIntArith contractCounted
          contractNatAbs contractNatToInt
      let lineE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
      let baseArgs ← inPhase "I (instantiation)"
        (ContractHeader.claimBaseArgs contractHeader contractNatArith programE contractIntArith)
      -- At once reads, the claim is `ContractOnceCallRefines`, under the premise
      -- `OnceStatics.Warm` of the caller world (`ContractOnce.refinesClaim`), and the reason for
      -- no `total` states the premise.
      let kernel ← inPhase "I (instantiation)" <| match contractCells? with
        | some (cellsE, names) => do
            let (type, value) ← ContractOnce.refinesClaim inputE entryReadyE calleeBodyE linksE
              linkedE' selectionArgs (mkConst bodyReadyName) cellsE programE functionE paramsE
              codeE (intArith := contractIntArith) (header := contractHeader)
            addTheorem refinesName type value
              (ContractOnce.refinesDoc contractNatToInt ns f paramsE.constName! names
                (intArith := contractIntArith) (header := contractHeader))
        | none => if contractCovered then do
            Verdict.addFirstClaim refinesName (← Verdict.coveredRefines ns f inputE entryReadyE
              calleeBodyE linksE linkedE' selectionArgs (mkConst bodyReadyName) programE
              functionE paramsE codeE code (Verdict.closedReads evaluation recording code)
              recording.internalized.declarations)
          else
          addTheorem refinesName
            (mkAppN (mkConst claim) #[programE, functionE, paramsE, codeE])
            (mkAppN (mkConst claimTheorem)
              (#[inputE, entryReadyE, calleeBodyE, linksE, linkedE'] ++ baseArgs ++
                selectionArgs ++
                #[mkConst bodyReadyName, mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name),
                  lineE]))
            (ContractHeader.refinesDoc contractHeader contractNatToInt ns f paramsE.constName!
              contractNatArith contractIntArith contractCounted contractNatAbs)
      if let some (_, names) := contractCells? then
        let context : Module.Context :=
          { f, evaluation, members := [index], recordE, evaluationE, validE := mkConst validName,
            checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq }
        if let some cost ← WarmModule.contractClosed? runHooks context ns runContext.reads
            inputE programE paramsE then
          kernelHeartbeats := kernelHeartbeats.push ("refines_initial_closed", cost)
          totalReason? := some "the contract claim from initialized cells refines terminating runs"
        else
          totalReason? := some (ContractOnce.premise refinesName names)
      else if let some reason := contractWarmReason? then
        totalReason? := some (← Verdict.warmReasonAt refinesName reason)
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
      -- A counted contract claim: its run from every reached memory (`addReached`).
      if contractCells?.isNone && !contractCovered then
        for (name, heartbeats) in ← DropsInitialClaim.addReached runHooks refinesName
            (mkAppN (mkConst claim) #[programE, functionE, paramsE, codeE]) do
          kernelHeartbeats := kernelHeartbeats.push
            ((name.replacePrefix ns .anonymous).toString, heartbeats)
      if contractCovered && contractCells?.isNone then
        if let some (typedName, typed) ← (ContractShaped.typedClaim?
            ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩ f ns refinesName
            ((← ContractShaped.treeParameters? evaluation f).getD []) : DecisionM _) then
          routeTyped? := some typedName
          kernelHeartbeats := kernelHeartbeats ++ typed.map fun (name, heartbeats) =>
            ((name.replacePrefix ns .anonymous).toString, heartbeats)
          push (← StepCost.since mark "typed" (typed.toList.map (·.1))
            { heartbeats := typed.foldl (· + ·.2) 0 })
          mark ← Mark.now
    else if let some (linksE, selectionArgs, externalsE) := contractArray? then
      arrayRoute := true
      let (kernel, reason) ← Verdict.contractArrayRefines (contractHeader || arrayHeader) paramsE
        inputE entryReadyE calleeBodyE programE namesNodupE linksE selectionArgs externalsE
        bodyReadyName refinesName functionE codeE ns f
      totalReason? := some reason
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
    else
      let kernel ← inPhase "I (instantiation)" <|
        addTheorem refinesName
          (mkAppN (mkConst ``CallRefines) #[programE, functionE, paramsE, codeE])
          (if headers.isEmpty then
            mkAppN (mkConst (if line then ``Closing.Input.LineCalleeReady.callRefines
                else ``Closing.Input.CalleeReady.callRefines))
              #[inputE, mkConst readyName, mkConst bodyReadyName]
          else
            mkAppN (mkConst (if line then ``Closing.Input.LineCalleeReady.callRefines_linked
                else ``Closing.Input.CalleeReady.callRefines_linked))
              #[inputE, mkConst readyName, mkConst linksName,
                Calls.externLinked headers (mkConst linksName) linkedE, mkConst bodyReadyName])
          s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
            the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
            `{f}` with its calls closed (`EndToEnd.CallRefines`): in the model of the top-half \
            primitives whose calls of the declaration run its body, every terminating run of \
            the body entered with arguments of the parameter types is a `ClightCallRun` of the \
            function in `clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})` \
            whose result has the generated type of the declaration's result type."
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
  else if object then
    let parameter := mkApp (mkConst ``Closing.Input.parameter) inputE
    let parameterE ← inPhase "I (instantiation)" do
      addDefinition (ns ++ `parameter) (← inferType parameter) parameter
        s!"The parameter of the impure LCNF declaration of `{f}`."
      return mkConst (ns ++ `parameter)
    let (contractName, contractText) := match objectFragment with
      | .tag => (``ObjectTagContract, "every primitive set whose literal steps are steps of \
          the concrete literal relation `LiteralEvaluation RuntimeLimits.lean64` \
          (`ObjectTagContract`), every choice of projection-helper identifiers")
      | .field => (``ObjectFieldContract, "every primitive set whose literal steps are steps \
          of the concrete literal relation `LiteralEvaluation RuntimeLimits.lean64` and \
          whose box and unbox steps are steps of the concrete boxing relations \
          (`ObjectFieldContract`), the projection-helper identifiers of \
          `Program.GeneratedMainInlineHeader.identifiers.projection`")
    let kernel ← inPhase "I (instantiation)" <|
      addTheorem refinesName
        (mkAppN (mkConst ``ObjectRefines) #[programE, functionE, parameterE, codeE,
          mkConst contractName])
        (mkApp3 (mkConst ``Closing.Input.objectRefines) inputE objectFragmentE
          (mkConst readyName))
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of `{f}` with the parameter \
          `{ns ++ `parameter}` on `Option UInt32` arguments (`EndToEnd.ObjectRefines`): for \
          every base runtime interface `base`, {contractText}, every \
          `o : Option UInt32`, memory `initialMemory` and continuation, and every source \
          execution of the body from `objectEntryState {ns ++ `parameter} o`, the call of \
          the function on `(objectArgument initialMemory o).2` from the memory \
          `(objectArgument initialMemory o).1` in \
          `clightModel {ns ++ `program} (IsScalarRuntimeLayer.extend base)` takes Clight \
          steps to a state related to the same source result by \
          `ResultRelation` with the return continuation \
          `continuation.callContinuation`."
    kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
    push (← StepCost.since mark "refines" [ns ++ `parameter, refinesName] kernel)
    mark ← Mark.now
    -- The claim `returns` of the object fragment (`Verdict.objectReturnsClaim`).
    let returned? ← Verdict.objectReturnsClaim parameters code parameter body inputE objectFragmentE
        readyName programE functionE ns
    if let some (type, value, doc) := returned? then
      let kernel ← inPhase "I (instantiation)" (addTheorem returnsName type value doc)
      kernelHeartbeats := kernelHeartbeats.push ("returns", kernel.heartbeats)
      returnsKernel := kernel
      returns? := some returnsName
  else if joinCalls then
    if inline && !joinDataHeader then
      reject "S (selection)" s!"joinCalls: the join route with call `let`s states its claim for \
        an input with no inline closure (`Closing.Input.CalleeEntryReady.joinCallsRefine_profile`)"
    -- Its call table has the functions of `lean.h` with a header row (`headers`) as targets.
    let untargeted := Calls.untargetedCallees headers code
    if joinDataHeader && !untargeted.isEmpty then
      reject "S (selection)" s!"joinCalls: the body of {f} calls {untargeted}, for which the call \
        table of the join route with projections has no target"
    let inline? ← if joinDataHeader then some <$> Verdict.addInlineClosure f ns inputE
      else pure none
    -- A body whose spine starts with field reads takes the prefix route (`ScalarPrefix.claim`).
    let scalarPrefix := inline?.isSome && ScalarPrefix.prefixRead code
    -- With calls of other functions of the C file, the joined module route over the module of
    -- the body (`JoinedModule.attempt?`) states `refines` (below).
    let joined? ← match if untargeted.isEmpty then none
        else Module.members? evaluation index with
      | none => pure none
      | some members => some <$> (JoinedModule.attempt?
          { addDefinition := fun name type value doc => addDefinition name type value doc
            addTheorem := fun name type value doc =>
              (·.heartbeats) <$> addTheorem name type value doc }
          { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
            checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq,
            headerNames := (headers.map fun header => some header.row.function).toArray,
            headerTargets := fun program functions namesNodup =>
              headers.map (·.target program functions namesNodup),
            links? := if headers.isEmpty then none else
              some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE) }
          (mkConst readyName) false : DecisionM _)
    let joinedCosts? := joined?.bind Except.toOption
    joinedTaken := joinedCosts?.isSome
    if joinedCosts?.isNone && !untargeted.isEmpty then
      let joinedReason := match joined? with
        | some (.error reason) => s!"; the joined module route does not take the module: {reason}"
        | _ => ""
      reject "S (selection)" s!"joinCalls: the body of {f} calls {untargeted}, for which the call \
        table of the join route with call `let`s has no target: its targets are the functions of \
        `lean.h` with a header row (`Closing.Input.joinCallCheck`){joinedReason}"
    let inputProgramE := match inline? with
      | some inlineE => JoinData.programE inputE inlineE
      | none => mkApp (mkConst ``Closing.Input.program) inputE
    let declarations ← inPhase "I (instantiation)" <|
      mkListLit (← inferType paramsE) [paramsE]
    let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarations
    -- The header targets (`headers`) are linked to the declaration's function, with no link when
    -- there is none (`Closing.Input.linkedFunctions` at `[]`).
    let joinLinksE := if headers.isEmpty then mkApp (mkConst ``List.nil [0]) Calls.linkType
      else mkConst linksName
    let joinLinkedE := if headers.isEmpty then Calls.externLinksNil
      else Calls.externLinked headers (mkConst linksName) linkedE
    -- At closed reads the call table includes their statics. Flat constructor literals without
    -- header calls retain the initial-memory claim; the other reads have `StaticCallRefinesAt`
    -- from every caller world that places them.
    let joinReads := Statics.staticReads evaluation.functions code
    let joinConstructorRuns := joinedCosts?.isNone && headers.isEmpty && !joinReads.isEmpty &&
      Statics.heapValued evaluation.functions joinReads &&
      EmitC.ToClight.flatConstructorStatics evaluation.unit.items joinReads.toList &&
      Statics.constructorLiterals recording.internalized.declarations joinReads
    -- At once reads of closed terms in a body with no closed scalar read (`Once.onceReadsWithin`),
    -- the call table has their once targets (`Once.targetE`), its function map is the lookup of
    -- the links, and the claim is `OnceCallRefines` from every caller world whose once cells are
    -- warm (`Closing.Input.CalleeEntryReady.joinOncesRefine_profile`).
    let joinOnces := if joinReads.isEmpty then
        Once.onceReadsWithin recording evaluation.functions code
      else []
    if inline?.isSome && !(joinReads.isEmpty && joinOnces.isEmpty) then
      reject "S (selection)" s!"joinCalls: the body of {f} reads closed terms, which the join \
        route with projections does not take"
    let functionsE ← if joinReads.isEmpty && joinOnces.isEmpty && !scalarPrefix then
        pure (mkApp2 (mkConst ``Closing.Input.linkedFunctions) inputE joinLinksE)
      else inPhase "I (instantiation)" (Statics.linkedFunctionsExpr joinLinksE)
    let profileE ← match inline? with
      | some inlineE => JoinData.profileE inputE inlineE globalsE
      | none =>
        Module.profileAtInput inputE
          (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.dispatcher)
            inputProgramE globalsE)
    let namesNodupE ← inPhase "I (instantiation)" do
      mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
        #[none, none, none, none, none, none, none, none,
          mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    let joinTargetsE ← mkListLit (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget)
      inputProgramE functionsE) (headers.map (·.target inputProgramE functionsE namesNodupE))
    let joinStaticsE? ← if joinReads.isEmpty then pure none else inPhase "I (instantiation)" do
      let staticsName := ns ++ `statics
      let staticsE ← Statics.staticsExpr joinReads
      addDefinition staticsName (← inferType staticsE) staticsE (Statics.staticsDoc f)
      pure (some (mkConst staticsName))
    let joinOnceTargetsE ← inPhase "I (instantiation)" do
      mkListLit (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.OnceTarget) inputProgramE)
        (← joinOnces.mapM fun read => do
          let targetE ← Once.targetE inputE read
          pure targetE)
    let moduleE := match joinStaticsE? with
      | none => if joinOnces.isEmpty then
          mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.ofTargets)
            inputProgramE functionsE joinTargetsE
        else mkApp5 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.mk)
          inputProgramE functionsE joinTargetsE
          (mkApp (mkConst ``List.nil [0])
            (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Name)
              (mkConst ``CertiLean.CompCert.V318.Clight.Ident)))
          joinOnceTargetsE
      | some staticsE => mkApp5 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.mk)
          inputProgramE functionsE joinTargetsE staticsE
          (mkApp (mkConst ``List.nil [0])
            (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.OnceTarget) inputProgramE))
    let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
      (mkConst ``CertiLean.Source.Model.prims) globalsE
    let extraCheckE := mkAppN (mkConst (if !joinReads.isEmpty then ``Closing.Input.joinStaticCheck
        else if !joinOnces.isEmpty then ``Closing.Input.joinOnceCheck
        else ``Closing.Input.joinCallCheck))
      #[inputE, mkApp (mkConst ``EndToEnd.dispatcher) inputProgramE,
        mkConst ``EndToEnd.dispatcherIds, mkApp (mkConst ``Closing.Input.header) inputE,
        primitivesE, functionsE, profileE, moduleE]
    let extraCheckE ← if inline?.isSome then JoinData.checkE inputE profileE moduleE declarations
      else pure extraCheckE
    let arityE := mkApp (mkConst ``Closing.lineArity)
      (mkApp (mkConst ``Closing.Input.directContext) inputE)
    let trueE := mkConst ``Bool.true
    let reflE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) trueE
    -- `Eq.refl true` at the type `e = true` (an expected-type hint, which the kernel checks).
    let isTrue (e : Expr) : Expr :=
      mkApp2 (mkConst ``id [Level.zero])
        (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) e trueE) reflE
    let bodyE := ScalarPrefix.bodyE scalarPrefix inputE extraCheckE arityE isTrue
    -- `profile.field.isSome = true` for a header field of the profile, which the kernel decides.
    let profileArguments := (← inferType profileE).getAppArgs.push profileE
    let headerIsSome (field : Name) : MetaM Expr := do
      let value := mkAppN (mkConst field) profileArguments
      let type := (← whnfR (← inferType value)).appArg!
      return isTrue (mkApp2 (mkConst ``Option.isSome [0]) type value)
    let boxesE ← headerIsSome ``CompCert.V318.Concrete.Runtime.BodyProfile.scalarBoxHeader
    let setterE ← headerIsSome ``CompCert.V318.Concrete.Runtime.BodyProfile.setterHeader
    let profileText := Module.profileDoc (← Module.inputFiltered inputE) "BodyProfile.dispatcher"
    let kernel ← if let some costs := joinedCosts? then
      pure ({ heartbeats := costs.foldl (· + ·.2) 0 } : KernelCost)
    else if let some inlineE := inline? then inPhase "I (instantiation)" do
      let (type, value) ← ScalarPrefix.claim scalarPrefix inputE inlineE (mkConst readyName)
        joinLinksE joinLinkedE moduleE bodyE declarations functionE paramsE codeE
      addTheorem refinesName type value
        (ScalarPrefix.claimDoc scalarPrefix (specName (← getEnv) f) paramsE.constName!)
    else if let some staticsE := joinStaticsE? then inPhase "I (instantiation)" do
      if joinConstructorRuns then
        let declarationsE ← mkAppM ``Array.toList #[mkApp
          (mkConst ``CertiLean.EmitC.Resolve.InternalizedDeclarations.declarations)
          (mkApp (mkConst ``CertiLean.EndToEnd.Recording.internalized) recordE)]
        let (type, value) ← Statics.joinedConstructorRunsClaim inputE (mkConst readyName)
          joinLinksE joinLinkedE profileE moduleE bodyE boxesE setterE staticsE programE
          declarationsE functionE paramsE codeE joinReads
        addTheorem refinesName type value (Statics.constructorRunsDoc ns f paramsE.constName!)
      else do
        let (type, value) ← withLocalDeclD `value (← mkArrow (mkConst ``Name)
          (mkConst ``CompCert.V318.Concrete.Runtime.SourceValue))
          fun value => do
            let type := mkAppN (mkConst ``StaticCallRefinesAt)
              #[programE, mkApp (mkConst ``Closing.Input.directContext) inputE,
                mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.StaticValues.mk) staticsE value,
                functionE, paramsE, codeE]
            let proof := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.joinStaticsRefineAt_profile)
              #[inputE, mkConst readyName, joinLinksE, joinLinkedE, profileE, moduleE, reflE, reflE,
                bodyE, boxesE, setterE, value]
            return (← mkForallFVars #[value] type, ← mkLambdaFVars #[value] proof)
        addTheorem refinesName type value
          s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
            the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
            `{f}`, which declares join points, calls other functions and reads the closed \
            constants `{staticsE.constName!}`, with its calls closed over those statics, for every \
            source value of each, from every caller world that places them at the signatures of \
            the context of the declaration (`EndToEnd.StaticCallRefinesAt`). The kernel evaluates \
            the body check `Closing.Input.joinStepsBodyWith` with the `let` check \
            `Closing.Input.joinStaticCheck` at the profile of the validator and the call table of \
            the header targets and the statics.{profileText}"
    else if !joinOnces.isEmpty then inPhase "I (instantiation)" do
      let partialE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.joinOncesRefine_profile)
        #[inputE, mkConst readyName, joinLinksE, joinLinkedE, profileE, moduleE, reflE, reflE,
          bodyE, boxesE, setterE]
      let partialType ← inferType partialE
      let (type, value) ← withLocalDeclD `value partialType.bindingDomain! fun value => do
        let typedType := (← whnfR (← Meta.instantiateForall partialType #[value])).bindingDomain!
        withLocalDeclD `typed typedType fun typed => do
          let conclusion ← Meta.instantiateForall partialType #[value, typed]
          let type := mkAppN (mkConst ``EndToEnd.OnceCallRefines)
            #[programE, conclusion.getAppArgs[1]!, functionE, paramsE, codeE]
          return (← mkForallFVars #[value, typed] type,
            ← mkLambdaFVars #[value, typed] (mkApp2 partialE value typed))
      addTheorem refinesName type value
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
          `{f}`, which declares join points, calls other functions and reads the once cells of \
          {Once.namesText (joinOnces.map (·.name))}, with its calls closed over those cells, for \
          every source value of each at its IR type, from every caller world in which the cells \
          are warm (`EndToEnd.OnceCallRefines`). The kernel evaluates the body check \
          `Closing.Input.joinStepsBodyWith` with the `let` check `Closing.Input.joinOnceCheck` at \
          the profile of the validator and the call table of the header targets and the once \
          targets.{profileText}"
    else inPhase "I (instantiation)" do
        addTheorem refinesName
          (mkAppN (mkConst ``CallRefines) #[programE, functionE, paramsE, codeE])
          (mkAppN (mkConst ``Closing.Input.CalleeEntryReady.joinCallsRefine_profile)
            #[inputE, mkConst readyName, joinLinksE, joinLinkedE, profileE, moduleE, bodyE, boxesE,
              setterE])
          s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
            the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
            `{f}`, which declares join points and calls other functions, with its calls closed \
            (`EndToEnd.CallRefines`): in the model of the top-half primitives whose calls of the \
            declaration run its body, every terminating run of the body entered with arguments \
            of the parameter types is a `ClightCallRun` of the function in \
            `clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})` whose result \
            has the generated type of the declaration's result type. The kernel evaluates the \
            body check `Closing.Input.joinStepsBodyWith` with the call `let` check \
            `Closing.Input.joinCallCheck` at the profile of the validator and the call table of \
            the header targets.{profileText}"
    kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
    push (← StepCost.since mark "refines" [refinesName] kernel)
    mark ← Mark.now
    -- At once reads that are all scalar once reads at the head of the body, the join route with
    -- once reads also states `refines_cold` from every caller world whose cells are cold or warm,
    -- when the kernel accepts it within the heartbeats left, and keeps the warm claim alone
    -- otherwise (`Verdict.joinColdClaim`).
    let joinCold ← Verdict.joinColdClaim joinOnces recording code codeE evaluation kernel
        inputProgramE inputE globalsE primitivesE functionsE moduleE arityE isTrue readyName
        programE functionE paramsE joinLinksE joinLinkedE reflE ns f
        (Once.addNoPremiseClaim spent configName evaluation recordE evaluationE
          (mkConst validName) (mkConst checksName) ns f)
    if let .proved coldKernel := joinCold then
      kernelHeartbeats := kernelHeartbeats.push ("refines_cold", coldKernel.heartbeats)
    totalReason? := some <| if joinConstructorRuns then
        s!"the join route states no scalar total; {refinesName} gives the initial-memory \
          constructor literals and concrete runs for selections accepted by casesReturn?"
      else if let some staticsE := joinStaticsE? then
        s!"the join route with call lets states no total; {refinesName} has the premise that the \
          caller world places the statics {staticsE.constName!} (StaticValues.PlacedAt)"
      else if !joinOnces.isEmpty then
        s!"the join route with call lets states no total; {refinesName} has the premise that the \
          once cells of the caller world are warm (OnceStatics.Warm)" ++ (match joinCold with
          | .proved _ => s!"; {ns ++ `refines_cold} holds from a caller world whose once cells \
              are cold or warm (OnceStatics.ColdOrWarm caller) under the premise that their \
              initializers refine the values (OnceInitRefines)"
          | .failed error => s!"; the attempt at the cold claim refines_cold failed: {error}"
          | .notApplicable => "")
      else s!"the join route with call lets states no total; {refinesName} holds for every \
        terminating run of the body"
    push (← StepCost.since mark "returns" [] returnsKernel)
    mark ← Mark.now
  else if joinShaped then
    let (kernel, names) ← if joinShapedCalls then
        Verdict.joinCallsRefines f ns paramsE.constName! inputE code headers linkedE
          evaluationBits evaluationBits_eq (filtered || !inline) evaluation flags.joinMembers?
      else Verdict.joinShapedRefines f ns paramsE.constName! inputE (filtered || !inline)
    kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
    push (← StepCost.since mark "refines" names kernel)
    mark ← Mark.now
    if let some (typedName, typed) ← (Verdict.joinTyped
        ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩ evaluation f ns :
          DecisionM _) then
      routeTyped? := some typedName
      kernelHeartbeats := kernelHeartbeats ++ typed.map fun (name, heartbeats) =>
        ((name.replacePrefix ns .anonymous).toString, heartbeats)
      push (← StepCost.since mark "typed" (typed.toList.map (·.1))
        { heartbeats := typed.foldl (· + ·.2) 0 })
      mark ← Mark.now
    totalReason? := some s!"the join route with object `cases` on parameters states no total; \
      {refinesName} holds for every terminating run of the body"
    push (← StepCost.since mark "returns" [] returnsKernel)
    mark ← Mark.now
  else if joinSteps then
    if filtered || inline then
      reject "S (selection)" s!"joinSteps: the join route with steps states its claim for an \
        input that is not filtered and has no inline closure \
        (`Closing.Input.JoinStepsReady.callRefines_unfiltered`)"
    let falseE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
    let kernel ← inPhase "I (instantiation)" <|
      addTheorem refinesName
        (mkAppN (mkConst ``CallRefines) #[programE, functionE, paramsE, codeE])
        (mkAppN (mkConst ``Closing.Input.JoinStepsReady.callRefines_unfiltered)
          #[inputE, mkConst readyName, falseE, falseE])
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of the declaration `{paramsE.constName!}` of \
          `{f}`, which declares join points, with its calls closed (`EndToEnd.CallRefines`): \
          in the model of the top-half primitives whose calls of the declaration run its body, \
          every terminating run of the body entered with arguments of the parameter types is \
          a `ClightCallRun` of the function in \
          `clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})` whose result \
          has the generated type of the declaration's result type."
    kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
    push (← StepCost.since mark "refines" [refinesName] kernel)
    mark ← Mark.now
    totalReason? := some s!"the join route with steps states no total; {refinesName} holds \
      for every terminating run of the body"
    push (← StepCost.since mark "returns" [] returnsKernel)
    mark ← Mark.now
  else if joins then
    let kernel ← inPhase "I (instantiation)" <|
      addTheorem refinesName
        (mkAppN (mkConst ``Refines) #[programE, functionE, paramsE, codeE,
          mkApp (mkConst ``Fragment.Contract) (mkConst ``Fragment.casesLine)])
        (mkApp2 (mkConst ``Closing.Input.JoinsReady.refines) inputE (mkConst readyName))
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of `{f}`, which declares join points, with the \
          parameters `{ns ++ `params}` (`EndToEnd.Refines`): for every runtime interface, \
          every primitive set whose literal steps are steps of the concrete literal relation \
          `LiteralEvaluation RuntimeLimits.lean64` (`LiteralRefinement`), every choice of \
          projection-helper identifiers, every list of scalar arguments of the parameters' \
          types, every memory and continuation, and every source execution of the body from \
          the entry state binding the parameters to the arguments, the call of the function on \
          the Clight values of the arguments in `clightModel {ns ++ `program} runtime` takes \
          Clight steps to a state related to the same source result by `ResultRelation` with \
          the return continuation `continuation.callContinuation`."
    kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
    push (← StepCost.since mark "refines" [refinesName] kernel)
    mark ← Mark.now
    totalReason? := some s!"the join route states no total; {refinesName} holds for every \
      source execution of the body"
    push (← StepCost.since mark "returns" [] returnsKernel)
    mark ← Mark.now
  else
    let contract := match fragment with
      | .return => "every primitive set"
      | .straightLine | .casesLine => "every primitive set whose literal steps are steps of \
          the concrete literal relation `LiteralEvaluation RuntimeLimits.lean64` \
          (`LiteralRefinement`)"
    let kernel ← inPhase "I (instantiation)" <|
      addTheorem refinesName
        (mkAppN (mkConst ``Refines) #[programE, functionE, paramsE, codeE,
          mkApp (mkConst ``Fragment.Contract) fragmentE])
        (mkApp3 (mkConst ``Closing.Input.refines) inputE fragmentE (mkConst readyName))
        s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
          the impure LCNF body `{ns ++ `code}` of `{f}` with the parameters \
          `{ns ++ `params}` (`EndToEnd.Refines`): for every runtime interface, {contract}, \
          every choice of projection-helper identifiers, every list of scalar arguments of \
          the parameters' types, every memory and continuation, and every source execution \
          of the body from the entry state binding the parameters to the arguments, the call \
          of the function on the Clight values of the arguments in \
          `clightModel {ns ++ `program} runtime` takes Clight steps to a state related to \
          the same source result by `ResultRelation` with the return \
          continuation `continuation.callContinuation`."
    kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
    push (← StepCost.since mark "refines" [ns ++ `parameter, refinesName] kernel)
    mark ← Mark.now
    let rows := parameters.filterMap (ScalarRow.ofImpureType? ·.type)
    let binders := (parameters.zip rows).map fun (parameter, row) =>
      (binderNameOf parameter, fun _ => pure row.binderType)
    -- The claim `returns` of the scalar fragment (`Verdict.scalarReturnsClaim`).
    let returned? ← Verdict.scalarReturnsClaim binders rows parameters counts code params body
        inputE fragmentE readyName programE functionE ns
    if let some (type, value, doc) := returned? then
      let kernel ← inPhase "I (instantiation)" (addTheorem returnsName type value doc)
      kernelHeartbeats := kernelHeartbeats.push ("returns", kernel.heartbeats)
      returnsKernel := kernel
      returns? := some returnsName
    push (← StepCost.since mark "returns" returns?.toList returnsKernel)
    mark ← Mark.now
    let attempt := Verdict.totalAttempt f parameters functionEvaluation programE functionE paramsE
        codeE fragmentE refinesName ns totalName
    -- By `Eq.refl` first; when the kernel rejects that, with the rewritten readback equation.
    let first ← match noTotal? with
      | some reason => pure (.error reason)
      | none => attempt false
    let outcome ← match first with
      | .error reason =>
        if reason.startsWith kernelRejects then attempt true else pure first
      | .ok _ => pure first
    match outcome with
    | .ok (kernel, scope) =>
      kernelHeartbeats := kernelHeartbeats.push ("total", kernel.heartbeats)
      totalKernel := kernel
      total? := some totalName
      totalScope? := some scope
    | .error reason => totalReason? := some reason
    push (← StepCost.since mark "total" total?.toList totalKernel)
  if callee || object then
    push (← StepCost.since mark "returns" returns?.toList returnsKernel)
  -- M: `f.certified.total` through the module route (`moduleTotalTheorem?`, or on the input image
  -- for one `Option UInt32` parameter, `moduleImageTotal?`), with the C functions of the members
  -- closed under calls into themselves alone (`symbols = []`) or with the functions `symbols` of
  -- `lean.h` with a header row that the C file calls (`ModuleRefinement.closedNames?`), over the
  -- runtime interface `EndToEnd.dispatcher` of the program; when the kernel accepts that
  -- statement, in every generated runtime in its place (`moduleGeneratedTotal?`), or else in
  -- `EndToEnd.dispatcher` only. The members alone go before the call route, and with the
  -- header-table functions after it (below), so that a body of the call route keeps its total in
  -- every runtime interface. A body whose statement over `EndToEnd.dispatcher` fails goes on to
  -- the call route. Both statements count their heartbeats from their own start (`tryFresh`).
  let moduleAttempt := Verdict.moduleAttempt f parameters refinesName ns totalName
  if total?.isNone && (moduleCosts?.isSome || joinedTaken) then
    mark ← Mark.now
    match ← moduleAttempt [] with
    | .ok (kernel, scope) =>
      kernelHeartbeats := kernelHeartbeats.push ("total", kernel.heartbeats)
      totalKernel := kernel
      total? := some totalName
      totalScope? := some scope
      totalReason? := none
    | .error reason => totalReason? := some s!"module: {reason}"
    push (← StepCost.since mark "total" total?.toList totalKernel)
  -- C: `f.certified.total` through the call route (`callsTotal`), for a body with calls of
  -- functions of the C file that the call-free total does not take, with `f.certified.returns`
  -- (`Calls.returnsTheorem`: `Returns` at every runtime interface, the result `f` applied to
  -- the arguments) when no route above states it.
  let mut callTheorems : Array Name := #[]
  if (fragment matches .straightLine) && !callee && !object && !filtered && total?.isSome &&
      memberRoots.isEmpty && noTotal?.isNone then
    if ← foldedConditional f evaluation then
      mark ← Mark.now
      if let some (name, kernel) ← inPhase "I (instantiation)" <|
          addFoldedComputes? ns evaluation index programE inputE then
        callTheorems := callTheorems.push name
        kernelHeartbeats := kernelHeartbeats.push (s!"computes {f}", kernel.heartbeats)
        push (← StepCost.since mark "computes" [name] kernel)
  -- whether `f.certified.returns` is the call route's, with the Lean definition applied as its result
  let mut returnsApplied := false
  -- The covered route after reads states no total and tries no call route (`coveredRead`).
  if total?.isNone && !(coveredRead && covered?.isSome) then
    -- After a failed call route (the line route took the body), its reason.
    if let some reason := callsReason? then
      totalReason? := some s!"calls: {reason}"
    else if let some calleeIndex ← totalCandidate? evaluation then
      mark ← Mark.now
      let env ← getEnv
      let failCalls {α : Type} (reason : String) : DecisionM α :=
        throwThe Rejection { phase := "C (calls)", reason }
      let attempt : DecisionM (Except String
          (Array Name × Array (String × Nat) × TotalScope × Option String)) :=
        tryCatchThe Rejection
          (.ok <$> callsTotal spent f configName evaluation calleeIndex recordE evaluationE
            (mkConst validName) (mkConst checksName) failCalls none
            (if returns?.isNone then some returnsName else none))
          fun rejection => pure (.error rejection.reason)
      match ← attempt with
      | .ok (theorems, heartbeats, scope, reason?) =>
        returnsReason? := reason?
        if returns?.isNone && theorems.back? == some returnsName then
          returns? := some returnsName
          returnsApplied := true
          callTheorems := theorems.pop.pop
        else
          callTheorems := theorems.pop
        kernelHeartbeats := kernelHeartbeats ++ heartbeats
        total? := some totalName
        totalScope? := some scope
        totalReason? := none
      | .error reason =>
        setEnv env
        totalReason? := some s!"calls: {reason}"
  -- M with the header-table functions: the module route (above) with the C functions of the
  -- members closed under calls with the functions of `lean.h` with a header row that the C file
  -- calls, when the call route gives no total. Its reason replaces that of the members alone,
  -- and not that of the call route.
  if total?.isNone && (moduleCosts?.isSome || joinedTaken) && !headers.isEmpty then
    mark ← Mark.now
    match ← moduleAttempt (headers.map (·.row.symbol)) with
    | .ok (kernel, scope) =>
      kernelHeartbeats := kernelHeartbeats.push ("total", kernel.heartbeats)
      totalKernel := kernel
      total? := some totalName
      totalScope? := some scope
      totalReason? := none
    | .error reason =>
      if (totalReason?.getD "").startsWith "module: " then
        totalReason? := some s!"module: {reason}"
    push (← StepCost.since mark "total" total?.toList totalKernel)
  -- L: `f.certified.total` through the callee route (`calleeTotalTheorem?`) for a body that no other
  -- route gives a total, whose result type is an `Option` or a product read from the final
  -- memory, in every generated runtime (`calleeGeneratedTotal?`) or else over
  -- `EndToEnd.dispatcher` only; or else, for `Nat` parameters, a `Nat` result or a result type
  -- with one value, in every runtime interface (`calleeNatTotalTheorem?`), and the same for one
  -- `Option UInt32` parameter on the input image (`calleeImageTotal?`).
  if callee && moduleCosts?.isNone && total?.isNone && totalReason?.isNone then
    mark ← Mark.now
    let env ← getEnv
    let attempt := Verdict.calleeTotalAttempt f parameters programE functionE paramsE codeE inputE
        refinesName ns totalName functionEvaluation headers
    -- no total and no reason outside the signatures of these routes, else the reason below
    match ← attempt with
    | .ok (some (kernel, scope)) =>
      kernelHeartbeats := kernelHeartbeats.push ("total", kernel.heartbeats)
      totalKernel := kernel
      total? := some totalName
      totalScope? := some scope
      push (← StepCost.since mark "total" total?.toList totalKernel)
    | .ok none => setEnv env
    | .error reason =>
      setEnv env
      totalReason? := some s!"the callee route, {reason}"
      push (← StepCost.since mark "total" [] {})
  -- O: `f.certified.total` through the object-tag route (`objectTotalTheorem?`) from
  -- `f.certified.returns`, over `IsScalarRuntimeLayer.extend base` for every `base` without a
  -- transition of `lean_is_scalar`.
  if object && total?.isNone && totalReason?.isNone then
    if let some returnsName := returns? then
      mark ← Mark.now
      let env ← getEnv
      let attempt : TermElabM (Except String (KernelCost × TotalScope)) :=
        tryFresh
          (do
            match ← objectTotalTheorem? f programE functionE inputE (mkConst returnsName) with
            | .error reason => return .error reason
            | .ok { type, value, scope } =>
              let doc := objectTotalDoc f ns returnsName
              return .ok (← addTheorem totalName type value doc, scope))
          fun error => return .error s!"{kernelRejects}{← error.toMessageData.toString}"
      match ← attempt with
      | .ok (kernel, scope) =>
        kernelHeartbeats := kernelHeartbeats.push ("total", kernel.heartbeats)
        totalKernel := kernel
        total? := some totalName
        totalScope? := some scope
        push (← StepCost.since mark "total" total?.toList totalKernel)
      | .error reason =>
        setEnv env
        totalReason? := some s!"the object-tag route, {reason}"
        push (← StepCost.since mark "total" [] {})
  -- Why the callee and object-tag routes have no total here when neither block above ran.
  if total?.isNone && totalReason?.isNone then
    let route := if object then "object-tag" else "callee"
    -- The first reason after the erased parameters (`erasedScalarSignature?`).
    let signature ← match evaluation.definitions.find? (·.declaration.name == f) with
      | some definition => erasedScalarSignature? f definition.declaration.params.toList
      | none => pure (.error s!"{f} is not a definition of the evaluation")
    -- an `Option UInt32` parameter that the input-image routes do not take (`imageDeclined?`)
    let declined ← match evaluation.definitions.find? (·.declaration.name == f) with
      | some definition => imageDeclined? f definition.declaration.params.toList
      | none => pure none
    -- a small `Int` parameter, which the routes over the source model do not take
    -- (`LeanScalar.intParameter?`)
    let intParameter ← match evaluation.definitions.find? (·.declaration.name == f) with
      | some definition => do
        match ← parameterSignature? f definition.declaration.params.toList with
        | .ok parameterSignature => pure (LeanScalar.intParameter? parameterSignature.scalars)
        | .error _ => pure none
      | none => pure none
    totalReason? := some <| match signature with
      | .error reason => s!"the {route} route: {declined.getD reason}"
      | .ok 0 => (intParameter.map fun reason => s!"the {route} route: {reason}").getD
        s!"the {route} route states no total for a body without calls"
      | .ok _ => s!"the {route} route states no total for a function with erased parameters"
  -- V: unless `f.certified.returns` is the Lean definition applied, `f.certified.returnsValue` from a
  -- scalar total at every runtime interface (`returnsValueAttempt`), and why it fails when the
  -- kernel rejects it
  let mut returnsValue? : Option Name := none
  if !returnsApplied then
    if let some total := total? then
      mark ← Mark.now
      match ← returnsValueAttempt f total with
      | .ok (some (name, kernel)) =>
        kernelHeartbeats := kernelHeartbeats.push ("returnsValue", kernel.heartbeats)
        returnsValue? := some name
        push (← StepCost.since mark "returnsValue" [name] kernel)
      | .ok none => pure ()
      | .error reason => returnsReason? := some (returnsReason?.getD s!"returnsValue: {reason}")
  -- R: without `f.certified.returns` and `f.certified.returnsValue`, `f.certified.returnsAtCalls` from a
  -- scalar total (`returnsAtCallsAttempt`; at a total at every runtime interface `returnsValue`
  -- states it: `ReturnsAtCalls` at each runtime interface is `Returns` from a call continuation),
  -- and why it fails when the kernel rejects it
  let mut returnsAtCalls? : Option Name := none
  if returns?.isNone && returnsValue?.isNone then
    if let some total := total? then
      mark ← Mark.now
      match ← returnsAtCallsAttempt f total with
      | .ok (some (name, kernel)) =>
        kernelHeartbeats := kernelHeartbeats.push ("returnsAtCalls", kernel.heartbeats)
        returnsAtCalls? := some name
        push (← StepCost.since mark "returnsAtCalls" [name] kernel)
      | .ok none => pure ()
      | .error reason => returnsReason? := some (returnsReason?.getD s!"returnsAtCalls: {reason}")
  mark ← Mark.now
  -- The principal claim: the typed claim of the shaped route, of the contract shaped route or of
  -- the join route when it states one (`Shaped.Outcome.typed?`, `routeTyped?`); on the once
  -- route and the join route with once reads, the claim with no premise
  -- `refines_initial_closed` or `refines_initial_nested` when certify states it
  -- (`Once.addNoPremiseClaim`), else, at an object once read whose initializer reads ground
  -- statics, the claim `refines_static_closed` from the caller worlds that place them with the
  -- cell cold or warm (`Once.addObjectStaticClaim`); else `f.certified.refines`.
  let env ← getEnv
  let onceClaim? := [ns ++ `refines_initial_closed, ns ++ `refines_initial_nested,
    ns ++ `refines_static_closed].find? env.contains
  let principal := (((shaped?.bind (·.typed?)).map (·.1)) <|> routeTyped?).getD
    (onceClaim?.getD refinesName)
  -- Each claim also from the memories reached from an initial memory, named after its source
  -- claim `n` as `n_reached` (the name the report classifies, `claimTheorem`): a shaped counted
  -- claim from every memory reached from the initial memory (`ShapedReached.add?`), at
  -- `f.certified.refines` and at the principal claim; a counted warm claim from every memory
  -- reached from an initial world with statics (`WarmReached.add?`) at the principal claim, when
  -- the shaped one does not apply.
  let mut reachedNames : Array Name := #[]
  for source in #[refinesName] ++ (if principal == refinesName then #[] else #[principal]) do
    let shapedReached? ← ShapedReached.add? (source.appendAfter "_reached") source
    let reached? ← if shapedReached?.isSome || source != principal then pure shapedReached?
      else WarmReached.add? (source.appendAfter "_reached") source
    if let some (name, kernel) := reached? then
      kernelHeartbeats :=
        kernelHeartbeats.push ((name.replacePrefix ns .anonymous).toString, kernel.heartbeats)
      push (← StepCost.since mark "reached" [name] kernel)
      mark ← Mark.now
      reachedNames := reachedNames.push name
  -- A
  let theorems := #[refinesName] ++ (if principal == refinesName then #[] else #[principal]) ++
    returns?.toArray ++ callTheorems ++ total?.toArray ++ returnsAtCalls?.toArray ++
    returnsValue?.toArray ++ reachedNames
  let axioms ← auditedAxioms theorems.toList
  push (← StepCost.since mark "audit" [])
  return {
    fragment := if contractRoute then "contract" else if arrayRoute then "array"
      else if groundStatics?.isSome then "ground"
      else if onceRead?.isSome then "once"
      else if counted?.isSome || run?.isSome then "counted"
      else if covered?.isSome then "covered"
      else if shaped?.isSome then "shaped" else fragmentText
    refines := principal
    returns?, returnsAtCalls?, returnsValue?, returnsReason?, total?, totalScope?, totalReason?,
    groundFallback?,
    axioms, kernelHeartbeats, nodes := code.size, costs := (← spent.get).2 }

/-- The original entry point, with no explicitly requested members. -/
def certifyRecordedCostingWith (shaped : Bool) (taken casesLast : IO.Ref Bool)
    (callsFailure : IO.Ref (Option Rejection)) (runCases : Bool) (runCasesSeen : IO.Ref Bool)
    (spent : IO.Ref (Nat × Array StepCost)) (f : Name)
    (recording : Recording) (counts : List (Option Nat)) (optionParameter : Bool)
    (closeResidual? : Option (MVarId → TermElabM Bool) := none)
    (noTotal? : Option String := none) (contractSeen? : Option (IO.Ref Bool) := none)
    (contractModule : Bool := true) (intInit : Bool := true)
    (intInitSeen? : Option (IO.Ref Bool) := none) :
    DecisionM Certified :=
  certifyRecordedCostingWithRoots shaped taken casesLast callsFailure runCases runCasesSeen spent f
    recording counts optionParameter closeResidual? noTotal? contractSeen? contractModule [] intInit
    intInitSeen?

end CertiLean.Tactic.Certify
