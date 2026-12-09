/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.ContractModule
import LeanCodegen.Tactic.Codegen.ContractOnce
import LeanCodegen.Tactic.Codegen.NatArithCalls
import LeanCodegen.Tactic.Codegen.IntArithCalls
import LeanCodegen.Tactic.Codegen.Counted
import LeanCodegen.Tactic.Codegen.RunCheck
import LeanCodegen.Tactic.Codegen.Wrapper
import LeanCodegen.EmitC.Calls
import LeanCodegen.Tactic.Codegen.OfBitVecCalls
import LeanCodegen.Tactic.Codegen.TotalOption
import LeanCodegen.Tactic.Codegen.TotalValues
import LeanCodegen.Tactic.Codegen.ClosureRoute

/-!
# The certification decision for one declaration

`certifyDeclaration f` decides whether the C code Lean's emitter produces for
the declaration `f` of the current module is certified by the closing theorem
of `EndToEnd.Closing`, and adds the theorems that certify it. It runs the
phases of AUTOMATION_PLAN 5.3:

* R (record): the kind of `f` (extern, `implemented_by`, unsafe or without an impure LCNF
  declaration are reported), and `f.codegen.record` unless it exists; a recording with a body whose
  chain of `let`s is longer than `Size.maxChain` (300) is rejected as too large before any `addDecl`;
  a recursive `f` is decided on its body as any other, and a `partial def` or
  `partial_fixpoint` definition gets no `f.codegen.total` and no call route (`noTotalReason?`);
* B (bridge): `checkBridge` on the recording;
* K (kernel evaluation): `f.codegen.evaluation` with `evaluation_eq`,
  `valid`, `f.codegen.sections` with `sections_eq` (the sections of the
  evaluation, a projection of it), `sections_render` (their rendering is the
  initialization text of the record, decided by the kernel) and `checks`, which
  takes the global-name checks from one kernel test,
  `Evaluation.checks_of_globalsCheck`; when an earlier declaration `g` of the
  module has the same sections, `f.codegen.sections_eq` states them as
  `g.codegen.sections`, `checks` uses `g.codegen.sections_render`, and neither
  `f.codegen.sections` nor `f.codegen.sections_render` is added;
* S (selection): the fragment of `f`'s body (`Fragment.select`), the first
  LCNF node it rejects, and `f.codegen.ready`, which the kernel checks from
  `Closing.Input.check` by `Eq.refl true`, run on the input with the
  evaluation whose identifiers are folded from character lists
  (`Closing.Input.of_check_of_evaluation_eq`);
* I (instantiation): `f.codegen.input`, `program`, `function`, `params`,
  `code`, `refines` and, when `run` computes a scalar result on every way
  through the body (`resultsOf`), `returns`, each built with `mkAppN` from
  `Closing.Input.refines` and `Closing.Input.returns` (one conjunct for each
  way);
* for a declaration whose only parameter has the source type
  `Option UInt32`, K evaluates under `Config.lp64InlineClosure`, S selects the
  object fragment (`ObjectTagReady.select`: `tag` when every arm is
  straight-line, `field` otherwise) and checks `ObjectTagReady`, and
  `f.codegen.ready` comes from `Closing.Input.objectCheck`; I adds
  `f.codegen.parameter` and states `refines` and `returns` as `ObjectRefines`,
  with the contract `ObjectTagContract` or `ObjectFieldContract` of the
  fragment, and `ObjectReturns`, from
  `Closing.Input.objectRefines` and `Closing.Input.objectReturns` (one
  conjunct for `none` and one for `some n` for every `n`);
* the validator route, for a declaration with a parameter that is not of a scalar row but whose
  parameters are all scalars of the rows or objects (`Direct.isObjectType`: `obj`, `tobj`,
  `tagged` and the erased `◾`): S requires a body of the fragment `casesLine` after increments and
  `let`s of field projections, of `UInt32` unboxes, of partial applications and of constructors
  (`Closing.ProjectedLineReady`; the route's text is `callee`), and `f.codegen.ready` comes from
  `Closing.Input.calleeCheck` (`Closing.Input.of_calleeCheck_of_evaluation_eq`); I adds
  `f.codegen.declaration` in place of `params`, then `f.codegen.body_ready`, the certificate
  `CalleeBodyReady` of the body over the generated callee `Closing.Input.CalleeReady.callee`, from
  a witness written by the untrusted search of `body_ready` (`Tactic.Body.search`) and ONE kernel
  evaluation of `BodyModule.validate` under the profile `BodyProfile.dispatcher`
  (`BodyModule.validate_sound`), and `refines` states `EndToEnd.CallRefines f.codegen.program
  f.codegen.function f.codegen.declaration f.codegen.code` from
  `Closing.Input.CalleeReady.callRefines` (`Closing.Input.CalleeReady.callRefines_linked` with
  the header targets `Calls.lineHeaders`, as on the line route); there is no `returns`;
* the line route of the validator, for a body that the callee route or the plain fragments do
  not take (also the body of a declaration with one `Option UInt32` parameter that the object-tag
  route does not take, whose routes `certifyRecorded` tries again under `Config.lp64`), whose
  parameters are those of the validator route, and that the call route may not
  take (`callsCandidate?`) or does not certify (a rejection then has the call route's
  reason, and so does the missing `total`): S requires a body of `Closing.LineReady` (`let`s of
  literals, erased values, constructor applications, field projections, boxes, unboxes, sharing
  tests and calls of other functions that the emitter context resolves with supported
  signatures; `cases` blocks of any type; `inc`, single `dec`, scalar sets of stored scalar
  types, `return` and `unreachable`; the route's text is `line`), and `f.codegen.ready` comes from
  `Closing.Input.lineCalleeCheck` (`Closing.Input.of_lineCalleeCheck_of_evaluation_eq`); I is
  that of the validator route over the generated callee `Closing.Input.LineCalleeReady.callee`,
  and `refines` states the same `EndToEnd.CallRefines` from
  `Closing.Input.LineCalleeReady.callRefines`; when the body calls functions of `lean.h` with
  rows of the header table of the source model whose bodies the lowered file defines
  (`Calls.lineHeaders`), they are the call targets of the validator, `f.codegen.links` lists
  them with their Clight functions, `body_ready` is over
  `Closing.Input.linkedFunctions f.codegen.input f.codegen.links` and `refines` comes from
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
  `EndToEnd.HeaderNatArithCallRefines`), or, without once reads and Nat arithmetic, `Int.add`,
  `Int.sub` or `Int.mul`, whose `lean_int_add`, `lean_int_sub` or `lean_int_mul` body the lowered
  file defines (`Calls.intArithNode?`; then the same with `EndToEnd.intArithRuntime`,
  `Closing.Input.contractFunctionsInt`, `BodyProfile.intArith`, `EndToEnd.IntArithCallRefines`
  and `Closing.Input.CalleeEntryReady.intArithCallRefines_linked` and the contracts of
  `Contract.IntArith.family`; at the inline-closure header `EndToEnd.headerIntArithRuntime`,
  `BodyProfile.headerIntArith` and `EndToEnd.HeaderIntArithCallRefines`), and the body passes
  `ContractLine.check [] [declaration]`:
  `body_ready` states `CalleeBodyReady` at every entry world and entry heap for the runtime
  `EndToEnd.contractRuntime` over `Closing.Input.contractFunctionsTied`, from one kernel
  evaluation of `BodyModule.validate` under the profile `BodyProfile.contract` with the
  comparisons and `Int.ofNat` as call targets, and `refines` states
  `EndToEnd.ContractCallRefines` (the tied claim `EndToEnd.ContractCallRefinesTied` at
  `dispatcher program`) from `Closing.Input.CalleeEntryReady.contractCallRefines_linked` (claim
  level 1 under the contract scope; the fragment is `contract`); at the once reads of closed terms
  of a body without ground statics that the once route does not take
  (`Tactic.Codegen.ContractOnce`), the search has their once targets too, `body_ready` states
  `CalleeBodyReadyWith` at the table `f.codegen.cells` of the closed terms read over
  `Closing.Input.contractCellFunctions`, and `refines` states `∀ value, (∀ entry ∈
  f.codegen.cells, GeneratedValueType (value entry.1) entry.2.1) →
  EndToEnd.ContractOnceCallRefines …` from
  `Closing.Input.CalleeEntryReady.contractOnceCallRefines_linked`, under the premise that the once
  cells read are warm (`OnceStatics.Warm` of the caller world); a body whose search under the
  contract profile leaves a hole keeps the residual of the body validator (G);
* G (residual), on the validator route when the search leaves holes in the
  witness (nodes the validator has no case for, or whose check fails under
  `BodyProfile.dispatcher`, such as a field projection, whose case needs the
  projection helpers of the generated main program): I adds
  `f.codegen.holes`, the bodies under the holes, and `f.codegen.residual :
  Prop`, the obligation `∀ hole ∈ f.codegen.holes, CalleeBodyReady … hole`
  over the same program, runtime, primitives and generated callee as
  `body_ready`. Without a closing tactic the declaration is not certified, and
  the rejection carries the residual (`Rejection.residual?`). With a closing
  tactic (`certify_codegen f by tac`), the tactic proves `f.codegen.residual`,
  and `body_ready` comes from ONE kernel evaluation of `BodyModule.check` on
  the witness and of its holes (`BodyModule.check_sound_of_holes`); `refines`
  is then the same statement as in the automatic case. When the validator
  certifies the body by itself, I adds the same `f.codegen.holes`, `[]`, and
  `f.codegen.residual`;
* A (audit): the axioms of every generated theorem are within
  `propext`, `Classical.choice` and `Quot.sound`;
* V (validation), for the executable on a module with constants named like those the
  certification of `f` adds (`certificateOwner?`, any suffix: `record`, `refines`, `returns`,
  `total`, `residual`, ...): `checkCertificate` accepts each only when it is the constant generated
  afresh under its name, every constant they depend on agrees with the generated constants, and
  their axioms pass the same audit; any other constant named like a certificate rejects.

The verdict `certified` names kernel-checked theorems of the environment; a
rejection names its phase and its reason. The command `certify_codegen` calls
`certifyDeclaration`. The executable `certify` runs R and B in the environment
of the module (`recordDeclaration`, `bridgeRecorded`) and the other phases in
an environment that imports `Tactic.Codegen.Certify` (`addRecorded`,
`certifyRecorded`), so the module need not import it; `calleesOf` gives the
external C functions and the functions of `lean.h` the module's code calls. A declaration named like a
certificate is never trusted by its name: `certifyDeclaration` rejects it, and
`checkCertificate` compares it with the certificate generated afresh.

The texts and diagnostics of the rejections are in `Tactic.Codegen.Diagnostics`;
phase V (`checkCertificate`) is in `Tactic.Codegen.Validation`; the helpers that
state `returns` (`resultsOf`, `ReturnPath`) are in `Tactic.Codegen.Returns`.

The verdict types, `DecisionM` and the phases R, B and S are in `Tactic.Codegen.Decision`;
the call route C is in `Tactic.Codegen.CallRoute`.
-/

namespace LeanCodegen.Tactic.Codegen

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic
-- The LCNF compiler takes more than the default heartbeats on this body.
set_option maxHeartbeats 400000 in
/--
K to A for the declaration `f`, whose recording `f.codegen.record` is a
constant of the environment that evaluates to `recording` and passes the
bridge check: decide whether the C code of `f` is certified, adding the
declarations under `f.codegen` that certify it. The environment holds
`EndToEnd.Closing`; it need not hold `f`. `counts` is `constructorCounts f` in
an environment that holds `f`: the constructor counts of the source types of
`f`'s parameters, which give the tags of a `cases` block's default alternative
in `f.codegen.returns`. `optionParameter` is `optionParameter f` in that
environment: when it holds, the object-tag path certifies `f` under
`Config.lp64InlineClosure`. When `shaped` holds, `optionParameter` does not, and the body of `f`
in the evaluation under `Config.lp64` is a candidate of the shaped route
(`Shaped.candidate?`, a body of the callee route, whose search has the other definitions that it
reaches as call targets), `taken` is set, `f` is evaluated under
`Config.lp64InlineClosure` and certified by the shaped route (`Shaped.certify?`) or rejected.
`noTotal?` is `noTotalReason? f` in that environment: when it is
`some reason`, `f` takes neither the call route nor a total, and `reason` is the
`totalReason?` of the result. `spent` collects the nodes of the impure LCNF
body and the costs of the steps as they finish. On the validator route it adds
`f.codegen.holes` and `f.codegen.residual` with a closing tactic `closeResidual?`
or without one: when the body validator certifies the body by itself
(`BodyModule.validate_sound`), they are `[]` and `∀ hole ∈ [], …`, as with a
closing tactic when the checked search leaves no hole, so that
`certify_codegen f by tac` and the executable, which runs no tactic of the module, then
add declarations of the same names, the same definitions and theorems of the
same statements. When the call route takes a body that S selects for no other route and does not
certify it, S selects the body for the line route when the line route takes it, `callsFailure`
is set to the call route's rejection, and `totalReason?` is the call route's reason.
-/
def certifyRecordedCostingWith (shaped : Bool) (taken : IO.Ref Bool)
    (callsFailure : IO.Ref (Option Rejection))
    (spent : IO.Ref (Nat × Array StepCost)) (f : Name)
    (recording : Recording) (counts : List (Option Nat)) (optionParameter : Bool)
    (closeResidual? : Option (MVarId → TermElabM Bool) := none)
    (noTotal? : Option String := none) :
    DecisionM Certified := do
  let push (cost : StepCost) : DecisionM Unit :=
    spent.modify fun (nodes, costs) => (nodes, costs.push cost)
  let ns := f ++ `codegen
  let recordName := ns ++ `record
  -- K
  let object := optionParameter
  -- With `noTotal?`, neither the call route nor a total: the routes of level (1) and (2).
  let candidate? (evaluation : Evaluation) : MetaM (Option Nat) :=
    if noTotal?.isSome then pure none else callsCandidate? f object evaluation
  -- The call route may give the total of a body with erased parameters as well (phase C).
  let totalCandidate? (evaluation : Evaluation) : MetaM (Option Nat) :=
    if noTotal?.isSome then pure none else callsTotalCandidate? f object evaluation
  -- The line route takes no body that the call route may take: the call route takes no body
  -- that reaches a definition without a scalar signature (`callsTotal`), where a specialization
  -- has the signature of its key (`Calls.specializationNode`); the line route keeps a body that
  -- reaches a `Char` signature (`charSignature`) or a structure with a scalar field
  -- (`LeanScalar.wrapSignature`).
  let lineAllowed (evaluation : Evaluation) : MetaM Bool := do
    let some index ← candidate? evaluation | return true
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
  -- `lean_obj_tag`. `object` is the route, `inline` the configuration.
  let lp64Compiled? := if shaped && !object && closeResidual?.isNone then
      some (evaluate Config.lp64 recording)
    else none
  -- On the module route, the call targets of the search of a candidate are the other definitions
  -- that `f` reaches (`Module.memberBodies?`), when that search leaves no hole in their bodies,
  -- whose increments and decrements are persistent; `f` is not one of them.
  let shapedTargets (evaluation : Evaluation) : MetaM (Array (Option Name)) := do
    let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return #[]
    let some (targetNames, bodies) := Module.memberBodies? evaluation index | return #[]
    let callees := targetNames.extract 1 targetNames.size
    if bodies.all Module.persistentCounts && (← Module.holeFree callees bodies) then
      return callees
    return #[]
  let shapedCandidate? : Option Shaped.Candidate ← match lp64Compiled? with
    | some (.ok evaluation) =>
      match evaluation.definitions.findIdx? (·.declaration.name == f) with
      | some index =>
        let some definition := evaluation.definitions[index]? | pure none
        match definition.declaration.value with
        | .code code =>
          if (parameterRejection definition.declaration.params.toList).isSome then
            Shaped.candidate? definition.declaration.params code (← shapedTargets evaluation)
              ((← Calls.lineHeaders evaluation index (mkConst ``Unit.unit)).map
                fun header => some header.row.function).toArray
          else pure none
        | _ => pure none
      | none => pure none
    | _ => pure none
  let wrapperCandidate? ← Wrapper.candidate? f lp64Compiled? shapedCandidate?
  -- The counted route at the inline-closure header (`Counted.Context.header`): a body that is not
  -- the shaped or wrapper route's, that the call route may not take, and whose module the counted
  -- route may take (`Counted.takesCalls`) with a projection or an unboxing in a body
  -- (`Module.projects`), whose facts `BodyProfile.dispatcher` lacks, is evaluated under
  -- `Config.lp64InlineClosure`. A body that calls no other definition of the C file is a module of
  -- its own (`alone`), unless the contract route at that header may take it
  -- (`ContractHeader.candidate`).
  let countedHeader ← match lp64Compiled?, shapedCandidate?, wrapperCandidate? with
    | some (.ok evaluation), none, none => do
      let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | pure false
      let some definition := evaluation.definitions[index]? | pure false
      let .code code := definition.declaration.value | pure false
      let alone := !ContractHeader.candidate lp64Compiled? f
      let some (_, bodies) := Module.memberBodies? evaluation index alone | pure false
      if !(code :: bodies).any Module.projects || (← candidate? evaluation).isSome then
        pure false
      else
        let headerNames := ((← Calls.lineHeaders evaluation index (mkConst ``Unit.unit)).map
          fun header => some header.row.function).toArray
        Counted.takesCalls evaluation index code headerNames alone
    | _, _, _ => pure false
  -- The run-check route at the inline-closure header (`RunCheck.candidate`): a body that no route
  -- above takes, with a nonpersistent decrement, whose nodes the run check takes.
  let runHeader ← match lp64Compiled?, shapedCandidate?, wrapperCandidate? with
    | some (.ok evaluation), none, none =>
      if countedHeader then pure false
      else match evaluation.definitions.find? (·.declaration.name == f) with
        | some definition => RunCheck.candidate definition.declaration
        | none => pure false
    | _, _, _ => pure false
  let routed := shapedCandidate?.isSome || wrapperCandidate?.isSome || countedHeader || runHeader
  let contractHeader := !routed && ContractHeader.candidate lp64Compiled? f
  -- The contract route for a module with members (`ContractModule.candidate`), for a body that no
  -- route above takes, at the inline-closure header when a body of the module projects or unboxes
  -- an object; a candidate at the header that the route does not take is rejected, and
  -- `certifyRecordedCosting` decides it again under `Config.lp64`.
  let contractModule? := if !routed && !contractHeader then
      ContractModule.candidate lp64Compiled? f
    else none
  let contractModuleHeader := contractModule? == some true
  -- The call route at the dispatcher (`Calls.dispatcherNodes`): a body that no route above takes,
  -- that the call route may take, in a lowered file whose bodies call a function with a node at
  -- the dispatcher (`Calls.bodiesCallDispatcher`: `lean_nat_to_int`, the `Int` functions and
  -- `lean_intN_of_nat`), whose `Computes` theorems (such as
  -- `Tactic.Header.NatToInt.computes_natToInt_small`) call the internal `lean_unbox` of the
  -- inline-closure header, is evaluated under `Config.lp64InlineClosure`; a rejection there is
  -- decided again under `Config.lp64`. So is a body whose lowered file calls a `Nat` comparison
  -- (`Calls.bodiesCallNatDec`, `natDec`; its rows call the adapted `lean_is_scalar`) and that
  -- neither the closure route below nor a route above takes, except the contract module route
  -- under `Config.lp64` (`ContractModule.candidate` = `some false`), which then runs at the
  -- inline-closure header too, beside the call route's level-(3) claim at the dispatcher.
  let natDec := match lp64Compiled? with
    | some (.ok evaluation) => !routed && !contractHeader && contractModule? != some true &&
      Calls.bodiesCallNatDec evaluation && (ClosureRoute.candidate? evaluation f).isNone
    | _ => false
  let dispatcherHeader ← match lp64Compiled? with
    | some (.ok evaluation) =>
      if routed || contractHeader || (contractModule?.isSome && !natDec) then pure false
      else if Calls.bodiesCallDispatcher evaluation || natDec then
        pure (← candidate? evaluation).isSome
      else pure false
    | _ => pure false
  if routed || contractHeader || contractModuleHeader || dispatcherHeader then taken.set true
  -- The closure route (`ClosureRoute.candidate?`): a root that no route above takes, whose lowered
  -- body allocates a closure of an internal function and passes it to an internal function, is
  -- evaluated under `Config.lp64InlineClosure`, whose header defines the `lean_unbox` and
  -- `lean_box` that the code of the closure calls; the call route does not take it
  -- (`lean_alloc_closure` has no header row).
  let closureHeader := match lp64Compiled? with
    | some (.ok evaluation) =>
      !(routed || contractHeader || contractModule?.isSome || dispatcherHeader) &&
        (ClosureRoute.candidate? evaluation f).isSome
    | _ => false
  let inline := object || routed || contractHeader || contractModuleHeader || dispatcherHeader ||
    closureHeader
  let (cfg, configName, factsName, reservedName, reservedEqName) := if inline then
      (Config.lp64InlineClosure, ``Config.lp64InlineClosure, ``Config.lp64InlineClosureFacts,
        ``lp64InlineClosureReservedNumbers, ``lp64InlineClosureFacts_reservedNumbers)
    else (Config.lp64, ``Config.lp64, ``Config.lp64Facts, ``lp64ReservedNumbers,
      ``lp64Facts_reservedNumbers)
  let lp64 := mkConst configName
  let facts := mkConst factsName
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
  -- may take it (`callsCandidate?`).
  let selected? : Option (Except Rejection BodySelection) ← match compiled with
    | .ok evaluation =>
        if (globalsRejection? evaluation inline configName).isNone then
          -- The line route takes no body that the call route may take.
          let line ← lineAllowed evaluation
          let attempt : TermElabM (Except Rejection BodySelection) :=
            ExceptT.run (selectBody spent f recording object evaluation line)
          match ← (ExceptT.lift attempt : DecisionM (Except Rejection BodySelection)) with
          | .ok selection =>
            -- A callee route body whose calls the module route may take (`Module.takesCalls`,
            -- with the header targets `Calls.lineHeaders`), or the counted route on the module
            -- route (`Counted.takesCalls`), goes through the line route when it passes the line
            -- route's checks.
            let headerNames := ((← Calls.lineHeaders evaluation selection.index
              (mkConst ``Unit.unit)).map fun header => some header.row.function).toArray
            if line && selection.callee && !selection.line && closeResidual?.isNone && (runHeader ||
                (← Module.takesCalls evaluation selection.index selection.code headerNames) ||
                  (← Counted.takesCalls evaluation selection.index selection.code headerNames)) then
              let lineAttempt : TermElabM (Except Rejection BodySelection) :=
                ExceptT.run (selectBody spent f recording object evaluation line true)
              pure (some (← (ExceptT.lift lineAttempt : DecisionM _)))
            else pure (some (.ok selection))
          | .error rejection =>
            if (← candidate? evaluation).isSome then
              pure (some (.error rejection))
            else throwThe Rejection rejection
        else pure none
    | .error _ => pure none
  -- The rejection before K of a body that the once route reads first, which it keeps when the
  -- once route does not take it (`Tactic.Codegen.Once`).
  let mut onceRejection? : Option String := none
  -- The rejection before K of a candidate of the contract module route, which it keeps when the
  -- route does not take it.
  let mut contractModuleRejection? : Option String := none
  -- G before K, when no tactic closes residuals: a callee route body with a hole of the search
  -- without node checks (`uncheckedHoleRejection?`) or a `pap` of `Counted.papRejection?`.
  if closeResidual?.isNone && wrapperCandidate?.isNone && !runHeader then
    if let some (.ok selection) := selected? then
      if selection.callee then
        let module := match compiled with
          | .ok evaluation =>
            if selection.line then Module.memberBodies? evaluation selection.index else none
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
        -- The once route takes the closed terms that a body without ground statics reads, with or
        -- without header calls, in a recording of at most `Once.maxDeclarations` declarations
        -- (`Once.onceReadsWithin`).
        let onceNames := match compiled with
          | .ok evaluation => if !staticNames.isEmpty then #[] else
              ((Once.onceReadsWithin recording evaluation.functions selection.code).map
                (·.name)).toArray
          | .error _ => #[]
        if let some reason :=
            (← uncheckedHoleRejection? f selection module headerNames staticNames
              (match compiled with
                | .ok evaluation => Statics.outsideReason? evaluation.functions
                | .error _ => fun _ => none)) <|>
            Counted.papRejection? compiled selection.index then
          -- A candidate of the contract module route, whose member bodies call comparisons of the
          -- registry, goes on to the route (`contractModuleRejection?`). A body with once reads
          -- is checked again with the closed terms read as statics; it keeps this rejection when
          -- that check rejects too, when a step of K rejects it, or when the once route does not
          -- take it (`onceRejection?`).
          if contractModule?.isSome then
            contractModuleRejection? := some reason
          else
            if onceNames.isEmpty then
              reject "G (residual)" reason
            if ((← uncheckedHoleRejection? f selection module headerNames onceNames) <|>
                Counted.papRejection? compiled selection.index).isSome then
              reject "G (residual)" reason
            onceRejection? := some reason
  -- The steps of K before the routes, under the recursion limit `recordingRecDepth` of the
  -- recording they evaluate: under the default limit the kernel stops with deep recursion on
  -- `evaluation_eq` of `Lean.Parser.Tactic.simpArith` (Init.Meta), of 38 declarations. A body that
  -- the once route reads first keeps its rejection before K when one of them rejects it
  -- (`onceRejection?`).
  let inKernel {α : Type} (action : TermElabM α) : DecisionM α :=
    tryCatchThe Rejection (inPhase "K (kernel evaluation)"
        (withOptions (maxRecDepth.set · recordingRecDepth) action)) fun rejection =>
      match onceRejection? with
      | some reason => reject "G (residual)" reason
      | none => throwThe Rejection rejection
  let mut kernelHeartbeats : Array (String × Nat) := #[]
  -- Whether `refines` is `ContractCallRefines` (the fragment `contract`).
  let mut contractRoute := false
  -- The ground statics of the ground route (`Tactic.Codegen.Statics`; the fragment `ground`).
  let mut groundStatics? : Option (Expr × Array (Name × String) × Option Statics.HeaderCalls) :=
    none
  -- The closed terms that the body of the once route reads, the kernel cost of its claim and the
  -- outcome of the attempt at its cold claim (`Tactic.Codegen.Once`; the fragment `once`).
  let mut onceRead? : Option (List Name × KernelCost × Once.ColdOutcome) := none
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
  let mut renderText := text
  if (← getEnv).contains renderName then
    match (← getConstInfo renderName).type.eq? with
    | some (_, _, existing) => renderText := existing
    | none => reject "K (kernel evaluation)" s!"{renderName} is not an equation"
  else
    let type ← mkEq (mkApp render sectionsE) text
    let proof ← `(term| by
        simp only [$(mkCIdent sectionsName):ident,
          LeanCodegen.EmitC.Clight.GeneratedSections.render,
          LeanCodegen.EmitC.InitializationClight.Program.render,
          LeanCodegen.EmitC.InitializationClight.Section.render,
          LeanCodegen.EmitC.InitializationClight.importedDeclarationText,
          LeanCodegen.EmitC.InitializationClight.renderStatements,
          LeanCodegen.EmitC.InitializationClight.Statement.render,
          LeanCodegen.EmitC.Surface.Expr.render, LeanCodegen.EmitC.Surface.IntegerSuffix.render,
          List.map_cons, List.map_nil]
        decide +kernel)
    let kernel ← inKernel do
      let value ← withDeclName renderName <| withOptions (Elab.async.set · false) <|
          Term.withoutErrToSorry do
        let value ← elabTermEnsuringType proof type
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars value
      addTheorem renderName type value
        s!"The sections `{sectionsName}` render to the initialization text of \
          `{recordName}`, the text of every declaration of the module that shares them."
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
    let string := mkConst ``String
    -- `evaluation.sections.render = sections.render = renderText = text`; the last step is
    -- definitional: the texts of the records of the module that share the sections agree.
    let renderEq := mkAppN (mkConst ``Eq.trans [Level.one])
      #[string, mkApp render evaluationSections, mkApp render sectionsE, text,
        mkAppN (mkConst ``congrArg [Level.one, Level.one])
          #[sectionsType, string, evaluationSections, sectionsE, render, mkConst sectionsEqName],
        mkAppN (mkConst ``Eq.trans [Level.one])
          #[string, mkApp render sectionsE, renderText, text, mkConst renderName,
            mkApp2 (mkConst ``Eq.refl [Level.one]) string text]]
    if filtered then
      let value := mkAppN (mkConst ``Evaluation.definedChecks_of_definedGlobalsTest_of_eq)
        #[lp64, facts, recordE, evaluationE, evaluationBits, renderEq, evaluationBits_eq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)]
      addTheorem checksName (← inferType value) value
        s!"The checks of `{evaluationName}` that `evaluate` does not compute, against the header \
          of `{configName}` without the declarations that its lowered definitions define \
          (`Evaluation.DefinedChecks`): its sections render to the initialization text of \
          `{recordName}` (`{renderName}`), and, from `Evaluation.definedGlobalsTest`, the names \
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
          render to the initialization text of `{recordName}` (`{renderName}`), and, from \
          `Evaluation.globalsCheck`, the names of its lowered globals are distinct, the \
          CompCert helpers and the header of `{configName}` define none of them, and every \
          direct call to a function whose prototype the lowering drops names one of the \
          assembled definitions."
  kernelHeartbeats := kernelHeartbeats.push ("checks", kernel.heartbeats)
  push (← StepCost.since mark "checks" [checksName] kernel)
  mark ← Mark.now
  -- S
  let selection ← match selected? with
    | some selection => pure selection
    | none =>
      let line ← lineAllowed evaluation
      let attempt : TermElabM (Except Rejection BodySelection) :=
        ExceptT.run (selectBody spent f recording object evaluation line)
      (ExceptT.lift attempt : DecisionM (Except Rejection BodySelection))
  -- The reason of a failed call route, which the total of the line route after it reports.
  let mut callsReason? : Option String := none
  let selection ← match selection with
    | .ok selection => pure selection
    | .error rejection => do
      -- C: a body with calls that no route selects, through the call route. The call route
      -- builds the inputs of the callees from `Evaluation.Checks` (`callsInputOf`), so a
      -- `filtered` input keeps the rejection of S.
      if filtered then throwThe Rejection rejection
      -- C: a root of the closure route, by `ClosureRoute.certifyClosure` or its rejection.
      if closureHeader then
        if let some (closureIndex, shape) := ClosureRoute.candidate? evaluation f then
          return ← ClosureRoute.certifyClosure spent f evaluation closureIndex shape recordE
            evaluationE (mkConst validName) (mkConst checksName) kernelHeartbeats rejection
      let some calleeIndex ← candidate? evaluation | throwThe Rejection rejection
      let env ← getEnv
      let calls : Except Rejection Certified ← tryCatchThe Rejection
        (Except.ok <$> certifyCalls spent f configName evaluation calleeIndex recordE evaluationE
          (mkConst validName) (mkConst checksName) kernelHeartbeats rejection closeResidual?)
        fun callsRejection => pure (Except.error callsRejection)
      let callsRejection ← match calls with
        | .ok certified => return certified
        | .error callsRejection => pure callsRejection
      -- The line route, which `lineAllowed` kept from S because the call route may take
      -- the body, when it takes the body; the call route's rejection otherwise, and as the
      -- rejection of every later phase (`certifyRecordedCosting`).
      if ← lineAllowed evaluation then throwThe Rejection callsRejection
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
      fragmentText⟩ := selection
  let declaration := functionEvaluation.declaration
  let parameters := declaration.params.toList
  let objectText := objectFragmentText objectFragment
  let fragmentE := match fragment with
    | .return => mkConst ``Fragment.return
    | .straightLine => mkConst ``Fragment.straightLine
    | .casesLine => mkConst ``Fragment.casesLine
  let objectFragmentE := match objectFragment with
    | .tag => mkConst ``ObjectFragment.tag
    | .field => mkConst ``ObjectFragment.field
  let inputName := ns ++ `input
  let inputE := mkConst inputName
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
        closing theorem \
        `EndToEnd.Closing.Input.{if object then "objectRefines"
          else if shapedCandidate?.isSome then
            if (Module.members? evaluation index).isSome then
              "shapedModuleCallRefines_of_validateShaped"
            else "shapedCallRefines_of_validateShaped"
          else if wrapperCandidate?.isSome then "wrapperCallRefines"
          else if line then "LineCalleeReady.callRefines"
          else if callee then "CalleeReady.callRefines" else "refines"}`."
  push (← StepCost.since mark "input" [inputName])
  mark ← Mark.now
  let readyName := ns ++ `ready
  let (readyType, readyValue, readyDoc, parts) := if object then
      (mkApp2 (mkConst ``Closing.Input.ObjectReady) inputE objectFragmentE,
        mkAppN (mkConst ``Closing.Input.of_objectCheck_of_evaluation_eq)
          #[inputE, objectFragmentE, evaluationBits, evaluationBits_eq,
            mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)],
        s!"The body of `{f}` is ready for the fragment `{objectText}` of the object-tag \
          closing theorem (`Closing.Input.ObjectReady`), from the kernel's reduction of \
          `Closing.Input.objectCheck` to `true` on the input with the evaluation's \
          identifiers computed from character lists.", objectReadinessParts)
    else if line then
      (mkApp (mkConst ``Closing.Input.LineCalleeReady) inputE,
        mkAppN (mkConst ``Closing.Input.of_lineCalleeCheck_of_evaluation_eq)
          #[inputE, evaluationBits, evaluationBits_eq,
            mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)],
        s!"The body of `{f}` is ready for the line route of the validator \
          (`Closing.Input.LineCalleeReady`): its parameters are scalars of the rows or objects \
          and its body is of the line route (`Closing.LineReady`) with the globals \
          `Closing.lineGlobals`, from the kernel's reduction of \
          `Closing.Input.lineCalleeCheck` to `true` on the input with the evaluation's \
          identifiers computed from character lists.", calleeReadinessParts)
    else if callee then
      (mkApp (mkConst ``Closing.Input.CalleeReady) inputE,
        mkAppN (mkConst ``Closing.Input.of_calleeCheck_of_evaluation_eq)
          #[inputE, evaluationBits, evaluationBits_eq,
            mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)],
        s!"The body of `{f}` is ready for the validator route of the closing theorem \
          (`Closing.Input.CalleeReady`): its parameters are scalars of the rows or objects and \
          its body is of the fragment `casesLine` after increments, field projections, `UInt32` \
          unboxes, partial applications and constructors (`Closing.ProjectedLineReady`), from \
          the kernel's \
          reduction of `Closing.Input.calleeCheck` to `true` on the input with the evaluation's \
          identifiers computed from character lists.", calleeReadinessParts)
    else
      (mkApp2 (mkConst ``Closing.Input.Ready) inputE fragmentE,
        mkAppN (mkConst ``Closing.Input.of_check_of_evaluation_eq)
          #[inputE, fragmentE, evaluationBits, evaluationBits_eq,
            mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)],
        s!"The body of `{f}` is ready for the fragment `{fragment.text}` of the closing \
          theorem (`Closing.Input.Ready`), from the kernel's reduction of \
          `Closing.Input.check` to `true` on the input with the evaluation's identifiers \
          computed from character lists.", readinessParts)
  let readyAttempt : TermElabM (Except String KernelCost) := do
    try
      .ok <$> addTheorem readyName readyType readyValue readyDoc
    catch error => return .error (← error.toMessageData.toString)
  let kernel ← match ← readyAttempt with
    | .ok kernel => pure kernel
    | .error kernelError =>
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
  let paramsName := ns ++ if callee then `declaration else `params
  let (programE, functionE, paramsE, codeE) ← inPhase "I (instantiation)" do
    addDefinition (ns ++ `program) (← inferType program) program
      s!"The CompCert program assembled from the C file of `{recordName}`, with the \
        checked composite environment of the header of `{configName}`."
    addDefinition (ns ++ `function) (← inferType function) function
      s!"The Clight function of the C definition of `{f}`."
    if callee then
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
  let mut totalScope? : Option TotalScope := none
  let mut totalKernel : KernelCost := {}
  let mut groundFallback? : Option String := none
  -- On the callee and line routes, the call targets include the functions of `lean.h` with a
  -- header row (`Calls.lineHeaders`), linked to the functions of the module or of the
  -- declaration (`f.codegen.links`).
  let headers ← if callee then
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
  -- does not take the body.
  let moduleCosts? ← match if callee && line && !inline && !filtered then
      Module.members? evaluation index else none with
    | none => pure none
    | some members =>
      let env ← getEnv
      let hooks : Module.Hooks :=
        { addDefinition := fun name type value doc => addDefinition name type value doc
          addTheorem := fun name type value doc =>
            (·.heartbeats) <$> addTheorem name type value doc }
      let attempt : TermElabM (Option (Array (Name × Nat))) := do
        try
          some <$> Module.certify hooks
            { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
              checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq,
              headerNames := (headers.map fun header => some header.row.function).toArray,
              headerTargets := fun program functions namesNodup =>
                headers.map (·.target program functions namesNodup),
              links? := if headers.isEmpty then none else
                some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE) }
        catch _ =>
          setEnv env
          pure none
      (attempt : DecisionM _)
  -- The contract module route (`ContractModule.certify`), for a candidate
  -- (`ContractModule.candidate`) of the line route that the module route does not take.
  -- A candidate that the route does not take is rejected with the route's error.
  let contractModuleAttempt? ← match if callee && line && moduleCosts?.isNone &&
      contractModule?.isSome && closeResidual?.isNone && !filtered && !object then
      Module.members? evaluation index else none with
    | none => pure none
    | some members =>
      -- Beside the call route's level-(3) claim at the dispatcher (`natDec`), the kernel checks
      -- the theorems of the route under the limit of the call route (`addCallsTheorem`): under
      -- the default limit, in `lake build`, it stops with deep recursion on `f.codegen.body_ready`
      -- of the roots of tests/LeanCodegenTest/Decide/NatDecDispatcher.lean.
      let hooks : Module.Hooks :=
        { addDefinition := fun name type value doc => addDefinition name type value doc
          addTheorem := fun name type value doc =>
            (·.heartbeats) <$> if natDec then addCallsTheorem name type value doc
              else addTheorem name type value doc }
      let moduleLinksE := if headers.isEmpty then mkApp (mkConst ``List.nil [0]) Calls.linkType
        else mkConst linksName
      let moduleLinkedE := if headers.isEmpty then Calls.externLinksNil
        else Calls.externLinked headers (mkConst linksName) linkedE
      some <$> (ContractModule.attempt hooks
        { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
          checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq }
        inline headers moduleLinksE moduleLinkedE : DecisionM _)
  let contractModuleCosts? := contractModuleAttempt?.bind Except.toOption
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
        !filtered && !runHeader then
      let headerNames := (headers.map fun header => some header.row.function).toArray
      let headerTargets := fun program functions namesNodup =>
        headers.map (·.target program functions namesNodup)
      let links? := if headers.isEmpty then none else
        some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE)
      (Counted.certify?
        { addDefinition := fun name type value doc => addDefinition name type value doc
          addTheorem := fun name type value doc =>
            (·.heartbeats) <$> addTheorem name type value doc }
        { f, line, inputE, programE, functionE, paramsE, codeE, readyName,
          bodyReadyName := ns ++ `body_ready, refinesName, headerNames, headerTargets, links?,
          header := countedHeader,
          module? := if line && (!inline || countedHeader) then
              (Module.members? evaluation index countedHeader).map fun members =>
                { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
                  checksE := mkConst checksName, evaluationBits,
                  evaluationBitsEq := evaluationBits_eq, headerNames, headerTargets, links? }
            else none
          papTargetsE? := match Module.papTargets evaluation index with
            | [] => none
            | targets => some (mkApp2 (mkConst ``Evaluation.declarationsAt) evaluationE
                (toExpr targets)) } :
          DecisionM _)
    else pure none
  -- The run-check route (`RunCheck.certify?`), for its candidate at the inline-closure header.
  let run? : Option RunCheck.Outcome ←
    if runHeader && callee && line && moduleCosts?.isNone && contractModuleCosts?.isNone then
      (RunCheck.certify?
        { addDefinition := fun name type value doc => addDefinition name type value doc
          addTheorem := fun name type value doc =>
            (·.heartbeats) <$> addTheorem name type value doc }
        { f, inputE, functionE, declarationE := paramsE, codeE, code, readyName, refinesName } :
          DecisionM _)
    else pure none
  -- The shaped route (`Shaped.certify?`), for a candidate (`Shaped.candidate?`); a candidate it
  -- does not take is rejected, and `certifyRecordedCosting` decides it again under `Config.lp64`.
  let shaped? : Option Shaped.Outcome ← match shapedCandidate? with
    | some candidate =>
      if callee && moduleCosts?.isNone && contractModuleCosts?.isNone && counted?.isNone then
        let hooks : Module.Hooks :=
          { addDefinition := fun name type value doc => addDefinition name type value doc
            addTheorem := fun name type value doc =>
              (·.heartbeats) <$> addTheorem name type value doc }
        -- On the module route, the callees of `f` (`Module.shapedMembers`).
        let module? := (Module.members? evaluation index).map fun members inputE inlineE =>
          Module.shapedMembers hooks
            { f, evaluation, members, recordE, evaluationE, validE := mkConst validName,
              checksE := mkConst checksName, evaluationBits, evaluationBitsEq := evaluationBits_eq }
            inputE inlineE
        (Shaped.certify? hooks
          { f, line, candidate, inputE, functionE, declarationE := paramsE, codeE, readyName,
            refinesName, module?,
            headerNames := (headers.map fun header => some header.row.function).toArray,
            headerTargets := fun program functions namesNodup =>
              headers.map (·.target program functions namesNodup),
            links? := if headers.isEmpty then none else
              some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE) } :
          DecisionM _)
      else pure none
    | none => pure none
  let shaped? ← if shaped?.isSome || counted?.isSome || run?.isSome ||
      contractModuleCosts?.isSome || !(callee && line) then pure shaped? else
    (Wrapper.certify? ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
      wrapperCandidate? { f, evaluation, members := [index], recordE, evaluationE,
                          validE := mkConst validName, checksE := mkConst checksName,
                          evaluationBits, evaluationBitsEq := evaluationBits_eq } : DecisionM _)
  if (shapedCandidate?.isSome || wrapperCandidate?.isSome) && shaped?.isNone then
    reject "I (instantiation)" "shaped: the kernel rejects the shaped validator on the body"
  -- A body evaluated under the inline-closure header for the counted route that the route does not
  -- take is rejected, and `certifyRecordedCosting` decides it again under `Config.lp64`.
  if countedHeader && counted?.isNone then
    reject "I (instantiation)" "counted: the kernel rejects the counted validator on the bodies \
      of the module at the inline-closure header"
  -- So is a candidate of the run-check route that the route does not take.
  if runHeader && run?.isNone then
    reject "I (instantiation)" "run check: the kernel rejects the run check on the body at the \
      inline-closure header"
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
      totalReason? := some s!"the contract module route states no total; {refinesName} holds \
        under the contracts of the registry comparisons"
  else if let some outcome := counted? then
    kernelHeartbeats := kernelHeartbeats ++ outcome.theorems.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "counted" (outcome.theorems.toList.map (·.1))
      { heartbeats := outcome.theorems.foldl (· + ·.2) 0 })
    mark ← Mark.now
    totalReason? := some s!"the counted route states no total; {refinesName} has the \
      premise {Counted.premise}"
  else if let some outcome := run? then
    kernelHeartbeats := kernelHeartbeats ++ outcome.theorems.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "run check" (outcome.theorems.toList.map (·.1))
      { heartbeats := outcome.theorems.foldl (· + ·.2) 0 })
    mark ← Mark.now
    totalReason? := some s!"the run-check route states no total; {refinesName} has the \
      premise {RunCheck.premise outcome.headroom}"
  else if let some outcome := shaped? then
    kernelHeartbeats := kernelHeartbeats ++ outcome.theorems.map fun (name, heartbeats) =>
      ((name.replacePrefix ns .anonymous).toString, heartbeats)
    push (← StepCost.since mark "shaped" (outcome.theorems.toList.map (·.1))
      { heartbeats := outcome.theorems.foldl (· + ·.2) 0 })
    mark ← Mark.now
    totalReason? := some s!"the shaped route states no total; {refinesName} has the \
      premises {Shaped.premises outcome.shapesName}"
  else if callee then
    let bodyReadyName := ns ++ `body_ready
    let declarations ← inPhase "I (instantiation)" <|
      mkListLit (← inferType paramsE) [paramsE]
    let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) programE
    let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarations
    let primitivesE := mkApp2 (mkConst ``LeanCodegen.Runtime.Primitives.withPartialApply)
      (mkConst ``LeanCodegen.Source.Model.prims) globalsE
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
    -- G: `f.codegen.holes`, the bodies under the holes `holes` of the witness, and the residual
    -- `f.codegen.residual` over them, whose statement is the result. Both ways of certifying the
    -- body state them, so that with no hole `certify_codegen f by tac` and `certify_codegen f`
    -- add the same declarations.
    let addResidual (holes : Array Expr) (witnessText : String) : TermElabM Expr := do
      addDefinition holesName (mkApp (mkConst ``List [.zero]) codeType)
        (← mkListLit codeType holes.toList)
        s!"The bodies under the holes of the witness `{witnessText}` of the body \
          `{ns ++ `code}` of `{f}`, in order: the nodes the body validator has no case for, or \
          whose check fails, under the profile `BodyProfile.dispatcher`."
      let statement ← withLocalDeclD `hole codeType fun hole => do
        let member ← mkAppM ``Membership.mem #[mkConst holesName, hole]
        withLocalDeclD `member member fun memberFVar => do
          mkForallFVars #[hole, memberFVar] (← readyOf hole)
      addDefinition residualName (mkSort .zero) statement
        s!"The residual obligation of the validator route for `{f}`: every body under a \
          hole of the witness of `{ns ++ `code}` (`{holesName}`) is certified over the \
          generated callee of the declaration (`CalleeBodyReady`), for the program, \
          runtime and primitives of `{ns ++ `body_ready}`."
      pure statement
    let attempt : TermElabM (Except String KernelCost) := do
      try
        unless holes.isEmpty && closeResidual?.isNone do
          throwError "the witness {Body.witnessFormat witness} has holes"
        let witnessE ← Body.witnessExpr witness
        let valid ← mkAppM ``CompCert.V318.Concrete.Runtime.BodyModule.validate
          #[profileE, moduleE, declarations, calleeE, witnessE, codeE]
        let validEq ← mkEq valid (mkConst ``Bool.true)
        let type ← mkAppM ``CompCert.V318.Concrete.Runtime.CalleeBodyReady
          #[mkApp (mkConst ``Closing.Input.programCertificate) inputE, programE, runtimeE,
            mkConst ``EndToEnd.dispatcherIds, declarations, primitivesE, functionsE, calleeE,
            codeE]
        let goal ← mkFreshExprMVar type
        Body.applyWith goal.mvarId!
          ``CompCert.V318.Concrete.Runtime.BodyModule.validate_sound
          #[← mkExpectedTypeHint
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
            validEq]
        let value ← instantiateMVars goal
        .ok <$> addTheorem bodyReadyName type value
          s!"The body `{ns ++ `code}` of `{f}` is certified over the generated callee of its \
            declaration (`CalleeBodyReady`), for the runtime of the closed theorems \
            `EndToEnd.dispatcher {ns ++ `program}` and the top-half primitives with the \
            partial applications at the arities of the declaration: one kernel evaluation of \
            `BodyModule.validate` under the profile `BodyProfile.dispatcher` on the witness \
            `{Body.witnessFormat witness}` (`BodyModule.validate_sound`)."
      catch error => return .error (← error.toMessageData.toString)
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
    -- Whether the contract route calls the lowered `lean_int_add`, `lean_int_sub` or
    -- `lean_int_mul` (`Calls.intArithNode?`): its claim is `EndToEnd.IntArithCallRefines`, or
    -- `EndToEnd.HeaderIntArithCallRefines` at the inline-closure header.
    let mut contractIntArith := false
    -- The table `f.codegen.cells` of the contract route at once reads and the closed terms read
    -- (`Tactic.Codegen.ContractOnce`).
    let mut contractCells? : Option (Expr × List Name) := none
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
          -- (`cellReads` below) the search has their once targets, at the cells `f.codegen.cells`
          -- (`ContractOnce.bodyReady`), and `refines` states `ContractOnceCallRefines`.
          -- The ground route: the body reads the ground statics `f.codegen.statics` of its unit,
          -- and `refines` states `GroundCallRefines` at every source address of the statics.
          let statics := Statics.staticReads evaluation.functions code
          let ground : TermElabM (Option (Expr × KernelCost)) := do
            let env ← getEnv
            try
              let staticsName := ns ++ `statics
              let staticsE ← Statics.staticsExpr statics
              addDefinition staticsName (← inferType staticsE) staticsE (Statics.staticsDoc f)
              let (type, value, witnessText) ← Statics.bodyReady
                (mkApp (mkConst ``Closing.Input.programCertificate) inputE) programE runtimeE
                declarations primitivesE calleeE profileE (mkConst staticsName) codeE headerCalls?
              discard <| addResidual #[] witnessText
              let kernel ← addTheorem bodyReadyName type value
                (Statics.bodyReadyDoc ns f witnessText headerCalls?.isSome ++
                  Module.profileDoc filtered "BodyProfile.dispatcher")
              return some (mkConst staticsName, kernel)
            catch _ =>
              setEnv env
              return none
          -- The ground and once routes are tried at a body with header calls too: they search it
          -- with the header targets at the function map of the links (`headerCalls?`).
          let ground? ← if closeResidual?.isNone && !statics.isEmpty then
              ground else pure none
          -- The once route: the body reads closed terms through their once cells at any `let`
          -- (`Once.onceReadsWithin`), it has no hole at the table `f.codegen.cells` of these
          -- cells with no static, and `refines` states `OnceCallRefines` under the premise
          -- `OnceStatics.Warm` of the caller world, with the calls of the header links closed at a
          -- body with header calls. When the kernel rejects its body or its claim, the body keeps
          -- its rejection before K (`onceRejection?`). At a body whose once reads are scalar
          -- once reads at its head (`Once.headReads`), it also states `refines_cold`,
          -- `OnceColdCallRefines` under the premise `OnceInitRefines` of each initializer
          -- (`Once.refinesColdClaim`), with the header links of the body, when the kernel accepts
          -- it within the heartbeats left, and keeps the warm claim alone otherwise, with the error
          -- of a failed attempt in the reason (`Once.tryCold`); a body with a once read after its
          -- head keeps the warm claim alone. Its kernel checks run under the recursion limit
          -- `recordingRecDepth`, as the steps of K (`inKernel`).
          let once : TermElabM
              (Option (List Name × KernelCost × KernelCost × Once.ColdOutcome)) :=
              withOptions (maxRecDepth.set · recordingRecDepth) do
            let reads := Once.onceReadsWithin recording evaluation.functions code
            if reads.isEmpty then return none
            let names := reads.map (·.name)
            let env ← getEnv
            try
              let cellsName := ns ++ `cells
              let cellsE ← Once.cellsE reads
              addDefinition cellsName (← inferType cellsE) cellsE (Once.cellsDoc f names)
              let (type, value, witnessText) ← Once.bodyReady
                (mkApp (mkConst ``Closing.Input.programCertificate) inputE) programE runtimeE
                declarations primitivesE calleeE profileE inputE (mkConst cellsName) codeE reads
                headerCalls?
              discard <| addResidual #[] witnessText
              let kernel ← addTheorem bodyReadyName type value
                (Once.bodyReadyDoc ns f witnessText (linked := headerCalls?.isSome) ++
                  Module.profileDoc filtered "BodyProfile.dispatcher")
              let (claimType, claimValue) ← Once.refinesClaim inputE entryReadyE calleeBodyE
                (mkConst bodyReadyName) (mkConst cellsName) programE functionE paramsE codeE
                headerCalls?
              let claimKernel ← addTheorem refinesName claimType claimValue
                (Once.refinesDoc ns f paramsE.constName! names headerCalls?.isSome)
              -- Not applicable (none) without a head chain of scalar once reads with no once read
              -- after it, or when the heartbeats left do not fit; an error of the attempt is a
              -- failure, kept with its message for the reason (`Once.tryCold`).
              let cold : TermElabM Once.ColdOutcome := Once.tryCold do
                let (chain, rest, nextE) ← Once.headReads evaluation.functions code codeE
                if chain.isEmpty || !(Once.codeReads evaluation.functions rest).isEmpty then
                  return none
                -- The cold claim costs about the kernel time of the body and of the warm claim
                -- again: it is tried only when that fits in the heartbeats left.
                let context ← readThe Core.Context
                let used := (← IO.getNumHeartbeats) - context.initHeartbeats
                if context.maxHeartbeats != 0 &&
                    used + 2 * 1000 * (kernel.heartbeats + claimKernel.heartbeats) >
                      context.maxHeartbeats then
                  return none
                let coldRuntimeE := mkApp (mkConst ``EndToEnd.onceColdDispatcher) programE
                let coldCalleeE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callee)
                  #[inputE, entryReadyE, calleeBodyE, programE, coldRuntimeE,
                    ← Module.sameInputE inputE programE]
                -- At a filtered input, the cold profile at the header of its certificate too
                -- (`Module.profileAtInput`).
                let coldProfileE ← Module.profileAtInput inputE (mkApp2
                  (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.onceCold)
                  programE globalsE)
                let (coldType, coldValue, coldWitness) ← Once.bodyReady
                  (mkApp (mkConst ``Closing.Input.programCertificate) inputE) programE
                  coldRuntimeE declarations primitivesE coldCalleeE coldProfileE inputE
                  (← Once.cellsE []) nextE [] headerCalls?
                let coldBodyName := ns ++ `body_ready_cold
                let coldBodyKernel ← addTheorem coldBodyName coldType coldValue
                  (Once.bodyReadyDoc ns f coldWitness "EndToEnd.onceColdDispatcher"
                    "BodyProfile.onceCold" true headerCalls?.isSome ++
                    Module.profileDoc filtered "BodyProfile.onceCold")
                let (type, value) ← Once.refinesColdClaim inputE entryReadyE calleeBodyE nextE
                  (mkConst coldBodyName) programE functionE paramsE codeE chain headerCalls?
                let coldKernel ← addTheorem (ns ++ `refines_cold) type value
                  (Once.refinesColdDoc ns f paramsE.constName! (chain.map (·.1.name))
                    headerCalls?.isSome)
                return some { heartbeats := coldBodyKernel.heartbeats + coldKernel.heartbeats
                              milliseconds := coldBodyKernel.milliseconds +
                                coldKernel.milliseconds }
              return some (names, kernel, claimKernel, ← cold)
            catch _ =>
              setEnv env
              return none
          let once? ← if ground?.isNone && closeResidual?.isNone && statics.isEmpty then once
              else pure none
          let holes := checkedWitness.holes code
          -- The contract route at once reads (`Tactic.Codegen.ContractOnce`): the once reads of a
          -- body without ground statics that the once route does not take, whose once targets the
          -- contract route searches the body with; the holes at them (`ContractOnce.readsCell`)
          -- are no holes of the contract route.
          let cellReads := if contractHeader || !statics.isEmpty || once?.isSome then []
            else Once.onceReadsWithin recording evaluation.functions code
          let contractHoles := holes.filter fun hole => !ContractOnce.readsCell cellReads hole
          -- A body whose rejection before K the once route keeps (`onceRejection?`) keeps it here,
          -- unless its other holes call comparisons of the registry or `Int.ofNat` and it passes
          -- `ContractLine.check`: it is then tried on the contract route at once reads, and keeps
          -- the rejection when that route does not take it.
          let keptOnce? := if once?.isNone then onceRejection? else none
          if let some reason := keptOnce? then
            unless !cellReads.isEmpty && !contractHoles.isEmpty && closeResidual?.isNone &&
                contractHoles.all (fun hole =>
                  (Contract.contractCallee? hole <|> Calls.natToIntCallee? hole).isSome) &&
                CompCert.V318.Concrete.Runtime.ContractLine.check [] [declaration] code do
              reject "G (residual)" reason
          let natToInt? ← tryCatchThe Rejection
            (if closeResidual?.isNone && !checkedHoles.isEmpty then
              inPhase "I (instantiation)"
                (Calls.natToIntNode? evaluation inputE programE namesNodupE inline)
            else pure none)
            fun rejection => match keptOnce? with
              | some reason => reject "G (residual)" reason
              | none => throwThe Rejection rejection
          let natToIntNode? := if holes.any (Calls.natToIntCallee? · |>.isSome) then natToInt?
            else none
          -- The kinds of the Nat arithmetic of `lean.h` that the holes call, or at the
          -- inline-closure header the body, with the lowered functions and slices
          -- (`Calls.natArithNode?`), without once reads.
          let natArithKinds := LeanCodegen.EmitC.NatArithClight.Kind.all.filter fun kind =>
            holes.any (fun hole => (Calls.natArithCall? hole).any (·.1 == kind)) ||
              (contractHeader && Calls.callsNatArith kind code)
          let natArithNodes ← if closeResidual?.isNone && !checkedHoles.isEmpty &&
              cellReads.isEmpty then
              inPhase "I (instantiation)" (natArithKinds.filterMapM
                fun kind => Calls.natArithNode? evaluation inputE namesNodupE inline kind)
            else pure []
          -- The binary `Int` operations that the holes call, or at the inline-closure header the
          -- body, with the lowered functions and slices (`Calls.intArithNode?`), without once
          -- reads and without Nat arithmetic: the claim has the contracts of one of the families.
          let intArithOperations := Calls.intArithOperations.filter fun operation =>
            holes.any (fun hole => (Calls.intArithCall? hole).any (·.1 == operation)) ||
              (contractHeader && Calls.callsIntArith operation code)
          let intArithNodes ← if closeResidual?.isNone && !checkedHoles.isEmpty &&
              cellReads.isEmpty && natArithNodes.isEmpty then
              inPhase "I (instantiation)" (intArithOperations.filterMapM
                fun operation => Calls.intArithNode? evaluation inputE namesNodupE inline operation)
            else pure []
          let holeCallees := contractHoles.mapM fun hole => Contract.contractCallee? hole <|>
            (if natToIntNode?.isSome then Calls.natToIntCallee? hole else none) <|>
            ((Calls.natArithCall? hole).filter fun call =>
              natArithNodes.any (·.kind == call.1)).map (·.2) <|>
            ((Calls.intArithCall? hole).filter fun call =>
              intArithNodes.any (·.operation == call.1)).map (·.2)
          -- G: the residual of the body validator, or its proof by the closing tactic.
          let residualPath : DecisionM KernelCost := do
            if checkedHoles.isEmpty && closeResidual?.isNone then
              reject "S (selection)" s!"callee: the kernel rejects the body validator: \
                {kernelError}"
            -- G
            let residualE ← inPhase "G (residual)"
              (addResidual checkedHoles (toString (Body.witnessFormat checkedWitness)))
            let some closeResidual := closeResidual?
              | let statement ← inPhase "G (residual)" do
                    return (← ppExpr residualE).pretty 1000000
                let holeTexts := (checkedWitness.holes code).toArray.map (codeText names)
                let count := if checkedHoles.size == 1 then "1 hole" else
                  s!"{checkedHoles.size} holes"
                throwThe Rejection {
                  phase := "G (residual)"
                  reason := s!"callee: the body validator leaves {count} in the body of {f} \
                    (witness {Body.witnessFormat checkedWitness}): \
                    {"; ".intercalate holeTexts.toList}; the residual {residualName} is open: \
                    {statement}"
                  residual? := some
                    { name := residualName, statement,
                      witness := toString (Body.witnessFormat checkedWitness),
                      holes := holeTexts } }
            let closing : TermElabM (Except String KernelCost) := do
              try
                let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst residualName)
                unless ← closeResidual goal.mvarId! do
                  throwError "the tactic leaves {residualName} open"
                let residualProof ← instantiateMVars goal
                if residualProof.hasMVar then
                  throwError "the proof of {residualName} has metavariables"
                let witnessE ← Body.witnessExpr checkedWitness
                let checked ← mkAppM ``CompCert.V318.Concrete.Runtime.BodyModule.check
                  #[profileE, moduleE, declarations, calleeE, witnessE, codeE]
                let holesOf ← mkAppM ``CompCert.V318.Concrete.Runtime.BodyWitness.holes
                  #[witnessE, codeE]
                let holesEq ← mkExpectedTypeHint (← mkEqRefl holesOf)
                  (← mkEq holesOf (mkConst holesName))
                let checkedEq ← mkExpectedTypeHint
                  (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
                  (← mkEq checked (mkConst ``Bool.true))
                let type ← readyOf codeE
                let goal ← mkFreshExprMVar type
                Body.applyWith goal.mvarId!
                  ``CompCert.V318.Concrete.Runtime.BodyModule.check_sound_of_holes
                  #[holesEq, checkedEq, residualProof]
                let value ← instantiateMVars goal
                .ok <$> addTheorem bodyReadyName type value
                  s!"The body `{ns ++ `code}` of `{f}` is certified over the generated callee of \
                    its declaration (`CalleeBodyReady`), for the runtime of the closed theorems \
                    `EndToEnd.dispatcher {ns ++ `program}` and the top-half primitives with the \
                    partial applications at the arities of the declaration: one kernel \
                    evaluation of `BodyModule.check` under the profile `BodyProfile.dispatcher` \
                    on the witness `{Body.witnessFormat checkedWitness}` and of its holes \
                    `{holesName}`, and the proof of the residual `{residualName}` \
                    (`BodyModule.check_sound_of_holes`)."
              catch error => return .error (← error.toMessageData.toString)
            match ← closing with
            | .ok kernel => pure kernel
            | .error reason => reject "G (residual)" s!"callee: {reason}"
          if let some (staticsE, kernel) := ground? then
            groundStatics? := some (staticsE, statics, headerCalls?)
            pure kernel
          else if let some (names, kernel, claimKernel, cold) := once? then
            onceRead? := some (names, claimKernel, cold)
            pure kernel
          else if closeResidual?.isNone && !checkedHoles.isEmpty &&
              (cellReads.isEmpty || !contractHoles.isEmpty) && (contractHeader ||
              holeCallees.isSome) &&
              (CompCert.V318.Concrete.Runtime.ContractLine.check [] [declaration] code) then
            -- A body taken at once reads or for its constructor allocations or persistent
            -- increments (`ContractOnce.heapShapes`) keeps the residual of the body validator when
            -- the route does not take it, as before the route took such bodies.
            let newShapes := !cellReads.isEmpty || ContractOnce.heapShapes code
            let envBefore ← getEnv
            let contractAttempt : DecisionM
                (Except String (KernelCost × Expr × Array Expr × Option Expr)) := do
              let natToIntNodes := natToIntNode?.toList
              let (intSelectedE, intSlicedE) ← inPhase "I (instantiation)"
                (Calls.natToIntSelection programE natToIntNode?)
              let nodes ← inPhase "I (instantiation)"
                (Calls.contractNodes evaluation inputE inline)
              let ofNatNodes ← inPhase "I (instantiation)"
                (Calls.ofNatNodes evaluation inputE inline)
              let ofIntNodes ← inPhase "I (instantiation)"
                (Calls.ofIntNodes evaluation inputE inline)
              let (selectedE, idsE, slicesE) ← inPhase "I (instantiation)"
                (Calls.contractSelection nodes programE namesNodupE
                  (ofNat := !ofNatNodes.isEmpty || !ofIntNodes.isEmpty || natToIntNode?.isSome ||
                    !natArithNodes.isEmpty || !intArithNodes.isEmpty))
              let (ofNatSelectedE, ofNatIdsE, ofNatSlicesE) ← inPhase "I (instantiation)"
                (Calls.ofNatSelection ofNatNodes programE namesNodupE)
              let (ofIntSelectedE, ofIntIdsE, scalarToInt64E, ofIntSlicesE) ←
                inPhase "I (instantiation)" (Calls.ofIntSelection ofIntNodes programE namesNodupE)
              let linksE := if headers.isEmpty then
                  mkApp (mkConst ``List.nil [0]) Calls.linkType
                else mkConst linksName
              -- the `ofBitVec` constructors `lean_uintN_of_nat_mk` that the lowered file defines
              -- with the internal `lean_dec` (`Calls.ofBitVecNodes`), whose slices
              -- `Calls.ofBitVecSelection` proves; with none, no kind is selected
              let ofBitVecNodes ← inPhase "I (instantiation)"
                (Calls.ofBitVecNodes evaluation inputE inline ofNatNodes)
              let (ofBitVecSelectedE, ofBitVecIdsE, ofBitVecMkE, decIdsE, ofBitVecSlicesE) ←
                inPhase "I (instantiation)"
                  (Calls.ofBitVecSelection ofBitVecNodes programE namesNodupE)
              let selectionE := mkAppN (mkConst ``Closing.ContractSelection.mk)
                #[selectedE, idsE, ofNatSelectedE, ofNatIdsE, ofIntSelectedE, ofIntIdsE,
                  scalarToInt64E, ofBitVecSelectedE, ofBitVecIdsE, ofBitVecMkE, decIdsE]
              let (natSelectedE, natSlicedE) ← inPhase "I (instantiation)"
                (Calls.natArithSelection inputE natArithNodes)
              let (arithSelectedE, arithSlicedE) ← inPhase "I (instantiation)"
                (Calls.intArithSelection inputE intArithNodes)
              let contractFunctionsE := if !natArithNodes.isEmpty then
                  mkAppN (mkConst ``Closing.Input.contractFunctionsNat)
                    #[inputE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE]
                else if !intArithNodes.isEmpty then
                  mkAppN (mkConst ``Closing.Input.contractFunctionsInt)
                    #[inputE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, arithSelectedE]
                else mkAppN (mkConst ``Closing.Input.contractFunctionsTied)
                  #[inputE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE]
              -- At once reads: the table `f.codegen.cells` of the reads, the function map without
              -- the names of the cells (`Closing.Input.contractCellFunctions`) and the once targets
              -- of the reads (`Once.targetE`).
              let cellsE? : Option Expr ← if cellReads.isEmpty then pure none else do
                let cellsName := ns ++ `cells
                let cellsE ← Once.cellsE cellReads
                addDefinition cellsName (← inferType cellsE) cellsE
                  (Once.cellsDoc f (cellReads.map (·.name)))
                pure (some (mkConst cellsName))
              let functionsE := match cellsE? with
                | some cellsE => mkAppN (mkConst ``Closing.Input.contractCellFunctions)
                    #[inputE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, cellsE]
                | none => contractFunctionsE
              let targets := headers.map (·.target programE functionsE namesNodupE) ++
                nodes.flatMap (·.targets programE functionsE namesNodupE) ++
                ofNatNodes.flatMap (·.targets programE functionsE namesNodupE) ++
                ofIntNodes.flatMap (·.targets programE functionsE namesNodupE) ++
                natToIntNodes.flatMap (·.targets programE functionsE namesNodupE) ++
                ofBitVecNodes.flatMap (·.targets programE functionsE namesNodupE) ++
                natArithNodes.flatMap (·.targets programE functionsE namesNodupE) ++
                intArithNodes.flatMap (·.targets programE functionsE namesNodupE)
              let targetNames := (headers.map (fun header => some header.row.function) ++
                (nodes.flatMap fun node => node.names.map some) ++
                (ofNatNodes.flatMap fun node => node.names.map some) ++
                (ofIntNodes.flatMap fun node => node.names.map some) ++
                (natToIntNodes.flatMap fun _ => Calls.natToIntNames.map some) ++
                (ofBitVecNodes.flatMap fun node => node.names.map some) ++
                (natArithNodes.flatMap fun node =>
                  (Calls.natArithNames node.kind).map some) ++
                (intArithNodes.flatMap fun node =>
                  (Calls.intArithNames node.operation).map some)).toArray
              let contractReady : MetaM (Except String (Expr × Expr × String)) :=
                ContractOnce.bodyReady contractHeader inputE programE globalsE entryReadyE
                  calleeBodyE declarations primitivesE functionsE codeE targets targetNames
                  (cellsE?.map (·, cellReads)) (natArith := !natArithNodes.isEmpty)
                  (intArith := !intArithNodes.isEmpty)
              match ← contractReady with
              | .ok (type, value, witnessText) =>
                  discard <| inPhase "G (residual)" (addResidual #[] witnessText)
                  let doc := (if cellsE?.isSome then
                      ContractOnce.bodyReadyDoc natToIntNode?.isSome ns f witnessText
                    else ContractHeader.bodyReadyDoc contractHeader natToIntNode?.isSome ns f
                      witnessText (natArith := !natArithNodes.isEmpty)
                      (intArith := !intArithNodes.isEmpty)) ++
                    Module.profileDoc (filtered && !contractHeader)
                      (if !natArithNodes.isEmpty then "BodyProfile.natArith"
                        else if !intArithNodes.isEmpty then "BodyProfile.intArith"
                        else "BodyProfile.contract")
                  -- A kernel error at a body that the route did not take before it is a rejection.
                  let kernel ← if newShapes then
                      inPhase "K (kernel evaluation)" (addTheorem bodyReadyName type value doc)
                    else addTheorem bodyReadyName type value doc
                  return .ok (kernel, linksE, #[selectionE,
                    mkAppN (mkConst ``Closing.ContractSelection.Slices.mk)
                      #[selectionE, programE, slicesE, ofNatSlicesE, ofIntSlicesE,
                        ofBitVecSlicesE], intSelectedE, Calls.natToIntIdsE, intSlicedE] ++
                    (if !natArithNodes.isEmpty then #[natSelectedE, natSlicedE]
                      else if !intArithNodes.isEmpty then #[arithSelectedE, arithSlicedE]
                      else #[]),
                    cellsE?)
              | .error reason => return .error reason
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
                pure kernel
            | .error reason =>
                setEnv envBefore
                if let some kept := keptOnce? then
                  reject "G (residual)" kept
                if newShapes then residualPath
                else reject "S (selection)" (ContractModule.rejection contractModuleAttempt?
                  s!"callee: the contract route: {reason}")
          else
            if let some reason := keptOnce? then
              reject "G (residual)" reason
            residualPath
    kernelHeartbeats := kernelHeartbeats.push ("body_ready", kernel.heartbeats)
    push (← StepCost.since mark "body_ready" [bodyReadyName] kernel)
    mark ← Mark.now
    -- The contract route: `ContractCallRefines`, claim level 1 under the contract scope (the
    -- fragment `contract`, its own sub-column of the scoreboard).
    if let some (staticsE, statics, headerCalls?) := groundStatics? then
      -- The claim at the initial memory of the program with the values of the statics when their
      -- declarations denote strings (`Statics.strings?`) that the kernel checks
      -- (`Closing.Input.groundStringCheck`), first with the run of a body that reads one of them
      -- and returns it (`readReturn?`) proved; then with their constructor objects when their
      -- pointer globals point to flat constructor statics (`ToClight.flatConstructorStatics`)
      -- that the kernel checks; then without the values when the kernel checks the pointer
      -- globals of the statics (`Closing.Input.groundReadCheck`), and otherwise from
      -- every caller world that places them, with the error of the third in `groundFallback?`.
      -- At a body with header calls, only the claim from every caller world that places the
      -- statics closes the calls of the header links (`Statics.refinesClaim`): the claims at the
      -- initial memory are stated at a body without header calls and at heap-valued statics
      -- (`Statics.heapValued`); a static that may hold a tagged scalar has the claim at source
      -- values (`StaticCallRefines`).
      let heap := Statics.heapValued evaluation.functions statics
      let (initial, runsTied, stringsTied, constructorRuns, constructorsTied) ←
        if headerCalls?.isSome then
          pure (.error s!"the claims of the ground route at the initial memory of the program \
            are stated at a body without header calls; the body calls the header links \
            {ns ++ `links}", false, false, false, false)
        else if !heap then
          pure (.error s!"the claims of the ground route at the initial memory of the program \
            are stated at statics that hold heap pointers; a static of {ns ++ `statics} is an \
            ordinary constant whose IR type is not `object`", false, false, false, false)
        else do
          let (initialType, initialValue) ← Statics.initialClaim inputE entryReadyE calleeBodyE
            staticsE (mkConst bodyReadyName) programE functionE paramsE codeE statics
          let attempt (type value : Expr) (doc : String) : TermElabM (Except String KernelCost) :=
            tryCatchRuntimeEx (.ok <$> addTheorem refinesName type value doc)
              fun error => return .error ((← error.toMessageData.toString).take 600).toString
          let declarationsE ← mkAppM ``Array.toList #[mkApp
            (mkConst ``LeanCodegen.EmitC.Resolve.InternalizedDeclarations.declarations)
            (mkApp (mkConst ``LeanCodegen.EndToEnd.Recording.internalized) recordE)]
          let (stringAttempt, runsTied) ←
            match Statics.strings? recording.internalized.declarations statics with
            | some strings => do
              let runAttempt ← match readReturn? code with
                | some name =>
                    if statics.any (·.1 == name) then do
                      let (type, value) ← Statics.runClaim inputE entryReadyE calleeBodyE staticsE
                        (mkConst bodyReadyName) programE declarationsE functionE paramsE codeE
                        statics
                        strings name
                      some <$> attempt type value
                        (Statics.runRefinesDoc ns f paramsE.constName! name)
                    else pure none
                | none => pure none
              match runAttempt with
              | some (.ok kernel) => pure (some (.ok kernel), true)
              | _ => do
                let (type, value) ← Statics.stringClaim inputE entryReadyE calleeBodyE staticsE
                  (mkConst bodyReadyName) programE declarationsE functionE paramsE codeE statics
                  strings
                let stringKernel ←
                  attempt type value (Statics.stringRefinesDoc ns f paramsE.constName!)
                pure (some stringKernel, false)
            | none => pure (none, false)
          let stringsTied := stringAttempt matches some (.ok _)
          let (constructorAttempt, constructorRuns) ←
            if !stringsTied &&
                EmitC.ToClight.flatConstructorStatics evaluation.unit.items statics.toList then do
              -- First with the constructor literals of the declarations of the statics
              -- (`Statics.constructorLiterals`) and the run of a cases body (`casesReturn?`).
              let runsAttempt ←
                if Statics.constructorLiterals recording.internalized.declarations statics then do
                  let (type, value) ← Statics.constructorRunsClaim inputE entryReadyE calleeBodyE
                    staticsE (mkConst bodyReadyName) programE declarationsE functionE paramsE codeE
                    statics
                  some <$> attempt type value (Statics.constructorRunsDoc ns f paramsE.constName!)
                else pure none
              match runsAttempt with
              | some (.ok kernel) => pure (some (.ok kernel), true)
              | _ => do
                let (type, value) ← Statics.constructorClaim inputE entryReadyE calleeBodyE staticsE
                  (mkConst bodyReadyName) programE functionE paramsE codeE statics
                let constructorKernel ← attempt type value
                  (Statics.constructorRefinesDoc ns f paramsE.constName!)
                pure (some constructorKernel, false)
            else pure (none, false)
          let constructorsTied := constructorAttempt matches some (.ok _)
          let initial ← match stringAttempt, constructorAttempt with
            | some (.ok kernel), _ | _, some (.ok kernel) => pure (.ok kernel)
            | _, _ =>
                attempt initialType initialValue (Statics.initialRefinesDoc ns f paramsE.constName!)
          pure (initial, runsTied, stringsTied, constructorRuns, constructorsTied)
      if let .error reason := initial then groundFallback? := some reason
      let kernel ← match initial with
        | .ok kernel => pure kernel
        | .error _ =>
            let (type, value) ← Statics.refinesClaim inputE entryReadyE calleeBodyE staticsE
              (mkConst bodyReadyName) programE functionE paramsE codeE heap headerCalls?
            inPhase "I (instantiation)" <|
              addTheorem refinesName type value
                (Statics.refinesDoc ns f paramsE.constName! heap headerCalls?.isSome)
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
      totalReason? := some <| if runsTied then
          s!"the ground route states no total; {refinesName} holds at the initial memory of the \
            program, from the source state that holds at the address of each static the ground \
            string object of the String that its declaration in {recordName} denotes, whose bytes \
            the initial memory holds at the block of that address, for every argument of the \
            parameter types and all Clight argument values related to it and cast to the \
            parameter types: the function returns a value related to the address of the static \
            that its body reads and returns"
        else if stringsTied then
          s!"the ground route states no total; {refinesName} holds at the initial memory of the \
            program, from every source state in AllocationStateRelation with the initial world, \
            one of which holds at the address of each static the ground string object of the \
            String that its declaration in {recordName} denotes, whose bytes the initial memory \
            holds at the block of that address"
        else if constructorRuns then
          s!"the ground route states no total; {refinesName} holds at the initial memory of the \
            program, from the source state that holds at the address of each static the uncounted \
            constructor object of the tag and the boxed payloads of the constructor that its \
            declaration in {recordName} returns, which represents it in the initial memory at the \
            block of that address, and on immediate arguments of the parameter types whose \
            selecting argument has the tag of an arm that reads a static and returns it, the \
            function returns the pointer to the block of the address of that static"
        else if constructorsTied then
          s!"the ground route states no total; {refinesName} holds at the initial memory of the \
            program, from every source state in AllocationStateRelation with the initial world, \
            one of which holds at the address of each static the uncounted constructor object \
            with the tag and the boxed object fields of the constructor static (const \
            lean_ctor_object, m_rc = 0, m_cs_sz) that its pointer global points to, which \
            represents it in the initial memory at the block of that address"
        else if groundFallback?.isNone then
          s!"the ground route states no total; {refinesName} holds at the initial memory of the \
            program, from every source state in AllocationStateRelation with the initial world, \
            one of which holds an uncounted object at the address of each static"
        else
          s!"the ground route states no total; {refinesName} has the premise that the caller \
            world places the ground statics {staticsE.constName!} \
            ({if heap then "GroundStatics.Placed" else "StaticValues.Placed"})"
    else if let some (names, kernel, cold) := onceRead? then
      -- The once route: its claim, `OnceCallRefines`, was added with its body (level 1 under the
      -- premise `OnceStatics.Warm` of the caller world), and at scalar once reads at the head of
      -- the body the cold claim `refines_cold` with its body (`OnceColdCallRefines`, under
      -- `OnceInitRefines`), which reads every cell of `names`; a failed attempt at the cold claim
      -- is reported with its error in the reason.
      kernelHeartbeats := kernelHeartbeats.push ("refines", kernel.heartbeats)
      push (← StepCost.since mark "refines" [refinesName] kernel)
      mark ← Mark.now
      let mut refinesCold? : Option Name := none
      if let .proved coldKernel := cold then
        refinesCold? := some (ns ++ `refines_cold)
        kernelHeartbeats := kernelHeartbeats.push ("refines_cold", coldKernel.heartbeats)
      totalReason? := some (Once.premise refinesName names refinesCold? cold.failure?)
    else if let some (linksE, selectionArgs) := contractSlices? then
      let linkedE' := if headers.isEmpty then Calls.externLinksNil
        else Calls.externLinked headers linksE linkedE
      let (claim, claimTheorem) :=
        ContractHeader.claimNames contractHeader contractNatArith contractIntArith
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
              codeE
            addTheorem refinesName type value
              (ContractOnce.refinesDoc contractNatToInt ns f paramsE.constName! names)
        | none =>
          addTheorem refinesName
            (mkAppN (mkConst claim) #[programE, functionE, paramsE, codeE])
            (mkAppN (mkConst claimTheorem)
              (#[inputE, entryReadyE, calleeBodyE, linksE, linkedE'] ++ baseArgs ++
                selectionArgs ++
                #[mkConst bodyReadyName, mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name),
                  lineE]))
            (ContractHeader.refinesDoc contractHeader contractNatToInt ns f paramsE.constName!
              contractNatArith contractIntArith)
      if let some (_, names) := contractCells? then
        totalReason? := some (ContractOnce.premise refinesName names)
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
    let returned? ← inPhase "I (instantiation)" do
      let some fvarId := parameters.head?.map (·.fvarId) | return none
      let uint32 := mkConst ``UInt32
      withLocalDeclD `n uint32 fun n => do
        let fields := [((fvarId, 1), [mkApp (mkConst ``UInt32.toNat) n])]
        let some paths ← resultsOf [fvarId] [] fields [] [] [] code | return none
        let tags := paths.map fun path => path.fixed.lookup fvarId
        unless tags == [some 0, some 1] do return none
        let conjuncts ← (paths.zip [none, some n]).mapM fun (path, value?) => do
          let o := match value? with
            | none => mkApp (mkConst ``Option.none [Level.zero]) uint32
            | some n => mkApp2 (mkConst ``Option.some [Level.zero]) uint32 n
          let entry := mkApp2 (mkConst ``LeanCodegen.EndToEnd.objectEntryState) parameter o
          let ran := mkApp2 (mkConst ``LeanCodegen.EndToEnd.run) entry body
          let snd ← mkAppOptM ``Prod.snd
            #[mkConst ``LeanCodegen.Runtime.Value, mkConst ``LeanCodegen.Runtime.State]
          let finalState ← mkAppM ``Option.getD
            #[(← mkAppM ``Option.map #[snd, ran]), mkConst ``LeanCodegen.Runtime.State.empty]
          let readBack? := do
            let read ← path.result.app1? ``LeanCodegen.Runtime.Scalar.uint32
            let payload ← read.app1? ``Nat.toUInt32
            payload.app1? ``UInt32.toNat
          let (result, value) ← match readBack? with
            | some read => pure (mkApp (mkConst ``LeanCodegen.Runtime.Scalar.uint32) read,
                mkAppN (mkConst ``Closing.Input.objectReturns_uint32)
                  #[inputE, objectFragmentE, mkConst readyName, o, read, finalState,
                    (← mkEqRefl ran)])
            | none => pure (path.result, mkAppN (mkConst ``Closing.Input.objectReturns)
                #[inputE, objectFragmentE, mkConst readyName, o, path.result, finalState,
                  (← mkEqRefl ran)])
          let type := mkAppN (mkConst ``ObjectReturns) #[programE, functionE, o, result]
          let free := value?.toArray
          let text := s!"{if free.isEmpty then "" else "for all `n : UInt32`, "}the call on \
            `(objectArgument initialMemory ({← ppExpr o})).2` returns the Clight value of \
            `{← ppExpr result}`"
          return (← mkForallFVars free type, ← mkLambdaFVars free value, text)
        let [(noneType, noneValue, noneText), (someType, someValue, someText)] := conjuncts
          | return none
        let type := mkApp2 (mkConst ``And) noneType someType
        let value := mkApp4 (mkConst ``And.intro) noneType someType noneValue someValue
        let doc := s!"For each constructor of `Option UInt32`, a conjunct: {noneText}; \
          {someText} (`EndToEnd.ObjectReturns`), where the call is the one of \
          `{ns ++ `function}` in `{ns ++ `program}`: from every memory `initialMemory` \
          and continuation `continuation` of `IsScalarRuntimeLayer.extend base` for every \
          base runtime interface `base`, Clight steps reach the returning state with that \
          value and the continuation `continuation.callContinuation`."
        return some (type, value, doc)
    if let some (type, value, doc) := returned? then
      let kernel ← inPhase "I (instantiation)" (addTheorem returnsName type value doc)
      kernelHeartbeats := kernelHeartbeats.push ("returns", kernel.heartbeats)
      returnsKernel := kernel
      returns? := some returnsName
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
    let returned? ← inPhase "I (instantiation)" <|
      withLocalDeclsD binders.toArray fun variables => do
        let arguments := (rows.zip variables.toList).map fun (row, x) =>
          mkApp (mkConst row.scalarConstructor) x
        let ids := parameters.map (·.fvarId)
        let tagCounts := if counts.length == ids.length then
            (ids.zip counts).filterMap fun (fvarId, count?) => count?.map (fvarId, ·)
          else []
        let some paths ← resultsOf ids tagCounts [] [] (ids.zip arguments) [] code
          | return none
        if paths.isEmpty then return none
        let scalarType := mkConst ``LeanCodegen.Runtime.Scalar
        let conjuncts ← paths.mapM fun path => do
          let mut fixedVariables := #[]
          let mut numerals := #[]
          for (fvarId, tag) in path.fixed do
            if let some (row, x) := ids.zip (rows.zip variables.toList) |>.lookup fvarId then
              fixedVariables := fixedVariables.push x
              numerals := numerals.push (← mkNumeral row.binderType tag)
          let free := variables.filter (!fixedVariables.contains ·)
          let argumentsE := (← mkListLit scalarType arguments).replaceFVars fixedVariables numerals
          let result := path.result.replaceFVars fixedVariables numerals
          let entry := mkApp2 (mkConst ``LeanCodegen.EndToEnd.entryState) params argumentsE
          let ran := mkApp2 (mkConst ``LeanCodegen.EndToEnd.run) entry body
          let typed ← mkEqRefl
            (← mkAppM ``List.map #[mkConst ``LeanCodegen.Runtime.Scalar.impureType, argumentsE])
          let snd ← mkAppOptM ``Prod.snd
            #[mkConst ``LeanCodegen.Runtime.Value, mkConst ``LeanCodegen.Runtime.State]
          let finalState ← mkAppM ``Option.getD
            #[(← mkAppM ``Option.map #[snd, ran]), mkConst ``LeanCodegen.Runtime.State.empty]
          let value := mkAppN (mkConst ``Closing.Input.returns)
            #[inputE, fragmentE, mkConst readyName, argumentsE, typed, result, finalState,
              (← mkEqRefl ran)]
          let type := mkAppN (mkConst ``Returns) #[programE, functionE, argumentsE, result]
          let binderTexts ← free.toList.mapM fun x => do
            return s!"`{← ppExpr x} : {← ppExpr (← inferType x)}`"
          let quantifier :=
            if binderTexts.isEmpty then "" else s!"for all {", ".intercalate binderTexts}, "
          let text := s!"{quantifier}the call on the Clight values of `{← ppExpr argumentsE}` \
            returns the Clight value of `{← ppExpr result}`"
          return (← mkForallFVars free type, ← mkLambdaFVars free value, text)
        let some (lastType, lastValue, _) := conjuncts.getLast? | return none
        let (type, value) := conjuncts.dropLast.foldr (init := (lastType, lastValue))
          fun (conjunct, proof, _) (rest, restProof) =>
            (mkApp2 (mkConst ``And) conjunct rest,
              mkApp4 (mkConst ``And.intro) conjunct rest proof restProof)
        let texts := conjuncts.map (·.2.2)
        let ways := if conjuncts.length == 1 then s!"{texts.head!.capitalize}"
          else s!"For each way through the `cases` blocks of the body, a conjunct: \
            {"; ".intercalate texts}"
        let doc := s!"{ways} (`EndToEnd.Returns`), where the call is the one of \
          `{ns ++ `function}` in `{ns ++ `program}`: from every memory and continuation \
          `continuation` of every runtime interface, Clight steps reach the returning \
          state with that value and the continuation `continuation.callContinuation`."
        return some (type, value, doc)
    if let some (type, value, doc) := returned? then
      let kernel ← inPhase "I (instantiation)" (addTheorem returnsName type value doc)
      kernelHeartbeats := kernelHeartbeats.push ("returns", kernel.heartbeats)
      returnsKernel := kernel
      returns? := some returnsName
    push (← StepCost.since mark "returns" returns?.toList returnsKernel)
    mark ← Mark.now
    let attempt (normalize : Bool) : TermElabM (Except String (KernelCost × TotalScope)) := do
      tryFresh
        (do
          match ← totalTheorem? f parameters functionEvaluation.lowered.function.body.callFree
              programE functionE paramsE codeE fragmentE (mkConst refinesName) normalize with
          | .error reason => return .error reason
          | .ok { type, value, scope } =>
            let rewritten := if normalize then ", after rewriting its right side with \
              `Tactic.Codegen.readbackLemmas`" else ""
            let readback := s!"the readback equation of `{ns ++ `code}` (checked by the kernel \
              on each constructor of the `Bool` and enumeration parameters{rewritten})"
            let (outcome, source) := if scope.output == .taggedNat then
              (s!"`.long (taggedWord n)` (`lean_box(n)`) for the value `n < 2 ^ 63` of `{f}` on \
                `a` (`Source.Claim.MemRep.nat`)", s!"From `{refinesName}` and {readback}: the \
                run at the runtime interface without external calls is the only execution \
                (`Source.Claim.totalCorrect_of_refines_denote_nat`).")
              else (s!"the Clight value of the scalar of `{f}` on `a`", s!"From \
                `{refinesName}`, {readback} and the call-free Clight body \
                (`Source.Claim.totalCorrect_of_refines_denote`).")
            let doc := s!"**Level 3 at Clight** (`Source.Claim.TotalCorrect` over \
              `Source.Claim.clightSystem`): for every runtime interface `runtime`, every \
              execution of `clightSystem {ns ++ `program} runtime {ns ++ `function}` from a \
              call on the Clight values of the scalars of the arguments `a` of `{f}` \
              (`Tactic.Codegen.LeanScalar.encode`) with a call continuation, from every \
              memory, ends, and every outcome at which it ends is {outcome}. {source}"
            return .ok (← addTheorem totalName type value doc, scope))
        fun error => return .error s!"{kernelRejects}{← error.toMessageData.toString}"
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
  -- M: `f.codegen.total` through the module route (`moduleTotalTheorem?`, or on the input image
  -- for one `Option UInt32` parameter, `moduleImageTotal?`), with the C functions of the members
  -- closed under calls into themselves alone (`symbols = []`) or with the functions `symbols` of
  -- `lean.h` with a header row that the C file calls (`ModuleRefinement.closedNames?`), over the
  -- runtime interface `EndToEnd.dispatcher` of the program; when the kernel accepts that
  -- statement, in every generated runtime in its place (`moduleGeneratedTotal?`), or else in
  -- `EndToEnd.dispatcher` only. The members alone go before the call route, and with the
  -- header-table functions after it (below), so that a body of the call route keeps its total in
  -- every runtime interface. A body whose statement over `EndToEnd.dispatcher` fails goes on to
  -- the call route. Both statements count their heartbeats from their own start (`tryFresh`).
  let moduleAttempt (symbols : List String) :
      TermElabM (Except String (KernelCost × TotalScope)) := do
    let moduleEnv ← getEnv
    let dispatcherAttempt : TermElabM (Except String (KernelCost × TotalScope)) :=
      tryFresh
        (do
          match ← moduleTotalTheorem? f parameters (mkConst refinesName) symbols with
          | .error reason =>
            -- one `Option UInt32` parameter, on the input image (`moduleImageTotal?`)
            match ← moduleImageTotal? f ns totalName refinesName parameters symbols with
            | .ok (some outcome) => return .ok outcome
            | .ok none => return .error reason
            | .error imageReason => return .error imageReason
          | .ok { type, value, scope } =>
            let doc := moduleTotalDoc f ns refinesName scope
            return .ok (← addTheorem totalName type value doc, scope))
        fun error => return .error s!"{kernelRejects}{← error.toMessageData.toString}"
    match ← dispatcherAttempt with
    | .error reason => return .error reason
    | .ok outcome =>
      -- the statement in every generated runtime, from the environment before the module route
      let dispatcherEnv ← getEnv
      setEnv moduleEnv
      let generated ← moduleGeneratedTotal? f ns totalName refinesName parameters symbols
      match generated with
      | some generatedOutcome => return .ok generatedOutcome
      | none =>
        setEnv dispatcherEnv
        return .ok outcome
  if total?.isNone && moduleCosts?.isSome then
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
  -- C: `f.codegen.total` through the call route (`callsTotal`), for a body with calls of
  -- functions of the C file that the call-free total does not take, with `f.codegen.returns`
  -- (`Calls.returnsTheorem`: `Returns` at every runtime interface, the result `f` applied to
  -- the arguments) when no route above states it.
  let mut callTheorems : Array Name := #[]
  -- whether `f.codegen.returns` is the call route's, with the Lean definition applied as its result
  let mut returnsApplied := false
  if total?.isNone then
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
  if total?.isNone && moduleCosts?.isSome && !headers.isEmpty then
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
  -- L: `f.codegen.total` through the callee route (`calleeTotalTheorem?`) for a body that no other
  -- route gives a total, whose result type is an `Option` or a product read from the final
  -- memory, in every generated runtime (`calleeGeneratedTotal?`) or else over
  -- `EndToEnd.dispatcher` only; or else, for `Nat` parameters, a `Nat` result or a result type
  -- with one value, in every runtime interface (`calleeNatTotalTheorem?`), and the same for one
  -- `Option UInt32` parameter on the input image (`calleeImageTotal?`).
  if callee && moduleCosts?.isNone && total?.isNone && totalReason?.isNone then
    mark ← Mark.now
    let env ← getEnv
    let attempt : TermElabM (Except String (Option (KernelCost × TotalScope))) :=
      tryFresh
        (do
          match ← calleeTotalTheorem? f parameters programE functionE paramsE codeE inputE
              (mkConst refinesName) with
          | .error reason => return .error reason
          | .ok none =>
            -- `Nat` parameters, in every runtime interface (`calleeNatTotalTheorem?`): by
            -- `Eq.refl` first; when the kernel rejects that, with the rewritten readback equation
            let natEnv ← getEnv
            let nat (normalize : Bool) :
                TermElabM (Except String (Option (KernelCost × TotalScope))) :=
              tryFresh
                (do
                  match ← calleeNatTotalTheorem? f parameters programE functionE
                      (mkConst refinesName) normalize with
                  | .error reason => return .error reason
                  | .ok none => return .ok none
                  | .ok (some { type, value, scope }) =>
                    let doc := calleeNatTotalDoc f ns refinesName scope normalize
                    return .ok (some (← addTheorem totalName type value doc, scope)))
                fun error => return .error s!"{kernelRejects}{← error.toMessageData.toString}"
            match ← nat false with
            | .error reason =>
              if reason.startsWith kernelRejects then
                setEnv natEnv
                nat true
              else return .error reason
            | .ok none =>
              -- one `Option UInt32` parameter, on the input image (`calleeImageTotal?`)
              calleeImageTotal? f ns totalName refinesName parameters
                functionEvaluation.lowered.function.body.callFree (headers.map (·.row.symbol))
                programE functionE
            | outcome => return outcome
          | .ok (some { type, value, scope }) =>
            -- in every generated runtime first (`calleeGeneratedTotal?`)
            if let some outcome ← calleeGeneratedTotal? f ns totalName refinesName parameters
                programE functionE paramsE codeE inputE then
              return .ok (some outcome)
            let doc := calleeTotalDoc f ns refinesName scope
            return .ok (some (← addTheorem totalName type value doc, scope)))
        fun error => return .error s!"{kernelRejects}{← error.toMessageData.toString}"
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
  -- O: `f.codegen.total` through the object-tag route (`objectTotalTheorem?`) from
  -- `f.codegen.returns`, over `IsScalarRuntimeLayer.extend base` for every `base` without a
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
  -- V: unless `f.codegen.returns` is the Lean definition applied, `f.codegen.returnsValue` from a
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
  -- R: without `f.codegen.returns` and `f.codegen.returnsValue`, `f.codegen.returnsAtCalls` from a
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
  -- A
  let theorems := #[refinesName] ++ returns?.toArray ++ callTheorems ++ total?.toArray ++
    returnsAtCalls?.toArray ++ returnsValue?.toArray
  let found ← inPhase "A (audit)" (Axioms.offenders theorems Axioms.defaultAllowed)
  unless found.isEmpty do
    reject "A (audit)" s!"axioms outside {Axioms.defaultAllowed}: \
      {found.toList.map fun (name, axioms) => s!"{name}: {axioms.toList}"}"
  let axioms ← inPhase "A (audit)" do
    let mut all : Array Name := #[]
    for name in theorems do
      for axiomName in ← collectAxioms name do
        unless all.contains axiomName do all := all.push axiomName
    return all
  push (← StepCost.since mark "audit" [])
  return {
    fragment := if contractRoute then "contract" else if groundStatics?.isSome then "ground"
      else if onceRead?.isSome then "once"
      else if counted?.isSome || run?.isSome then "counted"
      else if shaped?.isSome then "shaped" else fragmentText
    refines := refinesName
    returns?, returnsAtCalls?, returnsValue?, returnsReason?, total?, totalScope?, totalReason?,
    groundFallback?,
    axioms, kernelHeartbeats, nodes := code.size, costs := (← spent.get).2 }

/--
`certifyRecordedCostingWith true`: when a candidate of the shaped route is not certified by it
(`taken` is set and the attempt fails), `certifyRecordedCostingWith false` decides `f` in the
environment and with the costs before the attempt, so that the reason of its rejection is the
one without the shaped route. When the line route takes a body after a failed call route
(`callsFailure` is set), a rejection or an error (other than an interrupt) is the call route's
rejection, so that a function that the line route does not certify either is rejected with the
call route's reason.
-/
def certifyRecordedCosting (spent : IO.Ref (Nat × Array StepCost)) (f : Name)
    (recording : Recording) (counts : List (Option Nat)) (optionParameter : Bool)
    (closeResidual? : Option (MVarId → TermElabM Bool) := none)
    (noTotal? : Option String := none) :
    DecisionM Certified := do
  let env ← getEnv
  let before ← spent.get
  let taken ← IO.mkRef false
  let callsFailure ← IO.mkRef none
  -- After a failed call route, a rejection or an error of the line route (other than an
  -- interrupt) is the call route's rejection.
  let run (shaped : Bool) : DecisionM Certified :=
    tryCatchThe Rejection
      (tryCatchThe Exception
        (certifyRecordedCostingWith shaped taken callsFailure spent f recording counts
          optionParameter closeResidual? noTotal?)
        fun error => do
          let some rejection ← callsFailure.get | throw error
          if error.isInterrupt || error.isRuntime then throw error
          throwThe Rejection rejection)
      fun rejection => do throwThe Rejection ((← callsFailure.get).getD rejection)
  -- The rejection without the shaped routes keeps the contract module error of `first?`.
  let fallback (first? : Option String) : DecisionM Certified := do
    taken.set false
    callsFailure.set none
    setEnv env
    spent.set before
    tryCatchThe Rejection (run false) fun rejection =>
      throwThe Rejection { rejection with
        reason := ContractModule.keptFailure first? rejection.reason }
  tryCatchThe Rejection
    (tryCatchThe Exception (run true)
      fun error => do if ← taken.get then fallback none else throw error)
    fun rejection => do
      if ← taken.get then fallback (some rejection.reason) else throwThe Rejection rejection

/--
`certifyRecordedCosting`, with the nodes of the impure LCNF body and the
costs of the steps in the result, or in the rejection when `f` is not
certified. When `optionParameter` holds and the object-tag route does not take
the body (the rejection in S starts with `objectTagRejection`), the other
routes decide under `Config.lp64` (`certifyRecordedCosting` with
`optionParameter` false) in the environment before the first attempt; the
reason of a rejection of theirs in S ends with the reason of the object-tag
route.
-/
def certifyRecorded (f : Name) (recording : Recording) (counts : List (Option Nat))
    (optionParameter : Bool) (closeResidual? : Option (MVarId → TermElabM Bool) := none)
    (noTotal? : Option String := none) :
    DecisionM Certified := do
  let attempt (object : Bool) : DecisionM Certified := do
    let spent ← IO.mkRef (0, #[])
    tryCatchThe Rejection
      (certifyRecordedCosting spent f recording counts object closeResidual? noTotal?)
      fun rejection => do
        let (nodes, costs) ← spent.get
        throwThe Rejection { rejection with nodes, costs := rejection.costs ++ costs }
  unless optionParameter do
    return ← attempt false
  let env ← getEnv
  tryCatchThe Rejection (attempt true) fun rejection => do
    unless rejection.phase == "S (selection)" && rejection.reason.startsWith objectTagRejection do
      throwThe Rejection rejection
    -- The object-tag route does not take the body: the other routes under `Config.lp64`.
    setEnv env
    tryCatchThe Rejection (attempt false) fun other => do
      if other.phase == "S (selection)" then
        throwThe Rejection { other with reason := s!"{other.reason}\n  {rejection.reason}" }
      throwThe Rejection other

/--
The constants under `f.codegen` that `certifyDeclaration f` adds, in the order
it adds them; `sections`, `sections_render`, `params`, `declaration`,
`parameter`, `links`, `statics` (the ground route), `holes`, `residual`, `body_ready`, `returns`,
`computes` and `total` only in some cases. The call route (`certifyCalls`) also adds
`callee.g.input` and `callee.g.computes` for each callee `g` of `f`, and the
module route (`Module.certify`) `callee.g.input`, `callee.g.ready` and
`callee.g.body_ready`.
-/
def certificateSuffixes : List Name :=
  [`record, `evaluation, `evaluation_eq, `valid, `sections, `sections_eq, `sections_render,
    `checks, `input, `ready, `program, `function, `params, `declaration, `code, `parameter,
    `links, `statics, `holes, `residual, `body_ready, `refines, `returns, `computes, `total]

/--
The function `f` when `name`, without a private prefix, is named like a constant that
`certifyDeclaration f` or `record_codegen f` adds: `f.codegen.s` for `s` in
`certificateSuffixes`, or `f.codegen.callee.g.s` for a name `g` and `s` among `input` and
`computes` (the call route, `callsTotal`) and `ready` and `body_ready` (the module route,
`Module.certify`). `f` is never anonymous, so a declaration named
`codegen` or `A.codegen` is not named like a certificate; for a name of both forms the first
gives `f`. The executable validates every constant of the module named like a certificate of
one of its functions (`checkCertificate`), and lists a definition so named as a function unless it
is the constant that the certification of `f` generates under its name. A name with macro scopes
is matched without them (`Name.append` puts `codegen.total` before the scopes), and `f` gets them
back, so that `f` is the hygienic name of the function.
-/
def certificateOwner? (name : Name) : Option Name :=
  let user := privateToUserName name
  if user.hasMacroScopes then
    let view := extractMacroScopes user
    (plainOwner? view.name).map fun owner => { view with name := owner }.review
  else plainOwner? user
where
  /-- `certificateOwner?` for a name without a private prefix and without macro scopes. -/
  plainOwner? (name : Name) : Option Name :=
    let components := name.components
    match components.reverse with
    | suffix :: codegen :: owner@(_ :: _) =>
        if codegen == `codegen && certificateSuffixes.contains suffix then
          some (owner.foldr (fun component name => name ++ component) .anonymous)
        else calleeOwner? components
    | _ => none
  /-- `f` for the components of `f.codegen.callee.g.s` for `s` among `input`, `computes`,
  `ready` and `body_ready`, with the first `codegen.callee` that leaves `f` and `g` nonempty. -/
  calleeOwner? (components : List Name) : Option Name := Id.run do
    let last := components.getLast?.getD .anonymous
    unless [`input, `computes, `ready, `body_ready].contains last do
      return none
    for i in [1:components.length] do
      if components[i]? == some `codegen && components[i + 1]? == some `callee &&
          i + 3 < components.length then
        return some ((components.take i).foldl (· ++ ·) .anonymous)
    return none

/--
The suffix `s` of a constant `f.codegen.s` for `ns = f.codegen`, read without the private
prefixes and the macro scopes of both (`Name.append` puts `s` before the scopes of `f`), so that
the suffix of a certificate of a private function, under its private prefix, is `s` too.
-/
def certificateSuffix (ns name : Name) : Name :=
  (privateToUserName name).eraseMacroScopes.replacePrefix (privateToUserName ns).eraseMacroScopes
    .anonymous

/--
Decide whether the C code of the declaration `f` of the current module is
certified, adding the declarations under `f.codegen` that certify it. None of
them may exist already, except `f.codegen.record` when its value is the
recording `recordDeclaration f` computes.
-/
def certifyDeclaration (f : Name) (closeResidual? : Option (MVarId → TermElabM Bool) := none) :
    DecisionM Certified := do
  let ns := f ++ `codegen
  let recordName := ns ++ `record
  let start ← Mark.now
  -- R
  for suffix in certificateSuffixes.tail do
    if (← getEnv).contains (ns ++ suffix) then
      reject "R (record)" s!"{ns ++ suffix} exists already; certify_codegen adds it"
  let recording ← recordDeclaration f
  let (recordName, recording) ← match (← getEnv).find? recordName with
    | none => addRecorded recording
    | some info => do
        let quoted ← match quoteRecording recording with
          | .ok quoted => pure quoted
          | .error message => reject "R (record)" s!"cannot quote the recording: {message}"
        match info with
        | .defnInfo definition =>
            unless definition.type == mkConst ``Recording && definition.value == quoted do
              reject "R (record)" s!"{recordName} exists but is not the recording of {f}"
        | _ => reject "R (record)" s!"{recordName} exists but is not a definition"
        pure (recordName, recording)
  let recordCost ← StepCost.since start "record" [recordName]
  let start ← Mark.now
  -- B
  bridgeRecorded recordName recording
  let bridgeCost ← StepCost.since start "bridge" []
  let certified ← tryCatchThe Rejection
    (certifyRecorded f recording (← constructorCounts f) (← optionParameter f) closeResidual?
      (← noTotalReason? f))
    fun rejection => throwThe Rejection
      { rejection with costs := #[recordCost, bridgeCost] ++ rejection.costs }
  return { certified with costs := #[recordCost, bridgeCost] ++ certified.costs }

/-- The functions of `lean.h` that the C code of a declaration calls (`headerCallsOf`). -/
structure HeaderCalls where
  /-- Those that the function section calls and neither defines nor declares. -/
  functionSection : Array String := #[]
  /-- Those that only the module initializer calls. -/
  initializer : Array String := #[]
  /-- The functions of `EmitC.UIntHeaderClight.definitions` that the function section declares
  and that the lowering defines by their table body (`ToClight.headerBodies`). -/
  tableBodies : Array String := #[]
  /-- The `dec` wrappers of the comparisons (`EmitC.NatCompareClight.comparisons`, such as
  `lean_nat_dec_eq`) that the function section declares and that the lowering defines by their
  bodies (`ToClight.natCompareBodies`, `EmitC.NatCompareClight.definitionsIn`). -/
  natCompareBodies : Array String := #[]
  /-- The `ofNat` and `ofInt` conversions of `lean.h` (`lean_uint8_of_nat` to `lean_usize_of_nat`,
  then `lean_int8_of_nat` to `lean_isize_of_nat`, then `lean_int8_of_int` to `lean_isize_of_int`,
  then `lean_nat_to_int`), then the `Int` arithmetic (`lean_int_neg`, `lean_int_add`,
  `lean_int_sub`, `lean_int_mul`), then the conversions `lean_int8_to_int` to `lean_int32_to_int`,
  that the function section declares and that the lowering
  defines by their bodies (`ToClight.ofNatBodies`, `EmitC.OfNatClight.definition`,
  `ToClight.intOfNatBodies`, `EmitC.OfNatClight.intDefinition`, `ToClight.ofIntBodies`,
  `EmitC.OfNatClight.ofIntDefinition`, `ToClight.natToIntDefinitions`,
  `ToClight.intArithBodies`, `EmitC.IntArithClight.definitionsIn`, `ToClight.toIntBodies`,
  `EmitC.IntArithClight.toIntDefinitionsIn`). -/
  ofNatBodies : Array String := #[]
  /-- The once reads of `lean.h` that the lowering defines as internal helpers of the lowered
  program for the once cells of the unit (`ToClight.onceDefinitions`, `Once.definedReads`) and that
  the C calls: `lean_obj_once` (`EmitC.OnceHeaderClight.clight1Function`, `lean.h` lines
  3516-3521) and `lean_uint8_once` to `lean_float_once`
  (`EmitC.OnceHeaderClight.clight1TypedFunction` at the type of the slot, lines 3523-3584), when
  the unit defines a once cell (`ToClight.isOnceCellDefinition`). -/
  onceBodies : Array String := #[]
  /-- The functions that the bodies of `onceBodies` call and the lowered program does not define:
  the cold path of each (`lean_obj_once_cold`, `lean_uint8_once_cold` to `lean_float_once_cold`),
  which its once read calls only for a cell whose state is not 1, declared external
  (`RuntimeHeaderClight.onceColdSpec`, `RuntimeHeaderClight.scalarOnceColdSpec`). -/
  onceDependencies : Array String := #[]

/--
The functions of `lean.h` that the C code of the declaration `f` of the current module calls, and
that of the module's declarations it calls: the functions that the transparent emitter's function
section for them (`recordingFor`, `Resolve.FunctionSection.emit`), with the `_init_` functions of
the constants among them, and the module initializer for them (`InitializationClight.build`, the
initializer of each phase, which runs the `_init_` functions and marks the values persistent)
call and neither define nor declare (`Surface.TranslationUnit.undeclaredCalls`), such as
`lean_alloc_ctor` and `lean_mark_persistent`, except the initializers of the imported modules,
which the initializer declares apart (`InitializationClight.Program.importedDeclarations`); or
why the emitter or the initializer builder fails. `functionSection` holds those that the function
section calls (`Surface.TranslationUnit.calledFunctions`), `initializer` those that only the
module initializer calls, each in the order of its first call, and `tableBodies` the functions
that the function section declares and whose bodies the lowering takes from
`UIntHeaderClight.definitions` (`ToClight.headerBodies`), such as `lean_uint32_add`,
`natCompareBodies` the `dec` wrappers of the comparisons that the lowering defines
(`ToClight.natCompareBodies`), such as `lean_nat_dec_eq`, `ofNatBodies` the `ofNat` and `ofInt`
conversions, the `lean_nat_to_int` of `Int.ofNat`, the `Int` arithmetic and the conversions
`lean_intN_to_int` that the lowering defines (`ToClight.ofNatBodies`, `ToClight.intOfNatBodies`,
`ToClight.ofIntBodies`, `ToClight.natToIntDefinitions`, `ToClight.intArithBodies`,
`ToClight.toIntBodies`), such as `lean_uint8_of_nat`, `lean_int8_of_nat`, `lean_int8_of_int`,
`lean_int_add` and `lean_int8_to_int`,
and `onceBodies` the once reads, such as
`lean_obj_once`, that the lowering defines as internal helpers for the once cells of the unit
(`ToClight.onceDefinitions`), which `functionSection` and `initializer` replace by the functions
their bodies call on the cold path (`onceDependencies`), such as `lean_obj_once_cold`, which the
program declares external. The runtime initializer that the initializer declares and calls
(`lean_initialize_runtime_module` or `lean_initialize`, `Initialization.runtimeInitialization?`),
not a function of `lean.h`, is not among them.
-/
def headerCallsOf (f : Name) : CoreM (Except String HeaderCalls) := do
  let recording? : Except String Recording ← tryCatchRuntimeEx (.ok <$> recordingFor #[f])
    fun error => return .error (← error.toMessageData.toString)
  let recording ← match recording? with
    | .ok recording => pure recording
    | .error message => return .error message
  let resolved ← match recording.resolved with
    | .ok resolved => pure resolved
    | .error message => return .error message
  let unit ← match resolved.emit recording.runtime with
    | .ok unit => pure unit
    | .error error => return .error s!"the function section emitter failed: {reprStr error}"
  let initialization ← match EmitC.InitializationClight.build recording.moduleName
      resolved.environment resolved.localDeclarations with
    | .ok initialization => pure initialization
    | .error error => return .error s!"the initializer builder failed: {reprStr error}"
  let combined : EmitC.Surface.TranslationUnit :=
    { items := unit.items ++ initialization.surfaceUnit.items }
  let calls := combined.undeclaredCalls.filter (!initialization.importedDeclarations.contains ·)
  -- The once reads: a unit that defines a once cell gets the Clight bodies of the once
  -- reads it calls among its definitions (`ToClight.onceDefinitions`), so those calls are to
  -- internal functions, and the external that the cold path of each calls, such as
  -- `lean_obj_once_cold`, takes its place in the list.
  let onceBodies : Array String :=
    if unit.items.any EmitC.ToClight.isOnceCellDefinition then
      (Once.definedReads.map (·.1)).toArray.filter calls.contains
    else #[]
  let coldOf (symbol : String) : Option String :=
    if onceBodies.contains symbol then Once.definedReads.lookup symbol else none
  let onceDependencies : Array String := onceBodies.filterMap coldOf
  let calls := (calls.foldl (init := #[]) fun kept symbol =>
      let symbol := (coldOf symbol).getD symbol
      if kept.contains symbol then kept else kept.push symbol)
  let sectionCalls := unit.calledFunctions
  let inSection (symbol : String) : Bool :=
    sectionCalls.contains symbol ||
      onceBodies.any fun body => sectionCalls.contains body && coldOf body == some symbol
  return .ok { functionSection := calls.filter inSection
               initializer := calls.filter (!inSection ·)
               tableBodies := ((EmitC.ToClight.headerBodies unit.items).map (·.symbol)).toArray
               natCompareBodies :=
                 ((EmitC.ToClight.natCompareBodies unit.items).map (·.dec)).toArray
               ofNatBodies := ((EmitC.ToClight.ofNatBodies unit.items).map (·.symbol) ++
                 (EmitC.ToClight.intOfNatBodies unit.items).map (·.intSymbol) ++
                 (EmitC.ToClight.ofIntBodies unit.items).map (·.ofIntSymbol) ++
                 (if EmitC.ToClight.natToIntBody unit.items then [EmitC.NatToIntClight.symbol]
                   else []) ++
                 (EmitC.ToClight.intArithBodies unit.items).map (·.symbol) ++
                 (EmitC.ToClight.toIntBodies unit.items).map (·.symbol)).toArray
               onceBodies, onceDependencies }

/--
The external C functions the code of the declaration `f` of the current
module calls, the declarations of other modules it calls that are not
external, and the functions of `lean.h` its C calls (`headerCallsOf`), or why they are not known.
When `f` is `extern`, the first array is `f` alone and the others are empty. Otherwise the first
two come from the calls (`fap` and `pap`) of the impure LCNF body of `f`
and, transitively, of the module's declarations it calls; the bodies of other
modules' declarations are not followed. Each external function carries the
symbol Lean's emitter calls, or `none` for an inline C pattern.
-/
def calleesOf (f : Name) :
    CoreM (Array (Name × Option String) × Array Name × Except String HeaderCalls) := do
  let env ← getEnv
  if isExtern env f then
    return (#[(f, getExternNameFor env `c f)], #[], .ok {})
  if (← getLocalImpureDecl? f).isNone then
    return (#[], #[], .ok {})
  let (locals, signatures) ← collectUsedDecls #[f]
  let mut externs : Array (Name × Option String) := #[]
  let mut others : Array Name := #[]
  for name in locals.map (·.name) do
    if isExtern env name then externs := externs.push (name, getExternNameFor env `c name)
  for name in signatures.map (·.name) do
    if isExtern env name then externs := externs.push (name, getExternNameFor env `c name)
    else others := others.push name
  return (externs, others, ← headerCallsOf f)

end LeanCodegen.Tactic.Codegen
