/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Closing.ForwardStatic
public meta import CertiLean.Simulation.Concrete.Heap.ReleaseShapeCheck

public import CertiLean.EmitC.Calls
public import CertiLean.EndToEnd.Certify.ArrayClosing
public import CertiLean.EndToEnd.Certify.ArrayCounted
public import CertiLean.EndToEnd.Closing.ClosedIntInit
public import CertiLean.EndToEnd.Closing.ForwardStatic
public import CertiLean.Tactic.Certify.Array.Header
public import CertiLean.Tactic.Certify.Array.Module
public import CertiLean.Tactic.Certify.Calls.IntArith
public import CertiLean.Tactic.Certify.Calls.OfBitVec
public import CertiLean.Tactic.Certify.Closure.Route
public import CertiLean.Tactic.Certify.Contract.Module
public import CertiLean.Tactic.Certify.Contract.Once
public import CertiLean.Tactic.Certify.Contract.Shaped
public import CertiLean.Tactic.Certify.Counted
public import CertiLean.Tactic.Certify.Counted.Joins
public import CertiLean.Tactic.Certify.Counted.Members
public import CertiLean.Tactic.Certify.Counted.Read
public import CertiLean.Tactic.Certify.Covered.Contract
public import CertiLean.Tactic.Certify.Covered.JoinsRoute
public import CertiLean.Tactic.Certify.Covered.JoinsWrapperRoute
public import CertiLean.Tactic.Certify.Covered.ReadRoute
public import CertiLean.Tactic.Certify.Covered.Route
public import CertiLean.Tactic.Certify.Join.Contract
public import CertiLean.Tactic.Certify.Join.Data
public import CertiLean.Tactic.Certify.Join.Fields
public import CertiLean.Tactic.Certify.Join.Shaped
public import CertiLean.Tactic.Certify.JoinedModule
public import CertiLean.Tactic.Certify.Nat.ArithCalls
public import CertiLean.Tactic.Certify.Paths.Tails
public import CertiLean.Tactic.Certify.RunCheck
public import CertiLean.Tactic.Certify.Scalar.Prefix
public import CertiLean.Tactic.Certify.SelfTail
public import CertiLean.Tactic.Certify.Table.Module
public import CertiLean.Tactic.Certify.Tagged.Call
public import CertiLean.Tactic.Certify.Total.Option
public import CertiLean.Tactic.Certify.Total.Values
public import CertiLean.Tactic.Certify.Verdict.JoinContractModule
public import CertiLean.Tactic.Certify.Warm.Module
public import CertiLean.Tactic.Certify.Wrapper
public import CertiLean.Tactic.Certify.Wrapper.TopCalls

/-!
# The routes of the certification decision

The route flags of `certifyRecordedCostingWithRoots` (`Tactic.Certify.Verdict`): which route may take the
body of a declaration, decided on its evaluation under `Config.lp64` before G, and whether the body
is evaluated under `Config.lp64InlineClosure` (`RouteFlags.inline`). `routeFlagsWithRoots` is the block of
the decision that computes them, over the values of the decision that it reads; it is meta code and
states no theorem. `closureMemberBodies` gives the bodies of the other members of a module that the
search before G reads when the counted route may call them (`ClosureStep.call`). The candidate of
the call route (`callCandidate?`), whether the line route may take a body (`lineAllowed`) and phase
S on the compiled evaluation before the kernel steps (`selectCompiled`) are blocks of the decision
too.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- The route flags of `certifyRecordedCostingWithRoots`, computed by `routeFlagsWithRoots` on the evaluation of a
declaration under `Config.lp64` before G: a flag or a candidate per route, in the order of the
decision, and the configuration flag `inline`. -/
structure RouteFlags where
  /-- The candidate of the shaped route (`Shaped.candidate?`): a body whose parameters the plain
  route rejects and that the covered route does not take with a known-count decrement
  (`CoveredRoute.takesKnownCases`), over the call targets and shaped members of
  `Shaped.moduleTargets` on the module route, with counted members for a body with an increment or
  a decrement that is not persistent, or with counted field reads and call targets and only the
  constructs that the shape checker of the module route takes (`releaseShapeOk` at the empty
  witness), that the covered route does not take (`Shaped.Candidate.countedModule`,
  `Shaped.candidate?` at `moduleReads`, `CoveredRoute.takesCases`); else the candidate whose members
  are counted
  (`Shaped.countedCandidate?`); else, for a body that reaches no other definition, the candidate
  with self tail calls of its declaration, at any increments and decrements
  (`Shaped.tailCandidate?` at `counts = false`). -/
  shapedCandidate? : Option Shaped.Candidate
  /-- The candidate of the wrapper route (`Wrapper.candidate?`), for a body that is no candidate of
  the shaped route, and with a callee on the contract route of the join route only outside the
  contract module route. -/
  wrapperCandidate? : Option Wrapper.Candidate
  /-- The calls of the other functions of the module of `f` that the run-check route takes beside
  the body (`RunCheck.memberCalls`) in an evaluation, none when the covered route takes the module
  (`CoveredRoute.takes`). -/
  runCalls : Evaluation → Array Name
  /-- Whether the run-check route at the inline-closure header may take the body
  (`RunCheck.candidate`), with object `cases` when `cases` is set (the run-check route with `cases`,
  after the counted route) and else only where the counted route at that header does not go: a body
  that no route above takes, with a nonpersistent decrement, whose nodes the run check takes, beside
  the ground statics and once cells it reads and the calls `runCalls`. -/
  runCandidateWith : (cases : Bool) → DecisionM Bool
  /-- Whether the run-check route at the inline-closure header may take the body
  (`RunCheck.candidate`): a body that no route above takes, with a nonpersistent decrement, whose
  nodes the run check takes, beside the ground statics and once cells it reads and the calls
  `runCalls`. -/
  runHeader : Bool
  /-- Whether the covered route after reads of ground statics or once cells
  (`CoveredReadRoute.takesAt`) takes the body: a body that is no candidate of the shaped, wrapper or
  call route and that the counted and covered routes at the inline-closure header do not take. It
  goes where the covered route goes, and `CoveredReadRoute.certify?` takes it after
  `CoveredRoute.certify?` and the run-check route; the owned kind (`CoveredReadRoute.takesAt true`)
  is left to the other routes while `casesLast` is unset, which is then set. -/
  coveredRead : Bool
  /-- The covered route at the inline-closure header (`CoveredRoute.takes`): a body that no route
  above and not the call route takes, whose module has a nonpersistent decrement and only nodes of
  the covered check. -/
  coveredHeader : Bool
  /-- The contract route with its own body check at the inline-closure header, for a body that no
  route above takes: before a covered run (`CoveredContract.candidate`), a body that begins with
  calls of comparisons of the contract registry and goes on with a covered run with a
  nonpersistent decrement; or a counted body with object `cases` whose arms call those
  comparisons, with self calls only in tail position (`ContractShaped.candidate`), which without a
  self call in tail position is left to the other routes while `casesLast` is unset. -/
  coveredContract : Bool
  /-- Whether the contract route at the inline-closure header may take the body
  (`ContractHeader.candidate`, or `coveredContract` with its own body check), for a body that no
  route above takes. -/
  contractHeader : Bool
  /-- The contract route for a module with members (`ContractModule.candidate`), for a body that no
  route above takes, at the inline-closure header when a body of the module projects or unboxes an
  object; a candidate at the header that the route does not take is rejected, and
  `certifyRecordedCostingWithMembers` decides it again under `Config.lp64`. -/
  contractModule? : Option Bool
  /-- Whether the contract route for a module with members takes the body at the inline-closure
  header (`contractModule? = some true`). -/
  contractModuleHeader : Bool
  /-- The call route at the dispatcher (`Calls.dispatcherNodes`): a body that no route above takes,
  that the call route may take, in a lowered file whose bodies call a function with a node at the
  dispatcher (`Calls.bodiesCallDispatcher`: `lean_nat_to_int`, the `Int` functions and
  `lean_intN_of_nat`), whose `Computes` theorems (such as
  `Tactic.Header.NatToInt.computes_natToInt_small`) call the internal `lean_unbox` of the
  inline-closure header, is evaluated under `Config.lp64InlineClosure`; a rejection there is decided
  again under `Config.lp64`. So is a body whose lowered file calls a `Nat` comparison
  (`Calls.bodiesCallNatDec`, `natDec`; its rows call the adapted `lean_is_scalar`) and that neither
  the closure route below nor a route above takes, except the contract module route under
  `Config.lp64` (`ContractModule.candidate` = `some false`), which then runs at the inline-closure
  header too, beside the call route's total correctness claim at the dispatcher. -/
  natDec : Bool
  /-- The closure route (`ClosureRoute.candidate?`): a root that no route above takes, whose lowered
  body allocates a closure of an internal function and passes it to an internal function, is
  evaluated under `Config.lp64InlineClosure`, whose header defines the `lean_unbox` and `lean_box`
  that the code of the closure calls; the call route does not take it (`lean_alloc_closure` has no
  header row). -/
  closureHeader : Bool
  /-- The once route with counts at the inline-closure header (`ContractOnce.countedHeader`), for a
  body no route above takes; a rejection there is decided again under `Config.lp64`. -/
  onceHeader : Bool
  /-- The covered route for a body that begins with object `cases` (`CoveredRoute.takesCases`), at
  the inline-closure header: a body that no route above and not the call route takes, after every
  other route (`casesLast`); a rejection there is decided again under `Config.lp64`. -/
  coveredCases : Bool
  /-- The join route with projections at the inline-closure header (`JoinData.candidate`, with the
  bodies whose spine starts with field reads, `ScalarPrefix.prefixRead`), for a body that no route
  above, not the call route and not the selection under `Config.lp64` takes; a rejection there is
  decided again under `Config.lp64`. -/
  joinDataHeader : Bool
  /-- Whether the counted route at the inline-closure header takes the body: `Counted.takesCalls` on
  its module, or the closure applications of that route (`closureCounted`, and after the other
  routes of that header `closureReleases`, `Counted.releasesClosure`, or a head that releases before
  partial applications, `releasesBeforePap`, or a first call of a definition whose body
  `Counted.releasesClosure` takes). -/
  countedHeader : Bool
  /-- Whether the body is evaluated under `Config.lp64InlineClosure` (the object-tag route, any
  route above at that header, with `runCases` the run-check route with `cases` for a body of
  object `cases`, the wrapper route's `topCandidate?` or the join route with object `cases` on
  parameters, `joinShaped?`) rather than `Config.lp64`. -/
  inline : Bool
  /-- The array route at the inline-closure header (`ArrayHeader.candidate`): a body that no route
  above takes, that projects or unboxes an object and calls an operation of the `Array` table, and
  that passes the line check, is evaluated under `Config.lp64InlineClosure` (`inline` holds), whose
  profile `BodyProfile.headerArray` takes the projections; a rejection there is decided again under
  `Config.lp64`. -/
  arrayHeader : Bool := false
  /-- The array module route at the inline-closure header (`ArrayModule.headerCandidate`): a body
  that no route above takes, whose module is a candidate of the array module route and has a body
  that projects or unboxes an object, is evaluated under `Config.lp64InlineClosure` (`inline`
  holds), whose profile `BodyProfile.headerArray` takes the projections; a rejection there is
  decided again under `Config.lp64`. -/
  arrayModuleHeader : Bool := false
  /-- A module with field reads and calls belonging to one runtime table. -/
  tableHeader : Bool := false
  /-- The candidate of the wrapper route for a body in the place of the callee of a wrapper
  (`Wrapper.topCandidate?`, `Wrapper.Candidate.top`): a body that no route above takes and that is
  no candidate of the wrapper route, evaluated under `Config.lp64InlineClosure` (`inline`
  holds). -/
  topCandidate? : Option Wrapper.Candidate := none
  /-- The claims of the join route with object `cases` on parameters (`JoinShaped.candidate?`):
  for a body that no route above takes, that declares a join point and has an object `cases` on a
  parameter, the parameters with their types and constructors; with no such `cases`, the
  parameters whose fields the body reads before a reset block of them, when the covered route with
  reset blocks finds a budget at them (`CoveredJoinsRoute.resetCandidate?`); with field claims
  (`joinFields`), the claims on parameters, none when there are none; for a body that resets
  fields of parameters and no parameter, none, when the covered route with reset blocks finds a
  budget at the field claims of those blocks (`CoveredJoinsRoute.fieldResetCandidate`). The check
  of the route is the kernel evaluation of `Closing.Input.joinShapedCheck` at their shape context
  (`JoinFields.shapesE`, `JoinShaped.readyE`). -/
  joinShaped? : Option (List (FVarId × Name × List CtorInfo)) := none
  /-- The budget of the covered route with reset blocks (`CoveredJoinsRoute.candidate?`): for a
  candidate of the join route with object `cases` on parameters (`joinShaped?`), the least budget
  at which `checkCoveredJoins` accepts its body at the layouts of the claims of that route (with
  field claims and no claim on a parameter, also at the field layouts of `joinFields`,
  `CoveredJoinsRoute.Budget.fields`), or else `checkScalarJoins`
  (`CoveredJoinsRoute.Budget.scalar`). When the kernel rejects the readiness
  check of the join route for the body, the decision takes the covered route instead
  (`CoveredJoinsRoute.certify`). -/
  coveredJoins? : Option CoveredJoinsRoute.Budget := none
  /-- Whether the budget of `coveredJoins?` takes calls of the other members of the module of the
  body (`CoveredJoinsRoute.callsMembers`): the decision then leaves the join route with call
  `let`s, which takes calls of header targets only, for the readiness check of the join route
  without calls, whose rejection leads to the covered route. -/
  coveredJoinsCalls : Bool := false
  /-- The claims and the budget of the covered route for a wrapper of a member with reset blocks
  or join points (`CoveredJoinsWrapperRoute.candidate?`), for a body that no route above takes;
  the decision takes `CoveredJoinsWrapperRoute.certify?` at the inline-closure header. -/
  joinsWrapper? : Option (List (FVarId × Name × List CtorInfo) × CoveredJoinsRoute.Budget) := none
  /-- The candidate of the join route with calls of members (`Wrapper.topJoinCallsCandidate?`): for
  a body that no route above takes, with join points, whose calls outside the header rows are calls
  of members of its module with object `cases`; `joinShaped?` then holds its claims, and
  `Verdict.joinCallsRefines` takes the body with the calls of members
  (`Closing.Input.CalleeEntryReady.joinMembersRefines_header`). -/
  joinMembers? : Option Wrapper.Candidate := none
  /-- The field claims of the join route (`JoinFields.candidate?`): for a body that no route above
  takes, that declares a join point and has an object `cases` on a read `let y := proj[i] x` out of
  an object parameter `x` that no claim of `joinShaped?` is on, the fields shape of each such `x`
  at those positions and the constructor shape of each read of them. With field claims
  `joinShaped?` holds, with no claim when the body has no object `cases` on a parameter, and the
  check of the route is at the shape context of both (`JoinFields.shapesE`). Not for the claims of
  the covered route with reset blocks (`CoveredJoinsRoute.resetCandidate?`). -/
  joinFields : List (FVarId × CertiLean.Simulation.Concrete.Heap.ObjectShape) := []
  /-- Whether `joinShaped?` holds at no claim for a body with join points that calls a comparison
  of the contract registry or Nat arithmetic, or with no join point, scalar or `usize` field reads
  and a call of such a comparison or Nat arithmetic (`JoinShaped.callsCandidate`): a selection
  of the join route with call `let`s for it goes to the join route with object `cases` on
  parameters, whose call `let`s target them. -/
  callsJoin : Bool := false

/-- The route flags (`RouteFlags`) of the declaration `f` at its recording `recording`, from its
evaluation under `Config.lp64` (`lp64Compiled?`) and the candidate of the call route (`candidate?`);
a flag of a route that evaluates the body under `Config.lp64InlineClosure` sets `taken`, and the
covered route for object `cases` and the contract route for a body of object `cases` without a
self call in tail position (`ContractShaped.candidate`) are left to the other routes while
`casesLast` is unset, which is then set. With `runCases` (the pass of the run-check route with `cases`), a body of object `cases`
that this route may take (`runCandidateWith true`) is evaluated under `Config.lp64InlineClosure`.
A candidate of the contract module route sets `contractSeen?`; without `contractModule` the body is
no candidate of that route, and the routes below it decide it (`certifyRecordedCostingWithMembers`). So does a
reader of a closed small `Int` literal for `intInitSeen?` and `intInit`. At a last pass of the
decision (`last?`, `Last`) other than `.arrays` and `.applied` a body is the candidate of that pass
or rejected at once: at `.fieldMembers` the candidate of `Shaped.candidate?` at `fieldMembers`, at
`.registry` a module that only the conversions of the registry make a candidate of the contract
module route (`registry`). Without `last?`, a body with no shaped candidate that is the candidate at
`fieldMembers` (`fieldMembersSeen?` of `Shaped.candidate?`) marks `.fieldMembers` in `seen?`, and a
body evaluated under `Config.lp64` while the contract module route is on marks `.registry` with the
test that only the conversions make its module a candidate, which runs only after the decision
before the last passes rejected the body. A body whose module applies a closure
(`Counted.moduleApplies`) marks `.applied`, at which the flags of the counted route also take calls
after partial applications. -/
def routeFlagsWithRoots (lp64Compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name)
    (candidate? : Evaluation → MetaM (Option Nat)) (recording : Recording) (casesLast : IO.Ref Bool)
    (taken : IO.Ref Bool) (spent : IO.Ref (Nat × Array StepCost)) (object : Bool)
    (lineAllowed : Evaluation → MetaM Bool) (runCases : Bool)
    (contractSeen? : Option (IO.Ref Bool) := none) (contractModule : Bool := true)
    (memberRoots : List Name := [])
    (intInit : Bool := true) (intInitSeen? : Option (IO.Ref Bool) := none)
    (last? : Option Last := none) (seen? : Option Last.Seen := none) :
    DecisionM RouteFlags := do
  -- At the pass `Last.applied`, calls of members after partial applications and closure
  -- applications at the other positions are the counted route's.
  let applies := last? == some .applied
  let afterPaps := if applies then Counted.afterPaps else id
  -- At the pass `Last.registry`, the `ofNat` and `ofInt` conversions of the registry
  -- (`Contract.callsRegistry`) make a module a candidate of the contract module route while that
  -- route is on and the call route at the dispatcher may not take the body: the call route may not
  -- take it (`candidate?`), or no lowered body calls a function with a node at the dispatcher
  -- (`Calls.bodiesCallDispatcher`), whose rows give the call route's total correctness claim.
  let registry := last? == some .registry
  let conversions (_ : Unit) := contractModule &&
    (ContractModule.candidateWithRoots lp64Compiled? f memberRoots true).isSome &&
    (ContractModule.candidateWithRoots lp64Compiled? f memberRoots).isNone
  match lp64Compiled? with
  | some (.ok evaluation) =>
    if registry then
      unless conversions () do
        reject "S (selection)" "no candidate of the contract module route at the conversions"
      unless (← candidate? evaluation).isNone ||
          !Calls.bodiesCallDispatcher evaluation (some (← getEnv)) do
        reject "S (selection)" "the call route at the dispatcher may take the body"
    else if contractModule then Last.see seen? .registry conversions
    -- The pass `Last.applied` is for a module with a closure application in a body.
    let applied : Unit → Bool := fun _ =>
      match evaluation.definitions.findIdx? (·.declaration.name == f) with
      | some index =>
        Counted.moduleApplies evaluation ((Module.members? evaluation index true).getD [index])
      | none => false
    if memberRoots.isEmpty && !object then Last.see seen? .applied applied
  | _ => if registry then reject "S (selection)" "no evaluation under Config.lp64"
  unless memberRoots.isEmpty do
    unless contractModule && !object do
      reject "S (selection)" "with_members requires the contract module route"
    let some (.ok evaluation) := lp64Compiled?
      | reject "S (selection)" "with_members has no successful evaluation"
    let some index := evaluation.definitions.findIdx? (·.declaration.name == f)
      | reject "S (selection)" s!"with_members: {f} has no emitted definition"
    let some _ := Module.membersWithRoots? evaluation index memberRoots
        (ContractModule.moduleAlone evaluation index)
      | reject "S (selection)" "with_members: a requested member has no unique emitted code body"
    let some header := ContractModule.candidateWithRoots lp64Compiled? f memberRoots registry
      | reject "S (selection)" "with_members: the contract module route does not accept all members"
    return {
      shapedCandidate? := none, wrapperCandidate? := none,
      runCalls := fun _ => #[], runCandidateWith := fun _ => pure false, runHeader := false,
      coveredRead := false, coveredHeader := false, coveredContract := false,
      contractHeader := false, contractModule? := some header, contractModuleHeader := header,
      natDec := false, closureHeader := false, onceHeader := false, coveredCases := false,
      joinDataHeader := false, countedHeader := false, inline := header }
  -- On the module route, the call targets of the search of a candidate and its shaped members
  -- (`Shaped.moduleTargets`).
  let shapedCandidate? : Option Shaped.Candidate ← match lp64Compiled? with
    | some (.ok evaluation) =>
      match evaluation.definitions.findIdx? (·.declaration.name == f) with
      | some index =>
        let some definition := evaluation.definitions[index]? | pure none
        match definition.declaration.value with
        | .code code =>
          if (parameterRejection definition.declaration.params.toList).isSome &&
              !CoveredRoute.takesKnownCases evaluation index then
            let (targets, members) ← Shaped.moduleTargets evaluation f
            let headerNames := ((← Calls.lineHeaders evaluation index (mkConst ``Unit.unit)).map
              fun header => some header.row.function).toArray
            -- A body with an increment or a decrement that is not persistent, with counted members
            -- (`Shaped.Candidate.countedModule`), or with counted field reads and call targets
            -- (`moduleReads`), when the covered route for a body that begins with object `cases`
            -- does not take it (`CoveredRoute.takesCases`); with call targets only for a body
            -- whose constructs the shape checker of the module route takes (`releaseShapeOk` at
            -- the empty witness: no `oset`, join point, closure, `setTag`, `reset`, `reuse`, `pap`
            -- or copy of a local).
            let takesCases := CoveredRoute.takesCases evaluation index
            let fieldMembers := last? == some .fieldMembers
            let fieldCandidate ← IO.mkRef false
            let shaped ← Shaped.candidate? definition.declaration.params code targets headerNames
              (scalarReads := true) members
              (moduleReads := !takesCases &&
                Simulation.Concrete.Heap.releaseShapeOk [] ⟨fun _ => .none, fun _ => none⟩
                  .none none code) (fieldMembers := fieldMembers)
              (fieldMembersSeen? := some fieldCandidate)
            -- A body with no candidate that is the candidate at `fieldMembers` marks the pass
            -- `Last.fieldMembers`, which takes only that candidate.
            if shaped.isNone then
              if fieldMembers then reject "S (selection)" "no shaped candidate at field members"
              if ← fieldCandidate.get then Last.see seen? .fieldMembers
            let shaped := if takesCases then shaped
              else shaped.map (·.countedModule code targets)
            -- Else a body with field reads whose members are counted
            -- (`Shaped.countedCandidate?`), or a body with self tail calls that reaches no other
            -- definition of the C file, maybe through the header calls `headerNames`
            -- (`Shaped.tailCandidate?`, or for a body that does not start with an object `cases`
            -- and that no contract route below may take, `Shaped.bodyTailCandidate?`, else for a
            -- body that calls itself outside tail position, `Shaped.selfCandidate?`, also with
            -- the other definitions it reaches when the search took them all).
            if shaped.isSome then pure shaped
            else
              let counted ← Shaped.countedCandidate? evaluation f definition.declaration.params code
              let others := Module.members? evaluation index
              if counted.isSome || others.any (fun all => !Module.callsItself evaluation index ||
                  all.length != targets.size + 1) then pure counted
              else
                let tail ← if others.isSome then pure none
                  else Shaped.tailCandidate? definition.declaration (counts := false) headerNames
                if tail.isSome || ContractHeader.candidate lp64Compiled? f ||
                    CoveredContract.candidate lp64Compiled? f ||
                    (ContractModule.candidate lp64Compiled? f registry).isSome ||
                    (← ContractShaped.candidate lp64Compiled? f).isSome then
                  pure tail
                else
                  let body ← if others.isSome then pure none
                    else Shaped.bodyTailCandidate? definition.declaration headerNames
                  -- Else, for a body with a nonpersistent increment or decrement that also calls
                  -- itself outside tail position, the same two with self calls
                  -- (`Shaped.Candidate.selfCalls`).
                  let body ← if body.isSome || others.isSome then pure body else do
                    let withSelf ← Shaped.tailCandidate? definition.declaration (counts := false)
                      headerNames (selfCalls := !Module.persistentCounts code)
                    if withSelf.isSome then pure withSelf
                    else
                      Shaped.bodyTailCandidate? definition.declaration headerNames
                        (selfCalls := true)
                  if body.isSome then pure body
                  else Shaped.selfCandidate? definition.declaration headerNames targets members
          else pure none
        | _ => pure none
      | none => pure none
    | _ => pure none
  -- A wrapper whose callee takes the contract route of the join route
  -- (`Wrapper.Candidate.contract`) is left to the contract module route while that route is on and
  -- may take the module (`ContractModule.candidate`); the decision again without it
  -- (`contractModule` unset) takes the wrapper route. A wrapper whose callee takes the counted self
  -- tail route of the contract scope (`Wrapper.Candidate.tailContract`) is only taken by that
  -- decision again.
  let wrapperCandidate? ← Wrapper.candidate? f lp64Compiled? shapedCandidate?
  let wrapperCandidate? :=
    if contractModule && (ContractModule.candidate lp64Compiled? f registry).isSome then
      wrapperCandidate?.filter (!·.contract)
    else wrapperCandidate?
  let wrapperCandidate? := if contractModule then wrapperCandidate?.filter (!·.tailContract)
    else wrapperCandidate?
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
      let headerNames := ((← Calls.lineHeaders evaluation index (mkConst ``Unit.unit)).map
        fun header => some header.row.function).toArray
      -- At the pass `Last.applied`, also the bodies of the functions that the module partially
      -- applies and that join it as members (`Counted.builtMembers`).
      let bodies ← if !applies then pure bodies else do
        let members := (Module.members? evaluation index true).getD [index]
        pure (Counted.memberCodes evaluation
          (← Counted.builtMembers evaluation members headerNames (header := true)).tail)
      if !(code :: bodies).any Module.projects || (← candidate? evaluation).isSome then
        pure false
      else
        Counted.takesCalls evaluation index code headerNames alone (header := true)
          (applies := applies)
    | _, _, _ => pure false
  -- The run-check route at the inline-closure header (`RunCheck.candidate`): a body that no route
  -- above takes, with a nonpersistent decrement, whose nodes the run check takes, beside the
  -- ground statics that the body reads (`Statics.staticReads`) and the once cells it reads
  -- (`Once.onceReadsWithin`) and the calls of the other functions of its module
  -- (`RunCheck.memberCalls`), in a module that the covered route does not take. `runCandidateWith
  -- true` is the candidate of the run-check route with `cases`, which runs after every other route,
  -- the counted route among them, and needs no nonpersistent decrement.
  let runCalls (evaluation : Evaluation) : Array Name :=
    match evaluation.definitions.findIdx? (·.declaration.name == f) with
    | some index =>
      if CoveredRoute.takes evaluation index then #[] else RunCheck.memberCalls evaluation index
    | none => #[]
  let runCandidateWith (cases : Bool) : DecisionM Bool :=
    match lp64Compiled?, wrapperCandidate? with
    | some (.ok evaluation), none =>
      if countedHeader && !cases then pure false
      else match evaluation.definitions.find? (·.declaration.name == f) with
        | some definition =>
          match definition.declaration.value with
            | .code code =>
              RunCheck.candidate definition.declaration
                ((Statics.staticReads evaluation.functions code).map (·.1))
                ((Once.onceReadsWithin recording evaluation.functions code).map (·.name)).toArray
                (runCalls evaluation) cases
            | _ => RunCheck.candidate definition.declaration
        | none => pure false
    | _, _ => pure false
  let runCandidate ← runCandidateWith false
  -- A shaped candidate takes the run-check route only when the shaped route does not take it.
  let runHeader := runCandidate && shapedCandidate?.isNone
  -- The covered route at the inline-closure header (`CoveredRoute.takes`): a body that no route
  -- above and not the call route takes, whose module has a nonpersistent decrement and only nodes
  -- of the covered check.
  let coveredHeader ← match lp64Compiled?, shapedCandidate?, wrapperCandidate? with
    | some (.ok evaluation), none, none =>
      if countedHeader || runHeader || (← candidate? evaluation).isSome then pure false
      else pure (((evaluation.definitions.findIdx? (·.declaration.name == f)).map
        (CoveredRoute.takes evaluation)).getD false)
    | _, _, _ => pure false
  -- The covered route after reads of ground statics (`CoveredReadRoute.takes`), where the covered
  -- route does not take the bodies: it goes where the covered route goes, and
  -- `CoveredReadRoute.certify?` takes it after `CoveredRoute.certify?` and the run-check route.
  -- The owned kind (`CoveredReadRoute.takesAt true`, `some true`) comes after every other route
  -- (`casesLast`), so that a route that certifies the body without it, such as the ground route,
  -- keeps it.
  let last ← casesLast.get
  let coveredRead? : Option Bool := match lp64Compiled?, shapedCandidate?, wrapperCandidate? with
    | some (.ok evaluation), none, none =>
      if countedHeader || coveredHeader then none
      else (evaluation.definitions.findIdx? (·.declaration.name == f)).bind fun index =>
        if CoveredReadRoute.takesAt false evaluation index then some false
        else if CoveredReadRoute.takesAt true evaluation index then some true
        else none
    | _, _, _ => none
  let coveredRead ← if coveredRead?.isSome then match lp64Compiled? with
      | some (.ok evaluation) => pure (← candidate? evaluation).isNone
      | _ => pure false
    else pure false
  let coveredRead ← if coveredRead && coveredRead? == some true && !last then
      casesLast.set true *> pure false
    else pure coveredRead
  let coveredHeader := coveredHeader || coveredRead
  let routed := shapedCandidate?.isSome || wrapperCandidate?.isSome || countedHeader || runHeader ||
    coveredHeader
  -- The contract route with its own body check at the inline-closure header, for a body that no
  -- route above takes: before a covered run (`CoveredContract.candidate`), a body that begins with
  -- calls of comparisons of the contract registry and goes on with a covered run with a
  -- nonpersistent decrement; or a counted body with object `cases` whose arms call those
  -- comparisons, with self calls only in tail position (`ContractShaped.candidate`). A body of
  -- the latter without a self call in tail position is left to the other routes while `casesLast`
  -- is unset, which is then set; with `casesLast` set it is taken when neither the covered route
  -- for object `cases` (`CoveredRoute.takesCases`) nor the run-check route with `cases` may take
  -- it, so that a route that certifies the body without it keeps it. The searches of the latter
  -- read the closed terms of the body through their once cells (`Once.codeReads`) and its ground
  -- statics as `read` nodes; a body with a self call in tail position that reads one is left to
  -- the other routes while `casesLast` is unset, which is then set, and taken with `casesLast`
  -- set.
  let onceNames : Array Name := match lp64Compiled? with
    | some (.ok evaluation) =>
      match evaluation.definitions.find? (·.declaration.name == f) with
      | some definition => match definition.declaration.value with
        | .code code => ((Once.codeReads evaluation.functions code).map (·.name)).toArray
        | _ => #[]
      | none => #[]
    | _ => #[]
  -- The ground statics that the body reads (`Statics.staticReads`), which the searches of the
  -- shaped candidate read as `read` nodes.
  let staticNames : Array Name := match lp64Compiled? with
    | some (.ok evaluation) =>
      match evaluation.definitions.find? (·.declaration.name == f) with
      | some definition => match definition.declaration.value with
        | .code code => (Statics.staticReads evaluation.functions code).map (·.1)
        | _ => #[]
      | none => #[]
    | _ => #[]
  let coveredContract ← if routed then pure false
    else if CoveredContract.candidate lp64Compiled? f then pure true
    else match ← ContractShaped.candidate lp64Compiled? f onceNames staticNames, lp64Compiled? with
      | some true, _ =>
        if onceNames.isEmpty && staticNames.isEmpty || last then pure true
        else casesLast.set true *> pure false
      | some false, some (.ok evaluation) =>
        if !last then casesLast.set true *> pure false
        else if ((evaluation.definitions.findIdx? (·.declaration.name == f)).map
            (CoveredRoute.takesCases evaluation)).getD false then pure false
        else (! ·) <$> runCandidateWith true
      | _, _ => pure false
  -- A body with count steps (`ContractModule.countSteps`) that calls an operation of the `Array`
  -- table (`ArrayHeader.callsArray`) is left to the contract module route below, which takes it at
  -- the inline-closure header (`EndToEnd.HeaderCountedContractArrayModuleCallRefines`); without
  -- that route (`contractModule` unset, the decision again after its rejection) the contract route
  -- at that header may take it.
  let arrayCounted := match lp64Compiled? with
    | some (.ok evaluation) =>
      match evaluation.definitions.find? (·.declaration.name == f) with
      | some definition => match definition.declaration.value with
        | .code code => ContractModule.countSteps [code] && ArrayHeader.callsArray code
        | _ => false
      | none => false
    | _ => false
  -- A body with no join point that reads scalar or `usize` fields and calls a comparison of the
  -- contract registry or Nat arithmetic (`JoinShaped.readsCandidate`) is left to the join route
  -- below, whose routes with field reads take those reads; the validator of the contract route at
  -- the inline-closure header takes no field read.
  -- A scalar read followed by arithmetic needs both the memory invariant and
  -- the numeric wrappers. A comparison alone cannot certify the read.
  let tableCandidate := !routed && TableModule.headerCandidate lp64Compiled? f
  let readsJoin ← if routed || tableCandidate || !ContractHeader.candidate lp64Compiled? f then pure false
    else JoinShaped.readsCandidate lp64Compiled? f
  let contractHeader := !routed && !tableCandidate &&
    (ContractHeader.candidate lp64Compiled? f && !readsJoin && !(contractModule && arrayCounted) ||
      coveredContract)
  -- The contract route for a module with members (`ContractModule.candidate`), for a body that no
  -- route above takes, at the inline-closure header when a body of the module projects or unboxes
  -- an object. A candidate that the route does not take is decided again without the route
  -- (`contractModule` unset, `certifyRecordedCostingWithMembers`), where the call route at the dispatcher below
  -- may take it.
  -- Try a concrete recursive derivation before a contract that cannot give a total.
  let concreteRecursion := match lp64Compiled? with
    | some (.ok e) => (ClosureRoute.candidate? e f).any (·.2.isNone)
    | _ => false
  let contractModule? := if contractModule && !routed && !tableCandidate && !contractHeader && !concreteRecursion then
      ContractModule.candidate lp64Compiled? f registry
    else none
  if contractModule?.isSome then
    if let some seen := contractSeen? then seen.set true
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
  -- inline-closure header too, beside the call route's total correctness claim at the dispatcher.
  let natDec := match lp64Compiled? with
    | some (.ok evaluation) => !routed && !contractHeader && contractModule? != some true &&
      Calls.bodiesCallNatDec evaluation && (ClosureRoute.candidate? evaluation f).isNone
    | _ => false
  -- A body whose head is natural literals and calls of comparisons of the contract registry
  -- before a `cases` block with an arm that subtracts before a closure application that consumes
  -- the difference (`Counted.natClosure`) is the counted route's at the inline-closure header
  -- (`closureReleases` below), not the call route's at the dispatcher.
  let natClosure := match lp64Compiled? with
    | some (.ok evaluation) =>
      match evaluation.definitions.find? (·.declaration.name == f) with
      | some definition => match definition.declaration.value with
        | .code code => Counted.natClosure code
        | .extern _ => false
      | none => false
    | _ => false
  -- A Nat comparison alone can use the inline dispatcher. Keep the LP64
  -- contract when counted code also needs its Nat runtime table or once cells.
  -- For Int.ofNat, retain the existing preference for a scalar call proof.
  let lp64Module ← match lp64Compiled? with
    | some (.ok evaluation) =>
      if contractModule? != some false then pure false
      else match evaluation.definitions.findIdx? (·.declaration.name == f) with
        | some index =>
          match evaluation.definitions[index]?, Module.memberBodies? evaluation index
              (ContractModule.moduleAlone evaluation index) with
          | some definition, some (_, bodies) =>
            match definition.declaration.value with
            | .code code =>
              let all := code :: bodies
              if !ContractModule.countSteps all then pure false
              else if all.any (fun body =>
                  !(Once.codeReads evaluation.functions body).isEmpty ||
                  (Module.codeCalls body).any fun name =>
                    (Source.Model.NatCallOp.ofName? name).isSome) then pure true
              else if all.any (fun body => (Module.codeCalls body).any Calls.natToIntNames.contains)
              then lineAllowed evaluation
              else pure false
            | .extern _ => pure false
          | _, _ => pure false
        | none => pure false
    | _ => pure false
  -- For a closed scalar entry, a module contract can discharge the body with no
  -- total correctness result. Keep the dispatcher's integer rows available in that case too. A body of
  -- `lp64Module` stays under `Config.lp64` for its `Nat` comparisons (`natDec`).
  let dispatcherHeader ← match lp64Compiled? with
    | some (.ok evaluation) =>
      if routed || contractHeader || contractModuleHeader || natClosure then pure false
      -- Integer comparisons need the inline scalar helpers of the dispatcher,
      -- even when the module contract has already covered the body.
      else if (evaluation.definitions.find? (·.declaration.name == f)).any
          (fun d => Calls.onlyIntComparisons d.lowered.function.body) then
        pure (← candidate? evaluation).isSome
      else if Calls.bodiesCallDispatcher evaluation (some (← getEnv)) || natDec then
        pure ((← candidate? evaluation).any fun index =>
          contractModule?.isNone || (natDec && !lp64Module) ||
            (evaluation.definitions[index]?).any (·.declaration.params.isEmpty))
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
  -- The closure applications of the counted route at the inline-closure header
  -- (`Counted.takesClosure`): a body that no route above takes and the call route may not take,
  -- whose head projects fields before closure applications or starts with a `cases` on the result
  -- of a closure application (`Counted.appliesCases`), or begins with a `cases` on a parameter
  -- of object type (`CoveredRoute.objectCasesTop`) with closure applications in its arms, or that
  -- first calls a definition whose body is such or releases before partial applications and a
  -- return (`releasesBeforePap`), or is one `cases` block with such a head in an arm
  -- (`releasesBeforePapCases`) (`Counted.takesClosureCall`, also when the call route may take
  -- it), or that first calls a definition whose body begins with a `cases` on a parameter of
  -- object type (`CoveredRoute.objectCasesTop`) with closure applications in its arms, also when
  -- no arm projects (the callee route `casesCallee?` of `Counted.certifyClosure`), is evaluated
  -- under `Config.lp64InlineClosure` for the counted route
  -- (`Counted.Context.header`); a rejection there is decided again under `Config.lp64`.
  let closureCounted ← match lp64Compiled?, shapedCandidate?, wrapperCandidate? with
    | some (.ok evaluation), none, none =>
      if routed || contractHeader || contractModule?.isSome || dispatcherHeader ||
          closureHeader then
        pure false
      else
        match evaluation.definitions.find? (·.declaration.name == f) with
        | some definition => match definition.declaration.value with
          | .code code =>
            if Counted.takesClosure code || Counted.takesTails f code ||
                ((Counted.closureTail? true code).isSome &&
                ((evaluation.definitions.findIdx? (·.declaration.name == f)).map
                  (CoveredRoute.objectCasesTop evaluation)).getD false) then
              pure (← candidate? evaluation).isNone
            else if Counted.takesClosureCall evaluation (afterPaps code) fun callee =>
                Counted.takesClosure callee || releasesBeforePap false callee ||
                  releasesBeforePapCases callee then
              pure true
            else if (match code with
                | .let declaration _ => match declaration.value with
                  | .fap name _ =>
                    match evaluation.definitions.findIdx? (·.declaration.name == name) with
                    | some index => CoveredRoute.objectCasesTop evaluation index &&
                      (evaluation.definitions[index]?.any fun callee =>
                        match callee.declaration.value with
                        | .code callee => (Counted.closureTail? true callee).isSome
                        | .extern _ => false)
                    | none => false
                  | _ => false
                | _ => false : Bool) then
              pure true
            else pure false
          | .extern _ => pure false
        | none => pure false
    | _, _, _ => pure false
  if closureCounted then taken.set true
  -- The once route with counts at the inline-closure header (`ContractOnce.countedHeader`), for a
  -- body no route above takes; a rejection there is decided again under `Config.lp64`.
  let onceHeader := !(routed || contractHeader || contractModule?.isSome || dispatcherHeader ||
    closureHeader || closureCounted) && ContractOnce.countedHeader lp64Compiled? recording f
  if onceHeader then taken.set true
  -- The covered route for a body that begins with object `cases` (`CoveredRoute.takesCases`), at
  -- the inline-closure header: a body that no route above and not the call route takes, after
  -- every other route (`casesLast`); a rejection there is decided again under `Config.lp64`.
  let coveredCases ← match lp64Compiled?, shapedCandidate?, wrapperCandidate? with
    | some (.ok evaluation), none, none =>
      if routed || contractHeader || contractModule?.isSome || dispatcherHeader || closureHeader ||
          closureCounted || onceHeader || (← candidate? evaluation).isSome then pure false
      else pure (((evaluation.definitions.findIdx? (·.declaration.name == f)).map
        (CoveredRoute.takesCases evaluation)).getD false)
    | _, _, _ => pure false
  let coveredCases ← if coveredCases && !last then casesLast.set true *> pure false
    else pure coveredCases
  if coveredCases then taken.set true
  -- The join route with projections at the inline-closure header (`JoinData.candidate`, with the
  -- bodies whose spine starts with field reads, `ScalarPrefix.prefixRead`), for a body that no
  -- route above, not the call route and not the selection under `Config.lp64` takes; a rejection
  -- there is decided again under `Config.lp64`. Its check takes no object `cases`, so a candidate
  -- of the join route with object `cases` on parameters (`JoinShaped.candidate?`) or on fields of
  -- parameters (`JoinFields.candidate?`) goes there, and so does a body of the join route with call
  -- `let`s of the comparisons of the contract registry or Nat arithmetic
  -- (`JoinShaped.callsCandidate`).
  let joinDataHeader ← match lp64Compiled? with
    | some (.ok evaluation) =>
      if routed || contractHeader || contractModule?.isSome || dispatcherHeader || closureHeader ||
          closureCounted || onceHeader || coveredCases ||
          !JoinData.candidate (fun code => JoinData.hasDataLet code || ScalarPrefix.prefixRead code)
            lp64Compiled? f ||
          (← JoinShaped.candidate? lp64Compiled? f).isSome ||
          (← JoinFields.candidate? lp64Compiled? f []).isSome ||
          (← JoinShaped.callsCandidate lp64Compiled? f) ||
          (← candidate? evaluation).isSome then
        pure false
      else
        let attempt : TermElabM (Except Rejection BodySelection) :=
          ExceptT.run (selectBody spent f recording object evaluation (← lineAllowed evaluation)
            (applies := applies))
        pure ((← (ExceptT.lift attempt : DecisionM _)) matches .error _)
    | _ => pure false
  if joinDataHeader then taken.set true
  -- The array route at the inline-closure header (`ArrayHeader.candidate`), for a body that no
  -- route above takes; a rejection there is decided again under `Config.lp64`.
  let arrayHeader := !(routed || contractHeader || contractModule?.isSome || dispatcherHeader ||
    closureHeader || closureCounted || onceHeader || coveredCases || joinDataHeader) &&
    ArrayHeader.candidate lp64Compiled? f
  if arrayHeader then taken.set true
  -- The array module route at the inline-closure header (`ArrayModule.headerCandidate`), for a
  -- body that no route above takes; a rejection there is decided again under `Config.lp64`.
  let arrayModuleHeader := !(routed || contractHeader || contractModule?.isSome ||
    dispatcherHeader || closureHeader || closureCounted || onceHeader || coveredCases ||
    joinDataHeader || arrayHeader) && ArrayModule.headerCandidate lp64Compiled? f
  if arrayModuleHeader then taken.set true
  -- A runtime call can follow a projection, including in a local callee.
  let tableHeader := tableCandidate && !(dispatcherHeader ||
    closureHeader || closureCounted || onceHeader || coveredCases || joinDataHeader ||
    arrayHeader || arrayModuleHeader)
  if tableHeader then taken.set true
  -- The closure applications of the counted route at the inline-closure header after a head with
  -- releases (`Counted.releasesClosure`): a body that no route above and not the call route takes,
  -- whose head before closure applications has what only the counted route at that header reads,
  -- or whose head releases before partial applications and a return (`releasesBeforePap`), or
  -- that is one `cases` block with such a head in an arm (`releasesBeforePapCases`), or that first
  -- calls a definition whose body has such a head (`Counted.takesClosureCall` at
  -- `Counted.releasesClosure`), or whose head is natural literals and calls of comparisons of the
  -- contract registry before a `cases` block with such a head (`Counted.contractTail?`), read with
  -- the `Nat.sub` lets before closure applications when an arm subtracts before one (`natClosure`),
  -- such as a block whose other arm releases and returns a parameter, is
  -- evaluated under `Config.lp64InlineClosure` for the counted route (`Counted.Context.header`); a
  -- rejection there is decided again under `Config.lp64`. The last of these is taken also when
  -- the call route may take it, if an arm subtracts before a closure application
  -- (`natClosure`).
  let closureReleases ← match lp64Compiled?, shapedCandidate?, wrapperCandidate? with
    | some (.ok evaluation), none, none =>
      if routed || contractHeader || contractModule?.isSome || dispatcherHeader ||
          closureHeader || closureCounted || onceHeader || coveredCases || joinDataHeader ||
          arrayHeader || arrayModuleHeader || tableHeader then
        pure false
      else
        match evaluation.definitions.find? (·.declaration.name == f) with
        | some definition => match definition.declaration.value with
          | .code code =>
            if Counted.releasesClosure code || releasesBeforePap false code ||
                releasesBeforePapCases code ||
                Counted.takesClosureCall evaluation (afterPaps code) Counted.releasesClosure ||
                (Counted.contractTail? code).any
                  (Counted.releasesClosure (natApplies := natClosure)) then
              pure (natClosure || (← candidate? evaluation).isNone)
            else pure false
          | .extern _ => pure false
        | none => pure false
    | _, _, _ => pure false
  if closureReleases then taken.set true
  -- At the pass `Last.applied`, a body of the closure route (`closureHeader`), evaluated at that
  -- header too, whose first call after its partial applications is of a definition whose body
  -- applies closures.
  let closurePassed := applies && closureHeader && match lp64Compiled? with
    | some (.ok evaluation) =>
      (evaluation.definitions.find? (·.declaration.name == f)).any fun definition =>
        match definition.declaration.value with
        | .code code => Counted.takesClosureCall evaluation (Counted.afterPaps code)
            fun callee => (Counted.closureTail? true callee).isSome
        | .extern _ => false
    | _ => false
  -- From here on, the counted route at the inline-closure header includes these bodies.
  let countedHeader := countedHeader || closureCounted || closureReleases || closurePassed
  -- With `runCases`, a body of object `cases` that the run-check route with `cases` may take is
  -- evaluated under the inline-closure header, whose `Closing.Input.inlineClosure` that route
  -- needs, also when no flag above holds for it.
  let casesBody := match lp64Compiled? with
    | some (.ok evaluation) =>
      (evaluation.definitions.find? (·.declaration.name == f)).any fun definition =>
        (definition.declaration.value matches .code (.cases ..))
    | _ => false
  let runCasesHeader ← if runCases && casesBody then runCandidateWith true else pure false
  -- So is a body that the tagged call route may take (`TaggedCall.candidate`).
  let taggedCallHeader := runCases && match lp64Compiled? with
    | some (.ok evaluation) =>
      match evaluation.definitions.findIdx? (·.declaration.name == f) with
      | some index => match evaluation.definitions[index]? with
        | some definition => match definition.declaration.value with
          | .code code => TaggedCall.candidate evaluation index code
          | _ => false
        | none => false
      | none => false
    | _ => false
  let inline := object || routed || contractHeader || contractModuleHeader || dispatcherHeader ||
    closureHeader || closureCounted || onceHeader || coveredCases || joinDataHeader ||
    arrayHeader || closureReleases || runCasesHeader || arrayModuleHeader || tableHeader || taggedCallHeader
  -- A body that no route above takes, that no shaped or wrapper route may take and that reads
  -- through its once cell a closed term whose body is a small `Int` literal
  -- (`EndToEnd.intLiteral?`, a call of `lean_nat_to_int` on a literal), or a closed term whose
  -- body reads such a closed term through its once cell, is evaluated under the
  -- inline-closure header, where the call route gives the initializer of that cell its node of
  -- `lean_nat_to_int` at the dispatcher (`Calls.dispatcherNodes`, `Once.intInitRefines`). So is a
  -- body that reads through its once cell a closed term whose body reads, through at most four
  -- once cells, a closed term whose body is a natural literal converted by `Int8.ofNat` to
  -- `Int64.ofNat` (`Calls.intOfNatKinds`), whose node of `lean_intN_of_nat` is at the
  -- dispatcher too (`Once.addObjectScalarClaim`). Such a
  -- body sets `intInitSeen?`, and a rejection there is decided again from the start without
  -- `intInit` (`certifyRecordedCostingWithMembers`), by the routes that decide it without this flag.
  let onceIntInit := intInit && intInitSeen?.isSome && !inline && shapedCandidate?.isNone &&
    wrapperCandidate?.isNone &&
    match lp64Compiled? with
    | some (.ok evaluation) =>
      let closedBody (name : Name) : Option (Code .impure) :=
        (evaluation.definitions.find? (·.declaration.name == name)).bind fun closed =>
          if closed.declaration.params.isEmpty then
            match closed.declaration.value with
            | .code body => some body
            | .extern _ => none
          else none
      let intCell (name : Name) : Bool :=
        (closedBody name).any fun body => (intLiteral? body).isSome
      let reads (body : Code .impure) : List Name :=
        (Once.onceReadsWithin recording evaluation.functions body).map (·.name)
      -- A forwarding initializer can reach the literal through a helper with one erased
      -- parameter. Use the same inline header as a direct read to check lean_nat_to_int.
      let forwardedInt (name : Name) : Bool :=
        ((closedBody name).bind Closing.forwardErased?).any fun helper =>
          (evaluation.definitions.find? (·.declaration.name == helper)).any fun d =>
            match d.declaration.value with
            | .code code => (readReturn? code).any fun cell =>
              intCell cell && (reads code).contains cell
            | .extern _ => false
      let ofNatCell (name : Name) : Bool :=
        (closedBody name).any fun
          | .let first (.let second (.return _)) =>
            (first.value matches .lit (.nat _)) && match second.value with
              | .fap callee _ => Calls.intOfNatKinds.any (·.2 == callee)
              | _ => false
          | _ => false
      let below (names : List Name) : List Name :=
        names.flatMap fun name => ((closedBody name).map reads).getD []
      (evaluation.definitions.find? (·.declaration.name == f)).any fun definition =>
        match definition.declaration.value with
        | .code code => (Once.onceReadsWithin recording evaluation.functions code).any fun read =>
          intCell read.name || forwardedInt read.name ||
            (closedBody read.name).any (fun body => (reads body).any intCell) ||
            ((List.range 4).foldl (fun (level, found) _ =>
                (below level, found || (below level).any ofNatCell)) ([read.name], false)).2
        | .extern _ => false
    | _ => false
  if onceIntInit then if let some seen := intInitSeen? then seen.set true
  let inline := inline || onceIntInit
  -- The wrapper route for a body in the place of the callee of a wrapper
  -- (`Wrapper.topCandidate?`), for a body that no route above takes.
  let topCandidate? ← if inline || wrapperCandidate?.isSome then pure none
    else Wrapper.topCandidate? f lp64Compiled? shapedCandidate?
  -- The candidate of the covered route for a wrapper of a member with reset blocks or join points
  -- (`CoveredJoinsWrapperRoute.candidate?`), asked below; it is the same there whenever it is
  -- asked there.
  let joinsWrapperFirst? ← if inline || wrapperCandidate?.isSome || shapedCandidate?.isSome ||
      topCandidate?.isSome then pure none
    else CoveredJoinsWrapperRoute.candidate? recording lp64Compiled? f
  -- Else a body that passes parameters to members with object `cases`
  -- (`Wrapper.topCallsCandidate?`), and not a wrapper that the covered route for a wrapper of a
  -- joins member takes.
  let topCandidate? ← if inline || wrapperCandidate?.isSome || topCandidate?.isSome ||
      joinsWrapperFirst?.isSome then pure topCandidate?
    else Wrapper.topCallsCandidate? f lp64Compiled? shapedCandidate?
  let inline := inline || topCandidate?.isSome
  -- The join route with object `cases` on parameters (`JoinShaped.candidate?`), for a body that no
  -- route above takes.
  let joinShaped? ← if inline || wrapperCandidate?.isSome || shapedCandidate?.isSome then pure none
    else JoinShaped.candidate? lp64Compiled? f
  let parameterClaims := joinShaped?.isSome
  -- With no claim there, the claims of the parameters whose fields the body reads before a reset
  -- block of them, when the covered route with reset blocks finds a budget at them
  -- (`CoveredJoinsRoute.resetCandidate?`).
  let joinShaped? ← if joinShaped?.isSome || inline || wrapperCandidate?.isSome ||
      shapedCandidate?.isSome then pure joinShaped?
    else CoveredJoinsRoute.resetCandidate? recording lp64Compiled? f
  -- The field claims of the join route (`JoinFields.candidate?`) outside the parameters of its
  -- claims, for a body that no route above takes and not for the claims of the covered route with
  -- reset blocks; with field claims, the join route has a candidate.
  let joinFields ← if inline || wrapperCandidate?.isSome || shapedCandidate?.isSome ||
      (!parameterClaims && joinShaped?.isSome) then pure []
    else pure ((← JoinFields.candidate? lp64Compiled? f ((joinShaped?.getD []).map (·.1))).getD [])
  let joinShaped? := if joinFields.isEmpty then joinShaped? else some (joinShaped?.getD [])
  -- With no claim and no field claim, a body with join points that calls a comparison of the
  -- contract registry or Nat arithmetic, or a body with no join point that reads scalar or `usize`
  -- fields and calls such a comparison or Nat arithmetic (`JoinShaped.callsCandidate`), takes that
  -- route at the empty shape context, whose call `let`s target them (`Verdict.joinCallsRefines`).
  let callsJoin ← if joinShaped?.isSome || inline || wrapperCandidate?.isSome ||
      shapedCandidate?.isSome then pure false
    else JoinShaped.callsCandidate lp64Compiled? f
  let joinShaped? := if callsJoin then some [] else joinShaped?
  -- With no claim, no field claim and no call route, a body whose reset blocks are of fields of
  -- parameters and of no parameter takes the covered route with reset blocks at no claim and the
  -- field claims of those blocks (`CoveredJoinsRoute.fieldResetCandidate`).
  let fieldReset ← if joinShaped?.isSome || inline || wrapperCandidate?.isSome ||
      shapedCandidate?.isSome then pure false
    else CoveredJoinsRoute.fieldResetCandidate recording lp64Compiled? f
  let joinShaped? := if fieldReset then some [] else joinShaped?
  -- With none of these, and not a wrapper that the covered route for a wrapper of a joins member
  -- takes, a body with join points whose calls outside the header rows are calls of members of its
  -- module with object `cases` (`Wrapper.topJoinCallsCandidate?`) takes the join route at the
  -- claims of the parameters that it passes to them (`Verdict.joinCallsRefines`).
  let joinMembers? ← if joinShaped?.isSome || inline || wrapperCandidate?.isSome ||
      shapedCandidate?.isSome || joinsWrapperFirst?.isSome then pure none
    else Wrapper.topJoinCallsCandidate? f lp64Compiled? shapedCandidate?
  let joinShaped? := (joinMembers?.map (·.joinClaims)).orElse fun _ => joinShaped?
  -- With none of these, a body with join points and no claim, or with no join point and an object
  -- `cases` on a parameter and a comparison in it or its members, whose calls of other
  -- definitions of its evaluation reach, through their own calls, only definitions that never
  -- call it back and call one another without a cycle (`JoinContractModule.candidate`) takes the
  -- join route at the empty shape context, whose contract route with calls of members certifies
  -- it (`JoinContractModule.refines?`). One with no join point only when neither the call route
  -- (`candidate?`) nor a route that runs after the others may take it: the covered route for
  -- object `cases` or after owned reads (`casesLast`), the contract route of object `cases`
  -- (`ContractShaped.candidate`), the run-check route with `cases` and the tagged call route
  -- (`runCases`); and not while the contract module route is on and may take the module
  -- (`ContractModule.candidate`): the decision again without it (`contractModule` unset) does.
  let moduleJoin ← if joinShaped?.isSome || inline || wrapperCandidate?.isSome ||
      shapedCandidate?.isSome || joinsWrapperFirst?.isSome then pure false
    else match lp64Compiled? with
      | some (.ok evaluation) => do
        let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | pure false
        let some definition := evaluation.definitions[index]? | pure false
        let .code code := definition.declaration.value | pure false
        let others ← if !CompCert.V318.Concrete.Runtime.CodeJoinFree.check code then pure false
          else do pure ((← candidate? evaluation).isSome ||
            contractModule && (ContractModule.candidate lp64Compiled? f registry).isSome ||
            CoveredRoute.takesCases evaluation index ||
            CoveredReadRoute.takesAt true evaluation index ||
            TaggedCall.candidate evaluation index code ||
            (← ContractShaped.candidate lp64Compiled? f).isSome || (← runCandidateWith true))
        JoinContractModule.candidate lp64Compiled? f others
      | _ => pure false
  let joinShaped? := if moduleJoin then some [] else joinShaped?
  -- That route evaluates the body under the inline-closure header; a rejection there is decided
  -- again under `Config.lp64` with no route of that header (`taken`).
  if joinShaped?.isSome then taken.set true
  let inline := inline || joinShaped?.isSome
  -- The covered route with reset blocks, for a candidate of that route whose body passes
  -- `checkCoveredJoins` at a budget.
  -- With field claims and no claim on a parameter, at the field layouts of the field claims; for
  -- the claims of the join route or of its reset blocks, else at the field claims of the reset
  -- blocks of fields of parameters (`CoveredJoinsRoute.resetFields?`).
  let nested ← if (!parameterClaims && !joinFields.isEmpty) || joinShaped?.isNone ||
      joinMembers?.isSome then pure []
    else CoveredJoinsRoute.resetFields? lp64Compiled? f
  let coveredJoins? := if callsJoin || joinMembers?.isSome then none
    else joinShaped?.bind fun claims =>
      CoveredJoinsRoute.candidate? recording lp64Compiled? f claims
        (if parameterClaims then [] else joinFields) nested
  let coveredJoinsCalls := coveredJoins?.isSome && CoveredJoinsRoute.callsMembers lp64Compiled? f
  -- The covered route for a wrapper of a member with reset blocks or join points
  -- (`CoveredJoinsWrapperRoute.candidate?`), for a body that no route above takes; a rejection
  -- there is decided again under `Config.lp64` with no route of that header (`taken`).
  let joinsWrapper? := if inline || wrapperCandidate?.isSome || shapedCandidate?.isSome then none
    else joinsWrapperFirst?
  if joinsWrapper?.isSome then taken.set true
  let inline := inline || joinsWrapper?.isSome
  return {
    shapedCandidate? := shapedCandidate?, wrapperCandidate? := wrapperCandidate?,
    runCalls := runCalls, runCandidateWith := runCandidateWith, runHeader := runHeader,
    coveredRead := coveredRead, coveredHeader := coveredHeader, coveredContract := coveredContract,
    contractHeader := contractHeader || onceIntInit, contractModule? := contractModule?,
    contractModuleHeader := contractModuleHeader, natDec := natDec, closureHeader := closureHeader,
    onceHeader := onceHeader, coveredCases := coveredCases, joinDataHeader := joinDataHeader,
    countedHeader := countedHeader, inline := inline, arrayHeader := arrayHeader,
    arrayModuleHeader := arrayModuleHeader, tableHeader, topCandidate? := topCandidate?,
    joinShaped? := joinShaped?, coveredJoins? := coveredJoins?,
    coveredJoinsCalls := coveredJoinsCalls, joinFields := joinFields, callsJoin := callsJoin,
    joinsWrapper? := joinsWrapper?, joinMembers? := joinMembers? }

/-- Whether the contract route of the body `code` calls `lean_nat_to_int`: the body calls
`Int.ofNat` (`Module.codeCalls`), at a hole or after one, since a hole covers its continuation (the
arms of a `cases` after a comparison, the rest of the body after a call of the arithmetic). -/
def callsNatToInt (code : Code .impure) : Bool :=
  (Module.codeCalls code).any Calls.natToIntNames.contains

/-- The call targets and member bodies `module` of the module route (`Module.memberBodies?`), each
body after the closure applications at its head (`Counted.closureTail` at `projections`): the
members whose bodies start with closure applications are the callees of the call node of the
counted route (`ClosureStep.call`, `Counted.certifyClosure`), which takes those applications with
closure steps, so the search before G (`uncheckedHoleRejection?`) reads the rest of each body. -/
def closureMemberBodies (projections : Bool) :
    Option (Array (Option Name) × List (Code .impure)) →
      Option (Array (Option Name) × List (Code .impure))
  | some (names, bodies) => some (names, bodies.map (Counted.closureTail · projections))
  | none => none

/-- The candidate of the call route for the body of `f` on `evaluation` (`callsCandidate?`); none
when `skip` holds (`certifyRecordedCostingWithRoots` with `noTotal?` or with requested members: the
routes of compiler IR → C refinement and partial correctness only). -/
def callCandidate? (f : Name) (object skip : Bool) (evaluation : Evaluation) :
    MetaM (Option Nat) :=
  if skip then pure none else callsCandidate? f object evaluation

/-- Whether the line route may take the body of `f` on `evaluation`, where `candidate?` is the
candidate of the call route (`callCandidate?`). It keeps the literal refinement of a folded
conditional. Otherwise the call route takes no body that reaches a definition without a scalar
signature (`callsTotal`), where a specialization has the signature of its key
(`Calls.specializationNode`); the line route keeps a body that reaches a `Char` signature
(`charSignature`) or a structure with a scalar field (`LeanScalar.wrapSignature`). -/
def lineAllowed (f : Name) (candidate? : Evaluation → MetaM (Option Nat))
    (evaluation : Evaluation) : MetaM Bool := do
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

/-- S of `certifyRecordedCostingWithRoots` on the evaluation `compiled` of the recording of `f` under
the configuration `configName` of the route flags `flags`, before the kernel steps: none when the
evaluation fails or its lowered globals fail the tests of `globalsRejection?` (K runs first and
reports why), else the selection of `selectBody`, at the line route when `lineAllowed` holds and
with the join route with call `let`s when the call route may not take the body (`candidate?`). A
callee route body whose calls the module route may take (`Module.takesCalls`, with the header
targets `Calls.lineHeaders`), the counted route on the module route (`Counted.takesCalls`) or the
counted closure route at its header (`Counted.takesClosure`, `Counted.natClosure`), and every body
at the run-check or covered header, is selected again with the line route first when it passes
the line route's checks and `residual` (no closing tactic) holds; `applies` is the pass
`Last.applied`; `roots` is whether members are requested. A body that S rejects goes on to the
kernel steps with its rejection when the call route may take it or the counted route with join
points (`CountedJoins.candidate`); otherwise the rejection stops the decision. -/
def selectCompiled (spent : IO.Ref (Nat × Array StepCost)) (f : Name) (recording : Recording)
    (object : Bool) (compiled : Except Evaluation.Error Evaluation) (configName : Name)
    (flags : RouteFlags) (lineAllowed : Evaluation → MetaM Bool)
    (candidate? : Evaluation → MetaM (Option Nat)) (roots residual : Bool)
    (applies : Bool := false) :
    DecisionM (Option (Except Rejection BodySelection)) :=
  match compiled with
  | .ok evaluation => do
    if (globalsRejection? evaluation flags.inline configName).isNone then
      -- The line route takes no body that the call route may take.
      let line ← lineAllowed evaluation
      -- The join route with call `let`s waits for the call route (`selectBody`).
      let joinCalls := (← candidate? evaluation).isNone
      let attempt : TermElabM (Except Rejection BodySelection) :=
        ExceptT.run (selectBody spent f recording object evaluation line roots joinCalls
          flags.joinDataHeader (joinShaped := flags.joinShaped?.isSome) (applies := applies))
      match ← (ExceptT.lift attempt : DecisionM (Except Rejection BodySelection)) with
      | .ok selection =>
        let retryLine := line && selection.callee && !selection.line && residual
        let headerNames ← if retryLine then do
            let headers ← Calls.lineHeaders evaluation selection.index (mkConst ``Unit.unit)
            pure (headers.map fun header => some header.row.function).toArray
          else pure #[]
        if retryLine && (flags.runHeader ||
            flags.coveredHeader ||
            (← Module.takesCalls evaluation selection.index selection.code headerNames) ||
              (← Counted.takesCalls evaluation selection.index selection.code headerNames
                (applies := applies)) ||
              -- A single borrowed projection can pass the callee fragment first.
              -- The inline header proof requires the line fragment's readiness.
              (flags.countedHeader && Module.projects selection.code) ||
              (flags.countedHeader && Counted.takesClosure selection.code) ||
              (flags.countedHeader && Counted.natClosure selection.code)) then
          let lineAttempt : TermElabM (Except Rejection BodySelection) :=
            ExceptT.run (selectBody spent f recording object evaluation line true joinCalls
              flags.joinDataHeader (joinShaped := flags.joinShaped?.isSome) (applies := applies))
          pure (some (← (ExceptT.lift lineAttempt : DecisionM _)))
        else pure (some (.ok selection))
      | .error rejection =>
        if (← candidate? evaluation).isSome ||
            (← CountedJoins.candidate recording evaluation f) then
          pure (some (.error rejection))
        else throwThe Rejection rejection
    else pure none
  | .error _ => pure none

end CertiLean.Tactic.Certify.Verdict
