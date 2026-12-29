/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Table
public meta import CertiLean.EndToEnd.Closing.Joined.Calls
public meta import CertiLean.EndToEnd.Closing.PapLine
public meta import CertiLean.EndToEnd.Closing.Scalar.Prefix
public meta import CertiLean.Simulation.Concrete.Jump.Spine
public meta import CertiLean.Tactic.Certify.Diagnostics
public meta import CertiLean.Tactic.Certify.Size

public import CertiLean.Contract.Rows.Table
public import CertiLean.EndToEnd.Closing.Joined.Callee
public import CertiLean.EndToEnd.Closing.Joined.Calls
public import CertiLean.EndToEnd.Closing.Joined.OnceCold
public import CertiLean.EndToEnd.Closing.Joined.Statics
public import CertiLean.EndToEnd.Closing.Joins
public import CertiLean.EndToEnd.Closing.PapLine
public import CertiLean.EndToEnd.Closing.Scalar.Prefix
public import CertiLean.Tactic.Axioms
public import CertiLean.Tactic.Certify.CheckedDecl
public import CertiLean.Tactic.Certify.Diagnostics
public import CertiLean.Tactic.Certify.Ground
public import CertiLean.Tactic.Certify.Size

/-!
# Verdicts and the phases R, B and S of the certification decision

The types of `certifyDeclaration`'s verdict (`Certified`, `Rejection`, `Residual`, `Verdict`) and
of its costs (`KernelCost`, `StepCost`), the monad `DecisionM` of the phases, the helpers that add
the generated declarations (`addDefinition`, `addTheorem`), and the phases that come before the
kernel evaluation: R (record: `kindRejection`, `noTotalReason?`, `recordDeclaration` with the size
limit `Size.tooLarge?`, `addRecorded`), B (bridge: `bridgeRecorded`) and S (selection:
`selectBody`). The call route is in `Tactic.Certify.Call.Route`, the other phases and
`certifyDeclaration` in `Tactic.Certify.Verdict`, whose module docstring describes every phase.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic
/-! ## Verdicts -/

/--
The cost of one step of the decision: the wall-clock milliseconds and the
heartbeats (in the thousands that `maxHeartbeats` counts) of the whole step,
the allocations of the kernel's checks with a count of their own included,
failed ones too (`allHeartbeats`), the part of them that the kernel spends
checking the theorems the step adds, and the size of the declarations it adds.
A check that an earlier attempt or decision made from the same constants costs
the step nothing (`checkedOnce`), so the sum can be less than one decision alone needs.
The rest of the step is the elaboration (the interpreter, quotation, the meta
code of the phase) and the kernel's checks of definitions and of the auxiliary
lemmas of `decide +kernel`.
-/
structure StepCost where
  /-- The step: `record`, `bridge`, `instantiation` (`program`, `function`, `params`
  and `code`), `audit`, or the suffix under `f.certified` of the theorem it adds. -/
  step : String
  /-- Wall-clock milliseconds of the step. -/
  milliseconds : Nat
  /-- Heartbeats of the step, in thousands. -/
  heartbeats : Nat
  /-- The kernel's checks of the theorems the step adds. -/
  kernel : KernelCost
  /-- The `Expr` objects of the types and values of the declarations the step adds,
  with sharing (`Expr.numObjs`), summed over the declarations. -/
  size : Nat

/-- The cost as the reports print it. -/
def StepCost.text (cost : StepCost) : String :=
  s!"{cost.step} {cost.milliseconds} ms {cost.heartbeats}k (kernel \
    {cost.kernel.milliseconds} ms {cost.kernel.heartbeats}k) size {cost.size}"

/-- The step `total`: the sums of the costs. -/
def StepCost.total (costs : Array StepCost) : StepCost :=
  let zero : StepCost :=
    { step := "total", milliseconds := 0, heartbeats := 0, kernel := {}, size := 0 }
  costs.foldl (init := zero) fun total cost => { total with
    milliseconds := total.milliseconds + cost.milliseconds
    heartbeats := total.heartbeats + cost.heartbeats
    kernel := {
      heartbeats := total.kernel.heartbeats + cost.kernel.heartbeats
      milliseconds := total.kernel.milliseconds + cost.kernel.milliseconds }
    size := total.size + cost.size }

/-- What the costs say of an optional step that added no claim, between the step and the reason. -/
def StepCost.notAddedMark : String := ", not added: "

/-- What follows the name of an optional step in the costs when it added its claims. -/
def StepCost.addedMark : String := ", elaboration and audit"

/-- The optional step `step` that added no claim for the reason `reason`, without a cost of its own. -/
def StepCost.notAdded (step reason : String) : StepCost :=
  { step := step ++ notAddedMark ++ reason, milliseconds := 0, heartbeats := 0, kernel := {}, size := 0 }

/-- The step and the reason of a cost that says why an optional step added no claim. -/
def StepCost.notAdded? (cost : StepCost) : Option (String × String) :=
  match cost.step.splitOn notAddedMark with
  | step :: first :: rest => some (step, notAddedMark.intercalate (first :: rest))
  | _ => none

/-- `costs` and those of `stops`, costs of steps that added no claim, whose step has no such cost in
`costs` and did not add its claims there either (`StepCost.addedMark`). -/
def StepCost.withStops (costs stops : Array StepCost) : Array StepCost :=
  stops.foldl (init := costs) fun costs stop =>
    let known := stop.notAdded?.any fun (step, _) => costs.any fun cost =>
      cost.step == step ++ addedMark || cost.notAdded?.any (·.1 == step)
    if known then costs else costs.push stop

/-- The costs as the reports print them: the LCNF nodes, the total and each step. -/
def StepCost.report (nodes : Nat) (costs : Array StepCost) : String :=
  s!"{nodes} LCNF nodes; {", ".intercalate
    ((#[StepCost.total costs] ++ costs).toList.map StepCost.text)}"

/--
The residual obligation of the validator route, as the reports print it: the name of
`f.certified.residual`, its statement, the witness of the body and the first node of each body
under a hole of the witness.
-/
structure Residual where
  /-- The name `f.certified.residual`. -/
  name : Name
  /-- The statement of `f.certified.residual`. -/
  statement : String
  /-- The witness of the body (`Tactic.Body.witnessFormat`). -/
  witness : String
  /-- The first node of each body under a hole, in order. -/
  holes : Array String

/-- A last pass of the decision (`Verdict.Last`) that did not certify a declaration: the name of the
pass (`Verdict.Last.text`), and the phase and the reason of its rejection. A pass that does not take
the declaration has the phase `S (selection)`, and one that stopped with an exception has the phase
`X (runtime exception)`. -/
structure PassRejection where
  pass : String
  phase : String
  reason : String
  /-- Whether the functions of other modules were linked for the pass. -/
  linked : Bool := false
  /-- Whether a limit of heartbeats stopped the pass (`Rejection.timedOut`). -/
  timedOut : Bool := false

/-- The phase and the reason, for `noteDropped`. -/
def PassRejection.summary (why : PassRejection) : String := s!"{why.phase}: {why.reason}"

/--
Why a declaration is not certified: the phase that decided it and the reason,
and the costs of the steps before, with the nodes of the impure LCNF body when
the selection phase found it.
-/
structure Rejection where
  phase : String
  reason : String
  nodes : Nat := 0
  costs : Array StepCost := #[]
  /-- The residual obligation of the validator route, when the phase is G (residual). -/
  residual? : Option Residual := none
  /-- The last passes after this rejection that did not certify the declaration either, as far as
  they give a reason. -/
  passes : Array PassRejection := #[]
  /-- Whether a limit of heartbeats stopped the phase (`Certify.timedOut`), so that a larger one can
  change the verdict. -/
  timedOut : Bool := false

/-- The kind of the principal certificate of a route (`Certified.refines`, `Certified.kind`). -/
inductive CertificateKind where
  /-- `f.certified.refines`: the Clight function refines the recorded impure LCNF body, compiler IR → C refinement
  (`EndToEnd.Refines` and the routes' variants of it). -/
  | refines
  /-- `f.certified.computes` of the call route (`certifyCalls`), of the closure route
  (`ClosureRoute.certifyClosure`) or of the header route at a header row (`headerRoute?`): the
  Clight function computes the word of the Lean value `f parts` from the words of the arguments
  (`Runtime.Header.Inline.Computes`), from which the route states `f.certified.total`. It is not a
  refinement of the recorded LCNF body, and the reports do not count it by compiler IR → C refinement. -/
  | computes
  /-- `f.certified.total` alone, of the header route at a total correctness header row
  (`Tactic.Certify.totalRowRoute`): `Source.Claim.TotalCorrect` at Clight for the arguments and
  results that the relations of the row represent. It is neither a refinement of the recorded LCNF
  body nor a `Computes` theorem, and the reports do not count it by compiler IR → C refinement. -/
  | total
  deriving BEq, Repr

/-- The name of the kind in the reports of `certify` (the field `certificate` of `--json`). -/
def CertificateKind.text : CertificateKind → String
  | .refines => "refines"
  | .computes => "computes"
  | .total => "total"

/-- The theorems that certify a declaration and the kernel's heartbeats per step. -/
structure Certified where
  /-- The name of the fragment of the body: `Fragment.text`, `objectTag` or
  `objectField` for `ObjectTagReady` with the fragment `ObjectFragment.tag` or
  `ObjectFragment.field`, `callee` for the validator route, `line` for its line route,
  `contract` for its contract route (`EndToEnd.ContractCallRefines`, compiler IR → C refinement under the contract
  scope), `ground`, `counted` or `shaped` for the ground, counted or shaped route, `calls` for
  the call route (`certifyCalls`), or `groundConstant` for the ground route on a simple ground
  declaration (`groundVerdict?`). -/
  fragment : String
  /-- The name of the route's principal certificate: the refinement theorem `f.certified.refines`,
  except on the call route (`certifyCalls`), the closure route (`ClosureRoute.certifyClosure`) and
  the header route (`headerRoute?`), which have no `f.certified.refines` and name their `Computes`
  theorem `f.certified.computes` here, at a total correctness header row (`totalRowRoute`), which names
  `f.certified.total` (`kind`), and on a simple ground declaration (`groundVerdict?`), which names
  `f.certified.groundRefines` (`ToClight.GroundRefines`). -/
  refines : Name
  /-- A missing callee of an erased forwarding initializer. The CLI may
  relink to try to discharge the warm premise. This is only a search hint. -/
  publicationHelper? : Option Name := none
  /-- The constants of other modules that a publication order reads with no ground value in
  this file. The CLI may relink to try to discharge the warm premise. A search hint as well. -/
  publicationImports : Array Name := #[]
  /-- The kind of the principal certificate `refines`: `computes` on the call route, the closure
  route and the header route, `total` at a total correctness header row, `refines` on every other route. -/
  kind : CertificateKind := .refines
  /-- The return theorem `f.certified.returns`, when every way through the body returns a
  computed scalar (`EndToEnd.Returns`; on the call route, and for a body of another route whose
  total the call route gives, with the scalar of the Lean definition applied to the arguments as
  the result, `Calls.returnsTheorem`). -/
  returns? : Option Name
  /-- The theorem `f.certified.returnsAtCalls` when there is no `returns?` and no `returnsValue?`
  (which states it at a total at every runtime interface): `EndToEnd.ReturnsAtCalls`
  from a scalar `f.certified.total`, the call on the scalars of the arguments returning the scalar
  of the Lean definition applied to them from every memory and call continuation of the runtime
  interfaces of the total, or of every runtime interface that meets the helper contracts for a total
  in `GeneratedRuntime base` for every `base` (`returnsAtCallsTheorem?`,
  `EndToEnd.ReturnsAtCalls.of_totalCorrect` for a scalar result,
  `EndToEnd.ReturnsAtCalls.of_totalValue` for a tagged one,
  `EndToEnd.ReturnsAtCalls.of_generatedRuntime`). -/
  returnsAtCalls? : Option Name := none
  /-- The theorem `f.certified.returnsValue` when `returns?` is not the Lean definition applied and
  `f.certified.total` is scalar at every runtime interface: the call on the scalars of the Lean
  arguments `a` returns the scalar of the Lean definition applied to `a` (`EndToEnd.Returns`;
  `returnsValueTheorem?`, `EndToEnd.Returns.of_forall_totalCorrect` for a scalar result,
  `EndToEnd.Returns.of_forall_totalValue` for a tagged one). -/
  returnsValue? : Option Name := none
  /-- Why an attempt at `f.certified.returns` of the call route, at `f.certified.returnsAtCalls` or at
  `f.certified.returnsValue` failed, when one did: the error of the kernel or of the statement
  (prefixed `returnsAtCalls: ` or `returnsValue: `). -/
  returnsReason? : Option String := none
  /-- The total correctness theorem `f.certified.total` when the types of `f` admit one, from the first of
  these routes of `Tactic.Certify.Verdict` that states it:
  - the scalar route (`Tactic.Certify.totalTheorem?`), in every runtime interface, for `Bool`,
    `UInt8` to `USize`, `Char`, enumeration and one-field-structure parameters
    (`Tactic.Certify.LeanScalar`), and a scalar result when the Clight body is call-free, or a
    `Nat` result returned tagged below `2 ^ 63` (`Source.Claim.totalCorrect_of_refines_denote_nat`;
    the body may call the header's `lean_unsigned_to_nat`);
  - the module route (`Tactic.Certify.moduleTotalTheorem?`), for such parameters and a scalar
    result, or an `Option` or product result read from the final memory, from the refinement of
    the module in `GeneratedRuntime base program EndToEnd.dispatcherIds`
    (`Closing.moduleCallRefines_linked_at`; `Tactic.Certify.moduleGeneratedTotal?`): for every
    `base` at a scalar result, and for every `base` with `GeneratedRuntime.ExcludesOn base` at an
    `Option` or product result; in the runtime interface `EndToEnd.dispatcher` of the program only
    when that statement is not elaborated or the kernel rejects it;
  - the call route (`callsTotal`), in every runtime interface, for such parameters, also beside
    erased parameters passed as `lean_box(0)`, and a scalar result, when the body calls functions
    of the C file;
  - the callee route, from the refinement of the callee or the line route
    (`Closing.Input.CalleeReady.callRefines`, `Closing.Input.LineCalleeReady.callRefines` and
    their `_linked` forms), for such parameters and an `Option` or product result read from the
    final memory (`Tactic.Certify.calleeTotalTheorem?`), in `GeneratedRuntime base program
    EndToEnd.dispatcherIds` for every `base` without a transition for a payload external function
    (`GeneratedRuntime.ExcludesOn base`; `Tactic.Certify.calleeGeneratedTotal?`,
    `Source.Claim.totalCorrect_of_generatedRuntime_image_scalars`), and in `EndToEnd.dispatcher`
    only when that statement is not elaborated or the kernel rejects it; or in every runtime
    interface for `Nat`
    parameters, passed tagged below `2 ^ 63` as `lean_box(n)` (the statement quantifies over
    `Fin (2 ^ 63)`, not over every `Nat`), beside parameters of the scalar route, with a scalar
    result or a `Nat` result returned tagged as `lean_box(n)`, and for such parameters (or none)
    with the result `lean_box(0)` of a type with one value, from the refinement in the silent
    runtime interface `Concrete.Runtime.Interface.silent`, whose runs make no external call
    (`Tactic.Certify.calleeNatTotalTheorem?`);
  - the image routes, for one `Option UInt32` parameter passed as an object of the input heap
    image (`Source.Claim.imageInputs`) beside scalar and tagged `Nat` parameters, with a scalar
    result: in every runtime interface on the callee route, when the Clight body is call-free or
    calls only the header-table functions linked to it (`f.certified.links`), over the Clight
    functions closed under these calls (`Tactic.Certify.calleeImageTotalTheorem?`), and on the
    module route without `Nat` parameters (`Tactic.Certify.moduleImageTotalTheorem?`), in
    `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base`, or else in
    `EndToEnd.dispatcher`;
  - the object-tag route (`Tactic.Certify.objectTotalTheorem?`), for one `Option UInt32`
    parameter and a scalar result, in `IsScalarRuntimeLayer.extend base` for every base runtime
    interface `base` without a transition of `lean_is_scalar`. -/
  total? : Option Name := none
  /-- The scope of `f.certified.total`, when there is one (`Tactic.Certify.TotalScope`). Its runtime
  interfaces (`Tactic.Certify.TotalRuntime`): `every`, the statement quantifies over `runtime`
  (the scalar and call routes, and the callee route at `Nat` parameters, at a result with one
  value or on an input image);
  `dispatcher`, the runtime interface `EndToEnd.dispatcher` of the program only (the module
  routes, also on an input image, and the callee route, when the statement in every generated
  runtime fails); `isScalarExtension`, `IsScalarRuntimeLayer.extend base` for every `base` without
  a transition of `lean_is_scalar` (the object-tag route); and `generatedRuntime`,
  `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base` without a transition for
  a payload external function (`GeneratedRuntime.ExcludesOn base`; `EndToEnd.dispatcher` is the
  one over the empty interface): the callee route, from the refinement of the callee or the line
  route, for an `Option` or product result
  (`Tactic.Certify.calleeGeneratedTotal?`,
  `Source.Claim.totalCorrect_of_generatedRuntime_image_scalars`), and the module routes, also on
  an input image, from the refinement of the module there (`Tactic.Certify.moduleGeneratedTotal?`,
  `Closing.moduleCallRefines_linked_at`), for every `base` at a scalar result and for every `base`
  with `GeneratedRuntime.ExcludesOn base` at an `Option` or product result. The representations of the arguments and of the result
  (`Tactic.Certify.TotalRepresentation`): `scalar`, the Clight value of a scalar; `taggedNat`, a
  `Nat` below `2 ^ 63` as `lean_box(n)`; `constructor`, a constructor block read from the final
  memory; `single`, `lean_box(0)` of a type with one value; and `optionObject`, an `Option UInt32`
  argument as `lean_box(0)` or a pointer to a constructor block in the caller's memory
  (`Source.Claim.objectInputs`, or on the input image `Source.Claim.imageInputs`, built by
  `Concrete.Runtime.objectImage`). -/
  totalScope? : Option TotalScope := none
  /-- Why there is no `f.certified.total`, when there is none: the reason of the scalar route, of
  the module route (prefixed `module: `), of the call route (prefixed `calls: `), or why the
  callee and object-tag routes have none. -/
  totalReason? : Option String := none
  /-- Why the claim of the ground route is not the one at the initial memory of the program, when
  it falls back to `EndToEnd.GroundCallRefines` or `EndToEnd.StaticCallRefines`: the error of the
  claim at the initial memory. -/
  groundFallback? : Option String := none
  /-- The axioms the theorems depend on. -/
  axioms : Array Name
  /--
  The heartbeats of each checked step, in the thousands that `maxHeartbeats`
  counts: the kernel's, and for `checks` also those of the elaboration of its proof.
  -/
  kernelHeartbeats : Array (String × Nat)
  /-- The number of nodes of the impure LCNF body (`Code.size`). -/
  nodes : Nat := 0
  /-- The cost of each step, in order; the steps `record` and `bridge` when the caller
  ran them. -/
  costs : Array StepCost := #[]
  /-- Cost of searching for additional counted claims, including claims from filled cells
  (`withFilledCells`). The step has its own account outside `costs` and the decision limit.
  When no claims are added, `kernel` and `size` are zero. -/
  cells? : Option StepCost := none
  /-- Further total-correctness theorems with their own runtime and representation
  scopes. They supplement the primary total, whose name and scope stay unchanged. -/
  extraTotals : Array (Name × TotalScope) := #[]

/-- The costs as the reports print them (`StepCost.report`), and after them the cost of the step for
the additional counted claims, which their total does not include (`Certified.cells?`). -/
def Certified.costText (certified : Certified) : String :=
  StepCost.report certified.nodes certified.costs ++
    certified.cells?.elim "" fun cost => s!"; apart from the total {cost.text}"

/-- The decision for one declaration. -/
inductive Verdict where
  | certified (certified : Certified)
  | rejected (rejection : Rejection)

/-- A point of the decision: the wall clock, in milliseconds, and the heartbeats so far
(`allHeartbeats`). -/
structure Mark where
  milliseconds : Nat
  heartbeats : Nat

/-- The current point. -/
def Mark.now : BaseIO Mark := do
  return { milliseconds := ← IO.monoMsNow, heartbeats := ← allHeartbeats }

/-- The `Expr` objects of the types and values of those of `names` the environment holds. -/
def declarationSize (names : List Name) : CoreM Nat := do
  let env ← getEnv
  names.foldlM (init := 0) fun size name => do
    let some info := env.find? name | return size
    let value ← match info.value? with
      | some value => value.numObjs
      | none => pure 0
    return size + (← info.type.numObjs) + value

/--
The cost of the step `step` from `mark` to now, in which the kernel checked
theorems at the cost `kernel` and which added the declarations `names`.
-/
def StepCost.since (mark : Mark) (step : String) (names : List Name)
    (kernel : KernelCost := {}) : CoreM StepCost := do
  let now ← Mark.now
  let size ← declarationSize names
  return {
    step
    milliseconds := now.milliseconds - mark.milliseconds
    heartbeats := (now.heartbeats - mark.heartbeats) / 1000
    kernel
    size }

/-- The decision so far: a rejection or a value. -/
abbrev DecisionM := ExceptT Rejection TermElabM

/-- The decision `decide`, with the optional claims under `ns` that a limit stopped in it and that it does
not have in the end among its costs (`noteStopped`, `StepCost.notAdded`), each once. A decision inside
another one keeps its own. -/
def withStopped (ns : Name) (decide : DecisionM Certified) : DecisionM Certified := do
  let thread ← IO.getTID
  let outer ← stoppedClaims.modifyGet fun all => (all.getD thread #[], all.erase thread)
  try
    let certified ← decide
    let stopped := (← stoppedClaims.get).getD thread #[]
    let env ← getEnv
    let stops := stopped.filterMap fun (name, reason) =>
      if env.contains name then none
      else some (StepCost.notAdded ((name.replacePrefix ns .anonymous).toString (escape := false)) reason)
    return { certified with costs := StepCost.withStops certified.costs stops }
  finally
    stoppedClaims.modify fun all => if outer.isEmpty then all.erase thread else all.insert thread outer

/-- The phase and the reason, for `noteDropped`. -/
def Rejection.summary (why : Rejection) : String := s!"{why.phase}: {why.reason}"

/-- The rejection in the phase `phase` for the error `error`. A check that the kernel evaluates to `false` is its own
reason (`falseCheck?`). -/
def Rejection.ofError (phase : String) (error : Exception) : TermElabM Rejection := do
  let reason ← (← falseCheck? error).getDM error.toMessageData.toString
  return { phase, reason, timedOut := Certify.timedOut error }

/-- Run `action` in the phase `phase`, turning its errors into rejections. -/
def inPhase {α : Type} (phase : String) (action : TermElabM α) : DecisionM α :=
  ExceptT.mk do try .ok <$> action catch error => .error <$> Rejection.ofError phase error

/-- Run `action` in the phase `phase`, turning its errors, those of the resource limits
included, into rejections whose reasons start with `step`, the step of the phase that fails. -/
def inStep {α : Type} (phase step : String) (action : TermElabM α) : DecisionM α :=
  inPhase phase <| tryCatchRuntimeEx action fun error =>
    throwError "{step}: {error.toMessageData}"

/-- Reject in the phase `phase` with the reason `reason`. -/
def reject {α : Type} (phase reason : String) : DecisionM α :=
  throwThe Rejection { phase, reason }

/-- The axioms of the certificates `names`, each once, after rejecting in A any outside the
standard three. -/
def auditedAxioms (names : List Name) : DecisionM (Array Name) := do
  let (found, used) ← inPhase "A (audit)" (Axioms.audit names.toArray Axioms.defaultAllowed)
  unless found.isEmpty do
    reject "A (audit)" s!"axioms outside {Axioms.defaultAllowed}: \
      {found.toList.map fun (name, axioms) => s!"{name}: {axioms.toList}"}"
  return used

/-- `graftNamed source base ns claims`: the claims `claims` of the environment `source` added to
the current environment under `preferred`, with every constant they use (`graftConstant`, against
their common ancestor `base`). A dependency with a different statement there goes under
`ns.again`. The audit checks the claims at their new names (`auditedAxioms`). The result is the axioms
and the name that each constant of `source` has here. A failure of either
other than an interrupt, or a rejection of the audit, gives `none`, with the environment and the
messages before it (`attemptOr`). -/
def graftNamed (source base : Environment) (ns : Name) (claims : List Name)
    (preferred : Name → Name := id) : TermElabM (Option (Array Name × NameMap Name)) := do
  attemptOr (keep := Option.isSome) (do
      let again := fun name : Name => ns ++ `again ++ name.replacePrefix ns .anonymous
      let (added, names) ← (claims.mapM fun claim =>
        graftConstant source base again claim preferred).run {}
      unless added == claims.map preferred do
        noteDropped (ns.str "claims of another decision")
          s!"the certificate has another statement at a name of {claims.map preferred}, so they would be {added}"
        return none
      match ← (auditedAxioms added).run with
      | .ok axioms => return some (axioms, names)
      | .error why =>
        noteDropped (ns.str "claims of another decision") why.summary
        return none)
    fun error => do
      stepFails (ns.str "claims of another decision") error
      return none

/-- The axioms of `graftNamed`. -/
def graftAudited (source base : Environment) (ns : Name) (claims : List Name)
    (preferred : Name → Name := id) : TermElabM (Option (Array Name)) :=
  return (← graftNamed source base ns claims preferred).map (·.1)

/-! ## The phases -/

/-- The reason of `kindRejection` for a function `f` with `@[implemented_by target]` and no
`@[extern]`. Lean's compiler emits no code for `f` (`Lean.Compiler.LCNF.shouldGenerateCode`) and its
simplifier replaces each call of `f` by a call of `target` on the same arguments
(`Lean.Compiler.LCNF.Simp.applyImplementedBy?`), so the code that runs for `f` is `target`'s.
certify's report replaces the rejection by the claims of the end of the chain of `target` when it
has an entry for it (`CertiLeanCertify.replaceImplemented`). -/
def replacedReason (f target : Name) : String :=
  s!"implemented_by {target}: Lean's compiler emits no code for {f} and runs the code of {target} \
    at each of its calls"

/-- Check the defining module of a header theorem. Only the library's row modules supply
rows for certification, even when a client registers the same attribute. -/
def isHeaderRow (env : Environment) (row : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? row | return false
  let some mod := env.header.moduleNames[idx.toNat]? | return false
  return [`CertiLean.Contract.Rows, `CertiLean.Simulation.Rows, `CertiLean.Runtime.Rows,
    `CertiLean.EndToEnd.Rows, `CertiLean.Tactic.Rows].any (·.isPrefixOf mod)

/-- R: why `f` is not a declaration with an impure LCNF body of this module, or `none`. The
reason of an extern names its header theorem (`Header.headerTheorem?`) only when a module of the
header table (`isHeaderRow`) states it: `@[header_row]` registers any theorem whose statement
mentions `f` and `Computes`. An `unsafe` definition is not rejected here: compiler IR → C refinement relates the C
code to the impure LCNF, however `f` is defined, and `noTotalReason?` leaves it without total correctness. -/
def kindRejection (f : Name) : CoreM (Option String) := do
  let env ← getEnv
  if let some symbol := getExternNameFor env `c f then
    if let some header ← Header.headerTheorem? f symbol then
      if isHeaderRow env header then
        return some s!"extern: implemented by the C function {symbol}; the Clight body of its \
          lean.h definition computes {f} ({header})"
    return some s!"extern: implemented by the C function {symbol}"
  if isExtern env f then
    return some "extern: implemented by an external function"
  if let some target := Compiler.getImplementedBy? env f then
    return some (replacedReason f target)
  if (← getLocalImpureDecl? f).isNone then
    return some "no impure LCNF declaration in this module (noncomputable, a theorem, \
      or not compiled here)"
  return none

/--
Why `f` has no `f.certified.total` whatever its body, in the environment of its module: `f` is a
`partial def`, the opaque constant Lean's compiler compiles from `f._unsafe_rec` (its test,
`Compiler.mkUnsafeRecName`; structural and well-founded recursion add `f._unsafe_rec` to a
definition), whose value no theorem gives, a `partial_fixpoint` definition
(`PartialFixpoint.eqnInfoExt`), the least fixed point of its equation, whose value where the C
code does not end is the least element of the order of its result type (`none` for `Option`), or
an `unsafe` definition, which no theorem can name.
-/
def noTotalReason? (f : Name) : CoreM (Option String) := do
  let env ← getEnv
  if let some info := env.find? f then
    if info.isUnsafe then
      return some s!"no total correctness claim: unsafe: {f} is an unsafe definition, which no theorem can \
        name; its C code matches its impure LCNF only"
  if (Elab.PartialFixpoint.eqnInfoExt.find? env f).isSome then
    return some s!"no total correctness claim: partial_fixpoint: {f} is the least fixed point of its equation \
      in the order of its result type, whose value where the C code does not end is the least \
      element of that order"
  if let some (.opaqueInfo _) := env.find? f then
    if (env.find? (Compiler.mkUnsafeRecName f)).isSome then
      return some s!"no total correctness claim: partial: {f} is an opaque constant, whose value no theorem \
        gives; Lean compiles it from {Compiler.mkUnsafeRecName f}"
  return none

/-- The most declarations of a recording (`Recording.declarationNames`: the declaration and the
local declarations it uses) whose body the once route takes. The route evaluates the pipeline on
the whole recording in the kernel (`evaluation_eq`, then `checks`, `ready` and `body_ready` on
it), so its cost grows with the recording: in `lake exe certify --timings`, about 16 s for
`Lean.«term∀__,_»` of Init.BinderPredicates at 21 declarations, 22 s for
`Lean.Parser.Attr.cbvSimprocBuiltinAttr` of Init.CbvSimproc at 25, 43 s for
`Lean.Parser.«command__Builtin_cbv_simproc____(_):=_»` at 51, 59 s for
`Lean.Parser.Tactic.Conv.«convNext__=>_»` of Init.Conv at 57 and 116 s for
`Lean.Parser.Tactic.Conv.enter` at 94, the evaluation of the pipeline about two thirds of each.
In a check of one module the peak memory of `certilean` on the syntax of a `syntax` command
is about 6.4 GB at 58 declarations and 11.5 GB at 94, the kernel's `evaluation_eq` about four
fifths of its heartbeats; 96 keeps a certify process under 12 GB. A declaration whose recording
is larger is recorded without the chains of the closed terms it reads
(`recordDeclaration`), and a recording still larger keeps the rejection before K. -/
def Once.maxDeclarations : Nat := 96

/-- The bound of `Once.maxDeclarations` for a recording that links compiled functions of other
modules. It also bounds the once-read scan (`Once.onceReadsWithin`). For a larger cut recording the
counted route bounds the members and distinct cells instead (`ContractModule.countedReads`).
The limit of heartbeats of such a decision stops it before
it needs much more memory: about 3.2 GB and 3.4 MB for each node of the recorded bodies, 10.7 GB for
219 declarations with 2,220 nodes. -/
def Once.maxLinkedDeclarations : Nat := 512

/-- R: the recording of the declaration `f` of the current module, after `kindRejection`; a
recording with a body over certify's size limit is rejected before any `addDecl`
(`Size.tooLarge?`). When the declaration and the local declarations it uses are more than
`Once.maxDeclarations`, the recording leaves the chains of the closed terms they read out
(`EmitC.Resolve.collectUsedDeclsCut`): it declares those closed terms with their once cells and
initializers, whose definitions the warm claims of the once route do not read. A larger `limit`
keeps the chains of a larger recording (`Once.maxLinkedDeclarations`). With `withoutChains` the recording
leaves the chains out whatever its size: the linker has not linked what they call (`Decide.Links.cut`). -/
def recordDeclarationWithRoots (f : Name) (memberRoots : List Name := [])
    (limit : Nat := Once.maxDeclarations) (withoutChains : Bool := false) : DecisionM Recording := do
  let requested := ((f :: memberRoots).eraseDups).toArray
  for name in requested do
    unless memberRoots.isEmpty do
      let env ← getEnv
      if (env.getModuleIdxFor? name).isSome || isExtern env name then
        reject "R (record)" s!"with_members requires current-module non-extern roots: {name}"
    if let some reason ← inPhase "R (record)" (kindRejection name) then
      reject "R (record)" (if memberRoots.isEmpty then reason else s!"{name}: {reason}")
  -- `recordingFor`, step by step, retaining every explicitly requested root.
  let (used, _) ← inStep "R (record)" "collectUsedDecls" (collectUsedDecls requested)
  let full := requested ++ (used.map (·.name)).filter (!requested.contains ·)
  let cut := withoutChains || full.size > limit
  let names ← if cut then do
      let (used, _) ← inStep "R (record)" "collectUsedDeclsCut"
        (EmitC.Resolve.collectUsedDeclsCut requested)
      pure (requested ++ (used.map (·.name)).filter (!requested.contains ·))
    else pure full
  let recording ← inStep "R (record)" "prepare" do
    match ← recordOf (← getMainModule) names cut with
    | .ok recording => pure recording
    | .error message => throwError "certilean_record: {message}"
  let extended := certified.largeRecordings.get (← getOptions)
  if let some reason := Size.tooLargeAt? extended recording then
    reject "R (record)" reason
  return recording

/-- The original entry point, with no explicitly requested members. -/
def recordDeclaration (f : Name) (limit : Nat := Once.maxDeclarations) (withoutChains : Bool := false) :
    DecisionM Recording :=
  recordDeclarationWithRoots f [] limit withoutChains

/--
The recursion limit (`maxRecDepth`) under which `addRecorded` compiles `f.certified.record` for
`evalConst`. The quoted recording nests one `List.cons` per element of each of its lists
(`mkList`), so its depth grows with what it records; under the default limit Lean's compiler fails
on the recording of `CertiLean.EndToEnd.JoinLit.functionSection`, of 163 declarations.
-/
def recordingRecDepth : Nat := 1 <<< 16

/--
R: add the recording under `recordName` and return its name and interpreted value. The
caller deciding a constructor index supplies the certificate name of its safe definition.
-/
def addRecorded (recording : Recording)
    (recordName : Name := recording.declarationNames[0]! ++ `certified ++ `record) :
    DecisionM (Name × Recording) := do
  let step := s!"addAndCompile {recordName}"
  let name ← inStep "R (record)" step <|
    withOptions (maxRecDepth.set · recordingRecDepth) (addRecordingConstant recording recordName)
  let evaluated ← inStep "R (record)" s!"evalConst {name}" (evalRecording name)
  return (name, evaluated)

/--
B: `bridgeCheck` on `recording`, the recording of the constant `recordName`,
in the environment of the module it records.
-/
def bridgeRecorded (recordName : Name) (recording : Recording) : DecisionM Unit := do
  match ← inPhase "B (bridge)" (bridgeCheck recording) with
  | .ok () => pure ()
  | .error message => reject "B (bridge)" s!"check_bridge {recordName}: {message}"

/-- Whether `name` is `g.certified.sections` for some `g`. -/
def isSectionsName : Name → Bool
  | .str (.str _ "certified") "sections" => true
  | _ => false

/-- The name of the fragment `fragment` of the object-tag route in the rejection reasons. -/
def objectFragmentText : ObjectFragment → String
  | .tag => "objectTag"
  | .field => "objectField"

/--
K: the first two tests of `Evaluation.globalsCheck` on `evaluation`, run by the interpreter:
the reason when two lowered globals of `evaluation` have the same name or a lowered global
has the name of a CompCert helper or of a definition of the header of `configName` and is not
an external declaration that the header repeats (`Program.repeatsDeclaration`), and
`none` otherwise. `object` selects the names and the header of `Config.lp64InlineClosure` over
those of `Config.lp64`.
-/
def globalsRejection? (evaluation : Evaluation) (object : Bool) (configName : Name) :
    Option String :=
  let globals := evaluation.lowered.stringGlobals ++ evaluation.lowered.definitions
  let globalNumbers := (globals.map Prod.fst).map CompCert.V318.Clight.Positive.toNat
  if !natNodupCheck globalNumbers then
    some "two lowered globals of the evaluation have the same name"
  else
    let reservedNumbers :=
      if object then lp64InlineClosureReservedNumbers else lp64ReservedNumbers
    let taken := globals.filter fun global =>
      reservedNumbers.contains (CompCert.V318.Clight.Positive.toNat global.1)
    let taken :=
      if taken.isEmpty then taken
      else
        let headerDefinitions :=
          match (if object then Config.lp64InlineClosure else Config.lp64).header with
          | .ok header => header.definitions
          | .error _ => []
        taken.filter fun global => !EmitC.Program.repeatsDeclaration headerDefinitions global
    if taken.isEmpty then none
    else some s!"the CompCert helpers or the header of {configName} define the lowered \
      globals {taken.map fun global => identifierText global.1}"

/-- S: the C definition of a declaration in an evaluation and the route that takes its body. -/
structure BodySelection where
  /-- The resolved emitter context shared by the selected declaration and its callees. -/
  sectionContext : EmitC.Direct.Context
  /-- The position of the C definition in `Evaluation.definitions`. -/
  index : Nat
  /-- The C definition: its impure LCNF declaration and its lowering. -/
  functionEvaluation : FunctionEvaluation
  /-- The body of the declaration of `functionEvaluation`. -/
  code : Code .impure
  /-- The free variables of the parameters of the declaration, with their names. -/
  names : List (FVarId × Name)
  /-- Whether the body goes through the callee route (`CalleeBodyReady`). -/
  callee : Bool
  /-- Whether the body goes through the line route of the validator (`LineCalleeReady`), with
  `callee`. -/
  line : Bool
  /-- The fragment of the plain route that `Fragment.select` picks for the body. -/
  fragment : Fragment
  /-- The fragment of the object-tag route that `ObjectTagReady.select` picks for the body. -/
  objectFragment : ObjectFragment
  /-- The name of the route or fragment in the rejection reasons. -/
  fragmentText : String
  /-- Whether the body goes through the line route after partial applications
  (`Closing.Input.PapLineCalleeReady`), with `callee` and not `line`. -/
  papLine : Bool := false

/--
Why the declaration `f` has no C definition in an evaluation, from its function information `info?`
in the function table: `Direct.emitFunctionDefinition` emits no function for a declaration with an
`[init]` attribute, whose global the module initializer sets, nor for a simple ground declaration,
for which `Direct.emitGroundItems` (Lean's `emitGroundDecl`) emits a global that points to a static
object. `certifyRecorded` runs the ground route on a simple ground declaration first
(`groundVerdict?`), so this reason is given only when that route does not certify it, and
`certifyRecorded` adds the reason of the route after it. With the
option `certified.ground`, `selectBody` adds to the reason of a simple ground declaration what the
ground route (`Tactic.Certify.Ground.groundRejection`) proves about it.
-/
def noDefinitionRejection (f : Name) : Option EmitC.Direct.FunctionInfo → String
  | some info =>
      if info.hasInitAttribute then
        s!"{f} has an [init] attribute: the C file has no function for it, and the module \
          initializer sets its global {info.declarationCName}"
      else if info.declarationMode == .simpleGround then
        s!"{f} is a simple ground declaration: the C file has no function for it, only the global \
          {info.cName} that points to a static object, and the ground route does not certify it"
      else s!"{f} has no C definition in the evaluation"
  | none => s!"{f} has no C definition in the evaluation"

/-- Whether a body applies a closure, a variable to at least one argument, in a `let` of its chain
of leading `let`s, increments and decrements. -/
def appliesClosure : Code .impure → Bool
  | .let declaration next =>
      match declaration.value with
      | .fvar _ arguments => !arguments.isEmpty || appliesClosure next
      | _ => appliesClosure next
  | .inc _ _ _ _ next _ => appliesClosure next
  | .dec _ _ _ _ _ next _ => appliesClosure next
  | _ => false

/-- Whether a body calls, in its chain of leading `let`s, increments and decrements, a definition of
`evaluation` whose body applies a closure (`appliesClosure`). -/
def callsClosure (evaluation : Evaluation) : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .fap name _ => evaluation.definitions.any fun definition =>
            definition.declaration.name == name &&
              match definition.declaration.value with
              | .code code => appliesClosure code
              | .extern _ => false
        | _ => false) || callsClosure evaluation next
  | .inc _ _ _ _ next _ => callsClosure evaluation next
  | .dec _ _ _ _ _ next _ => callsClosure evaluation next
  | _ => false

/-- Whether a body reads a closed term in its chain of leading `let`s, increments and decrements: a
`let` of a function of `functions` with no parameter applied to no argument, of the reference mode
`closedTerm` (read through its once cell, as `Once.onceRead?` reads it) or `simpleGround` (a static
of the C file, such as the closure of a function with no captured variable). -/
def readsClosedTerm (functions : EmitC.Resolve.FunctionTable) : Code .impure → Bool
  | .let declaration next =>
      match declaration.value with
      | .fap name arguments =>
          arguments.isEmpty && (functions.lookup name).any (fun info =>
            info.signature.params.isEmpty &&
              (info.referenceMode == .closedTerm || info.referenceMode == .simpleGround)) ||
            readsClosedTerm functions next
      | _ => readsClosedTerm functions next
  | .inc _ _ _ _ next _ => readsClosedTerm functions next
  | .dec _ _ _ _ _ next _ => readsClosedTerm functions next
  | _ => false

/-- Whether a body starts with a head that releases before partial applications and applies no
closure: field projections with an object-represented destination (`EmitC.Direct.isObjectType`),
nonpersistent increments by at most `LEAN_RC_INC_MAX` and nonpersistent single releases
`dec x 1 c false o`, with no object count `o` or one below `2 ^ 32`, one release at least (`released`
after the first), then partial applications `let x := pap g ys`, one at least, and a return. The
counted route reads such a head at the inline-closure header only (`Counted.papHead?`). -/
def releasesBeforePap (released : Bool := false) : Code .impure → Bool
  | .let declaration next =>
      match declaration.value with
      | .oproj .. => EmitC.Direct.isObjectType declaration.type && releasesBeforePap released next
      | .pap .. => released && papsBeforeReturn next
      | _ => false
  | .inc _ count _ persistent next _ =>
      count ≤ 0x10000 && !persistent && releasesBeforePap released next
  | .dec _ count _ persistent objects next _ =>
      count == 1 && !persistent && (objects.all fun known => known < 2 ^ 32) &&
        releasesBeforePap true next
  | _ => false
where
  /-- Whether a body is partial applications `let x := pap g ys` followed by a return. -/
  papsBeforeReturn : Code .impure → Bool
    | .let declaration next => (declaration.value matches .pap ..) && papsBeforeReturn next
    | .return _ => true
    | _ => false

/-- Whether a body is one `cases` block with an arm whose head `releasesBeforePap` accepts. The
counted route reads such a body at the inline-closure header only (`Counted.papCases?`). -/
def releasesBeforePapCases : Code .impure → Bool
  | .cases cases => cases.alts.any fun alternative => releasesBeforePap false alternative.getCode
  | _ => false

/-- The start of the reason of the rejection in S of a body that the object-tag route does not take
(`selectBody`), after which `certifyRecorded` tries the other routes under `Config.lp64`. -/
def objectTagRejection : String := "objectTag, objectField: "

/-- Whether the C definition of `f` in `evaluation` has a body with a join point, which the join
route with call `let`s of `selectBody` may take after the call route rejects it. -/
def hasJoinPoint (f : Name) (evaluation : Evaluation) : Bool :=
  match evaluation.definitions.find? (·.declaration.name == f) with
  | some definition => match definition.declaration.value with
    | .code code => !CompCert.V318.Concrete.Runtime.CodeJoinFree.check code
    | .extern _ => false
  | none => false

/--
S: the C definition of `f` in `evaluation`, the evaluation of `recording`, and the route
that takes its body: the object-tag route when `object` holds, the callee route when
`parameterRejection` rejects the parameters of `f`, and the plain fragment of
`Fragment.select` otherwise. When the plain fragment does not take a body that declares a join
point, the join route (`Closing.joinsBodyCheck`, the closing theorem
`Closing.Input.JoinsReady.refines`) takes it when the check accepts it, with the name `joins`
and no `lexicalRejection` (the check contains its lexical check `Closing.joinLexicalCheck`);
when that check, the callee route of partial applications and the line route reject it, the
join route with steps (`Closing.joinStepsBodyCheck`, the closing theorem
`Closing.Input.JoinStepsReady.callRefines_unfiltered`) takes it when its check accepts it, with
the name `joinSteps` and no `lexicalRejection`; when that check rejects it too, the join route
with call `let`s (`Closing.joinCallsBodyCheck`, the closing theorem
`Closing.Input.CalleeEntryReady.joinCallsRefine_profile`) takes it when `joinCalls` holds, its
parameters are those of the callee route and the test accepts it, with the name `joinCalls` and no
`lexicalRejection` (`certifyRecorded` passes `joinCalls` false while the call route, whose claim is
the stronger total, may take the body, and runs S again with it after the call route rejects a body
with a join point, `hasJoinPoint`). With `joinData` (a candidate of the join route with projections
at the inline-closure header, `JoinData.candidate`), that route's test also accepts projection and
unbox `let`s (`Closing.joinCallsBodyCheck` at `data`), and it takes such a body of the callee route
too, before the line route, and so a body of the callee route whose spine starts with join
declarations and scalar or `usize` field reads (`Closing.scalarPrefixBodyCheck`). With
`joinShaped` (a candidate of the join route with object `cases` on parameters,
`JoinShaped.candidate?`), a body of the callee route goes to that route after the join route with
projections (each candidate declares a join point, but those of the contract route with calls of
members, `JoinContractModule.candidate`), with the name `joinShaped` and no `lexicalRejection` (the
route's check `Closing.joinShapedBodyCheck` contains `Closing.joinLexicalCheck`), which the kernel
then decides (`Closing.Input.joinShapedCheck`).
When `line` holds and the callee route, the plain fragment or the join route does
not take the body, the line route of the validator (`Closing.lineCheck`, with the globals
`Closing.lineGlobals`, and `Closing.selfCallsCheck` on its self calls) takes it when its
parameters are those of the callee route; when `line` and
`lineFirst` hold, the line route takes a body of the callee route that it accepts, before the
callee route, so that the module route may take its calls; when `line` holds, so it takes a body
with a leading increment, constructor or box (`Closing.ProjectedLineReady.hasIncrement`,
`Closing.ProjectedLineReady.hasConstructor`, `Closing.ProjectedLineReady.hasBox`). Where `line`
holds and the line route does not take a body with a leading partial application that applies a
closure (`appliesClosure`), calls a definition that does (`callsClosure`, only with `applies`, the
pass `Verdict.Last.applied` after every other decision rejected the body), reads a closed term
(`readsClosedTerm`) or comes after releases (`releasesBeforePap`), or that is one `cases` block
with an arm whose head releases before partial applications (`releasesBeforePapCases`), the line
route after partial applications
(`Closing.papCasesCheck`, `papLine`) takes it when it accepts it. A body that no
plain fragment takes, with a leading partial application
(`Closing.ProjectedLineReady.hasPartialApplication`), which the line route does not take, goes to
the callee route when `Closing.ProjectedLineReady.check` takes it and its parameters are those of
the callee route. Rejects when `f` has no C
definition in `evaluation` (with the reason `noDefinitionRejection`), no route takes the body, or
`lexicalRejection` rejects a body of the callee route or of a plain fragment. `spent` receives
the number of nodes of the body.
-/
def selectBody (spent : IO.Ref (Nat × Array StepCost)) (f : Name) (recording : Recording)
    (object : Bool) (evaluation : Evaluation) (line : Bool) (lineFirst : Bool := false)
    (joinCalls : Bool := true) (joinData : Bool := false) (joinShaped : Bool := false)
    (applies : Bool := false) : DecisionM BodySelection := do
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f)
    | let info? := evaluation.functions.lookup f
      let reason := noDefinitionRejection f info?
      if info?.any fun info => !info.hasInitAttribute && info.declarationMode == .simpleGround then
        let ns := certileanNamespace (← getEnv) f
        reject "S (selection)" (← groundRejection f (ns ++ `record) recording reason)
      else reject "S (selection)" reason
  let some functionEvaluation := evaluation.definitions[index]?
    | reject "S (selection)" s!"{f} has no C definition in the evaluation"
  let declaration := functionEvaluation.declaration
  let parameters := declaration.params.toList
  let code ← match declaration.value with
    | .code code => pure code
    | .extern _ => reject "S (selection)" "the declaration is extern"
  spent.modify fun (_, costs) => (code.size, costs)
  if !object && !line && !joinCalls then
    if let .let binding (.return returned) := code then
      if binding.fvarId == returned && (binding.value matches .lit _) &&
          functionEvaluation.lowered.function.body.callFree then
        reject "S (selection)" "the call route is preferred for the folded scalar literal"
  let names := parameters.map fun parameter => (parameter.fvarId, parameter.binderName)
  let callee := !object && (parameterRejection parameters).isSome
  if callee then
    if let some reason := calleeParameterRejection parameters then
      reject "S (selection)" reason
  let sectionContext ← match h : EmitC.Resolve.resolveFunctionTable recording.emitEnvironment
      recording.internalized.declarations recording.otherModuleDeclarations with
    | .ok functions =>
        pure <| (recording.functionSection functions h).context recording.runtime
    | .error _ => reject "S (selection)" "the function table does not resolve"
  let directContext := EmitC.FunctionContext.forDeclaration sectionContext declaration
  let fragment := Fragment.select code
  let objectFragment := ObjectTagReady.select directContext code
  -- The line route, when `line` holds and the parameters are those of the callee route, or the
  -- line route after partial applications (`Closing.papCasesCheck`) for a body with a leading
  -- partial application that applies a closure (`appliesClosure`), calls a definition that does
  -- (`callsClosure`, with `applies`) or comes after releases (`releasesBeforePap`), which only the
  -- closure route of the counted route takes, or that reads a closed term (`readsClosedTerm`),
  -- which the counted read route takes (`CountedRead.members?`), or for a `cases` block with an arm
  -- whose head releases before partial applications (`releasesBeforePapCases`), which the closure
  -- route takes; the rejection `reason` of the other routes otherwise, with the line route's when
  -- it ran. The result: whether the line route and whether the line route after partial
  -- applications takes the body. Why the line route rejects the body (`lineRejection`, then
  -- `selfCallsRejection` on its self calls), or `none` when `Closing.lineCheck` and
  -- `Closing.selfCallsCheck` accept it.
  let lineReason? := (lineRejection (Closing.lineGlobals directContext code) names
      (parameters.map (·.fvarId)) code).orElse fun _ =>
    selfCallsRejection directContext.currentFunction directContext.currentParameters.toList names
      code
  -- Whether the line route after partial applications accepts the body, one of those that it takes.
  let papLineAccepts :=
    (Closing.ProjectedLineReady.hasPartialApplication code &&
        (appliesClosure code || applies && callsClosure evaluation code ||
          readsClosedTerm evaluation.functions code || releasesBeforePap false code) ||
      releasesBeforePapCases code) &&
    Closing.papCasesCheck (Closing.lineGlobals directContext code) (parameters.map (·.fvarId))
      code &&
    Closing.selfCallsCheck directContext.currentFunction directContext.currentParameters.toList code
  let lineOr (reason : String) : DecisionM (Bool × Bool) := do
    unless line && (calleeParameterRejection parameters).isNone do
      reject "S (selection)" reason
    match lineReason? with
    | none => return (true, false)
    | some lineReason =>
      if papLineAccepts then
        return (false, true)
      reject "S (selection)" s!"{reason}\n  line: {lineReason}"
  let mut lineSelected := false
  let mut joinsSelected := false
  let mut joinStepsSelected := false
  let mut joinCallsSelected := false
  let mut joinShapedSelected := false
  let mut papCallee := false
  let mut papLineSelected := false
  if object then
    unless ObjectTagReady.check objectFragment directContext code do
      reject "S (selection)" s!"{objectTagRejection}the body of {f} is not a cases block \
        on an object with two constructor alternatives whose arms are straight-line, or \
        field projections and UInt32 unboxes before straight-line code: \
        {codeText names code}"
  else if callee then
    if (lineFirst || Closing.ProjectedLineReady.hasIncrement code ||
        Closing.ProjectedLineReady.hasConstructor code || Closing.ProjectedLineReady.hasBox code) &&
        line && lineReason?.isNone then
      lineSelected := true
    else if applies && line && callsClosure evaluation code && lineReason?.isSome &&
        papLineAccepts then
      papLineSelected := true
    else if joinData && joinCalls && !CompCert.V318.Concrete.Runtime.CodeJoinFree.check code &&
        (Closing.joinCallsBodyCheck directContext declaration.type parameters code (data := true) ||
          Closing.scalarPrefixBodyCheck directContext declaration.type parameters code) then
      joinCallsSelected := true
    else if joinShaped then
      joinShapedSelected := true
    else if !Closing.ProjectedLineReady.check directContext code then
      let reason := (casesLineRejection directContext names (projectedLineRest code)).getD
        s!"a field projection of a type that is not an object, an unbox to a type other than \
          UInt32, a partial application of a function that the emitter context does not \
          resolve to one with more parameters than arguments, or a constructor beyond the \
          limits of the runtime or with a number of arguments other than its number of fields: \
          {codeText names code}"
      (lineSelected, papLineSelected) ← lineOr s!"callee: the validator route takes the bodies \
        of the fragment casesLine after increments, field projections, UInt32 unboxes, partial \
        applications and constructors: {reason}"
  else
    unless fragment.accepts directContext code do
      if !CompCert.V318.Concrete.Runtime.CodeJoinFree.check code &&
          Closing.joinsBodyCheck directContext declaration.type parameters code then
        joinsSelected := true
      else if (calleeParameterRejection parameters).isNone &&
          Closing.ProjectedLineReady.hasPartialApplication code &&
          Closing.ProjectedLineReady.check directContext code then
        papCallee := true
      else if !(line && (calleeParameterRejection parameters).isNone && lineReason?.isNone) &&
          !CompCert.V318.Concrete.Runtime.CodeJoinFree.check code &&
          Closing.joinStepsBodyCheck directContext declaration.type parameters code then
        joinStepsSelected := true
      else if joinCalls && (calleeParameterRejection parameters).isNone &&
          !CompCert.V318.Concrete.Runtime.CodeJoinFree.check code &&
          Closing.joinCallsBodyCheck directContext declaration.type parameters code joinData then
        joinCallsSelected := true
      else
        let lines := [("return", returnRejection names code),
          ("straightLine", straightLineRejection names code),
          ("casesLine", casesLineRejection directContext names code)].filterMap
            fun (name, reason?) => reason?.map fun reason => s!"{name}: {reason}"
        (lineSelected, papLineSelected) ←
          lineOr s!"no fragment accepts the body of {f}:\n  {"\n  ".intercalate lines}"
  let fragmentText := if object then objectFragmentText objectFragment
    else if lineSelected then "line" else if papLineSelected then "papLine"
    else if joinsSelected then "joins"
    else if joinStepsSelected then "joinSteps"
    else if joinCallsSelected then "joinCalls"
    else if joinShapedSelected then "joinShaped"
    else if callee || papCallee then "callee" else fragment.text
  unless lineSelected || papLineSelected || joinsSelected || joinStepsSelected ||
      joinCallsSelected || joinShapedSelected do
    if let some reason := lexicalRejection (bodyGlobals code) names (parameters.map (·.fvarId))
        code then
      reject "S (selection)" s!"{fragmentText}: {reason}"
  return ⟨sectionContext, index, functionEvaluation, code, names,
    callee && !joinCallsSelected && !joinShapedSelected || papCallee || lineSelected ||
      papLineSelected, lineSelected,
    fragment,
    objectFragment, fragmentText, papLineSelected⟩

/--
The parts of `Closing.Input.joinsCheck` the kernel evaluates past the selection of the join route,
with what each one failing means.
-/
def joinsReadinessParts : List (Name × String) :=
  [(``Closing.Input.isCode, "the declaration has no body"),
   (``Closing.Input.joinsBody, "the body is not accepted by `JoinBodyReady.check` with no leaf, \
      or fails `Closing.joinLexicalCheck`"),
   (``Closing.Input.unboxedCheck, "the declaration has more parameters than `closureMaxArgs`"),
   (``Closing.Input.nonvoidCheck, "a parameter has the void type"),
   (``Closing.Input.functionCheck, "the declaration is not an active function of the emitter \
      context, or its C definition unpacks a parameter"),
   (``Closing.Input.entryCheck, "a parameter is not lowered to a C parameter of its scalar \
      row, or the emitted body does not lower to Clight"),
   (``Closing.Input.namesCheck, "the parameters and variables of the Clight function do not \
      have distinct names"),
   (``Closing.Input.localNamesCheck, "the local table gives two locals the same C name")]

/--
The parts of `Closing.Input.joinStepsCheck` the kernel evaluates past the selection of the join
route with steps, with what each one failing means.
-/
def joinStepsReadinessParts : List (Name × String) :=
  [(``Closing.Input.isCode, "the declaration has no body"),
   (``Closing.Input.joinStepsBody, "the body is not accepted by `JoinBodyReady.check` with no \
      leaf and the `let` step check `JoinLetStep.check`, or fails \
      `Closing.joinLexicalCheck`"),
   (``Closing.Input.unboxedCheck, "the declaration has more parameters than `closureMaxArgs`"),
   (``Closing.Input.nonvoidCheck, "a parameter has the void type"),
   (``Closing.Input.functionCheck, "the declaration is not an active function of the emitter \
      context, or its C definition unpacks a parameter"),
   (``Closing.Input.calleeEntryCheck, "a parameter is not lowered to a C parameter of its \
      scalar row or to a lean_object * parameter, or the emitted body does not lower to \
      Clight"),
   (``Closing.Input.namesCheck, "the parameters and variables of the Clight function do not \
      have distinct names"),
   (``Closing.Input.localNamesCheck, "the local table gives two locals the same C name"),
   (``Closing.Input.externNameCheck, "the declaration is named by a modeled extern")]

/--
The parts of `Closing.Input.joinCallsEntryCheck` the kernel evaluates past the selection of the
join route with call `let`s, with what each one failing means.
-/
def joinCallsReadinessParts : List (Name × String) :=
  [(``Closing.Input.isCode, "the declaration has no body"),
   (``Closing.Input.functionCheck, "the declaration is not an active function of the emitter \
      context, or its C definition unpacks a parameter"),
   (``Closing.Input.calleeEntryCheck, "a parameter is not lowered to a C parameter of its \
      scalar row or to a lean_object * parameter, or the emitted body does not lower to \
      Clight"),
   (``Closing.Input.namesCheck, "the parameters and variables of the Clight function do not \
      have distinct names"),
   (``Closing.Input.localNamesCheck, "the local table gives two locals the same C name"),
   (``Closing.Input.externNameCheck, "the declaration is named by a modeled extern")]

/--
The parts of `Closing.Input.joinShapedCheck` the kernel evaluates past the selection of the join
route with object `cases` on parameters that read the input alone, with what each one failing
means: those of `joinStepsReadinessParts` but its body part `Closing.Input.joinStepsBody`. The body
part of `joinShapedCheck`, `Closing.joinShapedBodyCheck`, reads the shape context too.
-/
def joinShapedReadinessParts : List (Name × String) :=
  joinStepsReadinessParts.filter (·.1 != ``Closing.Input.joinStepsBody)

end CertiLean.Tactic.Certify
