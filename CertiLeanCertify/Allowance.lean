/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Counted.Route
public import CertiLeanCertify.Context

/-!
# The heartbeats of a certification by the size of its recording

The checks of the counted route grow with the recording: the kernel evaluates the pipeline on all
of it, checks its program, and then each entry and each body. So one limit for all functions stops
those with many callees, for no other reason than their size. `allowance` is a limit by the size of
the recording, the nodes of its bodies and its declarations. `Context.forSize` applies it to the
certification of a recording, where the caller allows it (`Context.most?`). When a limit of
heartbeats still stops the counted pass (`countedStopped`), or a recording with many initializers
fails for another reason, `furtherAttempts` says what certify tries next, and `tryFurther` keeps the
reasons of every attempt. A certificate of a recording without the initializers of closed terms can
improve by a larger one (`Recorded.improvable`).

A limit by size is for the work of all checks together. One kernel check keeps the same ceiling in
every certification, the option `maxHeartbeats` of the context (`Arguments.kernelHeartbeats`),
because the memory of the kernel follows its largest check.

All of this bounds the work of certify's own checks. It never decides what they accept: the kernel
checks a certificate in the same way under every limit. The module that certify elaborates runs
under the limits of its own file.
-/

public meta section

open Lean

namespace CertiLeanCertify

open CertiLean.EndToEnd (Recording)
open CertiLean.Tactic.Certify

/-- The nodes of the bodies that `recording` declares; an external declaration has none. -/
def recordedNodes (recording : Recording) : Nat :=
  recording.localDeclarations.foldl (init := 0) fun count declaration =>
    match declaration.value with
    | .code code => count + CountedRoute.nodeCount code
    | .extern _ => count

/-- The heartbeats that a certification gets for each recorded node. Thirteen functions of 185 to
2,267 nodes and 17 to 198 declarations that the counted route certifies cost 288 to 793 thousand a
node. -/
def heartbeatsPerNode : Nat := 800000

/-- The heartbeats that a certification gets for each recorded declaration, besides those for its
nodes. The functions measured for `heartbeatsPerNode` cost about 160 thousand a node and 4,962
thousand a declaration, by least squares. So a limit by nodes alone is too low for a recording with
the initializers of many closed terms, which are small declarations. With both terms each of the
thirteen spends at most 63% of its limit. -/
def heartbeatsPerDeclaration : Nat := 4000000

/-- The most heartbeats that `allowance` gives, about 18 minutes of one core. -/
def maxAllowance : Nat := 4000000000

/-- The heartbeats for the certification of a recording with `nodes` nodes in `declarations`
declarations. -/
def allowance (nodes declarations : Nat) : Nat :=
  min maxAllowance (heartbeatsPerNode * nodes + heartbeatsPerDeclaration * declarations)

/-- `context` for the certification of a recording with `nodes` nodes in `declarations`
declarations: with `Context.most?`, its limit is their `allowance` when that is more, but at most
`most?`. -/
def Context.forSize (context : Context) (nodes declarations : Nat) : Context :=
  match context.most? with
  | some most =>
      { context with
        maxHeartbeats := max context.maxHeartbeats (min most (allowance nodes declarations)) }
  | none => context

/-- Whether a limit of heartbeats stopped the counted pass, in whatever phase, when the last passes
of a decision ended with `passes`. -/
def countedStopped (passes : Array PassRejection) : Bool :=
  passes.any fun pass => pass.timedOut && pass.pass != Verdict.Last.applied.text

/-- The most declarations of a recording that keeps the initializers of closed terms in the linked
retry of a publication. A larger limit would let a few large functions spend the budget of the
publications of their module, so only the decisions with an allowance or a budget of their own have
one (`Once.maxLinkedDeclarations`). -/
def publicationDeclarations : Nat := 2 * Once.maxDeclarations

/-- What a certification recorded, for the choice of the next attempt. -/
structure Recorded where
  /-- The limit of heartbeats of the certification (`Context.forSize`). -/
  limit : Nat := 0
  /-- The most declarations of a recording that keeps the initializers of closed terms, 0 when the
  certification ended because there was nothing to record. -/
  kept : Nat := 0
  /-- The declarations of the recording, 0 when there is none. -/
  declarations : Nat := 0
  /-- Whether the recording leaves these initializers out (`Recording.isCut`). -/
  cut : Bool := false
  deriving Repr, DecidableEq

/-- Whether a further linked decision can prove more than the one that recorded `recorded`: it keeps
the initializers of closed terms up to `Once.maxLinkedDeclarations` declarations, and this one left
them out, or had the smaller limit of heartbeats that comes with `Once.maxDeclarations`. -/
def Recorded.improvable (recorded : Recorded) : Bool :=
  0 < recorded.kept && recorded.kept < Once.maxLinkedDeclarations &&
    (recorded.cut || recorded.kept ≤ Once.maxDeclarations)

/-- What certify tries after the counted pass rejected a function that it recorded as `recorded`,
when a further attempt has at least `least` heartbeats: for each attempt, the most declarations of a
recording that keeps the initializers of closed terms.

* When a limit stopped the pass (`stopped`), the same recording gets another attempt only when it
  had less than `least`. Then the function is recorded without these initializers (0), which its
  body does not need, unless they were left out before.
* For another reason, only a function whose recording keeps them beyond `Once.maxDeclarations`
  declarations, or failed when it could, gets another attempt, without them. So keeping them never
  costs a certificate that the smaller recording has.

No attempt comes twice: when the pass kept no such initializers, the same recording again is the one
without them. -/
def furtherAttempts (stopped : Bool) (least : Nat) (recorded : Recorded) : List Nat :=
  let without := if recorded.cut then [] else [0]
  if stopped then ((if recorded.limit < least then [recorded.kept] else []) ++ without).eraseDups
  else if Once.maxDeclarations < recorded.kept &&
      (recorded.declarations == 0 || Once.maxDeclarations < recorded.declarations) then without
  else []

/-- The name of a further attempt in the reasons of a rejection (`PassRejection.pass`), by the
declarations that it keeps (`furtherAttempts`). -/
def attemptText (kept : Nat) : String :=
  let what := if kept == 0 then "without the initializers of closed terms" else "again"
  s!"{Verdict.Last.counted.text} ({what})"

/-- The reasons of the decision `why` at the last passes `text`: those of its passes, or its own
when it ended before a pass gave one. -/
def passReasons (text : String) (why : Rejection) : Array PassRejection :=
  if !why.passes.isEmpty then why.passes else
    #[{ pass := text, phase := why.phase, reason := why.reason, timedOut := why.timedOut }]

/-- Runs `attempt` for the further attempts (`furtherAttempts`) after the counted pass rejected the
recording `recorded` with the reasons `rejected`, until one succeeds. When one ends for another
reason than a limit, only those follow that `furtherAttempts` has for such a reason. So a repeated
attempt with many initializers does not take the place of the one without them. When none succeeds,
the result has the reasons of all: `rejected`, then those of each attempt under its name
(`attemptText`). So the timeouts before an ordinary error stay in the report, and so does that
error. -/
def tryFurther {m : Type → Type} [Monad m] {α : Type} (least : Nat) (recorded : Recorded)
    (rejected : Array PassRejection) (attempt : Nat → m (Except Rejection α)) :
    m (Except (Array PassRejection) α) := do
  let mut reasons := rejected
  let mut stopped := countedStopped rejected
  for kept in furtherAttempts stopped least recorded do
    unless stopped || (furtherAttempts false least recorded).contains kept do break
    match ← attempt kept with
    | .ok result => return .ok result
    | .error why =>
      let ended := passReasons (attemptText kept) why
      reasons := reasons ++ ended.map ({ · with pass := attemptText kept })
      stopped := why.timedOut || countedStopped ended
  return .error reasons

/-- `why` with the ceiling of one kernel check in its reasons (`Context.nameCeiling`), for a
certification that ran in `context`. -/
def Context.explain (context : Context) (why : Rejection) : IO Rejection := do
  let passes ← why.passes.mapM fun pass =>
    return { pass with reason := ← context.nameCeiling pass.reason }
  return { why with reason := ← context.nameCeiling why.reason, passes }

/-- `costs` with the ceiling of one kernel check in the reasons of the steps that added no claim
(`StepCost.notAdded`), for a decision that ran in `context`. -/
def Context.explainCosts (context : Context) (costs : Array StepCost) : IO (Array StepCost) :=
  costs.mapM fun cost => return { cost with step := ← context.nameCeiling cost.step }

end CertiLeanCertify
