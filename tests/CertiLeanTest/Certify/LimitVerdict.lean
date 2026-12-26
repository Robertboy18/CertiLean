/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Decision
import CertiLeanCertify.Allowance
import CertiLeanCertify.Preparation

/-!
# What a limit of heartbeats leaves in a verdict

Certify tries a function again when a limit of heartbeats stopped the counted pass. It reads that
from `Rejection.timedOut` and from the error of `Context.run` (`isTimeout`), not from the text of a
reason. The kernel's limit of steps, the elaboration's limit after a check and a limit on the way
all count. The recursion depth and a wrong proof do not: more heartbeats would not help. The reason
of a check that ran out names the constant and the limit that the check had, the ceiling of one check
or a share of what was left (`naming`). Nothing evaluates such a check again without a limit.

A large recording gets a higher limit (`Context.forSize`). A single check keeps its ceiling, the
option `maxHeartbeats` of the context, and the reason names its argument (`Context.nameCeiling`). After a
limit stopped the counted pass, the same recording gets another attempt only when it had less than
600,000 thousand (`furtherAttempts`). A recording that keeps many initializers never costs a
certificate: after any rejection, that of the recording itself included, the function is recorded
without them. A further attempt can end for another reason, and the report keeps that one too
(`tryFurther`). A certificate gets a further decision when that one can keep initializers which the
recording left out (`Recorded.improvable`).

A decision leaves an optional claim out when what is left of the limit is not enough for it. The verdict names
such a claim too, among those that a limit stopped (`needHeartbeats`, `halfOfRest`).
-/

namespace CertiLeanTest.Certify.LimitVerdict

open Lean Elab CertiLeanCertify
open Term (TermElabM)
open CertiLean.Tactic.Certify
open CertiLean.EndToEnd (kernelStepLimit)

/-- `n`, by recursion: the kernel unfolds `count n` `n` times. -/
def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1

/-- The kernel's check of `count n = value` by reflexivity, as the theorem `counted`, which is not
kept. -/
def check (n value : Nat) : TermElabM Unit := do
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (.app (mkConst ``count) (mkNatLit n))
    (mkNatLit value)
  let proof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit value)
  withoutModifyingEnv <| discard <| addTheorem `counted type proof ""

/-- The first line of the reason of `action` in the phase `G`, and whether a limit of heartbeats
stopped it. -/
def verdict (action : TermElabM Unit) : TermElabM Unit := do
  match ← (inPhase "G" action).run with
  | .ok () => logInfo "ok"
  | .error rejection =>
    logInfo m!"{(rejection.reason.splitOn "\n").headD ""}\ntimed out: {rejection.timedOut}"

/-- info: ok -/
#guard_msgs in
run_elab verdict (check 200 200)

/--
info: `counted`: (kernel) deterministic timeout after 1 thousand steps, the most for one check (the
option maxHeartbeats)
timed out: true
-/
#guard_msgs in
run_elab withOptions (maxHeartbeats.set · 1) (verdict (check 2000 2000))

/--
info: (kernel) declaration type mismatch, 'counted' has type
timed out: false
-/
#guard_msgs in
run_elab verdict (check 3 4)

/-- The error of `Context.run` on `action` under the limit `limit`, as certify reads it. -/
def passedOn (limit : Nat) (action : TermElabM Unit) (options : Options := {}) : TermElabM Unit := do
  let context : Context := { fileName := "", fileMap := .ofString "", options, maxHeartbeats := limit }
  try
    discard <| context.run (← getEnv) action
    logInfo "ok"
  catch error =>
    let error := IO.userError (← error.toMessageData.toString)
    logInfo m!"{((runtimeException? error).map (·.splitOn "\n" |>.headD ""))}\ntimed out: {isTimeout error}"

-- A check may take a sixth of the limit in steps, and this one needs more: an ordinary error of Lean.
/--
info: some (`counted`: (kernel) deterministic timeout after 1 thousand steps, its share of what was
left of the limit of heartbeats)
timed out: true
-/
#guard_msgs in
run_elab passedOn 11000 (check 2000 2000)

-- The ceiling is 10 thousand steps here, and what is left of the limit gives the check 1 thousand: a
-- larger ceiling would not help.
/--
info: some (`counted`: (kernel) deterministic timeout after 1 thousand steps, its share of what was
left of the limit of heartbeats)
timed out: true
-/
#guard_msgs in
run_elab passedOn 600000 (do IO.addHeartbeats 590000; check 2000 2000) (maxHeartbeats.set {} 10)

-- With more for the action, the ceiling of one check can be what stops it, so the reason names it.
/--
info: some (`counted`: (kernel) deterministic timeout after 1 thousand steps, the most for one check
(--kernel-heartbeats))
timed out: true
-/
#guard_msgs in
run_elab passedOn 1000000000 (check 2000 2000) (maxHeartbeats.set {} 1)

/-- The kernel's message for the limit of steps in the reason of an action under the limit `limit`, when
nothing named the check. -/
def unnamed (limit : Nat) : TermElabM Unit := do
  let context : Context := { fileName := "", fileMap := .ofString "", options := maxHeartbeats.set {} 7
                             maxHeartbeats := limit }
  let stopped ← (Kernel.Exception.deterministicTimeout.toMessageData {}).toString
  logInfo (← context.nameCeiling s!"first: {stopped}{stoppedAtOption 7}; then: {stopped}")

-- Without a limit on the action only the ceiling can have stopped it.
/--
info: first: (kernel) deterministic timeout after 7 thousand steps, the most for one check
(--kernel-heartbeats); then: (kernel) deterministic timeout after 7 thousand steps, the most for one
check (--kernel-heartbeats)
-/
#guard_msgs in
run_elab unnamed 0

/--
info: first: (kernel) deterministic timeout after 7 thousand steps, the most for one check
(--kernel-heartbeats); then: (kernel) deterministic timeout
-/
#guard_msgs in
run_elab unnamed 1000000

-- A certified function has the reason among its costs, where an optional step added no claim. The report names
-- the argument there too (`Context.explainCosts`).
/--
info: initializer source runs: `f`: (kernel) deterministic timeout after 7 thousand steps, the most for one check
(--kernel-heartbeats)
-/
#guard_msgs in
run_elab do
  let context : Context := { fileName := "", fileMap := .ofString "", options := maxHeartbeats.set {} 7
                             maxHeartbeats := 1000000 }
  let stopped ← (Kernel.Exception.deterministicTimeout.toMessageData {}).toString
  let costs ← context.explainCosts
    #[.notAdded "initializer source runs" s!"`f`: {stopped}{stoppedAtOption 7}"]
  for (step, reason) in costs.filterMap (·.notAdded?) do logInfo m!"{step}: {reason}"

-- The error of an evaluation quotes the kernel's message, after the equation. The reason names the check and its
-- limit all the same, and the limit counts as one. A wrong value is no limit.
/--
info: `value_eq`: (kernel) deterministic timeout after 1 thousand steps, the most for one check (the
option maxHeartbeats)
timed out: true
---
info: kernel_eval: the kernel rejected
timed out: false
-/
#guard_msgs in
run_elab do
  let evaluate (propose : Expr → MetaM (Except String Expr)) : TermElabM Unit := withoutModifyingEnv do
    discard <| checkOnceUsing propose `value `value_eq (mkConst ``Nat) (.app (mkConst ``count) (mkNatLit 2000)) ""
  verdict <| withOptions (maxHeartbeats.set · 1) <| evaluate fun _ => return .ok (mkNatLit 2000)
  verdict <| evaluate fun _ => return .ok (mkNatLit 3)

/-! ## No evaluation without a limit -/

-- The diagnosis of a rejected body evaluates its check again. After a timeout the error stays as it is,
-- after a wrong proof the diagnosis names the node.
/--
info: `counted`: (kernel) deterministic timeout after 1 thousand steps, the most for one check (the
option maxHeartbeats)
timed out: true
---
info: the check of the counted route rejects in the body of f: return x
timed out: false
-/
#guard_msgs in
run_elab do
  let diagnosed (run : TermElabM Unit) : TermElabM Unit := do
    try run catch error =>
      CountedRoute.rejectBody `f [] default (.return ⟨`x⟩) (mkConst ``Bool.true) error fun _ _ _ => mkConst `missing
  verdict <| diagnosed <| withOptions (maxHeartbeats.set · 1) (check 2000 2000)
  verdict <| diagnosed <| check 3 4

/-- What `checkTrue` finds about `check`, in a theorem that is not kept. -/
def evaluates (check : Expr) : TermElabM Unit := do
  verdict do logInfo m!"{← checkTrue `evaluated check}"
  if (← getEnv).contains `evaluated then throwError "the theorem is kept"

/-- The check that `count n` and `value` are equal, for the terms `n` and `value`. -/
def sides (n value : Expr) : Expr := mkApp2 (mkConst ``Nat.beq) (.app (mkConst ``count) n) value

/--
info: true
---
info: ok
-/
#guard_msgs in
run_elab evaluates (sides (mkNatLit 2000) (mkNatLit 2000))

/--
info: false
---
info: ok
-/
#guard_msgs in
run_elab evaluates (sides (mkNatLit 3) (mkNatLit 4))

/--
info: `evaluated`: (kernel) deterministic timeout after 1 thousand steps, the most for one check (the
option maxHeartbeats)
timed out: true
-/
#guard_msgs in
run_elab withOptions (maxHeartbeats.set · 1) (evaluates (sides (mkNatLit 2000) (mkNatLit 2000)))

-- The relation of the answers of foreign calls is a local variable of the counted route, and the checks of
-- a module with such calls name it. The evaluation is then about all its values.
/--
info: true
---
info: ok
---
info: false
---
info: ok
-/
#guard_msgs in
run_elab
  Meta.withLocalDeclD `n (mkConst ``Nat) fun n =>
  Meta.withLocalDeclD `h (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) n n) fun h => do
    let two := mkApp4 (mkConst ``Function.const [1, 0]) (mkConst ``Nat) (← Meta.inferType h) (mkNatLit 2) h
    evaluates (sides two (mkNatLit 2))
    evaluates (sides n n)

-- A term that is no check gives an error, so it does not pass for a check with another value.
/--
info: (kernel) application type mismatch
timed out: false
-/
#guard_msgs in
run_elab evaluates (sides (mkConst ``Nat.add) (mkNatLit 3))

-- The source runs of initializers have the limit of the step around them, from their own start, up to
-- what the step spends before them. A small limit does not get larger.
run_elab do
  let limits (limit : Nat) : TermElabM (Option (Nat × Bool)) :=
    withTheReader Core.Context ({ · with maxHeartbeats := limit }) do
      let before ← IO.getNumHeartbeats
      CountedRoute.onSourceAccount (dropped := (throw ·)) do
        let context ← readThe Core.Context
        return (context.maxHeartbeats, before ≤ context.initHeartbeats)
  for limit in [10000000, 300000000] do
    let some (found, later) ← limits limit | throwError "the source run has no result"
    unless found ≤ limit && limit - 1000000 < found && later do
      throwError "under the limit {limit} the source runs have {found}"

-- The allocations of a check pass the limit: a runtime exception, which keeps the name.
/--
info: some (`counted`: (deterministic) timeout at `«kernel check»`, maximum number of heartbeats
(1000) has been reached)
timed out: true
-/
#guard_msgs in
run_elab passedOn 1000000 do IO.addHeartbeats 1000000; check 1 1

/--
info: some (maximum recursion depth has been reached)
timed out: false
-/
#guard_msgs in
run_elab passedOn 0 (throwMaxRecDepthAt .missing)

/-- info: none
timed out: false -/
#guard_msgs in
run_elab passedOn 0 (check 3 4)

-- A retry that has spent its allowance runs nothing more. The certificate that it finished is compared all the
-- same: the comparison has the limit of the retry from its own start, or the larger one of a large recording.
run_elab do
  let retry : Context := { fileName := "", fileMap := .ofString "", options := {}, maxHeartbeats := 5000000
                           start := some (← IO.getNumHeartbeats) }
  IO.addHeartbeats 5000000
  let runs (context : Context) : TermElabM Bool := do
    try
      discard <| context.run (← getEnv) (check 200 200)
      return true
    catch error =>
      if isTimeout (IO.userError (← error.toMessageData.toString)) then return false else throw error
  if ← runs retry then throwError "the retry has {retry.maxHeartbeats} heartbeats, all spent, and still runs"
  for (limit, expected) in [(0, 5000000), (7000000, 7000000)] do
    let comparing := retry.comparing limit
    unless comparing.maxHeartbeats == expected && (← runs comparing) do
      throwError "the comparison under {comparing.maxHeartbeats} heartbeats does not run"

/-! ## The limit by size -/

-- 800 thousand a node and 4,000 thousand a declaration, at most 4,000,000 thousand.
example : allowance 2000 0 = 1600000000 := by decide
example : allowance 2000 150 = 2200000000 := by decide
example : allowance 5000 0 = maxAllowance := by decide

/-- The limit of a recording with `nodes` nodes in `declarations` declarations when a step has
300,000 thousand, and the steps of its first kernel check under the ceiling `ceiling`, all in
thousands. -/
def limits (nodes : Nat) (most? : Option Nat) (declarations : Nat := 0)
    (ceiling : Nat := ({} : Arguments).kernelHeartbeats) : TermElabM (Nat × Nat) := do
  let context : Context :=
    { fileName := "", fileMap := .ofString "", options := maxHeartbeats.set {} ceiling
      maxHeartbeats := 300000000, most? }
  let context := context.forSize nodes declarations
  let (steps, _) ← context.run (← getEnv) (α := Nat) do
    return kernelStepLimit (← IO.getNumHeartbeats) (← readThe Core.Context)
  return (context.maxHeartbeats / 1000, (steps + 500) / 1000 * 1000)

-- A check has a sixth of the limit, and at most the ceiling, by default the 200,000 of Lean.
/-- info: [(300000, 50000), (800000, 133000), (1600000, 200000), (3200000, 200000), (4000000,
200000)] -/
#guard_msgs in
run_elab do logInfo m!"{← [100, 1000, 2000, 4000, 7000].mapM (limits · (some maxAllowance))}"

-- A larger ceiling, none, and a smaller one.
/-- info: [(4000000, 500000), (4000000, 667000), (300000, 20000)] -/
#guard_msgs in
run_elab do
  logInfo m!"{[← limits 7000 (some maxAllowance) (ceiling := 500000),
    ← limits 7000 (some maxAllowance) (ceiling := 0),
    ← limits 100 (some maxAllowance) (ceiling := 20000)]}"

#guard (parseArguments ["--kernel-heartbeats", "500000", "M"] {}).map (·.kernelHeartbeats) ==
  some 500000

-- The kernel has its limit in 64 bits. A thousand times 2 ^ 61 is 0 there, which is no limit, so such a
-- ceiling is no argument. The largest one is below 2 ^ 64.
#guard (1000 * 2 ^ 61).toUSize == 0
#guard (parseArguments ["--kernel-heartbeats", toString (2 ^ 61), "M"] {}).isNone
#guard (parseArguments ["--kernel-heartbeats", toString (largestCeiling + 1), "M"] {}).isNone
#guard (parseArguments ["--kernel-heartbeats", toString largestCeiling, "M"] {}).any
  fun parsed => (1000 * parsed.kernelHeartbeats).toUSize.toNat == 1000 * largestCeiling

-- The initializers of closed terms are small: 400 nodes in 120 declarations, 1,756 in 198.
/-- info: [(800000, 133000), (2196800, 200000)] -/
#guard_msgs in
run_elab do
  logInfo m!"{[← limits 400 (some maxAllowance) 120, ← limits 1756 (some maxAllowance) 198]}"

-- A caller that sets no `most?` keeps its limit, and one with less left of its budget gets no more than that.
/-- info: [(300000, 50000), (2000000, 200000)] -/
#guard_msgs in
run_elab do logInfo m!"{[← limits 5000 none, ← limits 5000 (some 2000000000)]}"

/-! ## Claims that are not tried -/

/-- Runs `action` as an attempt at the optional claim `claim`, when `spent` thousand heartbeats of the limit,
`limit` thousand (0: none), are spent before it. Logs whether it succeeds, and what the verdict then says of the
claim. -/
def attemptAfter (limit spent : Nat) (action : TermElabM Unit) : TermElabM Unit := do
  let start ← IO.getNumHeartbeats
  IO.addHeartbeats (1000 * spent)
  let context (c : Core.Context) := { c with initHeartbeats := start, maxHeartbeats := 1000 * limit }
  let succeeds ← withTheReader Core.Context context do
    try action; return true
    catch error => claimFails `claim error; return false
  let thread ← IO.getTID
  let stops ← stoppedClaims.modifyGet fun all => (all.getD thread #[], all.erase thread)
  logInfo ("\n".intercalate (toString succeeds :: stops.toList.map fun (name, reason) => s!"{name}: {reason}"))

-- An attempt with an estimate of its cost.
/-- info: true -/
#guard_msgs in
run_elab attemptAfter 1000 500 (needHeartbeats 400000)

/--
info: false
claim: not tried: about 600 thousand heartbeats are needed, and 499 thousand are left of the limit
-/
#guard_msgs in
run_elab attemptAfter 1000 500 (needHeartbeats 600000)

/-- info: true -/
#guard_msgs in
run_elab attemptAfter 0 500 (needHeartbeats 600000)

/-- An attempt with half of what is left. -/
def withHalf : TermElabM Unit := do
  let context ← readThe Core.Context
  let left := context.maxHeartbeats - ((← IO.getNumHeartbeats) - context.initHeartbeats)
  let (bounded, enough) ← halfOfRest
  unless (bounded context).maxHeartbeats ≤ left / 2 do throwError "more than half of {left}"
  enough

/-- info: true -/
#guard_msgs in
run_elab attemptAfter 1000 400 withHalf

/--
info: false
claim: not tried: 600 thousand of the 1000 thousand heartbeats of the limit are spent, more than half
-/
#guard_msgs in
run_elab attemptAfter 1000 600 withHalf

-- The call route gives its reason as a text. An error made from the text of a limit counts as one too.
/--
info: false
claim: the call route rejects f: `counted`: (kernel) deterministic timeout after 1 thousand steps, the
most for one check (the option maxHeartbeats)
-/
#guard_msgs in
run_elab attemptAfter 0 0 do
  let .error rejection ← (inPhase "G" <| withOptions (maxHeartbeats.set · 1) (check 2000 2000)).run
    | return
  throwError "the call route rejects f: {rejection.reason}"

-- A claim that is not one for the function was not stopped.
/-- info: false -/
#guard_msgs in
run_elab attemptAfter 0 0 (throwError "f reads no once cell")

/-! ## Further attempts -/

/-- The further attempts after a recording of `declarations` declarations with the limit `limit`. -/
def next (stopped : Bool) (limit declarations : Nat) (cut : Bool) : List Nat :=
  furtherAttempts stopped 600000000 { limit, kept := Once.maxLinkedDeclarations, declarations, cut }

-- The recording had 300,000 thousand: again with 600,000 thousand, then without the initializers when it has some.
example : next true 300000000 40 false = [Once.maxLinkedDeclarations, 0] := by decide
example : next true 300000000 400 true = [Once.maxLinkedDeclarations] := by decide
-- It had 600,000 thousand or more: only without the initializers.
example : next true 600000000 40 false = [0] := by decide
example : next true 4000000000 400 true = [] := by decide
-- No limit stopped it: without the initializers when it has more than 96 declarations with them.
example : next false 300000000 97 false = [0] := by decide
example : next false 300000000 96 false = [] := by decide
example : next false 300000000 97 true = [] := by decide
-- The recording with them failed, or there was nothing to record.
example : next false 0 0 false = [0] := by decide
example : furtherAttempts false 600000000 {} = [] := by decide
-- A timeout before anything was recorded: once more without the initializers, not twice.
example : furtherAttempts true 600000000 {} = [0] := by decide

/-- Whether a further decision can improve a certificate of a recording that keeps the initializers
up to `kept` declarations, and that leaves them out when `cut`. -/
def improves (kept : Nat) (cut : Bool) : Bool := { kept, cut : Recorded }.improvable

-- The first linked decision had the smaller limit of heartbeats, with and without the initializers.
example : [false, true].map (improves Once.maxDeclarations) = [true, true] := by decide
-- The retry of a publication had the larger one, so only a recording without them can improve.
example : [false, true].map (improves publicationDeclarations) = [false, true] := by decide
-- The largest recording cannot, and neither can one with no room for initializers, or none at all.
example : [Once.maxLinkedDeclarations, 0].map (improves · true) = [false, false] := by decide
example : ({} : Recorded).improvable = false := by decide

/-- Whether certify tries again after the counted pass ended with `action` in `phase`. -/
def triesAgain (phase : String) (action : TermElabM Unit) : TermElabM Bool := do
  let .error why ← (inPhase phase action).run | return false
  return countedStopped #[{ pass := "counted", phase, reason := why.reason, timedOut := why.timedOut }]

-- A timeout in the evaluation of the recording counts as one in a later check does, and a wrong proof does not.
/-- info: [true, true, false] -/
#guard_msgs in
run_elab do
  let tight := withOptions (maxHeartbeats.set · 1) (check 2000 2000)
  logInfo m!"{[← triesAgain "K (kernel evaluation)" tight, ← triesAgain "G (counted route)" tight,
    ← triesAgain "G (counted route)" (check 3 4)]}"

-- The attempts are for the counted pass: a timeout of the pass `applied` alone gives none.
#guard !countedStopped #[{ pass := "applied", phase := "G", reason := "", timedOut := true }]

/-- What certify reports when a limit stopped the counted pass on the check `count 2000 = value`,
the recording had `limit` heartbeats, and a limit stops the further attempts that keep `stopped`:
for each attempt its name, whether a limit stopped it, and the first line of its reason up to the
steps of the check. -/
def attempts (value : Nat) (stopped : List Nat) (limit : Nat := 300000000) (tight : Bool := true)
    (declarations : Nat := 96) : TermElabM Unit := do
  let pass (tight : Bool) : TermElabM (Except Rejection Unit) :=
    (inPhase "G (counted route)" do
      if tight then withOptions (maxHeartbeats.set · 1) (check 2000 value)
      else check 2000 value).run
  let .error first ← pass tight | throwError "the first attempt succeeds"
  let recorded := { limit, kept := Once.maxLinkedDeclarations, declarations }
  match ← tryFurther 600000000 recorded (passReasons "counted" first)
      fun kept => pass (stopped.contains kept) with
  | .ok () => logInfo "ok"
  | .error reasons =>
    let lines := reasons.toList.map fun pass =>
      let reason := (pass.reason.splitOn "\n").headD ""
      s!"{pass.pass}, timed out {pass.timedOut}: {(reason.splitOn " after ").headD ""}"
    logInfo m!"{"\n".intercalate lines}"

-- A timeout, another one, and then a wrong proof: the report has all three.
/--
info: counted, timed out true: `counted`: (kernel) deterministic timeout
counted (again), timed out true: `counted`: (kernel) deterministic timeout
counted (without the initializers of closed terms), timed out false: (kernel) declaration type
mismatch, 'counted' has type
-/
#guard_msgs in
run_elab attempts 2001 [Once.maxLinkedDeclarations]

-- A wrong proof on a recording of at most 96 declarations ends the attempts.
/--
info: counted, timed out true: `counted`: (kernel) deterministic timeout
counted (again), timed out false: (kernel) declaration type mismatch, 'counted' has type
-/
#guard_msgs in
run_elab attempts 2001 []

-- A larger recording can fail because of its initializers, so the attempt without them follows.
/--
info: counted, timed out true: `counted`: (kernel) deterministic timeout
counted (again), timed out false: (kernel) declaration type mismatch, 'counted' has type
counted (without the initializers of closed terms), timed out false: (kernel) declaration type
mismatch, 'counted' has type
-/
#guard_msgs in
run_elab attempts 2001 [] (declarations := 150)

/-- The attempt that succeeds after a timeout when only the recording without the initializers can:
the same recording again ends for an ordinary reason. -/
def onlyWithout (declarations : Nat) : Option Nat :=
  let ended (timedOut : Bool) : Rejection := { phase := "G", reason := "", timedOut }
  let recorded := { limit := 300000000, kept := Once.maxLinkedDeclarations, declarations }
  let result := Id.run <| tryFurther 600000000 recorded (passReasons "counted" (ended true))
    fun kept => if kept == 0 then .ok kept else .error (ended false)
  result.toOption

#guard onlyWithout 150 == some 0
#guard onlyWithout 96 == none

-- The recording had 600,000 thousand already: only the attempt without the initializers is left.
/--
info: counted, timed out true: `counted`: (kernel) deterministic timeout
counted (without the initializers of closed terms), timed out true: `counted`: (kernel)
deterministic timeout
-/
#guard_msgs in
run_elab attempts 2000 [0] 600000000

/-- info: ok -/
#guard_msgs in
run_elab attempts 2000 []

-- A wrong proof on a recording with many initializers: one attempt without them, and both reasons.
/--
info: counted, timed out false: (kernel) declaration type mismatch, 'counted' has type
counted (without the initializers of closed terms), timed out true: `counted`: (kernel)
deterministic timeout
-/
#guard_msgs in
run_elab attempts 2001 [0] (tight := false) (declarations := 150)

-- On a smaller recording the wrong proof stays the only reason.
/-- info: counted, timed out false: (kernel) declaration type mismatch, 'counted' has type -/
#guard_msgs in
run_elab attempts 2001 [] (tight := false)

end CertiLeanTest.Certify.LimitVerdict
