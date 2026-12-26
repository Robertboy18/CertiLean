/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify

/-!
# The check of `evaluation_eq` made once from an environment

In one call (`reusingChecks`) `checkEvaluation` checks `f.certified.evaluation_eq` in the kernel once
per environment, recording, configuration and options (`checkOnce`): a decision that restores an
environment (`restoreReusingChecks`) and reaches the check again under the same configuration and
options takes the environment that the kernel's check gave from that environment and checks nothing,
at 0 heartbeats. `evaluation_checks inc` checks `evaluation_eq` of `inc` under `Config.lp64` from the
environment after its recording, then from that environment restored, then under
`Config.lp64InlineClosure` from it, then under `Config.lp64` from it with one more declaration,
then from it under another option (`pp.all`) twice, then twice at `maxHeartbeats 1`, where the
kernel's heartbeat limit rejects it (`limited`: any other error fails the test); only the second check and the second under `pp.all` are an earlier one again,
and the second at `maxHeartbeats 1` is rejected again.

`reuse_checks` runs `checkOnce` on `value_eq : big n = value` and tells a check that ran from one
that was kept by the trace of a kept one: a check runs again in another namespace, at another
type, term or option, under `debug.skipKernelTC = true` (which is never kept, so the second such
check runs too), and when the kernel rejected it (`wrong`, which the interpreter evaluates to another
value than the kernel, rejected again); a check under `debug.skipKernelTC = true` admits the false
equation, and the check after it with the kernel on rejects it. A kept check gives the declarations
of the first one, and a check of another term under the same names runs and gives its own. A kept
check never lowers `recordingConstGen`.
`evaluation_stages firstNil` decides `firstNil` before the passes (`.old`), which rejects it and
marks the pass `fieldMembers` (`FieldMembersPass`), then at the passes (`.passes`) from the
environment before `.old` restored, as `certified_decide` does (`checkedTotals`): the passes certify
it with the check of `.old`. At the passes from that environment with one more declaration they
check it again.

`calls` makes the same check in one call, in a call on another thread while the first one runs, in a
later call and outside of any call. The checks of a call are its own: the nine of the other thread do
not push out the check of the first call, and none of the others reuses it.
-/

namespace CertiLeanTest.Certify.EvaluationReuse

open Lean Elab Command Term CertiLean.EndToEnd CertiLean.Tactic CertiLean.Tactic.Certify

/-- The result of `action`, or its rejection as an error. -/
def decided {α : Type} (action : DecisionM α) : TermElabM α := do
  match ← action.run with
  | .ok a => return a
  | .error e => throwError "{e.phase}: {e.reason}"

/-- The kernel's heartbeats of the check of `evaluation_eq` among `heartbeats`, as `0` or `> 0`. -/
def evaluationHeartbeats (heartbeats : Array (String × Nat)) : TermElabM String := do
  let some n := heartbeats.findSome? fun (step, n) =>
      if step == "evaluation_eq" then some n else none
    | throwError "no check of evaluation_eq"
  return if n == 0 then "0" else "> 0"

/-- Add the definition `name : Nat := 0`, so that the environment is another one. -/
def addMarker (name : Name) : CoreM Unit :=
  addDecl <| .defnDecl {
    name, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0
    hints := .abbrev, safety := .safe }

/-- `rejected at the kernel's limit` for the rejection of `evaluation_eq` in K by the kernel's
heartbeat limit (`Kernel.Exception.deterministicTimeout`), any other error again. -/
def limited (error : Exception) : TermElabM String := do
  let message ← error.toMessageData.toString
  let limit ← (Kernel.Exception.deterministicTimeout.toMessageData {}).toString
  unless message.startsWith "K (kernel evaluation): " && (message.splitOn limit).length > 1 do
    throw error
  return "rejected at the kernel's limit"

/-- The heartbeats of the checks of `evaluation_eq` of `f`: from the environment after its
recording under `Config.lp64`, from it again, from it under `Config.lp64InlineClosure`, and from it
with one more declaration under `Config.lp64`. -/
elab "evaluation_checks " id:ident : command => liftTermElabM <| reusingChecks do
  let f ← realizeGlobalConstNoOverload id
  let (_, recording, _) ← decided (prepareDeclaration f)
  let f := codeName (← getEnv) f
  let ns := certileanNamespace (← getEnv) f
  let ready ← saveState
  let check (inline : Bool) : TermElabM String := do
    let cfg := if inline then Config.lp64InlineClosure else Config.lp64
    let (_, _, _, _, heartbeats) ←
      decided (checkEvaluation (← IO.mkRef (0, #[])) f ns inline (evaluate cfg recording))
    evaluationHeartbeats heartbeats
  let first ← check false
  restoreReusingChecks ready
  let again ← check false
  restoreReusingChecks ready
  let configuration ← check true
  restoreReusingChecks ready
  addMarker (ns ++ `marker)
  let environment ← check false
  restoreReusingChecks ready
  let option ← withOptions (pp.all.set · true) (check false)
  restoreReusingChecks ready
  let optionAgain ← withOptions (pp.all.set · true) (check false)
  restoreReusingChecks ready
  let tight (x : TermElabM String) : TermElabM String :=
    withOptions (maxHeartbeats.set · 1) <| tryCatchRuntimeEx x limited
  let rejected ← tight (check false)
  restoreReusingChecks ready
  let rejectedAgain ← tight (check false)
  restoreReusingChecks ready
  logInfo m!"evaluation_eq: {first}, again {again}, under another configuration \
    {configuration}, from another environment {environment}, under another option {option}, \
    again {optionAgain}, at maxHeartbeats 1 {rejected}, again {rejectedAgain}"

/-- The heartbeats of the check of `evaluation_eq` of `f` at the passes after the decision before
them (`.old`) rejected it: from the environment of that decision, and from it with one more
declaration. -/
elab "evaluation_stages " id:ident : command => liftTermElabM <| reusingChecks do
  let f ← realizeGlobalConstNoOverload id
  let (_, _, certify) ← decided (prepareDeclaration f)
  let ready ← saveState
  let seen : Verdict.Last.Seen ← IO.mkRef []
  if let .ok _ ← (certify (.old seen)).run then
    throwError "the decision before the passes certifies {f}"
  unless (← seen.get).any (·.holds) do throwError "no pass is marked"
  restoreReusingChecks ready
  let passes ← evaluationHeartbeats (← decided (certify (.passes seen))).kernelHeartbeats
  restoreReusingChecks ready
  addMarker (certileanNamespace (← getEnv) (codeName (← getEnv) f) ++ `marker)
  let environment ← evaluationHeartbeats (← decided (certify (.passes seen))).kernelHeartbeats
  restoreReusingChecks ready
  logInfo m!"evaluation_eq at the passes: {passes}, from another environment {environment}"

/-- A scalar body. -/
def inc (x : UInt8) : UInt8 := x + 1

/--
info: evaluation_eq: > 0, again 0, under another configuration > 0, from another environment > 0, under another option > 0, again 0, at maxHeartbeats 1 rejected at the kernel's limit, again rejected at the kernel's limit
-/
#guard_msgs in
evaluation_checks inc

/-- Whether a list is empty, compiled apart from its callers. -/
@[noinline] def isNil (l : List Nat) : Bool :=
  match l with
  | [] => true
  | _ :: _ => false

/-- Whether the first component of a pair is empty: the member `isNil` at a field, certified at
the pass `fieldMembers` (`FieldMembersPass`). -/
def firstNil (p : List Nat × List Nat) : Bool := isNil p.1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isNil

/-- info: evaluation_eq at the passes: 0, from another environment > 0 -/
#guard_msgs in
evaluation_stages firstNil

/-- `n`, by recursion. -/
def big : Nat → Nat
  | 0 => 0
  | n + 1 => big n + 1

/-- 5, which the interpreter runs for `wrong`. -/
def wrongCode : Nat := 5

/-- 4 in the kernel and 5 in the interpreter, so that the kernel rejects its quoted value. -/
@[implemented_by wrongCode] def wrong : Nat := 4

/-- `checkOnce` of `ns.value_eq : term = ns.value`, with `ns.value : type`: `kept` if it set the
environment of an earlier check (its trace), `run` if it checked, `rejected` if the kernel rejected
the equation; and the value of `ns.value` after it. -/
def reuse (ns : Name) (term : Expr) (type : Expr := mkConst ``Nat) :
    TermElabM (String × Option Expr) := do
  let saved ← getTraceState
  let outcome ← tryCatchRuntimeEx (do
      withOptions (·.setBool `trace.CertiLean.kernel true) do
        discard <| checkOnce (ns ++ `value) (ns ++ `value_eq) type term "A test value."
      let traces ← (← getTraceState).traces.toList.mapM (·.msg.toString)
      return if traces.any fun text => (text.splitOn "is the check made from").length > 1 then "kept"
        else "run")
    fun error => do
      let message ← error.toMessageData.toString
      unless (message.splitOn "the kernel rejected").length > 1 do throw error
      return "rejected"
  setTraceState saved
  let env ← getEnv
  return (outcome, do guard (env.contains (ns ++ `value_eq)); (← env.find? (ns ++ `value)).value?)

/-- The outcomes of `reuse` from one environment, restored before each: `big 4` twice; in another
namespace; at another type; under another option twice; under `debug.skipKernelTC = true` twice;
`wrong` twice; `wrong` under `debug.skipKernelTC = true` and then with the kernel on; and whether a
kept check keeps a `recordingConstGen` raised before it. -/
elab "reuse_checks" : command => liftTermElabM <| reusingChecks do
  let ready ← saveState
  let four := mkApp (mkConst ``big) (mkNatLit 4)
  let skip (x : TermElabM (String × Option Expr)) := withOptions (debug.skipKernelTC.set · true) x
  let other (x : TermElabM (String × Option Expr)) := withOptions (pp.all.set · true) x
  let mut out := #[]
  for (what, x) in [("first", reuse `a four), ("again", reuse `a four),
      ("another namespace", reuse `b four),
      ("another type", reuse `a four (mkApp2 (mkConst ``id [2]) (mkSort 1) (mkConst ``Nat))),
      ("another option", other (reuse `a four)), ("again", other (reuse `a four)),
      ("skipKernelTC", skip (reuse `e four)), ("again", skip (reuse `e four)),
      ("false", reuse `f (mkConst ``wrong)), ("again", reuse `f (mkConst ``wrong)),
      ("false under skipKernelTC", skip (reuse `g (mkConst ``wrong))),
      ("then with the kernel", reuse `g (mkConst ``wrong))] do
    out := out.push s!"{what} {(← x).1}"
    restoreReusingChecks ready
  -- A restore raises `recordingConstGen` of the saved environment to the current one.
  let raised := (← getEnv).constGen + 1
  setEnv ((← getEnv).raiseRecordingConstGen raised)
  restoreReusingChecks ready
  let (reused, _) ← reuse `a four
  let counter := if (← getEnv).recordingConstGen ≥ raised then "kept" else "lowered"
  restoreReusingChecks ready
  logInfo m!"{", ".intercalate out.toList}; with a raised counter {reused}, the counter {counter}"

/--
info: first run, again kept, another namespace run, another type run, another option run, again kept, skipKernelTC run, again run, false rejected, again rejected, false under skipKernelTC run, then with the kernel rejected; with a raised counter kept, the counter kept
-/
#guard_msgs in
reuse_checks

/-- From one environment, `big 4` checked as `h.value_eq`, `big 5` under the same names, and each
again: the outcomes, with the value of `h.value` after each. -/
elab "reuse_terms" : command => liftTermElabM <| reusingChecks do
  let ready ← saveState
  let mut out := #[]
  for n in [4, 5, 4, 5] do
    let (outcome, value?) ← reuse `h (mkApp (mkConst ``big) (mkNatLit n))
    out := out.push m!"big {n}: {outcome}, {value?}"
    restoreReusingChecks ready
  logInfo (.joinSep out.toList "; ")

/-- info: big 4: run, 4; big 5: run, 5; big 4: kept, 4; big 5: kept, 5 -/
#guard_msgs in
reuse_terms

/-- The outcomes of the check of `big 4` from one environment: twice in one call, between them in a
call on another thread that also checks `big 5` to `big 12`, then in a later call, and twice outside
of a call. -/
elab "calls" : command => liftTermElabM do
  let ready ← saveState
  let check (n : Nat) : TermElabM String := do
    let (outcome, _) ← reuse `t (mkApp (mkConst ``big) (mkNatLit n))
    restoreReusingChecks ready
    return outcome
  let (one, other) ← reusingChecks do
    let first ← check 4
    let checks : CoreM (List String) := (reusingChecks ((List.range' 4 9).mapM check)).run'.run'
    let task ← IO.asTask (prio := .dedicated) <|
      checks.toIO (← readThe Core.Context) (← getThe Core.State)
    let (other, _) ← IO.ofExcept task.get
    return ([first, ← check 4], other)
  let later ← reusingChecks (check 4)
  let outside := [← check 4, ← check 4]
  let text := ", ".intercalate
  logInfo m!"one call: {text one}; on another thread: {text other}; a later call: {later}; \
    outside: {text outside}"

/--
info: one call: run, kept; on another thread: run, run, run, run, run, run, run, run, run; a later call: run; outside: run, run
-/
#guard_msgs in
calls

/-- A proposed result is checked against the term even when the interpreter would
have given the right result. A failure cannot supply a later cache hit. -/
elab "proposed_values" : command => liftTermElabM <| reusingChecks do
  let ready ← saveState
  let term := mkApp (mkConst ``big) (mkNatLit 4)
  let check (n : Nat) := checkOnceUsing (fun _ => return .ok (mkNatLit n))
    `proposed `proposed_eq (mkConst ``Nat) term "A proposed result."
  try
    discard <| check 5
    throwError "accepted the wrong candidate"
  catch e =>
    unless (← e.toMessageData.toString).startsWith "kernel_eval: the kernel rejected" do
      throw e
  restoreReusingChecks ready
  discard <| check 4
  let some (.defnInfo info) := (← getEnv).find? `proposed | throwError "missing value"
  unless info.value == mkNatLit 4 && (← getEnv).contains `proposed_eq do
    throwError "missing checked equation"
  restoreReusingChecks ready

proposed_values

end CertiLeanTest.Certify.EvaluationReuse
