/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Declarations checked once from the same constants

In one call (`reusingChecks`) the kernel checks a declaration once per constants and options (`checkedOnce`),
and evaluates the pipeline on a recording once (`checkOnce`), for both configurations (`checkEvaluation`): a
decision that restores a state and reaches the check again takes the environment that the kernel's check gave
before and checks nothing, at 0 heartbeats.

`evaluation_checks inc` runs the step on `inc` under `Config.lp64` from the environment after its recording:
twice at `maxHeartbeats 1`, where the kernel's heartbeat limit rejects it (`limited`: any other error fails the
test) and nothing is kept, then without that limit, then from that state restored, then from it after Lean's
compiler has written its cache into the environment, then under `Config.lp64InlineClosure`, then under
`Config.lp64` with one more declaration, then under another option (`pp.all`) twice, then at `maxHeartbeats 1`
again. The kernel evaluates again only for the new declaration and the first time under `pp.all`. A limit is no
part of what is compared, so the last check takes the first one that succeeded.

The same equations check four groups of functions. Removing the last function
must be rejected even when earlier groups have already passed.

`reuse_checks` runs `checkOnce` on `value_eq : big n = value` and tells a check that ran from one
that was kept by the trace of a kept one: a check runs again in another namespace, at another
type, term or option other than a limit, under `debug.skipKernelTC = true` (which is never kept, so the second such
check runs too), and when the kernel rejected it (`wrong`, which the interpreter evaluates to another
value than the kernel, rejected again); a check under `debug.skipKernelTC = true` admits the false
equation, and the check after it with the kernel on rejects it. A kept check gives the declarations
of the first one, and a check of another term under the same names runs and gives its own. A kept
check never lowers `recordingConstGen`.

`reuse_declarations` adds a definition and a theorem about it, each time from the same environment. The same two
are kept, also under other limits, with the docstring and the mark `noncomputable` that `addDefinition` gives. After
a definition of another value under the same name the same theorem is checked again, and so is everything under
`debug.skipKernelTC = true`. A false theorem is rejected each time, after a kept definition too.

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

/-- The kernel's heartbeats of the step `evaluation_eq` among `heartbeats`, as `0` or `> 0`. The theorem that
gives the evaluation under the configuration takes at most one thousand, which counts as `0`. -/
def evaluationHeartbeats (heartbeats : Array (String × Nat)) : TermElabM String := do
  let some n := heartbeats.findSome? fun (step, n) =>
      if step == "evaluation_eq" then some n else none
    | throwError "no check of evaluation_eq"
  return if n ≤ 1 then "0" else "> 0"

/-- Add the definition `name : Nat := 0`, so that the environment has another constant. -/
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

/-- The heartbeats of the step `evaluation_eq` of `f`, each from the environment after its recording (see
the module docstring). -/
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
  let tight (x : TermElabM String) : TermElabM String :=
    withOptions (maxHeartbeats.set · 1) <| tryCatchRuntimeEx x limited
  let rejected ← tight (check false)
  ready.restore
  let rejectedAgain ← tight (check false)
  ready.restore
  let first ← check false
  ready.restore
  let again ← check false
  ready.restore
  let restored ← getEnv
  discard <| Compiler.LCNF.getOtherDeclMonoType ``List.rotateLeft
  let written ← getEnv
  if unsafe ptrEq restored written then throwError "the compiler has written nothing"
  let cache ← check false
  ready.restore
  let configuration ← check true
  ready.restore
  addMarker (ns ++ `marker)
  let environment ← check false
  ready.restore
  let option ← withOptions (pp.all.set · true) (check false)
  ready.restore
  let optionAgain ← withOptions (pp.all.set · true) (check false)
  ready.restore
  let limit ← tight (check false)
  ready.restore
  -- Force the large-record proof on the same small input. These stages must
  -- reject a missing part of the proposed result with the other parts intact.
  let .ok e := evaluate Config.lp64 recording | throwError "evaluation failed for {f}"
  let cfg := Lean.mkConst ``Config.lp64
  let record := Lean.mkConst (ns ++ `record)
  let name := ns ++ `evaluation
  let equation := ns ++ `evaluation_eq
  let phases := fun (result : Evaluation) =>
    checkPhases cfg record (toExpr result) name equation equation "A checked evaluation."
  for (phase, bad) in [(`definitions, { e with definitions := [] }),
      (`emitted, { e with unit := { items := [] } }),
      (`lowered, { e with lowered := { e.lowered with definitions := [] } })] do
    try
      discard <| phases bad
      throwError "accepted an incomplete evaluation"
    catch error =>
      unless (← error.toMessageData.toString).contains (equation ++ phase).toString do throw error
    ready.restore
  discard <| phases e
  for phase in evaluationParts do
    unless certificateOwner? (equation ++ phase) == some f do
      throwError "missing certificate owner for {phase}"
  -- Force the partition on a small input. The check of an incomplete
  -- last group must fail, even after the earlier groups have passed.
  let label := ns ++ `groundEvaluation_eq
  let groups := label ++ `definitions
  let whole := (← getConstInfo (equation ++ `definitions)).type
  let some (sort, lhs, rhs) := whole.eq?
    | throwError "missing the equation for the definitions"
  let checkGroups := checkDefinitionGroups groups "The lowered functions." 2 e.definitions.length
  let saved ← Before.now
  let shorter := mkApp rhs.appFn! (toExpr e.definitions.dropLast)
  let rejectedTail ← try
      discard <| checkGroups (mkApp3 (mkConst ``Eq [1]) sort lhs shorter)
      pure false
    catch error =>
      unless (← error.toMessageData.toString).contains groups.toString do throw error
      pure true
  saved.restore
  unless rejectedTail do throwError "accepted a missing function"
  discard <| checkGroups whole
  let names ← evaluationPartNames label
  for i in [:6] do
    let group := Name.num groups i
    unless names.contains group && certificateOwner? group == some f &&
        certificateOwner? (.num (equation ++ `definitions) i) == some f do
      throwError "unrecognized definitions proof {group}"
  for unrelated in [groups ++ `helper, label ++ `user, .num (equation ++ `resolved) 0] do
    unless (certificateOwner? unrelated).isNone do throwError "claimed {unrelated}"
  discard <| addTheorem (ns ++ `valid) (mkApp3 (mkConst ``Evaluation.Valid) cfg record (mkConst name))
    (mkApp4 (mkConst ``evaluate_valid) cfg record (mkConst name)
      (mkApp4 (mkConst ``evaluate_of_inKernel) cfg record (mkConst name) (mkConst equation)))
    "The staged equation supplies the ordinary evaluation certificate."
  ready.restore
  logInfo m!"evaluation_eq: at maxHeartbeats 1 {rejected}, again {rejectedAgain}, without that limit {first}, \
    again {again}, after a write of the compiler {cache}, under another configuration {configuration}, with \
    another constant {environment}, under another option {option}, again {optionAgain}, at maxHeartbeats 1 {limit}"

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
  ready.restore
  let passes ← evaluationHeartbeats (← decided (certify (.passes seen))).kernelHeartbeats
  ready.restore
  addMarker (certileanNamespace (← getEnv) (codeName (← getEnv) f) ++ `marker)
  let environment ← evaluationHeartbeats (← decided (certify (.passes seen))).kernelHeartbeats
  ready.restore
  logInfo m!"evaluation_eq at the passes: {passes}, with another constant {environment}"

/-- A scalar body. -/
def inc (x : UInt8) : UInt8 := x + 1

/--
info: evaluation_eq: at maxHeartbeats 1 rejected at the kernel's limit, again rejected at the kernel's limit, without that limit > 0, again 0, after a write of the compiler 0, under another configuration 0, with another constant > 0, under another option > 0, again 0, at maxHeartbeats 1 0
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

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isNil

/-- info: evaluation_eq at the passes: 0, with another constant > 0 -/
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

/-- `kept` if `step` set the environment of an earlier check (its trace), `run` if it checked, `rejected` if
the kernel rejected it. -/
def outcome (step : TermElabM Unit) : TermElabM String := do
  let saved ← getTraceState
  let outcome ← tryCatchRuntimeEx (do
      withOptions (·.setBool `trace.CertiLean.kernel true) step
      let traces ← (← getTraceState).traces.toList.mapM (·.msg.toString)
      return if traces.any fun text => (text.splitOn "is the check made from").length > 1 then "kept"
        else "run")
    fun error => do
      let message ← error.toMessageData.toString
      unless ["the kernel rejected", "(kernel) declaration type mismatch"].any fun text =>
          (message.splitOn text).length > 1 do throw error
      return "rejected"
  setTraceState saved
  return outcome

/-- The `outcome` of `checkOnce` of `ns.value_eq : term = ns.value`, with `ns.value : type`, and the value of
`ns.value` after it. -/
def reuse (ns : Name) (term : Expr) (type : Expr := mkConst ``Nat) :
    TermElabM (String × Option Expr) := do
  let result ← outcome <| discard <|
    checkOnce (ns ++ `value) (ns ++ `value_eq) type term "A test value."
  let env ← getEnv
  return (result, do guard (env.contains (ns ++ `value_eq)); (← env.find? (ns ++ `value)).value?)

/-- From one environment, the definition `d.four : Nat := value` and then the theorem `d.four = right`: the
outcome of each, and `unmarked` when the definition lacks its docstring or its mark. -/
def declared (value : Expr) (right : Nat := 4) : TermElabM String := do
  let defined ← outcome <| addDefinition `d.four (mkConst ``Nat) value "A test definition."
  let env ← getEnv
  let marked := isNoncomputable env `d.four && (← findDocString? env `d.four).isSome
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `d.four) (mkNatLit right)
  let proof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit right)
  let proved ← outcome <| discard <| addTheorem `d.four_eq type proof "A test theorem."
  return s!"{defined}{if marked then "" else " unmarked"} and {proved}"

/-- The outcomes of `reuse` from one environment, restored before each: `big 4` twice; under other limits; in
another namespace; at another type; under another option twice; under `debug.skipKernelTC = true` twice;
`wrong` twice; `wrong` under `debug.skipKernelTC = true` and then with the kernel on; and whether a
kept check keeps a `recordingConstGen` raised before it. -/
elab "reuse_checks" : command => liftTermElabM <| reusingChecks do
  let ready ← saveState
  let four := mkApp (mkConst ``big) (mkNatLit 4)
  let skip (x : TermElabM (String × Option Expr)) := withOptions (debug.skipKernelTC.set · true) x
  let other (x : TermElabM (String × Option Expr)) := withOptions (pp.all.set · true) x
  let limits (x : TermElabM (String × Option Expr)) := withOptions (fun options =>
    certified.sharedHeartbeats.set (certified.checkHeartbeats.set (maxHeartbeats.set options 7) true) true) x
  let mut out := #[]
  for (what, x) in [("first", reuse `a four), ("again", reuse `a four),
      ("other limits", limits (reuse `a four)), ("another namespace", reuse `b four),
      ("another type", reuse `a four (mkApp2 (mkConst ``id [2]) (mkSort 1) (mkConst ``Nat))),
      ("another option", other (reuse `a four)), ("again", other (reuse `a four)),
      ("skipKernelTC", skip (reuse `e four)), ("again", skip (reuse `e four)),
      ("false", reuse `f (mkConst ``wrong)), ("again", reuse `f (mkConst ``wrong)),
      ("false under skipKernelTC", skip (reuse `g (mkConst ``wrong))),
      ("then with the kernel", reuse `g (mkConst ``wrong))] do
    out := out.push s!"{what} {(← x).1}"
    ready.restore
  -- A restore raises `recordingConstGen` of the saved environment to the current one.
  let raised := (← getEnv).constGen + 1
  setEnv ((← getEnv).raiseRecordingConstGen raised)
  ready.restore
  let (reused, _) ← reuse `a four
  let counter := if (← getEnv).recordingConstGen ≥ raised then "kept" else "lowered"
  ready.restore
  logInfo m!"{", ".intercalate out.toList}; with a raised counter {reused}, the counter {counter}"

/--
info: first run, again kept, other limits kept, another namespace run, another type run, another option run, again kept, skipKernelTC run, again run, false rejected, again rejected, false under skipKernelTC run, then with the kernel rejected; with a raised counter kept, the counter kept
-/
#guard_msgs in
reuse_checks

/-- The outcomes of `declared` from one environment, restored before each (see the module docstring). -/
elab "reuse_declarations" : command => liftTermElabM <| reusingChecks do
  let ready ← saveState
  let four := mkApp (mkConst ``big) (mkNatLit 4)
  let mut out := #[]
  for (what, x) in [("first", declared four), ("again", declared four),
      ("under other limits", withOptions (maxHeartbeats.set · 7) (declared four)),
      ("another value", declared (mkNatLit 4)), ("the first value again", declared four),
      ("a false theorem", declared four 5), ("again", declared four 5),
      ("skipKernelTC", withOptions (debug.skipKernelTC.set · true) (declared four)),
      ("then with the kernel", declared four)] do
    out := out.push s!"{what}: {← x}"
    ready.restore
  logInfo ("; ".intercalate out.toList)

/--
info: first: run and run; again: kept and kept; under other limits: kept and kept; another value: run and run; the first value again: kept and kept; a false theorem: kept and rejected; again: kept and rejected; skipKernelTC: run and run; then with the kernel: kept and kept
-/
#guard_msgs in
reuse_declarations

/-- From one environment, `big 4` checked as `h.value_eq`, `big 5` under the same names, and each
again: the outcomes, with the value of `h.value` after each. -/
elab "reuse_terms" : command => liftTermElabM <| reusingChecks do
  let ready ← saveState
  let mut out := #[]
  for n in [4, 5, 4, 5] do
    let (outcome, value?) ← reuse `h (mkApp (mkConst ``big) (mkNatLit n))
    out := out.push m!"big {n}: {outcome}, {value?}"
    ready.restore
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
    ready.restore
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
  ready.restore
  discard <| check 4
  let some (.defnInfo info) := (← getEnv).find? `proposed | throwError "missing value"
  unless info.value == mkNatLit 4 && (← getEnv).contains `proposed_eq do
    throwError "missing checked equation"
  ready.restore

proposed_values

/-- The same entry proof can be checked again at an alias. A body with a
different statement must use its own proof even at a matching suffix. -/
elab "reader_checks" : command => liftTermElabM do
  let saved ← saveState
  let truth := Lean.mkConst ``True
  let intro := Lean.mkConst ``True.intro
  for name in [`first.entries_ready, `first.bodies_ready] do
    discard <| Certify.addTheorem name truth intro "The first check."
  let both := mkApp4 (Lean.mkConst ``And.intro) truth truth intro intro
  let hooks := CountedRoute.replayReader {
    addDefinition := fun _ _ _ _ => throwError "unexpected definition"
    addTheorem := fun n t v doc => do
      let expected := if n == `next.entries_ready then Lean.mkConst `first.entries_ready else both
      unless v == expected do throwError "wrong proof for {n}"
      return (← Certify.addTheorem n t v doc).heartbeats
  } `first `next
  discard <| hooks.addTheorem `next.entries_ready truth intro "The same statement."
  discard <| hooks.addTheorem `next.bodies_ready (mkAnd truth truth) both "A different statement."
  saved.restore

reader_checks

end CertiLeanTest.Certify.EvaluationReuse
