/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Decide

/-!
# The measuring tactic of the `native_decide` benchmark

`run.py` replaces each `native_decide` of a source file by `audit_decide N`, where `N` numbers the
occurrence in the file. The environment variables select what `audit_decide` does:

* `AUDIT_OUT`: the file to which each invocation appends one JSON line;
* `AUDIT_TARGET`: `all`, or `N:K` for the `K`-th invocation (from 0) of occurrence `N`;
* `AUDIT_METHOD`: `native` (`native_decide`), `kernel` (`decide +kernel`), `certified`
  (`certified_decide`), `fast` (`certified_decide +fast`), `c` (`certified_decide (share := 0)`),
  `observed` (`certified_decide +native`, for a file that imports `CertiLeanAsm.Native`) or `verbose`
  (`certified_decide +verbose`);
* `AUDIT_UNLIMITED`: when `1`, the target runs with `maxHeartbeats 0` and `maxRecDepth 100000`.

An invocation that is not the target runs `native_decide`, as the source file did. The target runs
the selected tactic with its limits measured from its start (the elaboration's from the heartbeat
count of the thread at the start, the kernel's on its step count, which `addDecl` restarts for each
check), then adds its proof as a theorem, so that the kernel checks it there, and records the outcome, the times of the tactic and of the kernel check
(wall clock, and the CPU time of both together, of the process and of the thread),
the axioms of the theorem, those of them that the tactic declared itself, and, for `certified_decide`, the
route that it recorded (`CertiLean.Tactic.Decide.routeOf`). After the target the
process exits. With `AUDIT_TARGET=all` every invocation runs `AUDIT_METHOD` and is recorded.
-/

open Lean Elab Tactic Meta

namespace CertiLeanAudit

/-- The CPU time of this process and of the child processes it waited for, in clock ticks
(fields 14 to 17 of `/proc/self/stat`; a tick is 10 ms here). Wall-clock times on a shared box
include waiting for a core; this does not. -/
def cpuTicks : IO Nat := do
  let stat ← IO.FS.readFile "/proc/self/stat"
  -- The fields after the command name, from field 3 on.
  let fields := ((stat.splitOn ")").getLastD "").splitOn " " |>.filter (· ≠ "") |>.toArray
  return [11, 12, 13, 14].foldl (fun t i => t + (fields[i]?.bind String.toNat?).getD 0) 0

/-- The CPU time of the current thread in nanoseconds (the first field of
`/proc/thread-self/schedstat`), finer than `cpuTicks`; the tactic and the kernel check run on this
thread with `Elab.async` off. -/
def threadNanos : IO Nat := do
  let stat ← IO.FS.readFile "/proc/thread-self/schedstat"
  return ((stat.splitOn " ").headD "").toNat?.getD 0

/-- Append one JSON line to `AUDIT_OUT`. -/
def emit (fields : List (String × Json)) : IO Unit := do
  let some path ← IO.getEnv "AUDIT_OUT" | return
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn (Json.mkObj fields).compress
  h.flush

/-- The number of earlier invocations of occurrence `n`, from the lines of `AUDIT_OUT`. -/
def invocations (n : Nat) : IO Nat := do
  let some path ← IO.getEnv "AUDIT_OUT" | return 0
  unless ← System.FilePath.pathExists path do return 0
  let lines ← IO.FS.lines path
  return lines.foldl (fun k l => match Json.parse l >>= (·.getObjValAs? Nat "occ") with
    | .ok m => if m == n then k + 1 else k
    | .error _ => k) 0

def methodSyntax : String → TacticM (TSyntax `tactic)
  | "native" => `(tactic| native_decide)
  | "kernel" => `(tactic| decide +kernel)
  | "certified" => `(tactic| certified_decide)
  | "fast" => `(tactic| certified_decide +fast)
  | "c" => `(tactic| certified_decide (share := 0))
  | "observed" => `(tactic| certified_decide +native)
  | "verbose" => `(tactic| certified_decide +verbose)
  | m => throwError "audit_decide: unknown method {m}"

def truncate (s : String) (n : Nat := 4000) : String :=
  if s.length ≤ n then s else String.ofList (s.toList.take n) ++ "…"

/-- Accept exactly the trust of this invocation. Check the declaration in the kernel environment,
including its type, before the benchmark records the run as a success. -/
def checkAxioms (method : String) (before : Environment) (goal : Expr) (axioms : Array Name) :
    MetaM Unit := do
  let extra := axioms.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
  unless method == "native" || method == "observed" do
    unless extra.isEmpty do throwError "unexpected axioms: {extra}"
    return
  let #[a] := extra | throwError "expected one native axiom, got {extra}"
  if before.contains a then throwError "reused native axiom {a}"
  let some (.axiomInfo info) := (← getEnv).checked.get.find? a
    | throwError "missing native axiom {a}"
  if info.isUnsafe || !info.levelParams.isEmpty then throwError "invalid native axiom {a}"
  if method == "native" then
    let expected ← mkEq (← mkDecide goal) (mkConst ``Bool.true)
    unless a.toString.contains "_native.native_decide.ax_" && info.type == expected do
      throwError "unexpected native decision {a}: {info.type}"
  else
    let tp := a.getPrefix ++ `tp
    let #[.lit (.strVal image), program, status] := info.type.getAppArgs
      | throwError "invalid observation {a}"
    unless a.toString.endsWith ".native.observed" && info.type.isAppOf `CertiLean.Native.Exits &&
        image.length == 64 && image.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) &&
        !before.contains tp && program == mkConst tp && status == mkNatLit 1 do
      throwError "unexpected observation {a}: {info.type}"

/-- Run `tac` on the main goal, check its proof in the kernel as a theorem, and give the fields of
the outcome. On failure the state is restored and the goal stays open. -/
def measure (method : String) (tac : TSyntax `tactic) (unlimited : Bool) (k : Nat) (n : Nat) :
    TacticM (Bool × List (String × Json)) := do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let statement := truncate (toString (← ppExpr type)) 2000
  let closed := !type.hasFVar && !type.hasMVar && !type.hasLevelParam
  let saved ← saveState
  let errorsBefore := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  let before ← getEnv
  let t0 ← IO.monoNanosNow
  let c0 ← cpuTicks
  let n0 ← threadNanos
  let withLimits {α : Type} (x : TacticM α) : TacticM α :=
    if unlimited then
      withOptions (fun o => maxRecDepth.set (maxHeartbeats.set o 0) 100000) <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) x
    else x
  let result ← tryCatchRuntimeEx
    (withLimits <| withCurrHeartbeats <| Term.withoutErrToSorry do
      let route ← CertiLean.Tactic.Decide.routeOf (evalTactic tac)
      let t1 ← IO.monoNanosNow
      let proof ← instantiateMVars (mkMVar goal)
      let errors := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
      if errors > errorsBefore then throwError "the tactic logged an error"
      if proof.hasSyntheticSorry || proof.hasSorry then throwError "the proof contains sorry"
      if proof.hasMVar then throwError "the proof contains metavariables"
      if proof.hasFVar then throwError "the proof uses the local context"
      -- In a theorem that Lean elaborates in a task of its own, a new name has to be below the name of that theorem.
      let name := ((← getEnv).asyncPrefix?.getD .anonymous) ++ Name.mkSimple s!"auditGoal_{n}_{k}"
      addDecl (.thmDecl { name, levelParams := [], type, value := proof })
      -- With `Elab.async` on, the kernel checks the theorem in a task of its own.
      let some (.thmInfo thm) := (← getEnv).checked.get.find? name
        | throwError "the kernel rejected the proof"
      unless thm.type == type do throwError "the checked statement changed"
      if ((← Core.getMessageLog).toList.filter (·.severity == .error)).length > errorsBefore then
        throwError "the kernel logged an error"
      let t2 ← IO.monoNanosNow
      let c1 ← cpuTicks
      let n1 ← threadNanos
      let axioms ← CertiLean.Tactic.Axioms.of name
      checkAxioms method before type axioms
      return Except.ok (t1 - t0, t2 - t1, c1 - c0, n1 - n0, axioms,
        (route.map toString).getD "other"))
    (fun e => do
      if e.isInterrupt then throw e
      let t1 ← IO.monoNanosNow
      let c1 ← cpuTicks
      let n1 ← threadNanos
      return Except.error (← (← addMessageContext e.toMessageData).toString, t1 - t0, c1 - c0,
        n1 - n0, e.isMaxHeartbeat, e.isRuntime))
  let base := [("occ", toJson n), ("k", toJson k), ("closed", toJson closed),
    ("statement", toJson statement)]
  match result with
  | .ok (tactic, kernel, cpu, thread, axioms, route) =>
    return (true, base ++ [("outcome", toJson "proved"), ("tactic_ms", toJson (tactic / 1000000)),
      ("kernel_ms", toJson (kernel / 1000000)), ("ms", toJson ((tactic + kernel) / 1000000)),
      ("tactic_us", toJson (tactic / 1000)), ("kernel_us", toJson (kernel / 1000)),
      ("us", toJson ((tactic + kernel) / 1000)), ("cpu_ms", toJson (cpu * 10)),
      ("thread_cpu_us", toJson (thread / 1000)),
      ("axioms", toJson (axioms.map toString)), ("checked", toJson true),
      ("declared", toJson ((axioms.filter (!before.contains ·)).map toString)), ("route", toJson route)])
  | .error (msg, ns, cpu, thread, heartbeats, runtime) =>
    saved.restore
    return (false, base ++ [("outcome", toJson "failed"), ("ms", toJson (ns / 1000000)),
      ("us", toJson (ns / 1000)), ("cpu_ms", toJson (cpu * 10)),
      ("thread_cpu_us", toJson (thread / 1000)),
      ("message", toJson (truncate msg)), ("heartbeats", toJson heartbeats),
      ("runtime", toJson runtime)])

syntax (name := auditDecide) "audit_decide " num : tactic

@[tactic auditDecide] def evalAuditDecide : Tactic := fun stx => do
  let n := stx[1].isNatLit?.getD 0
  let k ← invocations n
  let target := (← IO.getEnv "AUDIT_TARGET").getD "all"
  let method := (← IO.getEnv "AUDIT_METHOD").getD "native"
  let unlimited := (← IO.getEnv "AUDIT_UNLIMITED") == some "1"
  let native ← `(tactic| native_decide)
  if target == "all" then
    let (ok, fields) ← measure method (← methodSyntax method) false k n
    emit (("method", toJson method) :: fields)
    unless ok do throwError "audit_decide: {method} failed"
  else if target == s!"{n}:{k}" then
    -- The heartbeat count of the thread includes the file before the goal (`Elab.async` is off).
    -- The target starts from zero, as a proof that Lean elaborates in a task of its own does. This
    -- changes no limit: the tactic's is measured from its start (`withCurrHeartbeats`), and the
    -- kernel's on its step count, which `addDecl` restarts for each check.
    let before ← IO.getNumHeartbeats
    IO.setNumHeartbeats 0
    emit [("occ", toJson n), ("k", toJson k), ("event", toJson "start"),
      ("heartbeats_before", toJson before)]
    let (_, fields) ← measure method (← methodSyntax method) unlimited k n
    emit (("method", toJson method) :: ("unlimited", toJson unlimited) :: ("event", toJson "done") :: fields)
    IO.Process.exit 0
  else
    emit [("occ", toJson n), ("k", toJson k), ("event", toJson "context")]
    evalTactic native

end CertiLeanAudit
