/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.NestedCalls
public import Std.Sync.Mutex
public import Std.Sync.RecursiveMutex
public import Std.Sync.SharedMutex

import all Lean.Compiler.LCNF.Basic

/-!
# The locks that a thread holds

The locks of `Std.Sync` are C++ objects (src/runtime/mutex.cpp). ISO C++ gives a call on one a meaning only when the
calling thread keeps the lock protocol: it takes no lock that it holds, except a recursive one, and it releases a
lock, or waits with it, only while it holds it. The memory does not show which locks a thread holds, so the contracts
of these calls cannot ask for this. It is a condition on the run, and this file states and checks it.

* `Held`, `LockAct.Step`, `lockActs`: the locks that a thread holds, and what each lock primitive does with them. There
  is no step where the call is against the protocol;
* `LockEvent`, `LockProtocol`: a call of a lock primitive in a run, and a list of such calls that keep the protocol one
  after another;
* `loggedModel`, `loggedCalls`, `loggedGraded`: the source semantics on states that also have the log of the lock calls
  that the run has made. Every run of the program is a run there (`loggedCalls_of_call`,
  `loggedGraded_of_gradedCalls`);
* `KeepsLocks`: the lock calls of every run of a function keep the protocol, from all locks that the run does not take
  itself, and at its end the thread holds what it held at the start. `KeepsLocksDeep` says it for a module that applies
  closures, at every nesting depth;
* `locksPaired`: the check of a body. It follows the one lock that the body holds through the branches and the join
  points. `keepsLocksCheck` is the check of a module;
* `Exec.follows`, `keepsLocks_of_check`, `keepsLocksDeep_of_check`: the check is sound, for all primitives and every
  module.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Runtime

-- The kernel compares names and variables by the bytes of their components.
attribute [local instance high] EmitC.Utf8.Name.bytesBEq EmitC.Utf8.FVarId.bytesBEq

/-! ## The protocol -/

/-- How a thread holds a lock: `alone`, as one thread can; `shared`, with other readers; `again`, as the lock of a
recursive mutex, which its holder can take once more. -/
inductive LockMode where
  | alone
  | shared
  | again
  deriving DecidableEq

/-- What a lock primitive does: it takes a lock, attempts to take it, gives it back, or waits on a condition variable,
which gives the lock back and takes it again. -/
inductive LockAct where
  | take (mode : LockMode)
  | attempt (mode : LockMode)
  | give (mode : LockMode)
  | await

/-- The locks that a thread holds, each with its mode. -/
abbrev Held := List (Value × LockMode)

/-- The thread does not hold `lock`, in any mode. -/
def Held.Free (held : Held) (lock : Value) : Prop := ∀ entry ∈ held, entry.1 ≠ lock

/-- **The lock protocol of one call**: with `held` before the call and `later` after it. The lock is the first argument,
and the second one of a wait. A call against the protocol has no step: C++ gives it no meaning
(`std::mutex::lock`, `try_lock` and `unlock`, `std::shared_mutex`, `std::condition_variable::wait`). -/
def LockAct.Step (act : LockAct) (arguments : List Value) (result : Value) (held later : Held) : Prop :=
  match act with
  | .take mode => ∃ lock rest, arguments = lock :: rest ∧ (mode = .again ∨ Held.Free held lock) ∧
      later = (lock, mode) :: held
  | .attempt mode => ∃ lock rest, arguments = lock :: rest ∧ (mode = .again ∨ Held.Free held lock) ∧
      (result = .scalar (.uint8 1) ∧ later = (lock, mode) :: held ∨
        result = .scalar (.uint8 0) ∧ later = held)
  | .give mode => ∃ lock rest before after, arguments = lock :: rest ∧
      held = before ++ (lock, mode) :: after ∧ later = before ++ after
  | .await => ∃ condition lock rest, arguments = condition :: lock :: rest ∧ (lock, .alone) ∈ held ∧
      later = held

/-- The lock primitives of `Std.Sync`. -/
def lockActs : List (Name × LockAct) :=
  [(``Std.BaseMutex.lock, .take .alone), (``Std.BaseMutex.tryLock, .attempt .alone),
    (``Std.BaseMutex.unlock, .give .alone), (``Std.Condvar.wait, .await),
    (``Std.BaseSharedMutex.write, .take .alone), (``Std.BaseSharedMutex.tryWrite, .attempt .alone),
    (``Std.BaseSharedMutex.unlockWrite, .give .alone), (``Std.BaseSharedMutex.read, .take .shared),
    (``Std.BaseSharedMutex.tryRead, .attempt .shared), (``Std.BaseSharedMutex.unlockRead, .give .shared),
    (``Std.BaseRecursiveMutex.lock, .take .again), (``Std.BaseRecursiveMutex.tryLock, .attempt .again),
    (``Std.BaseRecursiveMutex.unlock, .give .again)]

/-- What the call of `name` does with locks. -/
def lockAct? (name : Name) : Option LockAct := lockActs.lookup name

/-- A call of a lock primitive in a run: what it does, its arguments and its result. -/
structure LockEvent where
  act : LockAct
  arguments : List Value
  result : Value

/-- **The lock calls `log` keep the protocol, one after another**, for a thread that holds `held` before the first one.
After the last one it holds `later`. -/
inductive LockProtocol : List LockEvent → Held → Held → Prop
  | nil {held : Held} : LockProtocol [] held held
  | cons {event : LockEvent} {log : List LockEvent} {held between later : Held}
      (step : event.act.Step event.arguments event.result held between) (rest : LockProtocol log between later) :
      LockProtocol (event :: log) held later

/-- Lock calls that keep the protocol after others that do. -/
theorem LockProtocol.append {log more : List LockEvent} {held between later : Held}
    (first : LockProtocol log held between) (second : LockProtocol more between later) :
    LockProtocol (log ++ more) held later := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

/-- The lock that a call takes, where a thread that holds it must not make the call. So a recursive mutex has none. -/
def LockEvent.takes? (event : LockEvent) : Option Value :=
  match event.act with
  | .take .again | .attempt .again | .give _ | .await => none
  | .take _ | .attempt _ => event.arguments.head?

/-- The locks that the calls of a run take, without the recursive ones. -/
def locksTaken (log : List LockEvent) : List Value := log.filterMap LockEvent.takes?

/-- A lock that later calls take is one that all calls take. -/
theorem locksTaken_cons {event : LockEvent} {log : List LockEvent} {lock : Value} (member : lock ∈ locksTaken log) :
    lock ∈ locksTaken (event :: log) :=
  have ⟨found, inside, takes⟩ := List.mem_filterMap.mp member
  List.mem_filterMap.mpr ⟨found, List.mem_cons_of_mem _ inside, takes⟩

/-- The locks that two lists of calls take. -/
theorem locksTaken_append {log more : List LockEvent} :
    locksTaken (log ++ more) = locksTaken log ++ locksTaken more :=
  List.filterMap_append

/-! ## The source semantics with the lock calls of the run -/

/-- A relation of calls or of closure applications on states with the lock calls that the run has made. -/
abbrev LoggedStep := State × List LockEvent → State × List LockEvent → Value → Prop

/-- What a call adds to the log: itself for a lock primitive, and nothing for every other function. -/
def lockEvents (name : Name) (arguments : List Value) (result : Value) : List LockEvent :=
  match lockAct? name with
  | some act => [⟨act, arguments, result⟩]
  | none => []

/-- A call of a lock primitive adds itself to the log. -/
theorem lockEvents_some {name : Name} {act : LockAct} (same : lockAct? name = some act) (arguments : List Value)
    (result : Value) : lockEvents name arguments result = [⟨act, arguments, result⟩] := by
  simp only [lockEvents, same]

/-- Every other call adds nothing. -/
theorem lockEvents_none {name : Name} (plain : lockAct? name = none) (arguments : List Value) (result : Value) :
    lockEvents name arguments result = [] := by
  simp only [lockEvents, plain]

/-- **A call of `call` that writes the log.** -/
def LoggedCall (call : Name → List Value → State → State → Value → Prop) (name : Name)
    (arguments : List Value) : LoggedStep := fun s t result =>
  call name arguments s.1 t.1 result ∧ t.2 = s.2 ++ lockEvents name arguments result

/-- The model of `primitives` on states with the lock calls that the run has made. Its calls write the log, its closure
applications are `apply`, and no other step changes the log. -/
def loggedModel (primitives : Primitives) (apply : Value → List Value → LoggedStep) : RuntimeModel where
  Value := Value
  State := State × List LockEvent
  erased := Value.erased
  literal literal s t result := primitives.literal literal s.1 t.1 result ∧ t.2 = s.2
  read s := s.1.read
  write s x value := (s.1.write x value, s.2)
  allocCtor info fields s t result := ConstructorAllocation info fields s.1 t.1 result ∧ t.2 = s.2
  objectProj index value s t result := ObjectProjection index value s.1 t.1 result ∧ t.2 = s.2
  usizeProj index value s t result := USizeProjection index value s.1 t.1 result ∧ t.2 = s.2
  scalarProj index offset type value s t result :=
    ScalarProjection primitives.byteOrder index offset type value s.1 t.1 result ∧ t.2 = s.2
  call := LoggedCall primitives.call
  partialApply name arguments s t result :=
    primitives.partialApply name arguments s.1 t.1 result ∧ t.2 = s.2
  applyClosure := apply
  reset fields value s t result := primitives.reset fields value s.1 t.1 result ∧ t.2 = s.2
  reuse value info update arguments s t result :=
    primitives.reuse value info update arguments s.1 t.1 result ∧ t.2 = s.2
  box type value s t result := primitives.box type value s.1 t.1 result ∧ t.2 = s.2
  unbox type value s t result := primitives.unbox type value s.1 t.1 result ∧ t.2 = s.2
  isShared value s t result := IsShared value s.1 t.1 result ∧ t.2 = s.2
  tag value s := value.readTag? primitives.smallTags s.1
  objectSet object index value s t := ObjectSet object index value s.1 t.1 ∧ t.2 = s.2
  usizeSet object index value s t := USizeSet object index value s.1 t.1 ∧ t.2 = s.2
  scalarSet object index offset value type s t :=
    ScalarSet primitives.byteOrder object index offset value type s.1 t.1 ∧ t.2 = s.2
  setTag object tag s t := SetTag object tag s.1 t.1 ∧ t.2 = s.2
  increment value count check persistent s t :=
    Increment value count check persistent s.1 t.1 ∧ t.2 = s.2
  decrement value count check persistent objects s t :=
    primitives.decrement value count check persistent objects s.1 t.1 ∧ t.2 = s.2
  delete value s t := primitives.delete value s.1 t.1 ∧ t.2 = s.2


/-- **The calls of the module `P` with the log**: the closed calls (`Source.closedCall`) over the logged model. -/
def loggedCalls (primitives : Primitives) (apply : Value → List Value → LoggedStep)
    (P : List (Decl .impure)) : Name → List Value → LoggedStep :=
  Source.closedCall (rt := loggedModel primitives apply) P (LoggedCall primitives.call)
    (fun s => (Source.Model.enter s.1, s.2)) fun s t => (Source.Model.leave s.1 t.1, t.2)

/-! ## The check of a body -/

/-- The lock that a body holds at a point, by its variable, with its mode; `none` where it holds no lock. A body that
passes the check holds at most one. -/
abbrev Holding := Option (FVarId × LockMode)

/-- `x` is not the variable of the lock. -/
def Holding.avoids (holding : Holding) (x : FVarId) : Bool :=
  match holding with
  | none => true
  | some (lock, _) => lock.name != x.name

/-- What a `let` does with locks: it keeps them, takes or gives back the lock of a variable, or calls a function that
takes locks and gives them all back. -/
inductive LockUse where
  | keeps
  | take (lock : FVarId) (mode : LockMode)
  | give (lock : FVarId) (mode : LockMode)
  | pairs
  | unknown

/-- What the value of a `let` does with locks, where the functions `silent` take none and those of `paired` give back
what they take. A closure application keeps them: this is what the logged model says of it. -/
def lockUse (silent paired : Name → Bool) : LetValue .impure → LockUse
  | .fap name arguments =>
      match lockAct? name with
      | none => if silent name then .keeps else if paired name then .pairs else .unknown
      | some (.take mode) =>
          match arguments.toList with
          | .fvar lock :: _ => .take lock mode
          | _ => .unknown
      | some (.give mode) =>
          match arguments.toList with
          | .fvar lock :: _ => .give lock mode
          | _ => .unknown
      | some _ => .unknown
  | _ => .keeps

mutual

/-- **The check of a body** that holds `holding` at its start: it takes a lock only while it holds none, gives back the
lock that it took, by the same variable, and holds none when it returns. No write reaches the variable of the lock. A
jump to a join point is in `joins` with the lock that the body holds there, and the join point passes the check for
each entry of `joins`. With `quiet` the body takes no lock at all. -/
def locksPaired (quiet : Bool) (silent paired : Name → Bool) (joins : List (FVarId × Holding)) :
    Code .impure → Holding → Bool
  | .let declaration next, holding =>
      holding.avoids declaration.fvarId &&
        match lockUse silent paired declaration.value with
        | .keeps => locksPaired quiet silent paired joins next holding
        | .take lock mode =>
            !quiet && holding.isNone && lock.name != declaration.fvarId.name &&
              locksPaired quiet silent paired joins next (some (lock, mode))
        | .give lock mode =>
            holding == some (lock, mode) && locksPaired quiet silent paired joins next none
        | .pairs => !quiet && holding.isNone && locksPaired quiet silent paired joins next none
        | .unknown => false
  | .jp declaration next, holding =>
      joinPaired quiet silent paired joins declaration &&
        locksPaired quiet silent paired joins next holding
  | .jmp join _, holding => joins.contains (join, holding)
  | .cases cases, holding => casesPaired quiet silent paired joins cases holding
  | .return _, holding => holding.isNone
  | .unreach _, _ => true
  | .oset _ _ _ next _, holding => locksPaired quiet silent paired joins next holding
  | .uset _ _ _ next _, holding => locksPaired quiet silent paired joins next holding
  | .sset _ _ _ _ _ next _, holding => locksPaired quiet silent paired joins next holding
  | .setTag _ _ next _, holding => locksPaired quiet silent paired joins next holding
  | .inc _ _ _ _ next _, holding => locksPaired quiet silent paired joins next holding
  | .dec _ _ _ _ _ next _, holding => locksPaired quiet silent paired joins next holding
  | .del _ next _, holding => locksPaired quiet silent paired joins next holding
  | .fun .., _ => false
  termination_by structural code _ => code

/-- `locksPaired` for the body of a join point, at each of its entries in `joins`. -/
def joinPaired (quiet : Bool) (silent paired : Name → Bool) (joins : List (FVarId × Holding)) :
    FunDecl .impure → Bool
  | .mk join _ parameters _ body =>
      joins.all fun entry => entry.1 != join ||
        (parameters.toList.all (fun parameter => entry.2.avoids parameter.fvarId) &&
          locksPaired quiet silent paired joins body entry.2)
  termination_by structural declaration => declaration

/-- `locksPaired` for every alternative of a `cases`. -/
def casesPaired (quiet : Bool) (silent paired : Name → Bool) (joins : List (FVarId × Holding)) :
    Cases .impure → Holding → Bool
  | .mk _ _ _ alternatives, holding => altsPaired quiet silent paired joins alternatives holding
  termination_by structural cases _ => cases

/-- `casesPaired` on an array of alternatives. -/
def altsPaired (quiet : Bool) (silent paired : Name → Bool) (joins : List (FVarId × Holding)) :
    Array (Alt .impure) → Holding → Bool
  | ⟨alternatives⟩, holding => altListPaired quiet silent paired joins alternatives holding
  termination_by structural alternatives _ => alternatives

/-- `casesPaired` on a list of alternatives. -/
def altListPaired (quiet : Bool) (silent paired : Name → Bool) (joins : List (FVarId × Holding)) :
    List (Alt .impure) → Holding → Bool
  | [], _ => true
  | alternative :: alternatives, holding =>
      altPaired quiet silent paired joins alternative holding &&
        altListPaired quiet silent paired joins alternatives holding
  termination_by structural alternatives _ => alternatives

/-- `locksPaired` for one alternative; the pure form `alt` fails. -/
def altPaired (quiet : Bool) (silent paired : Name → Bool) (joins : List (FVarId × Holding)) :
    Alt .impure → Holding → Bool
  | .alt .., _ => false
  | .ctorAlt _ code _, holding => locksPaired quiet silent paired joins code holding
  | .default code, holding => locksPaired quiet silent paired joins code holding
  termination_by structural alternative _ => alternative

end

/-! ## Every run has a log -/

/-- The memory step of a `let` that makes no lock call, at every log. -/
private theorem EvalLet.still {primitives : Primitives} {apply : Value → List Value → LoggedStep}
    {R : Source.CallRel (loggedModel primitives apply)} {state later : State} {type : Expr}
    {value : LetValue .impure} {result : Value}
    (evaluation : ∀ log : List LockEvent,
      EvalLet (Source.withCall (loggedModel primitives apply) R) (state, log) type value (later, log) result) :
    ∃ made, ∀ log : List LockEvent,
      EvalLet (Source.withCall (loggedModel primitives apply) R) (state, log) type value (later, log ++ made)
        result :=
  ⟨[], fun log => by rw [List.append_nil]; exact evaluation log⟩

section Logs

variable {primitives : Primitives} {apply : Value → List Value → LoggedStep}
  {R : Source.CallRel (model primitives)} {R' : Source.CallRel (loggedModel primitives apply)}

/-- An argument evaluates as without the log. -/
theorem EvalArg.logged {state : (Source.withCall (model primitives) R).State} {log : List LockEvent}
    {argument : Arg .impure} {value : (Source.withCall (model primitives) R).Value}
    (evaluation : EvalArg (Source.withCall (model primitives) R) state argument value) :
    EvalArg (Source.withCall (loggedModel primitives apply) R') (state, log) argument value := by
  cases evaluation with
  | erased => exact .erased
  | fvar read => exact .fvar read

/-- Arguments evaluate as without the log. -/
theorem EvalArgs.logged {state : (Source.withCall (model primitives) R).State} {log : List LockEvent}
    {arguments : List (Arg .impure)} {values : List (Source.withCall (model primitives) R).Value}
    (evaluation : EvalArgs (Source.withCall (model primitives) R) state arguments values) :
    EvalArgs (Source.withCall (loggedModel primitives apply) R') (state, log) arguments values := by
  induction evaluation with
  | nil => exact .nil
  | cons first _ ih => exact .cons (EvalArg.logged first) ih

/-- Parameters are bound as without the log. -/
theorem bindParams_logged {log : List LockEvent} :
    ∀ {parameters : List (Param .impure)} {values : List Value} {state later : State},
      bindParams (model primitives) parameters values state = some later →
        bindParams (loggedModel primitives apply) parameters values (state, log) = some (later, log)
  | [], [], _, _, bound => by cases bound; rfl
  | _ :: parameters, _ :: values, _, _, bound =>
      bindParams_logged (parameters := parameters) (values := values) bound
  | [], _ :: _, _, _, bound => by cases bound
  | _ :: _, [], _, _, bound => by cases bound

variable
  (applied : ∀ {closure : Value} {arguments : List Value} {state later : State} {result : Value},
    primitives.applyClosure closure arguments state later result →
      ∃ made, ∀ log : List LockEvent, apply closure arguments (state, log) (later, log ++ made) result)
  (called : ∀ {name : Name} {arguments : List Value} {state later : State} {result : Value},
    R name arguments state later result →
      ∃ made, ∀ log : List LockEvent, R' name arguments (state, log) (later, log ++ made) result)

include applied called in
/-- The evaluation of a `let` has a log when its call or application has one. -/
theorem EvalLet.logged {state later : (Source.withCall (model primitives) R).State} {type : Expr}
    {value : LetValue .impure} {result : (Source.withCall (model primitives) R).Value}
    (evaluation : EvalLet (Source.withCall (model primitives) R) state type value later result) :
    ∃ made, ∀ log : List LockEvent,
      EvalLet (Source.withCall (loggedModel primitives apply) R') (state, log) type value (later, log ++ made)
        result := by
  cases evaluation with
  | literal step => exact EvalLet.still fun _ => .literal ⟨step, rfl⟩
  | erased => exact EvalLet.still fun _ => .erased
  | closureApply read arguments step =>
      have ⟨made, steps⟩ := applied step
      exact ⟨made, fun log => .closureApply read (EvalArgs.logged arguments) (steps log)⟩
  | constructor arguments step =>
      exact EvalLet.still fun _ => .constructor (EvalArgs.logged arguments) ⟨step, rfl⟩
  | objectProjection read step => exact EvalLet.still fun _ => .objectProjection read ⟨step, rfl⟩
  | usizeProjection read step => exact EvalLet.still fun _ => .usizeProjection read ⟨step, rfl⟩
  | scalarProjection read step => exact EvalLet.still fun _ => .scalarProjection read ⟨step, rfl⟩
  | fullApply arguments step =>
      have ⟨made, steps⟩ := called step
      exact ⟨made, fun log => .fullApply (EvalArgs.logged arguments) (steps log)⟩
  | partialApply arguments step =>
      exact EvalLet.still fun _ => .partialApply (EvalArgs.logged arguments) ⟨step, rfl⟩
  | reset read step => exact EvalLet.still fun _ => .reset read ⟨step, rfl⟩
  | reuse read arguments step =>
      exact EvalLet.still fun _ => .reuse read (EvalArgs.logged arguments) ⟨step, rfl⟩
  | box read step => exact EvalLet.still fun _ => .box read ⟨step, rfl⟩
  | unbox read step => exact EvalLet.still fun _ => .unbox read ⟨step, rfl⟩
  | isShared read step => exact EvalLet.still fun _ => .isShared read ⟨step, rfl⟩

include applied called in
/-- **Every run that returns has a log**, when its calls and applications have one: the lock calls `made` of the run
come after those that the log has at its start. -/
theorem Exec.logged {J : JoinEnv} {state : (Source.withCall (model primitives) R).State} {code : Code .impure}
    {outcome : ExecResult (Source.withCall (model primitives) R)}
    (run : Exec (Source.withCall (model primitives) R) J state code outcome) :
    ∀ (result : Value) (final : State), outcome = .returned result final →
      ∃ made, ∀ log : List LockEvent,
        Exec (Source.withCall (loggedModel primitives apply) R') J (state, log) code
          (.returned result (final, log ++ made)) := by
  induction run with
  | letStep evaluation _ ih =>
      intro result final returned
      have ⟨first, evaluated⟩ := EvalLet.logged (R' := R') applied called evaluation
      have ⟨made, runs⟩ := ih result final returned
      exact ⟨first ++ made, fun log =>
        .letStep (evaluated log) (by rw [← List.append_assoc]; exact runs (log ++ first))⟩
  | joinPoint _ ih =>
      intro result final returned
      have ⟨made, runs⟩ := ih result final returned
      exact ⟨made, fun log => .joinPoint (runs log)⟩
  | jump found evaluated bound _ ih =>
      intro result final returned
      have ⟨made, runs⟩ := ih result final returned
      exact ⟨made, fun log => .jump found (EvalArgs.logged evaluated)
        ((Source.bindParams_withCall R' _ _ _).trans
          (bindParams_logged ((Source.bindParams_withCall R _ _ _).symm.trans bound))) (runs log)⟩
  | cases read tagged selected _ ih =>
      intro result final returned
      have ⟨made, runs⟩ := ih result final returned
      exact ⟨made, fun log => .cases read tagged selected (runs log)⟩
  | «return» read =>
      intro result final returned
      cases returned
      exact ⟨[], fun log => by rw [List.append_nil]; exact .return read⟩
  | unreachable =>
      intro _ _ returned
      cases returned
  | objectSet read evaluated step _ ih =>
      intro result final returned
      have ⟨made, runs⟩ := ih result final returned
      exact ⟨made, fun log => .objectSet read (EvalArg.logged evaluated) (by exact ⟨step, rfl⟩) (runs log)⟩
  | usizeSet read value step _ ih =>
      intro result final returned
      have ⟨made, runs⟩ := ih result final returned
      exact ⟨made, fun log => .usizeSet read value (by exact ⟨step, rfl⟩) (runs log)⟩
  | scalarSet read value step _ ih =>
      intro result final returned
      have ⟨made, runs⟩ := ih result final returned
      exact ⟨made, fun log => .scalarSet read value (by exact ⟨step, rfl⟩) (runs log)⟩
  | setTag read step _ ih =>
      intro result final returned
      have ⟨made, runs⟩ := ih result final returned
      exact ⟨made, fun log => .setTag read (by exact ⟨step, rfl⟩) (runs log)⟩
  | increment read step _ ih =>
      intro result final returned
      have ⟨made, runs⟩ := ih result final returned
      exact ⟨made, fun log => .increment read (by exact ⟨step, rfl⟩) (runs log)⟩
  | decrement read step _ ih =>
      intro result final returned
      have ⟨made, runs⟩ := ih result final returned
      exact ⟨made, fun log => .decrement read (by exact ⟨step, rfl⟩) (runs log)⟩
  | delete read step _ ih =>
      intro result final returned
      have ⟨made, runs⟩ := ih result final returned
      exact ⟨made, fun log => .delete read (by exact ⟨step, rfl⟩) (runs log)⟩

end Logs

/-- **Every call of a module has a log**, for all primitives and every module, when the applications of closures have
one. -/
theorem loggedCalls_of_call {primitives : Primitives} {apply : Value → List Value → LoggedStep}
    {P : List (Decl .impure)}
    (applied : ∀ {closure : Value} {arguments : List Value} {state later : State} {result : Value},
      primitives.applyClosure closure arguments state later result →
        ∃ made, ∀ log : List LockEvent, apply closure arguments (state, log) (later, log ++ made) result)
    {name : Name} {arguments : List Value} {state later : State} {result : Value}
    (call : Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
      Source.Model.leave name arguments state later result) :
    ∃ made, ∀ log : List LockEvent,
      loggedCalls primitives apply P name arguments (state, log) (later, log ++ made) result := by
  refine Source.closedCall_induction (rt := model primitives)
    (T := fun name arguments state later result => ∃ made, ∀ log : List LockEvent,
      loggedCalls primitives apply P name arguments (state, log) (later, log ++ made) result) ?_ ?_ call
  · exact fun name arguments _ _ result step =>
      ⟨lockEvents name arguments result, fun _ => Source.closedCall_prim ⟨step, rfl⟩⟩
  · intro R _ covered declaration member body value arguments state entry result final bound run
    have ⟨made, runs⟩ := Exec.logged (R' := loggedCalls primitives apply P) applied
      (fun step => covered _ _ _ _ _ step) run result final rfl
    exact ⟨made, fun log => Source.closedCall_body (rt := loggedModel primitives apply) (s := (state, log))
      (s₀ := (entry, log)) (s₁ := (final, log ++ made)) member value (bindParams_logged bound) (runs log)⟩

/-! ## Soundness -/

/-- The thread holds `held`: the lock of `holding`, whose variable has its value in `state`, and `before`. -/
def Holding.At (holding : Holding) (state : State) (held before : Held) : Prop :=
  match holding with
  | none => held = before
  | some (lock, mode) => ∃ value, state.read lock = some value ∧ held = (value, mode) :: before

/-- A step that keeps the locals keeps the lock of a body. -/
theorem Holding.At.kept {holding : Holding} {state later : State} {held before : Held}
    (holds : holding.At state held before) (same : later.locals = state.locals) :
    holding.At later held before := by
  unfold Holding.At at holds ⊢
  split at holds
  · exact holds
  · obtain ⟨value, read, rfl⟩ := holds
    exact ⟨value, (congrFun same _).trans read, rfl⟩

/-- The write of another variable keeps the lock of a body. -/
theorem Holding.At.write {holding : Holding} {state : State} {held before : Held} {x : FVarId}
    {value : Value} (holds : holding.At state held before) (avoids : holding.avoids x = true) :
    holding.At (state.write x value) held before := by
  unfold Holding.At at holds ⊢
  split at holds
  · exact holds
  · obtain ⟨lock, read, rfl⟩ := holds
    refine ⟨lock, ?_, rfl⟩
    rw [State.read_write_of_name_ne _ _ _ _ (by simpa [Holding.avoids] using avoids)]
    exact read

/-- **What a call does with locks**, where the functions `silent` make no lock call and those of `paired` give back what
they take. A lock primitive writes itself to the log. The lock calls of a function of `paired` keep the protocol from
all locks that have none of those that they take, and at its end the thread holds what it held before. -/
structure LocksCalled (silent paired : Name → Bool) (name : Name) (arguments : List Value)
    (start final : State × List LockEvent) (result : Value) : Prop where
  locals : final.1.locals = start.1.locals
  acts : ∀ {act : LockAct}, lockAct? name = some act → final.2 = start.2 ++ [⟨act, arguments, result⟩]
  silents : lockAct? name = none → silent name = true → final.2 = start.2
  paireds : lockAct? name = none → paired name = true →
    ∃ made, final.2 = start.2 ++ made ∧
      ∀ held : Held, (∀ lock ∈ locksTaken made, held.Free lock) → LockProtocol made held held

/-- The log after a step and the run that comes after it. -/
private theorem log_step {start later final made more : List LockEvent} (step : later = start ++ made)
    (rest : final = later ++ more) : final = start ++ (made ++ more) := by
  rw [rest, step, List.append_assoc]

section Runs

variable {primitives : Primitives} {apply : Value → List Value → LoggedStep}
  {R : Source.CallRel (loggedModel primitives apply)}
  {quiet : Bool} {silent paired : Name → Bool} {joins : List (FVarId × Holding)}

/-- What the calls and the closure applications of a run do with locks. An application makes no lock call. -/
structure LocksFollow (apply : Value → List Value → LoggedStep) (silent paired : Name → Bool)
    (R : Source.CallRel (loggedModel primitives apply)) : Prop where
  applied : ∀ {closure : Value} {arguments : List Value} {start final : State × List LockEvent} {result : Value},
    apply closure arguments start final result → final.1.locals = start.1.locals ∧ final.2 = start.2
  called : ∀ {name : Name} {arguments : List Value} {start final : State × List LockEvent} {result : Value},
    R name arguments start final result → LocksCalled silent paired name arguments start final result

/-- The binding of parameters makes no lock call. -/
theorem bindParams_log :
    ∀ {parameters : List (Param .impure)} {values : List Value} {start later : State × List LockEvent},
      bindParams (loggedModel primitives apply) parameters values start = some later → later.2 = start.2
  | [], [], _, _, bound => by cases bound; rfl
  | parameter :: parameters, value :: values, start, _, bound =>
      bindParams_log (parameters := parameters) (values := values)
        (start := (start.1.write parameter.fvarId value, start.2)) bound
  | [], _ :: _, _, _, bound => by cases bound
  | _ :: _, [], _, _, bound => by cases bound

/-- The binding of parameters keeps the lock of a body when no parameter is its variable. -/
theorem Holding.At.bind {holding : Holding} {held before : Held} :
    ∀ {parameters : List (Param .impure)} {values : List Value} {start later : State × List LockEvent},
      bindParams (loggedModel primitives apply) parameters values start = some later →
        (∀ parameter ∈ parameters, holding.avoids parameter.fvarId = true) →
          holding.At start.1 held before → holding.At later.1 held before
  | [], [], _, _, bound, _, holds => by cases bound; exact holds
  | _ :: parameters, _ :: values, _, _, bound, avoids, holds =>
      Holding.At.bind (parameters := parameters) (values := values) bound
        (fun parameter member => avoids parameter (List.mem_cons_of_mem _ member))
        (holds.write (avoids _ List.mem_cons_self))
  | [], _ :: _, _, _, bound, _, _ => by cases bound
  | _ :: _, [], _, _, bound, _, _ => by cases bound

/-- The check passes for the arm that a `cases` selects. -/
theorem altListPaired_mem {holding : Holding} :
    ∀ {alternatives : List (Alt .impure)},
      altListPaired quiet silent paired joins alternatives holding = true →
        ∀ alternative ∈ alternatives, altPaired quiet silent paired joins alternative holding = true
  | alternative :: alternatives, checked, found, member => by
      rw [altListPaired, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checked.1
      · exact altListPaired_mem checked.2 found member

/-- A call that keeps the locks is one of a function of `silent` that is no lock primitive. -/
theorem lockUse_keeps {name : Name} {arguments : Array (Arg .impure)}
    (use : lockUse silent paired (.fap name arguments) = .keeps) :
    lockAct? name = none ∧ silent name = true := by
  simp only [lockUse] at use
  split at use
  · rename_i none
    split at use
    · rename_i quiet
      exact ⟨none, quiet⟩
    · split at use <;> cases use
  · split at use <;> cases use
  · split at use <;> cases use
  · cases use

/-- A call that pairs its locks is one of a function of `paired`. -/
theorem lockUse_pairs {value : LetValue .impure} (use : lockUse silent paired value = .pairs) :
    ∃ name arguments, value = .fap name arguments ∧ lockAct? name = none ∧ paired name = true := by
  unfold lockUse at use
  split at use
  · rename_i name arguments
    split at use
    · rename_i none
      split at use
      · cases use
      · split at use
        · rename_i given
          exact ⟨name, arguments, rfl, none, given⟩
        · cases use
    · split at use <;> cases use
    · split at use <;> cases use
    · cases use
  · cases use

/-- A `let` that takes a lock or gives one back calls a primitive at the variable of the lock. -/
theorem lockUse_call {value : LetValue .impure} {lock : FVarId} {mode : LockMode}
    {does : FVarId → LockMode → LockUse} {act : LockMode → LockAct}
    (which : does = .take ∧ act = .take ∨ does = .give ∧ act = .give)
    (use : lockUse silent paired value = does lock mode) :
    ∃ name arguments rest, value = .fap name arguments ∧ lockAct? name = some (act mode) ∧
      arguments.toList = .fvar lock :: rest := by
  rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    unfold lockUse at use
    split at use
    · rename_i name arguments
      split at use
      · split at use
        · cases use
        · split at use <;> cases use
      iterate 2
        rename_i found
        split at use
        · rename_i rest listed
          cases use <;> exact ⟨name, arguments, rest, rfl, found, listed⟩
        · cases use
      · cases use
    · cases use

/-- A `let` that keeps the locks makes no lock call. -/
theorem EvalLet.quietLog (follow : LocksFollow apply silent paired R)
    {start later : (Source.withCall (loggedModel primitives apply) R).State} {type : Expr}
    {value : LetValue .impure} {result : (Source.withCall (loggedModel primitives apply) R).Value}
    (use : lockUse silent paired value = .keeps)
    (evaluation : EvalLet (Source.withCall (loggedModel primitives apply) R) start type value later result) :
    (later : State × List LockEvent).2 = (start : State × List LockEvent).2 := by
  cases evaluation with
  | erased => rfl
  | closureApply _ _ step => exact (follow.applied step).2
  | fullApply _ step =>
      have ⟨plain, still⟩ := lockUse_keeps use
      exact (follow.called step).silents plain still
  | literal step => exact And.right step
  | constructor _ step | objectProjection _ step | usizeProjection _ step | scalarProjection _ step
  | partialApply _ step | reset _ step | reuse _ _ step | box _ step | unbox _ step | isShared _ step =>
      exact And.right step

/-- A `let` keeps the locals. -/
theorem EvalLet.loggedLocals (keeps : primitives.KeepsCountedSteps) (follow : LocksFollow apply silent paired R)
    {start later : (Source.withCall (loggedModel primitives apply) R).State} {type : Expr}
    {value : LetValue .impure} {result : (Source.withCall (loggedModel primitives apply) R).Value}
    (evaluation : EvalLet (Source.withCall (loggedModel primitives apply) R) start type value later result) :
    (later : State × List LockEvent).1.locals = (start : State × List LockEvent).1.locals := by
  cases evaluation with
  | literal step => exact (keeps.literal (And.left step)).1
  | erased => rfl
  | closureApply _ _ step => exact (follow.applied step).1
  | constructor _ step => exact (ConstructorAllocation.keepsCounted (And.left step)).1
  | objectProjection _ step => exact congrArg State.locals (ObjectProjection.preservesState (And.left step))
  | usizeProjection _ step => exact congrArg State.locals (USizeProjection.preservesState (And.left step))
  | scalarProjection _ step => exact congrArg State.locals (ScalarProjection.preservesState (And.left step))
  | fullApply _ step => exact (follow.called step).locals
  | partialApply _ step => exact (keeps.partialApply (And.left step)).1
  | reset _ step => exact (keeps.reset (And.left step)).1
  | reuse _ _ step => exact (keeps.reuse (And.left step)).1
  | box _ step => exact (keeps.box (And.left step)).1
  | unbox _ step => exact (keeps.unbox (And.left step)).1
  | isShared _ step => exact congrArg State.locals (IsShared.preservesState (And.left step))

/-- A call whose first argument is a variable reads it. -/
theorem EvalArgs.first {state : (Source.withCall (loggedModel primitives apply) R).State} {x : FVarId}
    {rest : List (Arg .impure)} {values : List (Source.withCall (loggedModel primitives apply) R).Value}
    (evaluation :
      EvalArgs (Source.withCall (loggedModel primitives apply) R) state (.fvar x :: rest) values) :
    ∃ value more, values = value :: more ∧ State.read (state : State × List LockEvent).1 x = some value := by
  cases evaluation with
  | cons first _ =>
      cases first with
      | fvar read => exact ⟨_, _, rfl, read⟩

/-- **What a body does with locks that starts with the lock `holding`.** `made` are the lock calls that it adds to the
log. They keep the protocol from all locks that have none of those that they take, and at its end the thread holds what
it held before the body. With `quiet` a body that holds no lock makes none. -/
def RunsLocked (quiet : Bool) (holding : Holding) (start final : State × List LockEvent) : Prop :=
  ∃ made, final.2 = start.2 ++ made ∧ (quiet = true → holding = none → made = []) ∧
    ∀ held before : Held, holding.At start.1 held before → (∀ lock ∈ locksTaken made, before.Free lock) →
      LockProtocol made held before

/-- A step that keeps the locals and makes no lock call, in front of a body. -/
private theorem RunsLocked.after {holding : Holding} {start later final : State × List LockEvent}
    (runs : RunsLocked quiet holding later final) (locals : later.1.locals = start.1.locals)
    (log : later.2 = start.2) : RunsLocked quiet holding start final :=
  have ⟨made, added, nothing, follows⟩ := runs
  ⟨made, added.trans (congrArg (· ++ made) log), nothing, fun held before holds free =>
    follows held before (holds.kept locals) free⟩

/-- **A body that passes the check keeps the lock protocol**, in every run that returns (`RunsLocked`). -/
theorem Exec.follows (keeps : primitives.KeepsCountedSteps) (follow : LocksFollow apply silent paired R)
    {J : JoinEnv} {start : (Source.withCall (loggedModel primitives apply) R).State} {code : Code .impure}
    {outcome : ExecResult (Source.withCall (loggedModel primitives apply) R)}
    (run : Exec (Source.withCall (loggedModel primitives apply) R) J start code outcome) :
    (∀ join declaration, J join = some declaration → declaration.fvarId = join ∧
        joinPaired quiet silent paired joins declaration = true) →
      ∀ holding : Holding, locksPaired quiet silent paired joins code holding = true →
        ∀ (result : Value) (final : State × List LockEvent), outcome = .returned result final →
          RunsLocked quiet holding start final := by
  induction run with
  | @letStep start later answer _ _ _ _ evaluation _ ih =>
      rename LetDecl .impure => declaration
      intro joined holding checked result final returned
      rw [locksPaired, Bool.and_eq_true] at checked
      obtain ⟨avoids, checked⟩ := checked
      have same := EvalLet.loggedLocals keeps follow evaluation
      cases use : lockUse silent paired declaration.value with
      | keeps =>
          simp only [use] at checked
          obtain ⟨made, added, nothing, follows⟩ := ih joined holding checked result final returned
          have still := EvalLet.quietLog follow use evaluation
          exact ⟨made, added.trans (congrArg (· ++ made) still), nothing, fun held before holds free =>
            follows held before ((holds.kept same).write avoids) free⟩
      | take lock mode =>
          simp only [use, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
            Option.isNone_iff_eq_none] at checked
          obtain ⟨⟨⟨loud, rfl⟩, other⟩, checked⟩ := checked
          obtain ⟨made, added, _, follows⟩ := ih joined _ checked result final returned
          obtain ⟨name, arguments, rest, equal, act, listed⟩ := lockUse_call (.inl ⟨rfl, rfl⟩) use
          rw [equal] at evaluation
          cases evaluation with
          | fullApply evaluated step =>
              rw [listed] at evaluated
              obtain ⟨first, more, rfl, read⟩ := EvalArgs.first evaluated
              refine ⟨⟨.take mode, first :: more, answer⟩ :: made, log_step ((follow.called step).acts act) added,
                fun hush => (by rw [loud] at hush; cases hush), fun held before holds free => ?_⟩
              obtain rfl : held = before := holds
              refine .cons (between := (first, mode) :: held) ⟨first, more, rfl, ?_, rfl⟩
                (follows ((first, mode) :: held) held
                  ⟨first, (State.read_write_of_name_ne _ _ _ _ other).trans ((congrFun same lock).trans read), rfl⟩
                  fun lock member => free lock (locksTaken_cons member))
              cases mode with
              | again => exact .inl rfl
              | alone | shared =>
                  exact .inr (free first (List.mem_filterMap.mpr ⟨_, List.mem_cons_self, rfl⟩))
      | give lock mode =>
          simp only [use, Bool.and_eq_true, beq_iff_eq] at checked
          obtain ⟨rfl, checked⟩ := checked
          obtain ⟨made, added, _, follows⟩ := ih joined _ checked result final returned
          obtain ⟨name, arguments, rest, equal, act, listed⟩ := lockUse_call (.inr ⟨rfl, rfl⟩) use
          rw [equal] at evaluation
          cases evaluation with
          | fullApply evaluated step =>
              rw [listed] at evaluated
              obtain ⟨first, more, rfl, read⟩ := EvalArgs.first evaluated
              refine ⟨⟨.give mode, first :: more, answer⟩ :: made, log_step ((follow.called step).acts act) added,
                fun _ none => (by cases none), fun held before holds free => ?_⟩
              obtain ⟨found, reads, rfl⟩ := holds
              obtain rfl : found = first := Option.some.inj (reads.symm.trans read)
              exact .cons (between := before) ⟨found, more, [], before, rfl, rfl, rfl⟩
                (follows before before rfl fun lock member => free lock (locksTaken_cons member))
      | pairs =>
          simp only [use, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at checked
          obtain ⟨⟨loud, rfl⟩, checked⟩ := checked
          obtain ⟨made, added, _, follows⟩ := ih joined _ checked result final returned
          obtain ⟨name, arguments, equal, act, given⟩ := lockUse_pairs use
          rw [equal] at evaluation
          cases evaluation with
          | fullApply evaluated step =>
              obtain ⟨inside, wrote, pairs⟩ := (follow.called step).paireds act given
              refine ⟨inside ++ made, log_step wrote added, fun hush => (by rw [loud] at hush; cases hush),
                fun held before holds free => ?_⟩
              obtain rfl : held = before := holds
              rw [locksTaken_append] at free
              exact (pairs held fun lock member => free lock (List.mem_append_left _ member)).append
                (follows held held rfl fun lock member => free lock (List.mem_append_right _ member))
      | unknown => simp only [use, Bool.false_eq_true] at checked
  | joinPoint _ ih =>
      intro joined holding checked result final returned
      rw [locksPaired, Bool.and_eq_true] at checked
      exact ih (fun join found inside => by
        unfold JoinEnv.insert at inside
        split at inside
        · rename_i same
          cases inside
          exact ⟨(eq_of_beq same).symm, checked.1⟩
        · exact joined join found inside) holding checked.2 result final returned
  | jump found evaluated bound _ ih =>
      rename FunDecl .impure => declaration
      intro joined holding checked result final returned
      rw [locksPaired, List.contains_iff_mem] at checked
      obtain ⟨rfl, inside⟩ := joined _ _ found
      cases declaration with
      | mk join binder parameters type body =>
          rw [joinPaired] at inside
          have entry := List.all_eq_true.mp inside _ checked
          simp only [FunDecl.fvarId, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
            List.all_eq_true] at entry
          have bound := (Source.bindParams_withCall R _ _ _).symm.trans bound
          obtain ⟨made, added, nothing, follows⟩ := ih joined holding entry.2 result final returned
          exact ⟨made, added.trans (congrArg (· ++ made) (bindParams_log bound)), nothing,
            fun held before holds free => follows held before (holds.bind bound entry.1) free⟩
  | cases read tagged selected _ ih =>
      rename Cases .impure => cases
      intro joined holding checked result final returned
      rw [locksPaired] at checked
      cases cases with
      | mk typeName type discr alternatives =>
          cases alternatives with
          | mk alternatives =>
              rw [casesPaired, altsPaired] at checked
              have arm : locksPaired quiet silent paired joins _ holding = true :=
                selectAlt?_of_forall
                  (Q := fun alternative =>
                    altPaired quiet silent paired joins alternative holding = true)
                  (P := fun code => locksPaired quiet silent paired joins code holding = true)
                  (fun _ _ passes => by rwa [altPaired] at passes)
                  (fun _ passes => by rwa [altPaired] at passes)
                  (altListPaired_mem checked) selected
              exact ih joined holding arm result final returned
  | «return» _ =>
      intro _ holding checked result final returned
      rw [locksPaired, Option.isNone_iff_eq_none] at checked
      subst checked
      cases returned
      exact ⟨[], (List.append_nil _).symm, fun _ _ => rfl, fun held before holds _ => by
        obtain rfl : held = before := holds
        exact .nil⟩
  | unreachable =>
      intro _ _ _ _ _ returned
      cases returned
  | objectSet _ _ step _ ih =>
      intro joined holding checked result final returned
      rw [locksPaired] at checked
      exact (ih joined holding checked result final returned).after
        (ObjectSet.keepsCounted (And.left step)).1 (And.right step)
  | usizeSet _ _ step _ ih =>
      intro joined holding checked result final returned
      rw [locksPaired] at checked
      exact (ih joined holding checked result final returned).after
        (USizeSet.keepsCounted (And.left step)).1 (And.right step)
  | scalarSet _ _ step _ ih =>
      intro joined holding checked result final returned
      rw [locksPaired] at checked
      exact (ih joined holding checked result final returned).after
        (ScalarSet.keepsCounted (And.left step)).1 (And.right step)
  | setTag _ step _ ih =>
      intro joined holding checked result final returned
      rw [locksPaired] at checked
      exact (ih joined holding checked result final returned).after
        (SetTag.keepsCounted (And.left step)).1 (And.right step)
  | increment _ step _ ih =>
      intro joined holding checked result final returned
      rw [locksPaired] at checked
      exact (ih joined holding checked result final returned).after
        (Increment.keepsCounted (And.left step)).1 (And.right step)
  | decrement _ step _ ih =>
      intro joined holding checked result final returned
      rw [locksPaired] at checked
      exact (ih joined holding checked result final returned).after
        (keeps.decrement (And.left step)).1 (And.right step)
  | delete _ step _ ih =>
      intro joined holding checked result final returned
      rw [locksPaired] at checked
      exact (ih joined holding checked result final returned).after
        (keeps.delete (And.left step)).1 (And.right step)

end Runs

/-! ## The calls of a module -/

mutual

/-- The jumps of a body that starts with the lock `holding`, each with the lock that the body holds there. It is where
`locksPaired` looks for the entries of a join point; the check does not trust it. -/
def lockJumps (silent paired : Name → Bool) : Code .impure → Holding → List (FVarId × Holding)
  | .let declaration next, holding =>
      lockJumps silent paired next
        (match lockUse silent paired declaration.value with
          | .take lock mode => some (lock, mode)
          | .give .. => none
          | _ => holding)
  | .jp declaration next, holding =>
      let jumps := lockJumps silent paired next holding
      jumps ++ lockJumpsJoin silent paired declaration jumps
  | .jmp join _, holding => [(join, holding)]
  | .cases cases, holding => lockJumpsCases silent paired cases holding
  | .return _, _ | .unreach _, _ | .fun .., _ => []
  | .oset _ _ _ next _, holding => lockJumps silent paired next holding
  | .uset _ _ _ next _, holding => lockJumps silent paired next holding
  | .sset _ _ _ _ _ next _, holding => lockJumps silent paired next holding
  | .setTag _ _ next _, holding => lockJumps silent paired next holding
  | .inc _ _ _ _ next _, holding => lockJumps silent paired next holding
  | .dec _ _ _ _ _ next _, holding => lockJumps silent paired next holding
  | .del _ next _, holding => lockJumps silent paired next holding
  termination_by structural code _ => code

/-- The jumps of the body of a join point that `jumps` enter. -/
def lockJumpsJoin (silent paired : Name → Bool) :
    FunDecl .impure → List (FVarId × Holding) → List (FVarId × Holding)
  | .mk join _ _ _ body, jumps =>
      ((jumps.filter (·.1 == join)).map (·.2)).eraseDups.flatMap fun holding =>
        lockJumps silent paired body holding
  termination_by structural declaration _ => declaration

/-- The jumps of the alternatives of a `cases`. -/
def lockJumpsCases (silent paired : Name → Bool) : Cases .impure → Holding → List (FVarId × Holding)
  | .mk _ _ _ alternatives, holding => lockJumpsAlts silent paired alternatives holding
  termination_by structural cases _ => cases

/-- `lockJumpsCases` on an array of alternatives. -/
def lockJumpsAlts (silent paired : Name → Bool) :
    Array (Alt .impure) → Holding → List (FVarId × Holding)
  | ⟨alternatives⟩, holding => lockJumpsAltList silent paired alternatives holding
  termination_by structural alternatives _ => alternatives

/-- `lockJumpsCases` on a list of alternatives. -/
def lockJumpsAltList (silent paired : Name → Bool) :
    List (Alt .impure) → Holding → List (FVarId × Holding)
  | [], _ => []
  | alternative :: alternatives, holding =>
      lockJumpsAlt silent paired alternative holding ++
        lockJumpsAltList silent paired alternatives holding
  termination_by structural alternatives _ => alternatives

/-- The jumps of one alternative. -/
def lockJumpsAlt (silent paired : Name → Bool) : Alt .impure → Holding → List (FVarId × Holding)
  | .alt .., _ => []
  | .ctorAlt _ code _, holding => lockJumps silent paired code holding
  | .default code, holding => lockJumps silent paired code holding
  termination_by structural alternative _ => alternative

end

/-- **The check of a module**: the body of every function of `silent` takes no lock and calls no function that does, and
the body of every function of `paired` gives back what it takes. No declaration with a body has the name of a lock
primitive. -/
def locksChecked (P : List (Decl .impure)) (silent paired : Name → Bool) : Bool :=
  P.all fun declaration =>
    match declaration.value with
    | .code body =>
        (lockAct? declaration.name).isNone &&
          (!silent declaration.name || locksPaired true silent paired
            (lockJumps silent paired body none).eraseDups body none) &&
          (!paired declaration.name || locksPaired false silent paired
            (lockJumps silent paired body none).eraseDups body none)
    | .extern _ => true

/-- **What the calls of a module that passes the check do with locks** (`LocksCalled`), for all primitives that keep the
locals, when the applications of closures make no lock call. -/
theorem LocksCalled.of_loggedCalls {primitives : Primitives} {apply : Value → List Value → LoggedStep}
    {silent paired : Name → Bool} {P : List (Decl .impure)} (keeps : primitives.KeepsCounted)
    (applied : ∀ {closure : Value} {arguments : List Value} {start final : State × List LockEvent} {result : Value},
      apply closure arguments start final result → final.1.locals = start.1.locals ∧ final.2 = start.2)
    (checked : locksChecked P silent paired = true) {name : Name} {arguments : List Value}
    {start final : State × List LockEvent} {result : Value}
    (call : loggedCalls primitives apply P name arguments start final result) :
    LocksCalled silent paired name arguments start final result := by
  refine Source.closedCall_induction (rt := loggedModel primitives apply)
    (T := LocksCalled silent paired) ?_ ?_ call
  · rintro name arguments start final result ⟨step, log⟩
    exact
      { locals := (keeps.call step).1
        acts := fun same => log.trans (congrArg (start.2 ++ ·) (lockEvents_some same arguments result))
        silents := fun plain _ => (log.trans (congrArg (start.2 ++ ·) (lockEvents_none plain arguments result))).trans
          (List.append_nil _)
        paireds := fun plain _ =>
          ⟨[], log.trans (congrArg (start.2 ++ ·) (lockEvents_none plain arguments result)), fun _ _ => .nil⟩ }
  · intro R _ covered declaration member body value arguments start entry result final bound run
    have passes := List.all_eq_true.mp checked declaration member
    simp only [value, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at passes
    obtain ⟨⟨plain, quietly⟩, pairs⟩ := passes
    have follow : LocksFollow apply silent paired R := ⟨applied, fun step => covered _ _ _ _ _ step⟩
    have log : entry.2 = start.2 := bindParams_log (start := (Source.Model.enter start.1, start.2)) bound
    have unjoined : ∀ {quiet : Bool} {joins : List (FVarId × Holding)} (join : FVarId)
        (declaration : FunDecl .impure), JoinEnv.empty join = some declaration →
          declaration.fvarId = join ∧ joinPaired quiet silent paired joins declaration = true := nofun
    exact
      { locals := rfl
        acts := fun act => by rw [plain] at act; cases act
        silents := fun _ still => by
          have ⟨made, added, nothing, _⟩ := Exec.follows keeps.toKeepsCountedSteps follow run unjoined none
            (quietly.resolve_left (by rw [still]; exact Bool.noConfusion)) result final rfl
          rw [nothing rfl rfl, List.append_nil] at added
          exact added.trans log
        paireds := fun _ given => by
          have ⟨made, added, _, follows⟩ := Exec.follows keeps.toKeepsCountedSteps follow run unjoined none
            (pairs.resolve_left (by rw [given]; exact Bool.noConfusion)) result final rfl
          exact ⟨made, added.trans (congrArg (· ++ made) log), fun held free => follows held held rfl free⟩ }

end CertiLean.Runtime

/-! ## Closures at every depth -/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.Runtime
open CertiLean.EmitC

/-- **An application of a closure with the log**: its lock calls are those of the call that it makes. -/
def LoggedApply (calls : Name → List SourceValue → LoggedStep) (closure : SourceValue)
    (arguments : List SourceValue) : LoggedStep := fun s t result =>
  MatchedApplyClosure
    (fun name values state later result => calls name values (state, s.2) (later, t.2) result) closure
    arguments s.1 t.1 result

/-- An application has a log when the calls that applications make have one. -/
theorem LoggedApply.of_matched {calls : SourceCalls} {logged : Name → List SourceValue → LoggedStep}
    (le : ∀ ⦃name : Name⦄ ⦃arguments : List SourceValue⦄ ⦃state later : State⦄ ⦃result : SourceValue⦄,
      calls name arguments state later result →
        ∃ made, ∀ log : List LockEvent, logged name arguments (state, log) (later, log ++ made) result)
    {closure : SourceValue} {arguments : List SourceValue} {state later : State} {result : SourceValue}
    (applied : MatchedApplyClosure calls closure arguments state later result) :
    ∃ made, ∀ log : List LockEvent,
      LoggedApply logged closure arguments (state, log) (later, log ++ made) result := by
  rcases applied with
    ⟨address, object, function, fixed, rfl, lookup, count, payload, positive, bound, run⟩ |
      ⟨⟨address, object, function, fixed, incremented, released, rfl, lookup, count, payload, positive,
        bound, increments, release, run⟩, kept⟩
  · have ⟨made, runs⟩ := le run
    exact ⟨made, fun log => .inl ⟨address, object, function, fixed, rfl, lookup, count, payload, positive, bound,
      runs log⟩⟩
  · have ⟨made, runs⟩ := le run
    exact ⟨made, fun log => .inr ⟨⟨address, object, function, fixed, incremented, released, rfl, lookup, count,
      payload, positive, bound, increments, release, runs log⟩, kept⟩⟩

/-- An application keeps the locals and makes no lock call when this holds of the calls that it makes. -/
theorem LoggedApply.quiet {calls : Name → List SourceValue → LoggedStep}
    (still : ∀ ⦃name : Name⦄ ⦃arguments : List SourceValue⦄ ⦃start final : State × List LockEvent⦄
      ⦃result : SourceValue⦄, calls name arguments start final result →
        final.1.locals = start.1.locals ∧ final.2 = start.2)
    {closure : SourceValue} {arguments : List SourceValue} {start final : State × List LockEvent}
    {result : SourceValue} (applied : LoggedApply calls closure arguments start final result) :
    final.1.locals = start.1.locals ∧ final.2 = start.2 :=
  ⟨MatchedApplyClosure.keeps (rel := fun state later => later.locals = state.locals)
      (fun first next => next.trans first) (fun increments => (Increments.keepsCounted increments).1)
      (fun release => (SynchronousRelease.keepsCounted release).1)
      (fun state address => (State.KeepsCounted.eraseObject state address).1) (fun run => (still run).1) applied,
    have ⟨_, _, _, _, call⟩ := MatchedApplyClosure.called applied
    (still call).2⟩

/-- **The calls of closures at the nesting depth `depth`, with the log** (`gradedCalls`): a function of `built` runs its
body in the logged model, over the applications one depth below. The log does not have the lock calls of another
function, since the module does not have its code. -/
def loggedGraded (primitives : Primitives) (globals : GlobalInfo) (P : List (Decl .impure))
    (built : List Name) (calls : Nat → SourceCalls) : Nat → Name → List SourceValue → LoggedStep
  | 0 => fun name arguments s t result =>
      name ∉ built ∧ calls 0 name arguments s.1 t.1 result ∧ t.2 = s.2
  | depth + 1 => fun name arguments s t result =>
      (name ∉ built ∧ calls (depth + 1) name arguments s.1 t.1 result ∧ t.2 = s.2) ∨
        (name ∈ built ∧ result.IsObject ∧
          loggedCalls (primitives.withPartialApply globals)
            (LoggedApply (loggedGraded primitives globals P built calls depth)) P name arguments s t result)

/-- **Every run of the function `name` of the module `P` keeps the lock protocol.** Let `log` be the calls of lock
primitives that a run makes, in their order. From all locks that have none of those that these calls take, each of them
keeps the protocol, and at the end of the run the thread holds what it held before it. `apply` are the applications of
closures with the log. -/
def KeepsLocks (primitives : Primitives) (globals : GlobalInfo)
    (apply : SourceValue → List SourceValue → LoggedStep) (P : List (Decl .impure)) (name : Name) : Prop :=
  ∀ ⦃arguments : List SourceValue⦄ ⦃state later : State⦄ ⦃log : List LockEvent⦄ ⦃result : SourceValue⦄,
    loggedCalls (primitives.withPartialApply globals) apply P name arguments (state, []) (later, log) result →
      ∀ held : Held, (∀ lock ∈ locksTaken log, held.Free lock) → LockProtocol log held held

/-- **`KeepsLocks` for a module that applies closures**, at every nesting depth of the applications. `calls` are the
calls of the closures that the module does not build, one relation for each depth. Their lock calls are not in the log,
so this says nothing about a run in which one of them changes the locks that the thread holds. -/
def KeepsLocksDeep (primitives : Primitives) (globals : GlobalInfo) (P : List (Decl .impure))
    (built : List Name) (name : Name) : Prop :=
  ∀ (calls : Nat → SourceCalls) (depth : Nat), (∀ below ≤ depth, KeepInPlace (calls below)) →
    KeepsLocks primitives globals (LoggedApply (loggedGraded primitives globals P built calls depth)) P name

section Depth

variable {primitives : Primitives} {globals : GlobalInfo} {P : List (Decl .impure)} {built : List Name}
  {silent paired : Name → Bool} {calls : Nat → SourceCalls} {depth : Nat}

/-- **Every call of a closure has a log**, at every depth. -/
theorem loggedGraded_of_gradedCalls :
    ∀ ⦃name : Name⦄ ⦃arguments : List SourceValue⦄ ⦃state later : State⦄ ⦃result : SourceValue⦄,
      gradedCalls primitives globals P built calls depth name arguments state later result →
        ∃ made, ∀ log : List LockEvent,
          loggedGraded primitives globals P built calls depth name arguments (state, log) (later, log ++ made)
            result := by
  induction depth with
  | zero =>
      exact fun _ _ _ _ _ ⟨other, called⟩ => ⟨[], fun _ => ⟨other, called, List.append_nil _⟩⟩
  | succ depth ih =>
      rintro name arguments state later result
        (⟨other, called⟩ | ⟨member, object, declaration, declared, rfl, body, value, run⟩)
      · exact ⟨[], fun _ => .inl ⟨other, called, List.append_nil _⟩⟩
      · obtain ⟨_, entry, final, bound, execution, rfl⟩ := run
        have ⟨made, runs⟩ := loggedCalls_of_call
          (apply := LoggedApply (loggedGraded primitives globals P built calls depth))
          (fun step => LoggedApply.of_matched ih step)
          (Primitives.closeCallsAt_call declared value bound execution)
        exact ⟨made, fun log => .inr ⟨member, object, runs log⟩⟩

/-- A terminating run of the body of a function, in the form of the claims of the counted route, has a log, and the lock
calls in it keep the protocol when the function does. -/
theorem KeepsLocks.run {apply : SourceValue → List SourceValue → LoggedStep} {declaration : Decl .impure}
    (keeps : KeepsLocks primitives globals apply P declaration.name)
    (applied : ∀ {closure : SourceValue} {arguments : List SourceValue} {state later : State}
      {result : SourceValue}, primitives.applyClosure closure arguments state later result →
        ∃ made, ∀ log : List LockEvent, apply closure arguments (state, log) (later, log ++ made) result)
    (declared : declaration ∈ P) {body : Code .impure} (value : declaration.value = .code body)
    {arguments : List SourceValue} {state entryState bodyState : State} {result : SourceValue}
    (bound :
      bindParams (model (primitives.closeCallsAt globals P)) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (model (primitives.closeCallsAt globals P)) .empty entryState body
        (.returned result bodyState)) :
    ∃ log : List LockEvent,
      loggedCalls (primitives.withPartialApply globals) apply P declaration.name arguments (state, [])
          (Source.Model.leave state bodyState, log) result ∧
        ∀ held : Held, (∀ lock ∈ locksTaken log, held.Free lock) → LockProtocol log held held :=
  have ⟨log, runs⟩ := loggedCalls_of_call (primitives := primitives.withPartialApply globals) (apply := apply)
    (fun step => applied step) (Primitives.closeCallsAt_call declared value bound execution)
  ⟨log, runs [], keeps (runs [])⟩

/-- The calls of closures at a depth keep the locals and make no lock call, when the functions that the module partially
applies make none. -/
theorem loggedGraded_quiet (keeps : primitives.KeepsInPlace)
    (checked : locksChecked P silent paired = true)
    (still : ∀ name ∈ built, lockAct? name = none ∧ silent name = true)
    (given : ∀ below ≤ depth, KeepInPlace (calls below)) :
    ∀ ⦃name : Name⦄ ⦃arguments : List SourceValue⦄ ⦃start final : State × List LockEvent⦄ ⦃result : SourceValue⦄,
      loggedGraded primitives globals P built calls depth name arguments start final result →
        final.1.locals = start.1.locals ∧ final.2 = start.2 := by
  induction depth with
  | zero => exact fun _ _ _ _ _ ⟨_, called, log⟩ => ⟨(given 0 (Nat.le_refl 0) called).1.1, log⟩
  | succ depth ih =>
      rintro name arguments start final result (⟨_, called, log⟩ | ⟨member, _, call⟩)
      · exact ⟨(given (depth + 1) (Nat.le_refl _) called).1.1, log⟩
      · have ⟨plain, silent⟩ := still _ member
        have called := LocksCalled.of_loggedCalls (paired := paired) (keeps.withPartialApply globals).counted
          (fun step => LoggedApply.quiet (ih fun below le => given below (Nat.le_succ_of_le le)) step) checked call
        exact ⟨called.locals, called.silents plain silent⟩

/-- **The check of a module for the function `name`**: the functions outside `loud` take no lock, those of `paired` give
back what they take, `name` is one of these, and the functions `built` of closures take none. -/
def keepsLocksCheck (P : List (Decl .impure)) (loud paired built : List Name) (name : Name) : Bool :=
  locksChecked P (fun function => !loud.contains function) (fun function => paired.contains function) &&
    ((lockAct? name).isNone && paired.contains name) &&
      built.all fun function => (lockAct? function).isNone && !loud.contains function

variable {loud pairs : List Name} {name : Name}

/-- A function that gives back what it takes keeps the protocol. -/
private theorem KeepsLocks.of_called {apply : SourceValue → List SourceValue → LoggedStep}
    (called : ∀ {arguments : List SourceValue} {start final : State × List LockEvent} {result : SourceValue},
      loggedCalls (primitives.withPartialApply globals) apply P name arguments start final result →
        LocksCalled silent paired name arguments start final result)
    (plain : lockAct? name = none) (given : paired name = true) : KeepsLocks primitives globals apply P name := by
  intro _ _ _ log _ call
  obtain ⟨made, added, follows⟩ := (called call).paireds plain given
  obtain rfl : log = made := added
  exact follows

/-- **A function of a module that passes the check keeps the lock protocol** (`KeepsLocks`), for all primitives that
keep the locals and every module, when the module applies no closure. -/
theorem keepsLocks_of_check (keeps : primitives.KeepsInPlace)
    (checked : keepsLocksCheck P loud pairs [] name = true) :
    KeepsLocks primitives globals (fun _ _ _ _ _ => False) P name := by
  simp only [keepsLocksCheck, Bool.and_eq_true, Option.isNone_iff_eq_none] at checked
  obtain ⟨⟨module, plain, given⟩, _⟩ := checked
  exact .of_called (fun call => LocksCalled.of_loggedCalls (keeps.withPartialApply globals).counted
    (fun step => step.elim) module call) plain given

/-- **A function of a module that passes the check keeps the lock protocol at every nesting depth of closures**
(`KeepsLocksDeep`), for all primitives that keep the locals and constructors, and every module. -/
theorem keepsLocksDeep_of_check (keeps : primitives.KeepsInPlace)
    (checked : keepsLocksCheck P loud pairs built name = true) :
    KeepsLocksDeep primitives globals P built name := by
  simp only [keepsLocksCheck, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true] at checked
  obtain ⟨⟨module, plain, given⟩, quiet⟩ := checked
  exact fun _ _ kept => .of_called (fun call =>
    LocksCalled.of_loggedCalls (keeps.withPartialApply globals).counted
      (fun step => LoggedApply.quiet (loggedGraded_quiet keeps module quiet kept) step) module call) plain given

end Depth

end CertiLean.CompCert.V318.Concrete.Runtime
