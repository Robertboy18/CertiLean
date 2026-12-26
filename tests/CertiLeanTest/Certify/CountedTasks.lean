/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim
import CertiLeanCertify.Extern

/-!
# Programs that start tasks and use promises

* One function for each row of `Source.Model.foreignCalls` that starts a task or makes a promise. The
  closure and the task that such a call takes over get thread-shared counts, with all that they reach
  (`lean_mark_mt`), and the new task has no value yet.
* One for each operation of `Source.Model.PromiseOp`, and two that use a promise together with a task.
* One for each operation of `Source.Model.WaitOp`, which return the value of a task, and one for each row that borrows
  a task.
* `Task.pure` after a release, with and without a call of a closure. The object that it makes needs
  nothing of the release invariant.

The claims hold for every interleaving with other threads, among them the one that runs a closure. What it
computes is no part of a claim, and the report says both in the scope.
-/

namespace CertiLeanTest.Certify.CountedTasks

open Lean

/-! ## Pure tasks -/

/-- Counts a list on another thread. The closure holds the list, whose cells get thread-shared counts. -/
def lengthLater (xs : List Nat) : Task Nat := Task.spawn fun _ => xs.length

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lengthLater

/-- Starts two tasks on one list. The second call finds the list with a shared count and stops there. -/
def lengthTwice (xs : List Nat) : Task Nat × Task Nat :=
  (Task.spawn fun _ => xs.length, Task.spawn fun _ => xs.length + 1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lengthTwice

/-- Works on the value of a task when it is there. -/
def scaled (factor : Nat) (count : Task Nat) : Task Nat := count.map (factor * ·)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean scaled

/-- Starts a second task when the first has its value. -/
def lengthAfter (name : Task String) : Task Nat := name.bind fun text => Task.spawn fun _ => text.length

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lengthAfter

/-! ## Tasks with effects, which the task manager keeps alive -/

/-- Writes a line on another thread. -/
def logLater (file : IO.FS.Handle) (line : String) : BaseIO (Task (Except IO.Error Unit)) :=
  BaseIO.asTask (file.putStrLn line).toBaseIO

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean logLater

/-- Stores the value of a task when it is there. -/
def storeLater (count : Task Nat) (total : IO.Ref Nat) : BaseIO (Task Unit) :=
  BaseIO.mapTask (fun n => total.modify (· + n)) count

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean storeLater

/-- Starts another task when the first has its value. -/
def thenLater (count : Task Nat) (total : IO.Ref Nat) : BaseIO (Task Unit) :=
  BaseIO.bindTask count fun n => storeLater (.pure n) total

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean thenLater

/-! ## Promises -/

/-- Makes a promise for a list of numbers. -/
def promised : BaseIO (IO.Promise (List Nat)) := IO.Promise.new

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean promised

/-- Gives a promise its value. The task of the promise gets `some numbers`, with thread-shared counts. -/
def fulfilled (promise : IO.Promise (List Nat)) (numbers : List Nat) : BaseIO Unit := promise.resolve numbers

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fulfilled

/-- The task of a promise. -/
def awaited (promise : IO.Promise (List Nat)) : Task (Option (List Nat)) := promise.result?

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean awaited

/-- A promise that has its value. -/
def kept (numbers : List Nat) : BaseIO (IO.Promise (List Nat)) := do
  let promise ← IO.Promise.new
  promise.resolve numbers
  return promise

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean kept

/-- Works on the value of a promise when it is there, on the thread that resolves the promise. -/
def firstOf (promise : IO.Promise (Nat × Nat)) : Task Nat :=
  promise.result?.map (sync := true) fun | some pair => pair.1 | none => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstOf

/-- Resolves a promise on another thread. -/
def later (n : Nat) : BaseIO (Task (Option Nat)) := do
  let promise ← IO.Promise.new
  discard <| BaseIO.asTask (promise.resolve (n + 1))
  return promise.result?

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean later

/-! ## The value and the state of a task -/

/-- Waits for a task. -/
def afterwards (count : Task Nat) : Nat := count.get + 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean afterwards

/-- Waits for a task at this place of a program with effects. -/
def waited (count : Task Nat) (total : IO.Ref Nat) : BaseIO Unit := do total.set (← IO.wait count)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean waited

/-- Waits for one of two tasks. -/
def firstDone (one two : Task Nat) : BaseIO Nat := IO.waitAny [one, two]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstDone

/-- Whether a task has its value. -/
def settled (count : Task Nat) : BaseIO Bool := return (← IO.getTaskState count) matches .finished

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean settled

/-- Cancels a task and still waits for it. -/
def stopped (count : Task Nat) : BaseIO Nat := do
  IO.cancel count
  IO.wait count

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean stopped

/-- `IO.Option.getOrBlock!`, which is private in its module. -/
elab "getOrBlock% " option:term : term => do
  let blocks ← Meta.mkConstWithFreshMVarLevels CertiLean.Source.Model.WaitOp.option.name
  Elab.Term.elabAppArgs blocks #[] #[.stx option] none (explicit := false) (ellipsis := false)

/-- The value that `Promise.result!` takes out of the option of a promise. -/
def unwrapped (option : Option Nat) : Nat := (getOrBlock% option) + 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean unwrapped

/-! ## Finished tasks beside releases -/

/-- Applies `f` and releases the pair before it makes the finished task. -/
def answered (f : Nat → Nat) (pair : Nat × Nat) : Task Nat := Task.pure (f pair.1)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean answered

/-- The same release without a closure. -/
def finished (pair : Nat × Nat) : Task Nat := Task.pure pair.1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean finished

/-! ## Reports -/

run_meta do
  let env ← getEnv
  let functions : List (Name × String) := [(``lengthLater, "lean_task_spawn"),
    (``lengthTwice, "lean_task_spawn"), (``scaled, "lean_task_map"), (``lengthAfter, "lean_task_bind"),
    (``logLater, "lean_io_as_task"), (``storeLater, "lean_io_map_task"),
    (``thenLater, "lean_io_bind_task"), (``promised, "lean_io_promise_new"),
    (``fulfilled, "lean_io_promise_resolve"), (``awaited, "lean_io_promise_result_opt"),
    (``kept, "lean_io_promise_resolve"), (``firstOf, "lean_task_map"), (``later, "lean_io_as_task"),
    (``afterwards, "lean_task_get_own"), (``waited, "lean_io_wait"), (``firstDone, "lean_io_wait_any"),
    (``settled, "lean_io_get_task_state"), (``stopped, "lean_io_cancel"),
    (``unwrapped, "lean_option_get_or_block"),
    (``answered, "lean_task_pure"), (``finished, "lean_task_pure")]
  for (function, symbol) in functions do
    -- The report names the C function among the trusted ones.
    let (externs, _, _) ← CertiLeanCertify.implementationCallees function
    unless externs.any (·.2 == some symbol) do
      throwError "{function}: {symbol} is not among the external functions"
    let claim := function ++ `certified.refines
    let some info := env.find? claim | throwError "{claim} is missing"
    unless (CertiLeanCertify.unlistedPremises env claim info.type).isEmpty do
      throwError "{claim}: {CertiLeanCertify.unlistedPremises env claim info.type}"
    -- At the memories of the program nothing is left to ask of a caller, except of one that passes a closure.
    -- A function with a closure that captures nothing has it as a closed term, which the initial memory holds.
    let initial := function ++ `certified.refines_initial_statics
    let final := if env.contains initial then initial else function ++ `certified.refines_reached
    let premises := (CertiLeanCertify.claimReport env final).1
    if function == ``answered then
      unless premises.any fun found => found.size == 1 &&
          found.all (·.startsWith "ArgumentClosuresRun calls ") do
        throwError "{final}: {premises}"
    else unless premises == some #[] do throwError "{final}: {premises}"
    -- The claim is about every interleaving, and the report says so.
    let scope := (CertiLeanCertify.claimReport env final).2
    unless (scope.splitOn "it holds for every interleaving with other threads").length == 2 do
      throwError "{final}: {scope}"

end CertiLeanTest.Certify.CountedTasks
