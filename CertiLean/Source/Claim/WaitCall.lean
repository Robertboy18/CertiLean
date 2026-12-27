/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim.PromiseCall

import all Init.Meta.Defs
import all Init.Prelude

/-!
# The value of a task that the caller waits for

`Task.get` and `IO.wait` take over a task and return its value. `IO.waitAny` borrows a list of tasks and returns
the value of one of them. `IO.Promise.result!` takes the value of a promise out of an option, which it takes over.
Each returns the value with one more reference, and what the call takes over is released after that (Lean 4.37.0
lean.h:1637, object.cpp:977, 1046, 1070 and 1247, io.cpp:1661, 1665 and 1858).

A step is what the calling thread does at the moment when the value is there. So a call that has to wait has no step
by itself. It has one after a change that gives the task its value (`Change.finish`), and the table of all calls adds
the changes of other threads before and after each step (`CallFamily.Step`). A claim then covers a call that waits,
whichever thread gives the value. A call that never returns has no step, and an execution of the C function that does
not end is none either: a wait for a task that never ends, and the option of a promise that was dropped.

**`IO.waitAny`** reads the tasks one after the other and returns the first that has its value, and other threads can
finish tasks meanwhile. The tasks before the one that it returns had no value when it read them. Nothing else that the
call reads or writes depends on them, so they can as well get their values after the step (`First`).

**The last reference.** `Task.get` and `IO.wait` often have the only reference to the task. Then the call frees it. The
value loses the reference that the task had to it, so it keeps the count that it had before the call (`LastTask`).

Every task here has a count, of one thread or shared: the claims say nothing about the block of a persistent task.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

open PromiseOp (TaskAt)

/-- The calls that return the value of a task or of an option. -/
inductive WaitOp where
  | get
  | wait
  | any
  | option
  deriving DecidableEq

namespace WaitOp

def all : List WaitOp := [.get, .wait, .any, .option]

theorem mem_all (op : WaitOp) : op ∈ all := by cases op <;> decide

/-- `IO.Option.getOrBlock!` is private in `Init.System.Promise`. -/
def name : WaitOp → Name
  | .get => ``Task.get
  | .wait => ``IO.wait
  | .any => ``IO.waitAny
  | .option => .str (.str (.str (.num (.str (.str (.str (.str .anonymous "_private") "Init") "System") "Promise") 0)
    "IO") "Option") "getOrBlock!"

def symbol : WaitOp → String
  | .get => "lean_task_get_own"
  | .wait => "lean_io_wait"
  | .any => "lean_io_wait_any"
  | .option => "lean_option_get_or_block"

/-- The call reads whether a task has its value, and waits for it. -/
def waits : WaitOp → Bool
  | .option => false
  | _ => true

/-- Types, proofs and the state token have no C argument. -/
def dropped : WaitOp → List Bool
  | .get => [true, false]
  | .wait => [true, false, true]
  | .any => [true, false, true, true]
  | .option => [true, true, false]

theorem name_inj {op op' : WaitOp} (h : op.name = op'.name) : op = op' :=
  (by decide +kernel : ∀ p ∈ all, ∀ q ∈ all, p.name = q.name → p = q) op op.mem_all op' op'.mem_all h

/-- **The first task of the list `l` that has a value**, and this value `r`. The tasks before it have none. -/
inductive First (s : State) (r : Value) : Value → Prop
  | here {a t : Address} {o task : HeapObject} {tail : Value} (cell : s.heap a = some o)
      (cons : o.payload = .constructor [.heap t, tail] [] []) (held : TaskAt s t task (.finished r)) :
      First s r (.heap a)
  | later {a t : Address} {o task : HeapObject} {state : TaskState} {tail : Value}
      (cell : s.heap a = some o) (cons : o.payload = .constructor [.heap t, tail] [] [])
      (held : TaskAt s t task state) (waits : ∀ w, state ≠ .finished w) (rest : First s r tail) :
      First s r (.heap a)

theorem First.unique {s : State} {r q l : Value} (left : First s r l) (right : First s q l) : r = q := by
  induction left with
  | here cell cons held =>
    cases right with
    | here cell' cons' held' =>
      cases Option.some.inj (cell.symm.trans cell')
      cases cons.symm.trans cons'
      cases (held.unique held').2
      rfl
    | later cell' cons' held' waits =>
      cases Option.some.inj (cell.symm.trans cell')
      cases cons.symm.trans cons'
      exact absurd (held.unique held').2.symm (waits _)
  | later cell cons held waits _ ih =>
    cases right with
    | here cell' cons' held' =>
      cases Option.some.inj (cell.symm.trans cell')
      cases cons.symm.trans cons'
      exact absurd (held.unique held').2 (waits _)
    | later cell' cons' _ _ rest =>
      cases Option.some.inj (cell.symm.trans cell')
      cases cons.symm.trans cons'
      exact ih rest

/-- **The release of the last reference to a task with the value `r`** (`deactivate_task`, object.cpp:1081): `r` loses
the reference of the task, and then the task is gone. `SynchronousRelease` has no such step. -/
def LastTask (a : Address) (r : Value) (s t : State) : Prop :=
  ∃ o u, TaskAt s a o (.finished r) ∧ o.header.references.Final ∧ SynchronousRelease [r] s [] u ∧
    u.heap a = some o ∧ t = u.eraseObject a

theorem LastTask.unique {a : Address} {r : Value} {s t u : State} (left : LastTask a r s t)
    (right : LastTask a r s u) : t = u := by
  obtain ⟨_, _, -, -, drop, -, rfl⟩ := left
  obtain ⟨_, _, -, -, drop', -, rfl⟩ := right
  rw [drop.final_unique drop']

theorem LastTask.not_release {a : Address} {r : Value} {s t u : State} (last : LastTask a r s t) :
    ¬ SynchronousRelease [.heap a] s [] u := by
  intro drop
  obtain ⟨o, _, held, final, -⟩ := last
  cases drop with
  | tail first _ =>
    cases first with
    | uncounted found counts =>
      cases Option.some.inj (held.found.symm.trans found)
      rw [counts] at final
      cases final
    | nonfinal found decrement =>
      cases Option.some.inj (held.found.symm.trans found)
      generalize o.header.references = count at final decrement
      cases final <;> cases decrement
    | final found _ children =>
      cases Option.some.inj (held.found.symm.trans found)
      rw [held.payload] at children
      cases children

/-- **The value `r` leaves the object at `a`**, which the call has taken over: `r` gets one more reference, and then
the reference to the object is released. A task is freed with its last reference. -/
def Leaves (a : Address) (r : Value) (s t : State) : Prop :=
  r.IsObject ∧ ∃ u, Increment r 1 true false s u ∧ (SynchronousRelease [.heap a] u [] t ∨ LastTask a r u t)

theorem Leaves.unique {a : Address} {r : Value} {s t u : State} (left : Leaves a r s t)
    (right : Leaves a r s u) : t = u := by
  obtain ⟨-, _, inc, left⟩ := left
  obtain ⟨-, _, inc', right⟩ := right
  cases ArrayOp.increment_unique inc inc'
  rcases left with drop | last <;> rcases right with drop' | last'
  · exact drop.final_unique drop'
  · exact absurd drop last'.not_release
  · exact absurd drop' last.not_release
  · exact last.unique last'

theorem Leaves.reads {a : Address} {r : Value} {s t : State} (leaves : Leaves a r s t) (x : FVarId) :
    t.read x = s.read x := by
  obtain ⟨-, _, inc, drop | ⟨_, _, -, -, drop, -, rfl⟩⟩ := leaves
  all_goals exact (drop.preserves_read x).trans (inc.preserves_read _ _ _ _ _ _ x)

/-- The steps of the four calls. The option of `IO.Promise.result!` is `some r`. -/
def Step : WaitOp → List Value → State → State → Value → Prop
  | .get, vs, s, t, r => ∃ α a o, vs = [α, .heap a] ∧ TaskAt s a o (.finished r) ∧ Leaves a r s t
  | .wait, vs, s, t, r => ∃ α a w o, vs = [α, .heap a, w] ∧ TaskAt s a o (.finished r) ∧ Leaves a r s t
  | .any, vs, s, t, r => ∃ α l h w, vs = [α, l, h, w] ∧ r.IsObject ∧ First s r l ∧ Increment r 1 true false s t
  | .option, vs, s, t, r => ∃ α h a o, vs = [α, h, .heap a] ∧ s.heap a = some o ∧
      o.payload = .constructor [r] [] [] ∧ Leaves a r s t

theorem Step.reads {op : WaitOp} {vs s t r} (step : op.Step vs s t r) (x : FVarId) :
    t.read x = s.read x := by
  cases op with
  | get =>
    obtain ⟨_, _, _, -, -, leaves⟩ := step
    exact leaves.reads x
  | wait =>
    obtain ⟨_, _, _, _, -, -, leaves⟩ := step
    exact leaves.reads x
  | any =>
    obtain ⟨_, _, _, _, -, -, -, inc⟩ := step
    exact inc.preserves_read _ _ _ _ _ _ x
  | option =>
    obtain ⟨_, _, _, _, -, -, -, leaves⟩ := step
    exact leaves.reads x

theorem Step.unique {op : WaitOp} {vs s t u r q} (left : op.Step vs s t r)
    (right : op.Step vs s u q) : t = u ∧ r = q := by
  cases op with
  | get =>
    obtain ⟨_, _, _, rfl, held, leaves⟩ := left
    obtain ⟨_, _, _, eq, held', leaves'⟩ := right
    cases eq
    cases (held.unique held').2
    exact ⟨leaves.unique leaves', rfl⟩
  | wait =>
    obtain ⟨_, _, _, _, rfl, held, leaves⟩ := left
    obtain ⟨_, _, _, _, eq, held', leaves'⟩ := right
    cases eq
    cases (held.unique held').2
    exact ⟨leaves.unique leaves', rfl⟩
  | any =>
    obtain ⟨_, _, _, _, rfl, -, first, inc⟩ := left
    obtain ⟨_, _, _, _, eq, -, first', inc'⟩ := right
    cases eq
    cases first.unique first'
    exact ⟨ArrayOp.increment_unique inc inc', rfl⟩
  | option =>
    obtain ⟨_, _, _, _, rfl, found, payload, leaves⟩ := left
    obtain ⟨_, _, _, _, eq, found', payload', leaves'⟩ := right
    cases eq
    cases Option.some.inj (found.symm.trans found')
    cases payload.symm.trans payload'
    exact ⟨leaves.unique leaves', rfl⟩

/-- The value of a task or an option is an object. -/
theorem Step.isObject {op : WaitOp} {vs s t r} (step : op.Step vs s t r) : r.IsObject := by
  cases op with
  | get =>
    obtain ⟨_, _, _, -, -, object, -⟩ := step
    exact object
  | wait =>
    obtain ⟨_, _, _, _, -, -, object, -⟩ := step
    exact object
  | any =>
    obtain ⟨_, _, _, _, -, object, -⟩ := step
    exact object
  | option =>
    obtain ⟨_, _, _, _, -, -, -, object, -⟩ := step
    exact object

def table : CallTable WaitOp := ⟨name, symbol, dropped, Step, name_inj⟩

end WaitOp

end CertiLean.Source.Model
