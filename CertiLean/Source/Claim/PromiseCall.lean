/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.Share
public import CertiLean.Source.Claim.Answer
public import CertiLean.Source.Claim.RefCall

import all Init.Meta.Defs
import all Init.Prelude

/-!
# Resolving a promise, and its task

`IO.Promise.resolve` gives the task of a promise its value, and `IO.Promise.result?` returns that task.
Both borrow the promise. Their steps are exact: they name the promise, its task and the state after the
call (Lean 4.37.0 object.cpp:1354-1372).

* The first `resolve` wraps the value in `some`, gives thread-shared counts to the objects of one thread
  that it reaches (`Shares`), and makes it the value of the task (`Resolves.first`). A later one releases
  its value, and the task keeps the first (`Resolves.later`).
* `result?` returns the task with one more reference.

The promise and its task have a count, of one thread or shared. A persistent promise has no step here.

These are the steps of the calling thread. The changes that other threads make before and after them are added for
all tables at once (`CallFamily.Step`). A task that waits for the promise runs after the promise has its value, on
another thread. One made with `sync := true` runs inside the call of `resolve`. Its closure reaches only objects that
threads share, so what it does to them is also a list of changes after the step.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- The operations on a promise. -/
inductive PromiseOp where
  | resolve
  | result
  deriving DecidableEq

namespace PromiseOp

def all : List PromiseOp := [.resolve, .result]

theorem mem_all (op : PromiseOp) : op ∈ all := by cases op <;> decide

def name : PromiseOp → Name
  | .resolve => ``IO.Promise.resolve
  | .result => ``IO.Promise.result?

def symbol : PromiseOp → String
  | .resolve => "lean_io_promise_resolve"
  | .result => "lean_io_promise_result_opt"

/-- The type argument and the state token have no C argument. -/
def dropped : PromiseOp → List Bool
  | .resolve => [true, false, false, true]
  | .result => [true, false]

theorem name_inj {op op' : PromiseOp} (h : op.name = op'.name) : op = op' :=
  (by decide +kernel : ∀ p ∈ all, ∀ q ∈ all, p.name = q.name → p = q) op op.mem_all op' op'.mem_all h

/-- The object `some v` that `resolve` allocates (`mk_option_some`). It takes over `v`. -/
def someObject (v : Value) : HeapObject := Answer.record 1 [v] []

/-- The object at `a` is a promise with a count, and `task` is its task. -/
def PromiseAt (s : State) (a task : Address) : Prop :=
  ∃ o n, s.heap a = some o ∧ o.header.references.count? = some n ∧ o.payload = .promise task

/-- The object `o` at `a` is a task with a count, in the state `state`. -/
structure TaskAt (s : State) (a : Address) (o : HeapObject) (state : TaskState) : Prop where
  found : s.heap a = some o
  counted : ∃ n, o.header.references.count? = some n
  payload : o.payload = .task state

theorem PromiseAt.unique {s : State} {a t u : Address} (left : PromiseAt s a t)
    (right : PromiseAt s a u) : t = u := by
  obtain ⟨_, _, found, -, payload⟩ := left
  obtain ⟨_, _, found', -, payload'⟩ := right
  cases Option.some.inj (found.symm.trans found')
  cases payload.symm.trans payload'
  rfl

/-- One object is at an address, and a task has one state. -/
theorem TaskAt.unique {s : State} {a : Address} {o p : HeapObject} {one two : TaskState}
    (left : TaskAt s a o one) (right : TaskAt s a p two) : o = p ∧ one = two := by
  cases Option.some.inj (left.found.symm.trans right.found)
  cases left.payload.symm.trans right.payload
  exact ⟨rfl, rfl⟩

/-- A task keeps its count and its state while a new object enters the heap and values are shared. -/
theorem TaskAt.before {s u : State} {v : Value} {vs : List Value} {task : Address} {o : HeapObject}
    {state : TaskState} (shares : ShareRun (s.allocate (someObject v)).1 vs u)
    (after : TaskAt u task o state) : ∃ was, TaskAt s task was state := by
  have old {p : HeapObject} (found : (s.allocate (someObject v)).1.heap task = some p)
      (payload : p.payload = .task state) : s.heap task = some p := by
    by_cases same : task = s.next
    · subst same
      cases Option.some.inj ((Heap.insert_self ..).symm.trans found)
      cases payload
    · exact (Heap.insert_other _ _ _ _ same).symm.trans found
  rcases shares.keeps.2.2 task with same | ⟨p, n, found, single, marked⟩
  · exact ⟨o, old (same.symm.trans after.found) after.payload, after.counted, after.payload⟩
  · cases Option.some.inj (after.found.symm.trans marked)
    exact ⟨p, old found after.payload, ⟨n, by rw [single]; rfl⟩, after.payload⟩

/-- **The task at `task` gets the value `v`**, from the state `s`. -/
inductive Resolves (v : Value) (task : Address) (s t : State) : Prop
  /-- The task has no value yet. The object `some v` is allocated and shared, and becomes its value. -/
  | first {u : State} {o : HeapObject}
      (shares : Shares (.heap s.next) (s.allocate (someObject v)).1 u)
      (held : TaskAt u task o .promised)
      (eq : t = u.replaceObject task { o with payload := .task (.finished (.heap s.next)) })
  /-- The task has its value already. The object `some v` is allocated and released. -/
  | later {o : HeapObject} {w : Value} (held : TaskAt s task o (.finished w))
      (drop : SynchronousRelease [.heap s.next] (s.allocate (someObject v)).1 [] t)

theorem Resolves.unique {v : Value} {task : Address} {s t u : State} (left : Resolves v task s t)
    (right : Resolves v task s u) : t = u := by
  cases left with
  | first shares held eq =>
    cases right with
    | first shares' held' eq' =>
      cases ShareRun.unique shares shares'
      cases (held.unique held').1
      exact eq.trans eq'.symm
    | later held' =>
      obtain ⟨_, was⟩ := held.before shares
      cases (was.unique held').2
  | later held drop =>
    cases right with
    | first shares' held' =>
      obtain ⟨_, was⟩ := held'.before shares'
      cases (was.unique held).2
    | later _ drop' => exact drop.final_unique drop'

/-- Both operations borrow the promise. `resolve` takes over the value and returns `()`, and `result?`
returns the task with one more reference. -/
def Step : PromiseOp → List Value → State → State → Value → Prop
  | .resolve, vs, s, t, r =>
    ∃ α w v p task, vs = [α, v, .heap p, w] ∧ v.IsObject ∧ r = .tagged 0 ∧ PromiseAt s p task ∧
      Resolves v task s t
  | .result, vs, s, t, r =>
    ∃ α p task, vs = [α, .heap p] ∧ r = .heap task ∧ PromiseAt s p task ∧
      Increment r 1 true false s t

theorem Resolves.reads {v : Value} {task : Address} {s t : State} (step : Resolves v task s t)
    (x : FVarId) : t.read x = s.read x := by
  cases step with
  | first shares _ eq =>
    subst eq
    exact shares.keeps.2.1 x
  | later _ drop => exact drop.preserves_read x

theorem Step.reads {op : PromiseOp} {vs s t r} (step : op.Step vs s t r) (x : FVarId) :
    t.read x = s.read x := by
  cases op with
  | resolve =>
    obtain ⟨_, _, _, _, _, -, -, -, -, step⟩ := step
    exact step.reads x
  | result =>
    obtain ⟨_, _, _, -, -, -, inc⟩ := step
    exact inc.preserves_read _ _ _ _ _ _ x

theorem Step.unique {op : PromiseOp} {vs s t u r q} (left : op.Step vs s t r)
    (right : op.Step vs s u q) : t = u ∧ r = q := by
  cases op with
  | resolve =>
    obtain ⟨_, _, _, _, _, rfl, -, rfl, held, step⟩ := left
    obtain ⟨_, _, _, _, _, eq, -, rfl, held', step'⟩ := right
    cases eq
    cases held.unique held'
    exact ⟨step.unique step', rfl⟩
  | result =>
    obtain ⟨_, _, _, rfl, rfl, held, inc⟩ := left
    obtain ⟨_, _, _, eq, rfl, held', inc'⟩ := right
    cases eq
    cases held.unique held'
    exact ⟨ArrayOp.increment_unique inc inc', rfl⟩

/-- `resolve` returns `()` and `result?` a pointer. -/
theorem Step.isObject {op : PromiseOp} {vs s t r} (step : op.Step vs s t r) : r.IsObject := by
  cases op with
  | resolve =>
    obtain ⟨_, _, _, _, _, -, -, rfl, -⟩ := step
    trivial
  | result =>
    obtain ⟨_, _, _, -, rfl, -⟩ := step
    trivial

/-- **An instance in every state**: a new promise is resolved with an immediate object. -/
theorem resolve_step (α w : Value) (n : Nat) (s : State) :
    let made := (Answer.promise false).run [] s
    ∃ t, Step .resolve [α, .tagged n, made.2, w] made.1 t (.tagged 0) ∧
      ∃ o, TaskAt t s.next o (.finished (.heap made.1.next)) := by
  have other (a b : Address) (h : a < b) : a ≠ b := Nat.ne_of_lt h
  let made := (Answer.promise false).run [] s
  have task : made.1.heap s.next = some (Answer.taskObject false .promised) :=
    (Heap.insert_other _ _ _ _ (other _ _ (Nat.lt_succ_self _))).trans (Heap.insert_self ..)
  let some := (made.1.allocate (someObject (.tagged n))).1
  let shared := some.replaceObject made.1.next (someObject (.tagged n)).share
  have share : Shares (.heap made.1.next) some shared :=
    .mark (Heap.insert_self ..) rfl rfl (.tagged .done)
  have kept : shared.heap s.next = Option.some (Answer.taskObject false .promised) :=
    (Heap.insert_other _ _ _ _ (other _ _ (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))).trans
      ((Heap.insert_other _ _ _ _ (other _ _ (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))).trans task)
  exact ⟨_, ⟨α, w, _, _, s.next, rfl, trivial, rfl, ⟨_, 1, Heap.insert_self .., rfl, rfl⟩,
    .first share ⟨kept, ⟨1, rfl⟩, rfl⟩ rfl⟩, _, Heap.insert_self .., ⟨1, rfl⟩, rfl⟩

def table : CallTable PromiseOp := ⟨name, symbol, dropped, Step, name_inj⟩

end PromiseOp

end CertiLean.Source.Model
