/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.ReleaseOrder
public import CertiLean.Source.Claim.NameCall

/-!
# Source steps of `panicCore`

`panicCore msg` is `default` in Lean, and its compiled code calls `lean_panic_fn_borrowed` of the
runtime library with the default value, which it borrows, and the message, which it owns. The calls of
`Source.Model.prims` have no such step.

* `PanicOp`, `PanicOp.Step`, `PanicOp.table`: the function as a `CallTable`. The step returns the
  default value itself, with one reference more, and gives up the reference to the message, which is a
  string object: a shared message loses one reference, one that is never counted stays as it is, and
  one with a single reference is freed.
* `PanicOp.Step.reads`, `PanicOp.Step.unique`: the step keeps the locals and is deterministic.
* `PanicOp.step_owned`: an instance in every state, a panic with a new message, which it frees.

The step says nothing about the message on the standard error stream.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- The functions of the runtime library that panic and go on with a default value. -/
inductive PanicOp
  /-- `panicCore`, with a borrowed default value and an owned message. -/
  | core
  deriving DecidableEq

namespace PanicOp

/-- The operations in declaration order. -/
def all : List PanicOp := [.core]

/-- Every operation is listed. -/
theorem mem_all (op : PanicOp) : op ∈ all := by
  cases op
  simp [all]

/-- The Lean extern. -/
def name : PanicOp → Name
  | .core => ``panicCore

/-- The C function. -/
def symbol : PanicOp → String
  | .core => "lean_panic_fn_borrowed"

/-- The C call drops the type. -/
def dropped : PanicOp → List Bool
  | .core => [true, false, false]

/-- The Lean constant determines the operation. -/
theorem name_inj {op op' : PanicOp} (_ : op.name = op'.name) : op = op' := by
  cases op
  cases op'
  rfl

/-- **The source step.** On a type, a default value and a string object, the default value gets one
reference more, then the reference to the message is given up, and the result is the default
value. -/
def Step : PanicOp → List Value → State → State → Value → Prop
  | .core, vs, s, s', r =>
    ∃ type message text middle, vs = [type, r, message] ∧ StringAt s text message ∧
      Increment r 1 true false s middle ∧ SynchronousRelease [message] middle [] s'

/-- A step keeps every variable. -/
theorem Step.reads {op : PanicOp} {vs : List Value} {s s' : State} {r : Value}
    (step : op.Step vs s s' r) (x : FVarId) : s'.read x = s.read x := by
  cases op
  obtain ⟨_, _, _, _, -, -, increment, release⟩ := step
  exact (release.preserves_read x).trans (increment.preserves_read _ _ _ _ _ _ x)

/-- The arguments and the heap determine the result and the final state. -/
theorem Step.unique {op : PanicOp} {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (left : op.Step vs s s₁ r₁) (right : op.Step vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  cases op
  obtain ⟨_, _, _, _, rfl, -, increment, release⟩ := left
  obtain ⟨_, _, _, _, same, -, increment', release'⟩ := right
  cases same
  cases ArrayOp.increment_unique increment increment'
  exact ⟨release.final_unique release', rfl⟩

/-- **An instance in every state**: a panic with a new message, which no other object has, frees the
message. The default value is a tagged one, which has no count. -/
theorem step_owned (type : Value) (payload : Nat) (text : String) (s : State) :
    Step .core [type, .tagged payload, .heap s.next] (s.allocate (.initialString text)).1
      ((s.allocate (.initialString text)).1.eraseObject s.next) (.tagged payload) := by
  have found := s.allocate_lookup (.initialString text)
  exact ⟨type, _, text, _, rfl, ⟨_, _, _, _, _, rfl, found, rfl⟩, .taggedChecked payload 1 _,
    .tail (.final found .singleThreaded rfl) (.refl _ _)⟩

/-- The function as a table of standard externs. -/
def table : CallTable PanicOp :=
  ⟨name, symbol, dropped, Step, name_inj⟩

end PanicOp

end CertiLean.Source.Model
