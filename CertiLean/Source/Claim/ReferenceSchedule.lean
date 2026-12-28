/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.PersistentRef
public import CertiLean.Source.Claim.CallFamily

/-! # Reading and exchanging references with scheduled changes

At the calling thread's own step either retain the original counted
operation or use the persistent operation. Both use the original
scheduler and all the changes approved by the given foreign environment.
Those changes can affect any shared cell. A write by another thread to
an uncounted receiver is outside `Change.Step`.
-/

@[expose] public section

namespace CertiLean.Source.Model.PersistentRef

open CertiLean.Runtime

/-- Counted and persistent operations at the actual instant of access. -/
def Op.own (op : Op) : CallStep :=
  fun args s t result => op.base.Step args s t result ∨ op.step args s t result

/-- Retain the two operation names, ABI and argument erasures. -/
def scheduled (gives : ForeignAnswers) : CallTable Op :=
  { table with Step := fun op => Beside (gives.others op.base.symbol) op.own }

variable {op : Op} {gives : ForeignAnswers} {args : List Value} {s t : State} {v : Value}

/-- Both instructions are ordinary scheduling points. -/
theorem Op.concurrent (op : Op) :
    CallFamily.concurrent (.fixed .refs) op.base = true := by
  cases op <;> rfl

/-- Lift an existing interleaving without changing its times, states,
storage effects, arguments or returned value. -/
theorem scheduled.of_beside {own : CallStep}
    (included : ∀ ⦃xs x y r⦄, own xs x y r → op.own xs x y r)
    (run : Beside (gives.others op.base.symbol) own args s t v) :
    (scheduled gives).Step op args s t v := by
  obtain ⟨x, allowed, run, eq⟩ := run
  exact ⟨x, allowed, ⟨run.enters, included run.step, run.leaves⟩, eq⟩

/-- Every ordinarily scheduled get or swap remains a step. -/
theorem scheduled.of_ordinary
    (step : CallFamily.Step gives (.fixed .refs) op.base args s t v) :
    (scheduled gives).Step op args s t v :=
  of_beside (own := op.base.Step) (fun _ _ _ _ => Or.inl)
    (CallFamily.Step.of_concurrent op.concurrent step)

/-- Every persistent get or swap with the permitted surrounding changes
is also a step, even when the entered heap differs from the caller's heap. -/
theorem scheduled.of_persistent
    (run : Beside (gives.others op.base.symbol) op.step args s t v) :
    (scheduled gives).Step op args s t v :=
  of_beside (fun _ _ _ _ => Or.inr) run

/-- A returning action in either case supplies an object word. -/
theorem Op.own_object (step : op.own args s t v) : v.IsObject := by
  rcases step with counted | ⟨_, _, _, _, _, _, _, run⟩
  · cases op with
    | get =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, inc⟩ := counted
      cases inc <;> trivial
    | swap =>
      obtain ⟨_, _, _, _, _, _, _, _, obj, _⟩ := counted
      exact obj
  · exact run.object

end CertiLean.Source.Model.PersistentRef
