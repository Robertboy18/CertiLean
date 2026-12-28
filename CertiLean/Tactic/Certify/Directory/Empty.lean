/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Directory.Read
public import CertiLean.Source.Claim.TableHeap

/-!
# The singleton used for an empty directory

An empty listing has the shape of an empty directory result in the system
answer relation. The only new object is the successful IO result. Its sole
field holds the address of the persistent array from `initialize_object`
(object.cpp:2976–2977). That address is independent of the path and can be
shared by several calls.
-/

@[expose] public section

namespace CertiLean.Source.Model.DirectoryRead

open CertiLean.Runtime

/-- The object installed by `lean_alloc_array(0, 0)` and `mark_persistent`. -/
def Root (s : State) (root : Address) : Prop :=
  s.heap root = some ⟨⟨.uncounted, SpecialTag.array.encode, 0⟩, .array 0 0 []⟩

/-- Only the result wrapper is new. Its argument is the runtime root. -/
def wrapper : Answer := .node 0 [.argument 0] []

/-- An empty response is a choice of the system on a valid path. -/
def Empty (gives : ForeignAnswers) (path : String) : Prop :=
  path.contains '\x00' = false ∧ gives.has row [.text path] (.directory 0 [])

/-- The path is borrowed, and the runtime root has its persistent header at this call. -/
def EmptyStep (root : Address) (gives : ForeignAnswers) (args : List Value)
    (s t : State) (v : Value) : Prop :=
  ∃ path arg world, args = [arg, world] ∧ StringAt s path arg ∧ Empty gives path ∧
    Root s root ∧ wrapper.run [.heap root] s = (t, v)

/-- Directory reads including the path errors and both kinds of successful result. -/
def Step (root : Address) (gives : ForeignAnswers) (args : List Value)
    (s t : State) (v : Value) : Prop :=
  row.Step (answers gives) args s t v ∨ EmptyStep root gives args s t v

/-- Exactly one row is added to the ordinary counted source. -/
def full (root : Address) (gives : ForeignAnswers) : CallTable Unit where
  name _ := row.name
  symbol _ := row.symbol
  dropped _ := row.dropped
  Step _ := Step root gives
  name_inj := fun _ => rfl

variable {gives : ForeignAnswers} {root : Address} {args : List Value} {s t : State} {v : Value}

/-- On the empty branch the result points to the old array and the new result has a single owner. -/
theorem empty_iff (arg world : Value) :
    EmptyStep root gives [arg, world] s t v ↔
      (∃ path, StringAt s path arg ∧ Empty gives path) ∧ Root s root ∧
        s.allocate (Answer.record 0 [.heap root] []) = (t, v) := by
  constructor
  · rintro ⟨path, arg', world', eq, read, given, found, out⟩
    cases eq
    exact ⟨⟨_, read, given⟩, found, out⟩
  · rintro ⟨⟨path, read, given⟩, found, out⟩
    exact ⟨path, arg, world, rfl, read, given, found, out⟩

/-- Both branches preserve the locals and use only ordinary table changes. -/
theorem Step.frame (step : Step root gives args s t v) :
    (∀ f, t.read f = s.read f) ∧ s.TableStep t := by
  rcases step with fresh | ⟨_, _, _, _, _, _, _, out⟩
  · exact ForeignCall.StepWith.frame fresh
  have frame := wrapper.frame [.heap root] s
  rw [out] at frame
  exact frame

/-- Errors and both successes have the boxed result required by the emitted declaration. -/
theorem Step.isObject (step : Step root gives args s t v) : v.IsObject := by
  rcases step with fresh | ⟨_, _, _, _, _, _, _, out⟩
  · exact ForeignCall.StepWith.isObject fresh rfl
  obtain ⟨_, rfl⟩ := Prod.mk.inj out
  trivial

end CertiLean.Source.Model.DirectoryRead
