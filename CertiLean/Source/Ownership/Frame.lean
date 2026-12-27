/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Source.Ownership.ReuseRun

/-! # Executing reference operations in different local frames -/

@[expose] public section

namespace CertiLean.Runtime

/-- A field release reads the object and its child, never a local variable. -/
theorem ConstructorReleaseField.withLocals {a k : Nat} {s t : State}
    (run : ConstructorReleaseField a k s t) (locals : Lean.FVarId → Option Value) :
    ConstructorReleaseField a k {s with locals} {t with locals} := by
  cases run with
  | intro first ctor index release last shape field =>
    exact .intro (state := {s with locals}) first ctor index (release.withLocals locals) last shape field

/-- Clearing each consumed field works in any frame. -/
theorem ConstructorReleaseFields.withLocals {a k count : Nat} {s t : State}
    (run : ConstructorReleaseFields a k count s t) (locals : Lean.FVarId → Option Value) :
    ConstructorReleaseFields a k count {s with locals} {t with locals} := by
  induction run with
  | zero => exact .zero ..
  | succ step _ ih => exact .succ (step.withLocals locals) ih

/-- The count operation works at the current instruction after its argument
has been loaded from the caller's locals. -/
theorem Increment.inFrame {v : Value} {n : Nat} {check persistent : Bool} {s t : State}
    (step : Increment v n check persistent s t) (caller : State)
    (heap : caller.heap = s.heap) (next : caller.next = s.next) :
    Increment v n check persistent caller (Source.Model.leave caller t) := by
  have eq : {s with locals := caller.locals} = caller := by
    simp [← heap, ← next]
  exact eq ▸ step.withLocals caller.locals

/-- Both known-arity and generic decrements are independent of the local frame.
A known-arity decrement can release several constructor fields before freeing. -/
theorem ReferenceDecrement.inFrame {v : Value} {n : Nat} {check persistent : Bool}
    {s t : State} {known : Option Nat}
    (step : ReferenceDecrement v n check persistent known s t) (caller : State)
    (heap : caller.heap = s.heap) (next : caller.next = s.next) :
    ReferenceDecrement v n check persistent known caller (Source.Model.leave caller t) := by
  have eq : {s with locals := caller.locals} = caller := by
    simp [← heap, ← next]
  have run : ReferenceDecrement v n check persistent known {s with locals := caller.locals}
      {t with locals := caller.locals} := by
    cases step with
    | persistent => exact .persistent ..
    | taggedChecked _ _ one => exact .taggedChecked _ _ one _
    | genericHeap one release => exact .genericHeap one (release.withLocals caller.locals)
    | knownShared one found count release =>
        exact .knownShared one found count (release.withLocals caller.locals)
    | knownExclusive one found ctor count fits release =>
        exact .knownExclusive (state := {s with locals := caller.locals}) one found ctor count fits (release.withLocals caller.locals)
  rw [eq] at run
  exact run

end CertiLean.Runtime
