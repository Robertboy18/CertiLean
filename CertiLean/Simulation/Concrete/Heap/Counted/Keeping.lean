/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.RunKeeps
public import CertiLean.Runtime.SetGuard
public import CertiLean.Simulation.Concrete.Body.Once.Read
public import CertiLean.Source.Model

import all CertiLean.Runtime.Box

/-!
# Runs and closed calls keep counted objects counted

A fact `counted x` of the setter check (`CertiLean.Runtime.setsGuarded`) survives a call when
the call keeps counted objects counted (`Primitives.KeepsCounted`). This file lifts that property
from the steps of the primitives to whole runs and to the closed calls of a module:

* `Exec.keepsCounted`: every run of the runtime model of primitives that keep counted objects
  counted ends in a state whose heap keeps them (`State.KeepsCounted`, back in the locals of the
  first state);
* `Primitives.KeepsCounted.closedCall`: when the primitives keep counted objects counted, so do
  the primitives whose calls are among the closed calls of a module over them;
* `Source.Model.prims_keepsCounted`: the primitives of the source models of certify keep counted
  objects counted (their literals, boxes and modeled externs allocate counted objects or change
  a count without making it uncounted, and their decrements and deletions free objects or lower
  counts, `SynchronousRelease.keepsCounted`, `ReferenceDecrement.keepsCounted`);
* `Primitives.KeepsCounted.withPartialApply`, `.withWarmCells`: the concrete partial
  application and the warm reads of once-cells keep that property.

All hold for every program, code, state and primitives.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- **A run keeps counted objects counted.** Every run of the runtime model of primitives that
keep counted objects counted ends in a state where every uncounted object was uncounted at the same
address in the first state: writes keep the heap, and `let` evaluations
(`EvalLet.keepsCounted`), field and tag updates (`ObjectSet.keepsCounted`,
`USizeSet.keepsCounted`, `ScalarSet.keepsCounted`, `SetTag.keepsCounted`), increments
(`Increment.keepsCounted`), decrements and deletions keep it (`Exec.keeps`). -/
theorem _root_.CertiLean.Exec.keepsCounted {primitives : Primitives}
    (keeps : primitives.KeepsCounted) {joins : JoinEnv} {state : State} {code : Code .impure}
    {result : ExecResult (model primitives)}
    (execution : Exec (model primitives) joins state code result) :
    state.KeepsCounted { result.state with locals := state.locals } := by
  have heap : ∀ {first second : State}, first.KeepsCounted second →
      first.KeepsCounted { second with locals := first.locals } := fun kept => ⟨rfl, kept.2⟩
  exact (CertiLean.Exec.keeps (rt := model primitives) (fun _ => True)
    (fun first second : State => first.KeepsCounted { second with locals := first.locals })
    (fun _ => ⟨rfl, fun _ found lookup uncounted => ⟨found, lookup, uncounted⟩⟩)
    (fun first second => ⟨rfl, fun address found lookup uncounted =>
      have ⟨middle, middleLookup, middleUncounted⟩ := second.2 address found lookup uncounted
      first.2 address middle middleLookup middleUncounted⟩)
    (fun _ _ _ => ⟨trivial, rfl, fun _ found lookup uncounted => ⟨found, lookup, uncounted⟩⟩)
    (fun evaluation _ => ⟨trivial, heap (EvalLet.keepsCounted keeps evaluation)⟩)
    (fun set _ => ⟨trivial, heap (ObjectSet.keepsCounted set)⟩)
    (fun set _ => ⟨trivial, heap (USizeSet.keepsCounted set)⟩)
    (fun set _ => ⟨trivial, heap (ScalarSet.keepsCounted set)⟩)
    (fun set _ => ⟨trivial, heap (SetTag.keepsCounted set)⟩)
    (fun step _ => ⟨trivial, heap (Increment.keepsCounted step)⟩)
    (fun step _ => ⟨trivial, heap (keeps.decrement step)⟩)
    execution (.inl fun step _ => ⟨trivial, heap (keeps.delete step)⟩) trivial).1.2

/-- **Closed calls keep counted objects counted.** When the primitives keep counted objects
counted, the primitives whose calls `R` are among the closed calls of a module `P` over them
(`closed`) do too: a call of a declaration of `P` binds its parameters on the caller's heap, runs
the body, whose calls keep counted objects counted by induction (`Source.closedCall_induction`,
`Exec.keepsCounted`), and returns to the caller's locals. -/
theorem Primitives.KeepsCounted.closedCall {primitives : Primitives}
    (keeps : primitives.KeepsCounted) {P : List (Decl .impure)}
    {R : Source.CallRel (model primitives)}
    (closed :
      ∀ name arguments state later result, R name arguments state later result →
        Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state later result) :
    Primitives.KeepsCounted { primitives with call := R } :=
  { keeps with
    call := fun called' => by
      have called := closed _ _ _ _ _ called'
      refine Source.closedCall_induction (rt := model primitives)
        (T := fun _ _ state later _ => State.KeepsCounted state later) ?_ ?_ called
      · intro _ _ _ _ _ primitive
        exact keeps.call primitive
      · intro R _ inner d _ body _ _ state entryState _ bodyState binding execution
        have bodyKeeps : Primitives.KeepsCounted { primitives with call := R } :=
          { keeps with call := fun call => inner _ _ _ _ _ call }
        have run := CertiLean.Exec.keepsCounted bodyKeeps execution
        have entry : entryState.heap = state.heap :=
          (CertiLean.bindParams_keeps (holds := fun _ => True)
            (keeps := fun (first second : State) => second.heap = first.heap)
            (fun _ => rfl) (fun first second => second.trans first)
            (fun _ _ _ => ⟨trivial, rfl⟩) binding trivial).2
        refine ⟨rfl, fun address found lookup uncounted => ?_⟩
        obtain ⟨previous, previousLookup, previousUncounted⟩ := run.2 address found lookup uncounted
        rw [entry] at previousLookup
        exact ⟨previous, previousLookup, previousUncounted⟩ }

/-- `Primitives.KeepsCounted.closedCall` at every flag `calls`: at `calls = true` the closed calls
keep counted objects counted; at `calls = false` only the other steps do, and those do not change
with the calls. -/
theorem Primitives.KeepsCountedAt.closedCall {primitives : Primitives} :
    ∀ {calls : Bool}, primitives.KeepsCountedAt calls → ∀ {P : List (Decl .impure)}
      {R : Source.CallRel (model primitives)},
      (∀ name arguments state later result, R name arguments state later result →
        Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state later result) →
      Primitives.KeepsCountedAt { primitives with call := R } calls
  | true, keeps, _, _, closed => Primitives.KeepsCounted.closedCall keeps closed
  | false, steps, _, _, _ => steps.withCalls _ primitives.applyClosure

/-- An erasure keeps counted objects counted: it only removes an object. -/
theorem State.KeepsCounted.eraseObject (state : State) (address : Address) :
    state.KeepsCounted (state.eraseObject address) :=
  ⟨rfl, fun _ found lookup uncounted =>
    ⟨found, (State.eraseObject_heap_some lookup).2, uncounted⟩⟩

/-- A count that a non-final decrement makes uncounted was uncounted. -/
theorem RefCount.uncounted_of_decrementNonfinal {current : RefCount}
    (decrement : current.decrementNonfinal = some .uncounted) : current = .uncounted := by
  rcases current with _ | (_ | _ | _) | (_ | _ | _) | _ <;>
    simp [RefCount.decrementNonfinal] at decrement ⊢

/-- A non-final decrement keeps counted objects counted. -/
theorem DecrementNonfinal.keepsCounted {value : Value} {check persistent : Bool}
    {objects : Option Nat} {state later : State}
    (step : DecrementNonfinal value check persistent objects state later) :
    state.KeepsCounted later := by
  cases step with
  | persistent | taggedChecked => exact State.KeepsCounted.refl _
  | heap lookup decrement =>
      refine State.KeepsCounted.replaceObject lookup fun uncounted => ?_
      simp only [HeapObject.withReferences] at uncounted
      subst uncounted
      exact RefCount.uncounted_of_decrementNonfinal decrement

/-- A step of the release worklist keeps counted objects counted: it keeps the state, lowers a
count without making it uncounted, or erases an object. -/
theorem SynchronousReleaseStep.keepsCounted {worklist worklist' : List Value}
    {state later : State} (step : SynchronousReleaseStep worklist state worklist' later) :
    state.KeepsCounted later := by
  cases step with
  | tagged | uncounted => exact State.KeepsCounted.refl _
  | nonfinal lookup decrement =>
      refine State.KeepsCounted.replaceObject lookup fun uncounted => ?_
      simp only [HeapObject.withReferences] at uncounted
      subst uncounted
      exact RefCount.uncounted_of_decrementNonfinal decrement
  | final => exact State.KeepsCounted.eraseObject _ _

/-- A release keeps counted objects counted. -/
theorem SynchronousRelease.keepsCounted {worklist worklist' : List Value} {state later : State}
    (release : SynchronousRelease worklist state worklist' later) : state.KeepsCounted later := by
  induction release with
  | refl => exact State.KeepsCounted.refl _
  | tail step _ rest => exact step.keepsCounted.trans rest

/-- The release of one constructor field keeps counted objects counted: the release of the child
does, and the field update keeps the count. -/
theorem ConstructorReleaseField.keepsCounted {address : Address} {index : Nat}
    {state later : State} (field : ConstructorReleaseField address index state later) :
    state.KeepsCounted later := by
  cases field with
  | intro _ _ _ release releasedLookup _ _ =>
      refine release.keepsCounted.trans
        (State.KeepsCounted.replaceObject releasedLookup fun uncounted => ?_)
      rw [← uncounted]
      unfold HeapObject.withObjectField
      split <;> rfl

/-- The release of a prefix of constructor fields keeps counted objects counted. -/
theorem ConstructorReleaseFields.keepsCounted {address : Address} {start count : Nat}
    {state later : State} (fields : ConstructorReleaseFields address start count state later) :
    state.KeepsCounted later := by
  induction fields with
  | zero => exact State.KeepsCounted.refl _
  | succ field _ next => exact field.keepsCounted.trans next

/-- A reference decrement keeps counted objects counted: a release does, and the exclusive path
of a known decrement releases fields and erases its object. -/
theorem ReferenceDecrement.keepsCounted {value : Value} {count : Nat}
    {check persistent : Bool} {objects : Option Nat} {state later : State}
    (step : ReferenceDecrement value count check persistent objects state later) :
    state.KeepsCounted later := by
  cases step with
  | persistent | taggedChecked => exact State.KeepsCounted.refl _
  | genericHeap _ release | knownShared _ _ _ release => exact release.keepsCounted
  | knownExclusive _ _ _ _ _ fields =>
      exact fields.keepsCounted.trans (State.KeepsCounted.eraseObject _ _)

/-- A deletion keeps counted objects counted. -/
theorem DeleteObject.keepsCounted {value : Value} {state later : State}
    (step : DeleteObject value state later) : state.KeepsCounted later := by
  cases step with
  | tagged | scalar => exact State.KeepsCounted.refl _
  | heap => exact State.KeepsCounted.eraseObject _ _

/-- A literal keeps counted objects counted: it keeps the state or allocates a counted object. -/
theorem LiteralEvaluation.keepsCounted {limits : RuntimeLimits} {literal : LitValue}
    {state later : State} {value : Value}
    (step : LiteralEvaluation limits literal state later value) :
    state.KeepsCounted later := by
  cases step with
  | natMPZ => exact State.KeepsCounted.allocate _ (by simp [HeapObject.initialMPZ])
  | string => exact State.KeepsCounted.allocate _ (by simp [HeapObject.initialString])
  | _ => exact State.KeepsCounted.refl _

/-- A box keeps counted objects counted: it keeps the state or allocates a counted object. -/
theorem BoxEvaluation.keepsCounted {byteOrder : ByteOrder} {type : Expr} {value : Value}
    {state later : State} {result : Value}
    (step : BoxEvaluation byteOrder type value state later result) :
    state.KeepsCounted later := by
  cases step with
  | uint8 | uint16 | uint32 => exact State.KeepsCounted.refl _
  | _ => exact State.KeepsCounted.allocate _ (by simp [HeapObject.initialBoxedScalar])

/-- **The modeled externs keep counted objects counted** (`Source.Model.Prim`): each keeps the
state, allocates one counted literal or MPZ object, or increments a count and lowers it again
without making it uncounted. -/
theorem _root_.CertiLean.Source.Model.Prim.keepsCounted {function : Name}
    {values : List Value} {state later : State} {result : Value}
    (call : Source.Model.Prim function values state later result) : state.KeepsCounted later := by
  induction call with
  | natAdd _ _ hr | natSub _ _ hr | natMul _ _ hr | natDiv _ _ hr | natLand _ _ hr | natLor _ _ hr
  | natXor _ _ hr | natShiftRight _ _ _ hr => exact hr.keepsCounted
  | intOfNat _ hr =>
      unfold Source.Model.IntOfNatResult at hr
      rcases hr with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩
      · exact State.KeepsCounted.refl _
      · exact State.KeepsCounted.allocate _ (by simp [HeapObject.initialMPZ])
  | intArith _ _ hr =>
      unfold Source.Model.IntOp.Result at hr
      split at hr
      · exact hr.2.keepsCounted
      · unfold Source.Model.IntResult at hr
        rcases hr with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact State.KeepsCounted.refl _
        · exact State.KeepsCounted.allocate _
            (by simp [Source.Model.intObject, HeapObject.initialMPZ])
  | cAlias _ _ _ ih => exact ih
  | natMod _ _ hr =>
      unfold Source.Model.NatModResult at hr
      split at hr
      · exact hr.2.keepsCounted
      · exact hr.keepsCounted
  | intNatAbs _ hk hr =>
      refine State.KeepsCounted.trans ?_ hr.keepsCounted
      unfold Source.Model.NatAbsKept at hk
      split at hk
      · split at hk
        · obtain ⟨_, hi, hd⟩ := hk
          exact hi.keepsCounted.trans hd.keepsCounted
        · exact hk ▸ State.KeepsCounted.refl _
      · exact hk ▸ State.KeepsCounted.refl _
  | _ => exact State.KeepsCounted.refl _

/-- **The source primitives keep counted objects counted.** Every step of `Source.Model.prims`
keeps the locals and leaves no uncounted object where its first state has none: literals, boxes
and modeled externs (`LiteralEvaluation.keepsCounted`, `BoxEvaluation.keepsCounted`,
`Source.Model.Prim.keepsCounted`), unboxing keeps the state, decrements and deletions only lower
counts and free objects (`ReferenceDecrement.keepsCounted`, `DeleteObject.keepsCounted`), and its
partial applications, closure applications, `reset` and `reuse` are empty. -/
theorem _root_.CertiLean.Source.Model.prims_keepsCounted :
    Source.Model.prims.KeepsCounted where
  literal step := LiteralEvaluation.keepsCounted step
  call step := Source.Model.Prim.keepsCounted step
  partialApply step := False.elim step
  applyClosure step := False.elim step
  reset step := False.elim step
  reuse step := False.elim step
  box step := BoxEvaluation.keepsCounted step
  unbox step := by
    rw [UnboxEvaluation.preservesState step]
    exact State.KeepsCounted.refl _
  decrement step := ReferenceDecrement.keepsCounted step
  delete step := DeleteObject.keepsCounted step

/-- Replacing the partial applications of primitives that keep counted objects counted by the
concrete one (`closurePartialApply`) keeps them counted: it allocates a counted closure. -/
theorem Primitives.KeepsCounted.withPartialApply {primitives : Primitives}
    (keeps : primitives.KeepsCounted) (globals : GlobalInfo) :
    (primitives.withPartialApply globals).KeepsCounted :=
  { keeps with
    partialApply := fun step => by
      obtain ⟨_, _, _, _, rfl, _⟩ := closurePartialApply_iff.mp step
      exact State.KeepsCounted.allocate _ (by simp [HeapObject.initialClosure]) }

/-- Answering the calls of the names with a stored value in `cells` by warm reads
(`WarmCellRead`) keeps counted objects counted under primitives that keep them: a warm read keeps
the state. -/
theorem Primitives.KeepsCounted.withWarmCells {primitives : Primitives}
    (keeps : primitives.KeepsCounted) (cells : Name → Option Value) :
    (primitives.withWarmCells cells).KeepsCounted :=
  { keeps with
    call := fun step => by
      dsimp only [Primitives.withWarmCells] at step
      split at step
      · cases step
        exact State.KeepsCounted.refl _
      · exact keeps.call step }

end CertiLean.Runtime
