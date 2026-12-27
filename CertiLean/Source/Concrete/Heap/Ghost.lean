/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.EraseRC

/-!
# Counted source runs as ghost runs

The source model `Runtime.model primitives.withConcreteReferenceEffects` counts references: `inc`
raises the count of an object (`Increment`), `dec` lowers it and frees the objects whose last
reference it drops (`ReferenceDecrement`), and `del` frees an object (`DeleteObject`). The model
`Source.ghostRC` of `Source/EraseRC.lean` keeps the state at those three instructions. This module
relates the two models on code made of object projections, unboxes, calls and reference-count
instructions that ends in a return:

* `State.CountErasure counted ghost`: the two states have the same locals, and every object of
  `counted` is the object of `ghost` at the same address with its count replaced, so the tag, the
  size and the payload agree. It is reflexive and transitive.
* `Increment.countErasure`, `ReferenceDecrement.countErasure` and `DeleteObject.countErasure`: a
  counted `inc`, `dec` or `del` step ends in a state related to the state before it. A count
  changes or objects are freed; no payload of an object that survives changes.
* `CountErasable code`: `code` is object projections `let x := y.i`, `inc`, `dec` and `del`, then
  a `return`.
* `CountErasable.ghost`: every counted run of such code is matched, from every related state, by
  a run under `ghostRC` with the same returned value, and the final states are related.
* `CountErasable.eraseRC`: with `Source.exec_eraseRC_of_ghost`, every counted run of such code
  from `state` is matched by a run of its erasure `Source.eraseRC code` (`inc`, `dec` and `del`
  removed) from `state` in the same model, with the same returned value.
* `CountErasable.of_withCall`: such code makes no call, so its runs under `Source.withCall rt R`
  are runs in `rt`.
* `State.CountErasure.enter`, `.leave`, `.evalArgs`, `.bindParams` and
  `UnboxEvaluation.of_countErasure`: the relation is kept by the frames of a call, argument
  evaluation, parameter binding and the concrete unbox.
* `CallErasable primitives calls code`: `CountErasable` code with unboxes (when the unbox of
  `primitives` is `UnboxEvaluation`) and full applications of the names `calls`.
* `CallErasable.eraseRC`: every run of such code under a call relation `counted` is matched, from
  every related state, by a run of `Source.eraseRC code` under a call relation `erased` that
  matches the calls of `counted` in the same way.
* `CallErasable.eraseRC_of_closedCall`: when the bodies of the names `calls` of a module `P` are
  such code, every closed call of `P` of such a name is matched, from every related state, by a
  closed call of the erased module `P.map Source.eraseRCDecl` with the same result; the callees
  call each other to any depth.

Compiler IR → C refinement: each result is an inclusion of source runs or closed calls, the counted one in
the ghost or erased one, with the same returned value.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- Setting the count of an object to its own count with `withReferences` gives back the object. -/
@[simp]
theorem HeapObject.withReferences_eq_self (object : HeapObject) :
    object.withReferences object.header.references = object := by
  cases object
  rfl

/--
`counted.CountErasure ghost`: `counted` and `ghost` have the same locals, and every object of
`counted` is, up to its count, the object of `ghost` at the same address: the object of `ghost` is
the object of `counted` with some count (`HeapObject.withReferences`), so the tag, the size and the
payload agree. `ghost` may hold objects that `counted` has freed.
-/
structure State.CountErasure (counted ghost : State) : Prop where
  locals : counted.locals = ghost.locals
  objects : ∀ address object, counted.heap address = some object →
    ∃ references, ghost.heap address = some (object.withReferences references)

namespace State.CountErasure

/-- `State.CountErasure` is reflexive: every state is a count erasure of itself. -/
theorem refl (state : State) : state.CountErasure state :=
  ⟨rfl, fun _ object lookup => ⟨object.header.references, by simpa using lookup⟩⟩

/-- `State.CountErasure` is transitive: if `first.CountErasure second` and `second.CountErasure third`, then
`first.CountErasure third`. -/
theorem trans {first second third : State} (left : first.CountErasure second)
    (right : second.CountErasure third) :
    first.CountErasure third :=
  ⟨left.locals.trans right.locals, fun address object lookup => by
    obtain ⟨references, lookup'⟩ := left.objects address object lookup
    obtain ⟨references', lookup''⟩ := right.objects address _ lookup'
    exact ⟨references', by simpa using lookup''⟩⟩

/-- Related states read the same value at every free variable: `counted.CountErasure ghost` implies `counted.read fvarId
= ghost.read fvarId`. -/
theorem read {counted ghost : State} (erasure : counted.CountErasure ghost) (fvarId : FVarId) :
    counted.read fvarId = ghost.read fvarId :=
  congrFun erasure.locals fvarId

/-- Writing the same value to the same free variable of two related states keeps them related by `State.CountErasure`.
-/
theorem write {counted ghost : State} (erasure : counted.CountErasure ghost) (fvarId : FVarId)
    (value : Value) :
    (counted.write fvarId value).CountErasure (ghost.write fvarId value) :=
  ⟨by unfold State.write; rw [erasure.locals], erasure.objects⟩

/-- Replacing the count of an object gives a state related to the state before. -/
theorem replaceReferences {state : State} {address : Address} {object : HeapObject}
    (lookup : state.heap address = some object) (references : RefCount) :
    (state.replaceObject address (object.withReferences references)).CountErasure state :=
  ⟨rfl, fun candidate found foundLookup => by
    simp only [State.replaceObject] at foundLookup
    by_cases same : candidate = address
    · rw [same, Heap.insert_self] at foundLookup
      cases foundLookup
      exact ⟨object.header.references, by simpa [same] using lookup⟩
    · rw [Heap.insert_other _ _ _ _ same] at foundLookup
      exact ⟨found.header.references, by simpa using foundLookup⟩⟩

/-- Freeing an object gives a state related to the state before. -/
theorem eraseObject (state : State) (address : Address) :
    (state.eraseObject address).CountErasure state :=
  ⟨rfl, fun candidate object lookup => by
    simp only [State.eraseObject] at lookup
    by_cases same : candidate = address
    · rw [same, Heap.erase_self] at lookup
      cases lookup
    · rw [Heap.erase_other _ _ _ same] at lookup
      exact ⟨object.header.references, by simpa using lookup⟩⟩

/-- Entering a fresh frame (`Source.Model.enter`) keeps the relation. -/
theorem enter {counted ghost : State} (erasure : counted.CountErasure ghost) :
    (Source.Model.enter counted).CountErasure (Source.Model.enter ghost) :=
  ⟨rfl, erasure.objects⟩

/-- Returning to related callers (`Source.Model.leave`) from related callee states keeps the
relation. -/
theorem leave {counted ghost countedCallee ghostCallee : State}
    (erasure : counted.CountErasure ghost) (callee : countedCallee.CountErasure ghostCallee) :
    (Source.Model.leave counted countedCallee).CountErasure
      (Source.Model.leave ghost ghostCallee) :=
  ⟨erasure.locals, callee.objects⟩

/-- An argument evaluates to the same value in related states, for every two primitive sets. -/
theorem evalArg {primitives primitives' : Primitives} {counted ghost : State}
    (erasure : counted.CountErasure ghost) {argument : Arg .impure} {value : Value} :
    EvalArg (model primitives) counted argument value →
      EvalArg (model primitives') ghost argument value
  | .erased => .erased
  | .fvar read => .fvar ((erasure.read _).symm.trans read)

/-- Arguments evaluate to the same values in related states, for every two primitive sets. -/
theorem evalArgs {primitives primitives' : Primitives} {counted ghost : State}
    (erasure : counted.CountErasure ghost) :
    ∀ {arguments : List (Arg .impure)} {values : List Value},
      EvalArgs (model primitives) counted arguments values →
        EvalArgs (model primitives') ghost arguments values
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (erasure.evalArg head) (evalArgs erasure tail)

/-- Binding parameters in related states gives related states, for every two primitive sets. -/
theorem bindParams {primitives primitives' : Primitives} :
    ∀ {parameters : List (Param .impure)} {arguments : List Value} {counted ghost bound : State},
      counted.CountErasure ghost →
        CertiLean.bindParams (model primitives) parameters arguments counted = some bound →
          ∃ ghostBound,
            CertiLean.bindParams (model primitives') parameters arguments ghost =
                some ghostBound ∧
              bound.CountErasure ghostBound
  | [], [], _, _, _, erasure, binding => by
      cases Option.some.inj binding
      exact ⟨_, rfl, erasure⟩
  | [], _ :: _, _, _, _, _, binding => by simp [CertiLean.bindParams] at binding
  | _ :: _, [], _, _, _, _, binding => by simp [CertiLean.bindParams] at binding
  | parameter :: _, value :: _, _, _, _, erasure, binding => by
      simp only [CertiLean.bindParams] at binding ⊢
      exact bindParams (erasure.write parameter.fvarId value) binding

end State.CountErasure

/-- A counted increment changes one count at most. -/
theorem Increment.countErasure {value : Value} {count : Nat} {check persistent : Bool}
    {state state' : State} (increment : Increment value count check persistent state state') :
    state'.CountErasure state := by
  cases increment with
  | persistent => exact .refl _
  | taggedChecked => exact .refl _
  | heap lookup => exact .replaceReferences lookup _

/-- One step of the synchronous release changes a count or frees an object. -/
theorem SynchronousReleaseStep.countErasure {worklist worklist' : List Value}
    {state state' : State} (step : SynchronousReleaseStep worklist state worklist' state') :
    state'.CountErasure state := by
  cases step with
  | tagged => exact .refl _
  | uncounted => exact .refl _
  | nonfinal lookup _ => exact .replaceReferences lookup _
  | final => exact .eraseObject _ _

/-- The synchronous release changes counts and frees objects. -/
theorem SynchronousRelease.countErasure {worklist worklist' : List Value} {state state' : State}
    (release : SynchronousRelease worklist state worklist' state') :
    state'.CountErasure state := by
  induction release with
  | refl => exact .refl _
  | tail step _ ih => exact ih.trans step.countErasure

/--
Releasing one field of the constructor at `address` changes no payload away from `address`: the
locals are kept, and every other object of the later state is, up to its count, an object of the
earlier one.
-/
theorem ConstructorReleaseField.countErasure_away {address : Address} {index : Nat}
    {state state' : State} (field : ConstructorReleaseField address index state state') :
    state'.locals = state.locals ∧
      ∀ candidate, candidate ≠ address → ∀ object, state'.heap candidate = some object →
        ∃ references, state.heap candidate = some (object.withReferences references) := by
  cases field with
  | intro _ _ _ release _ _ _ =>
      have erasure := release.countErasure
      refine ⟨erasure.locals, fun candidate away object lookup => ?_⟩
      simp only [State.replaceObject] at lookup
      rw [Heap.insert_other _ _ _ _ away] at lookup
      exact erasure.objects candidate object lookup

/-- `ConstructorReleaseField.countErasure_away` for a run of field releases. -/
theorem ConstructorReleaseFields.countErasure_away {address : Address} {start count : Nat}
    {state state' : State} (fields : ConstructorReleaseFields address start count state state') :
    state'.locals = state.locals ∧
      ∀ candidate, candidate ≠ address → ∀ object, state'.heap candidate = some object →
        ∃ references, state.heap candidate = some (object.withReferences references) := by
  induction fields with
  | zero =>
      exact ⟨rfl, fun _ _ object lookup => ⟨object.header.references, by simpa using lookup⟩⟩
  | succ field _ ih =>
      obtain ⟨locals, objects⟩ := field.countErasure_away
      refine ⟨ih.1.trans locals, fun candidate away object lookup => ?_⟩
      obtain ⟨references, lookup'⟩ := ih.2 candidate away object lookup
      obtain ⟨references', lookup''⟩ := objects candidate away _ lookup'
      exact ⟨references', by simpa using lookup''⟩

/-- Releasing the fields of the constructor at `address` and then freeing it. -/
theorem ConstructorReleaseFields.countErasure_eraseObject {address : Address} {start count : Nat}
    {state state' : State} (fields : ConstructorReleaseFields address start count state state') :
    (state'.eraseObject address).CountErasure state := by
  obtain ⟨locals, objects⟩ := fields.countErasure_away
  refine ⟨locals, fun candidate object lookup => ?_⟩
  simp only [State.eraseObject] at lookup
  by_cases same : candidate = address
  · rw [same, Heap.erase_self] at lookup
    cases lookup
  · rw [Heap.erase_other _ _ _ same] at lookup
    exact objects candidate same object lookup

/-- A counted decrement changes counts and frees objects. -/
theorem ReferenceDecrement.countErasure {value : Value} {count : Nat} {check persistent : Bool}
    {objects : Option Nat} {state state' : State}
    (decrement : ReferenceDecrement value count check persistent objects state state') :
    state'.CountErasure state := by
  cases decrement with
  | persistent => exact .refl _
  | taggedChecked => exact .refl _
  | genericHeap _ release => exact release.countErasure
  | knownShared _ _ _ release => exact release.countErasure
  | knownExclusive _ _ _ _ _ release => exact release.countErasure_eraseObject

/-- A deletion frees one object at most. -/
theorem DeleteObject.countErasure {value : Value} {state state' : State}
    (delete : DeleteObject value state state') :
    state'.CountErasure state := by
  cases delete with
  | tagged => exact .refl _
  | scalar => exact .refl _
  | heap _ => exact .eraseObject _ _

/-- An object projection from `counted` is the same projection from a related `ghost`. -/
theorem ObjectProjection.of_countErasure {index : Nat} {value result : Value}
    {counted counted' ghost : State}
    (projection : ObjectProjection index value counted counted' result)
    (erasure : counted.CountErasure ghost) :
    ObjectProjection index value ghost ghost result ∧ counted' = counted := by
  cases projection with
  | constructor lookup payload field =>
      obtain ⟨_, ghostLookup⟩ := erasure.objects _ _ lookup
      exact ⟨.constructor ghostLookup payload field, rfl⟩

/-- An unbox from `counted` is the same unbox from a related `ghost`: it reads a tagged value, or
the tag and the payload of a heap object, which the relation keeps. -/
theorem UnboxEvaluation.of_countErasure {byteOrder : ByteOrder} {type : Lean.Expr}
    {value result : Value} {counted counted' ghost : State}
    (unbox : UnboxEvaluation byteOrder type value counted counted' result)
    (erasure : counted.CountErasure ghost) :
    UnboxEvaluation byteOrder type value ghost ghost result ∧ counted' = counted := by
  cases unbox with
  | uint8 => exact ⟨.uint8, rfl⟩
  | uint16 => exact ⟨.uint16, rfl⟩
  | uint32 => exact ⟨.uint32, rfl⟩
  | uint64 lookup tag payload bytes =>
      obtain ⟨_, ghostLookup⟩ := erasure.objects _ _ lookup
      exact ⟨.uint64 ghostLookup tag payload bytes, rfl⟩
  | usize lookup tag payload =>
      obtain ⟨_, ghostLookup⟩ := erasure.objects _ _ lookup
      exact ⟨.usize ghostLookup tag payload, rfl⟩
  | float lookup tag payload bytes =>
      obtain ⟨_, ghostLookup⟩ := erasure.objects _ _ lookup
      exact ⟨.float ghostLookup tag payload bytes, rfl⟩
  | float32 lookup tag payload bytes =>
      obtain ⟨_, ghostLookup⟩ := erasure.objects _ _ lookup
      exact ⟨.float32 ghostLookup tag payload bytes, rfl⟩

end CertiLean.Runtime

namespace CertiLean.Simulation.Concrete.Heap

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/--
`CountErasable code`: `code` is object projections `let x := y.i`, `inc`, `dec` and `del`
instructions in any order, then a `return`.
-/
inductive CountErasable : Code .impure → Prop where
  | oproj {decl : LetDecl .impure} {next : Code .impure} {index : Nat} {fvarId : FVarId}
      (value : decl.value = .oproj index fvarId) (rest : CountErasable next) :
      CountErasable (.let decl next)
  | inc {fvarId : FVarId} {count : Nat} {check persistent : Bool} {next : Code .impure}
      (rest : CountErasable next) :
      CountErasable (.inc fvarId count check persistent next)
  | dec {fvarId : FVarId} {count : Nat} {check persistent : Bool} {objects : Option Nat}
      {next : Code .impure} (rest : CountErasable next) :
      CountErasable (.dec fvarId count check persistent objects next)
  | del {fvarId : FVarId} {next : Code .impure} (rest : CountErasable next) :
      CountErasable (.del fvarId next)
  | ret (fvarId : FVarId) : CountErasable (.return fvarId)

/--
**Counted runs are ghost runs (compiler IR → C refinement).** For every primitive set, every run of
count-erasable code in the counted model `Runtime.model primitives.withConcreteReferenceEffects`
that returns `value` from `state` is matched, from every state `ghost` related to `state`
(`State.CountErasure`), by a run of the same code under `Source.ghostRC` of that model that
returns `value`, and the final states are related.
-/
theorem CountErasable.ghost {primitives : Primitives} {code : Code .impure}
    (erasable : CountErasable code) {joins : JoinEnv} {state ghost final : State}
    {value : Value} (erasure : state.CountErasure ghost)
    (run : Exec (model primitives.withConcreteReferenceEffects) joins state code
      (.returned value final)) :
    ∃ ghostFinal,
      Exec (Source.ghostRC (model primitives.withConcreteReferenceEffects)) joins ghost code
          (.returned value ghostFinal) ∧
        final.CountErasure ghostFinal := by
  induction erasable generalizing state ghost with
  | oproj valueEq _ ih =>
      obtain ⟨state', result, evaluation, nextRun⟩ := (Exec.let_iff _ _ _ _ _ _).mp run
      rw [valueEq] at evaluation
      obtain ⟨object, objectRead, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
      obtain ⟨ghostProjection, rfl⟩ := ObjectProjection.of_countErasure projection erasure
      obtain ⟨ghostFinal, ghostRun, finalErasure⟩ :=
        ih (erasure := erasure.write _ result) (run := nextRun)
      refine ⟨ghostFinal, (Exec.let_iff _ _ _ _ _ _).mpr ⟨ghost, result, ?_, ghostRun⟩,
        finalErasure⟩
      rw [valueEq]
      exact (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mpr
        ⟨object, (erasure.read _).symm.trans objectRead, ghostProjection⟩
  | inc _ ih =>
      obtain ⟨object, state', objectRead, increment, nextRun⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp run
      obtain ⟨ghostFinal, ghostRun, finalErasure⟩ :=
        ih (erasure := (Increment.countErasure increment).trans erasure) (run := nextRun)
      exact ⟨ghostFinal, (Exec.increment_iff _ _ _ _ _ _ _ _ _).mpr
        ⟨object, ghost, (erasure.read _).symm.trans objectRead, rfl, ghostRun⟩, finalErasure⟩
  | dec _ ih =>
      obtain ⟨object, state', objectRead, decrement, nextRun⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp run
      obtain ⟨ghostFinal, ghostRun, finalErasure⟩ :=
        ih (erasure := (ReferenceDecrement.countErasure decrement).trans erasure) (run := nextRun)
      exact ⟨ghostFinal, (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mpr
        ⟨object, ghost, (erasure.read _).symm.trans objectRead, rfl, ghostRun⟩, finalErasure⟩
  | del _ ih =>
      match run with
      | .delete objectRead deletion nextRun =>
          obtain ⟨ghostFinal, ghostRun, finalErasure⟩ :=
            ih (erasure := (DeleteObject.countErasure deletion).trans erasure) (run := nextRun)
          exact ⟨ghostFinal, .delete ((erasure.read _).symm.trans objectRead) rfl ghostRun,
            finalErasure⟩
  | ret fvarId =>
      obtain ⟨returned, objectRead, resultEq⟩ := (Exec.return_iff _ _ _ _ _).mp run
      cases resultEq
      exact ⟨ghost, .return ((erasure.read _).symm.trans objectRead), erasure⟩

/--
**Counted runs are runs of the erasure (compiler IR → C refinement).** For every primitive set, every run of
count-erasable code in `Runtime.model primitives.withConcreteReferenceEffects` from `state` that
returns `value` is matched by a run of `Source.eraseRC code` in the same model, from `state` with
the erased join points, that returns `value`; its final state agrees with the counted one up to
counts and freed objects.
-/
theorem CountErasable.eraseRC {primitives : Primitives} {code : Code .impure}
    (erasable : CountErasable code) {joins : JoinEnv} {state final : State} {value : Value}
    (run : Exec (model primitives.withConcreteReferenceEffects) joins state code
      (.returned value final)) :
    ∃ erasedFinal,
      Exec (model primitives.withConcreteReferenceEffects) (Source.eraseRCJoins joins) state
          (Source.eraseRC code) (.returned value erasedFinal) ∧
        final.CountErasure erasedFinal := by
  obtain ⟨ghostFinal, ghostRun, finalErasure⟩ := erasable.ghost (.refl state) run
  exact ⟨ghostFinal, Source.exec_eraseRC_of_ghost ghostRun, finalErasure⟩

/--
**Count-erasable code makes no call.** For every runtime model `rt` and call relation `R`, every
run of count-erasable code under `Source.withCall rt R` that returns `value` is a run in `rt` with
the same result: its projections, reference-count instructions and return do not read the call
relation.
-/
theorem CountErasable.of_withCall {rt : RuntimeModel} {R : Source.CallRel rt}
    {code : Code .impure} (erasable : CountErasable code) {joins : JoinEnv} {state : rt.State}
    {value : rt.Value} {final : rt.State}
    (run : Exec (Source.withCall rt R) joins state code (.returned value final)) :
    Exec rt joins state code (.returned value final) := by
  induction erasable generalizing state with
  | oproj valueEq _ ih =>
      obtain ⟨state', result, evaluation, nextRun⟩ := (Exec.let_iff _ _ _ _ _ _).mp run
      rw [valueEq] at evaluation
      obtain ⟨object, objectRead, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
      refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨state', result, ?_, ih nextRun⟩
      rw [valueEq]
      exact .objectProjection objectRead projection
  | inc _ ih =>
      obtain ⟨object, state', objectRead, increment, nextRun⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp run
      exact .increment objectRead increment (ih nextRun)
  | dec _ ih =>
      obtain ⟨object, state', objectRead, decrement, nextRun⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp run
      exact .decrement objectRead decrement (ih nextRun)
  | del _ ih =>
      match run with
      | .delete objectRead deletion nextRun => exact .delete objectRead deletion (ih nextRun)
  | ret fvarId =>
      obtain ⟨returned, objectRead, resultEq⟩ := (Exec.return_iff _ _ _ _ _).mp run
      cases resultEq
      exact .return objectRead

/--
`CallErasable primitives calls code`: `code` is object projections `let x := y.i`, unboxes
`let x := unbox y` when the unbox of `primitives` is the concrete relation `UnboxEvaluation`,
full applications `let x := f ys` of names `f` with `calls f`, `inc` instructions, and `dec` and
`del` instructions when the decrement and deletion of `primitives` refine the concrete relations
(`DecrementRefinement`), in any order, then a `return`.
-/
inductive CallErasable (primitives : Primitives) (calls : Name → Prop) : Code .impure → Prop where
  | oproj {decl : LetDecl .impure} {next : Code .impure} {index : Nat} {fvarId : FVarId}
      (value : decl.value = .oproj index fvarId) (rest : CallErasable primitives calls next) :
      CallErasable primitives calls (.let decl next)
  | unbox {decl : LetDecl .impure} {next : Code .impure} {fvarId : FVarId}
      (unbox_eq : primitives.unbox = UnboxEvaluation primitives.byteOrder)
      (value : decl.value = .unbox fvarId) (rest : CallErasable primitives calls next) :
      CallErasable primitives calls (.let decl next)
  | call {decl : LetDecl .impure} {next : Code .impure} {name : Name}
      {arguments : Array (Arg .impure)} (value : decl.value = .fap name arguments)
      (callable : calls name) (rest : CallErasable primitives calls next) :
      CallErasable primitives calls (.let decl next)
  | inc {fvarId : FVarId} {count : Nat} {check persistent : Bool} {next : Code .impure}
      (rest : CallErasable primitives calls next) :
      CallErasable primitives calls (.inc fvarId count check persistent next)
  | dec {fvarId : FVarId} {count : Nat} {check persistent : Bool} {objects : Option Nat}
      {next : Code .impure} (refinement : DecrementRefinement primitives)
      (rest : CallErasable primitives calls next) :
      CallErasable primitives calls (.dec fvarId count check persistent objects next)
  | del {fvarId : FVarId} {next : Code .impure} (refinement : DecrementRefinement primitives)
      (rest : CallErasable primitives calls next) :
      CallErasable primitives calls (.del fvarId next)
  | ret (fvarId : FVarId) : CallErasable primitives calls (.return fvarId)

/--
**Counted runs with calls are runs of the erasure from every related state (compiler IR → C refinement).**
Let `counted` and `erased` be call relations such that every call by `counted` of a name `f` with
`calls f` from `state` is matched, from every state `ghost` related to `state`
(`State.CountErasure`), by a call by `erased` from `ghost` with the same result to a state related
to the final one. Then every run of `CallErasable primitives calls` code under
`Source.withCall (model primitives) counted` that returns `value` from `state` is matched, from
every `ghost` related to `state` and in every join environment, by a run of `Source.eraseRC code`
under `Source.withCall (model primitives) erased` from `ghost` that returns `value`, and the final
states are related.
-/
theorem CallErasable.eraseRC {primitives : Primitives} {calls : Name → Prop}
    {counted erased : Source.CallRel (model primitives)}
    (callsErase :
      ∀ name, calls name → ∀ arguments state final result ghost,
        State.CountErasure state ghost → counted name arguments state final result →
          ∃ ghostFinal : State,
            erased name arguments ghost ghostFinal result ∧ State.CountErasure final ghostFinal)
    {code : Code .impure} (erasable : CallErasable primitives calls code) {joins : JoinEnv}
    (erasedJoins : JoinEnv) {state ghost final : State} {value : Value}
    (erasure : state.CountErasure ghost)
    (run :
      Exec (Source.withCall (model primitives) counted) joins state code
        (.returned value final)) :
    ∃ ghostFinal,
      Exec (Source.withCall (model primitives) erased) erasedJoins ghost (Source.eraseRC code)
          (.returned value ghostFinal) ∧
        final.CountErasure ghostFinal := by
  induction erasable generalizing state ghost with
  | @oproj decl next index fvarId valueEq _ ih =>
      obtain ⟨state', result, evaluation, nextRun⟩ := (Exec.let_iff _ _ _ _ _ _).mp run
      rw [valueEq] at evaluation
      obtain ⟨object, objectRead, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
      obtain ⟨ghostProjection, rfl⟩ := ObjectProjection.of_countErasure projection erasure
      obtain ⟨ghostFinal, ghostRun, finalErasure⟩ :=
        ih (erasure := erasure.write decl.fvarId result) (run := nextRun)
      refine ⟨ghostFinal, ?_, finalErasure⟩
      simp only [Source.eraseRC]
      refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨ghost, result, ?_, ghostRun⟩
      rw [valueEq]
      exact (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mpr
        ⟨object, (erasure.read _).symm.trans objectRead, ghostProjection⟩
  | @unbox decl next fvarId unboxEq valueEq _ ih =>
      obtain ⟨state', result, evaluation, nextRun⟩ := (Exec.let_iff _ _ _ _ _ _).mp run
      rw [valueEq] at evaluation
      obtain ⟨input, inputRead, unboxStep⟩ := (EvalLet.unbox_iff _ _ _ _ _ _).mp evaluation
      have step : primitives.unbox decl.type input state state' result := unboxStep
      rw [unboxEq] at step
      obtain ⟨ghostStep, rfl⟩ := UnboxEvaluation.of_countErasure step erasure
      obtain ⟨ghostFinal, ghostRun, finalErasure⟩ :=
        ih (erasure := erasure.write decl.fvarId result) (run := nextRun)
      refine ⟨ghostFinal, ?_, finalErasure⟩
      simp only [Source.eraseRC]
      refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨ghost, result, ?_, ghostRun⟩
      rw [valueEq]
      have ghostUnbox : primitives.unbox decl.type input ghost ghost result := by
        rw [unboxEq]
        exact ghostStep
      exact (EvalLet.unbox_iff _ _ _ _ _ _).mpr
        ⟨input, (erasure.read _).symm.trans inputRead, ghostUnbox⟩
  | @call decl next name arguments valueEq callable _ ih =>
      obtain ⟨state', result, evaluation, nextRun⟩ := (Exec.let_iff _ _ _ _ _ _).mp run
      rw [valueEq] at evaluation
      have invert :
          ∀ {runtime : RuntimeModel} {state final : runtime.State} {type : Lean.Expr}
            {name : Name} {arguments : Array (Arg .impure)} {result : runtime.Value},
            EvalLet runtime state type (.fap name arguments) final result →
              ∃ values, EvalArgs runtime state arguments.toList values ∧
                runtime.call name values state final result := by
        intro runtime state final type name arguments result evaluation
        cases evaluation with
        | fullApply arguments calling => exact ⟨_, arguments, calling⟩
      obtain ⟨values, argumentsRun, callRun⟩ := invert evaluation
      obtain ⟨calleeGhost, erasedCall, calleeErasure⟩ :=
        callsErase name callable values state state' result ghost erasure callRun
      obtain ⟨ghostFinal, ghostRun, finalErasure⟩ :=
        ih (erasure := calleeErasure.write decl.fvarId result) (run := nextRun)
      refine ⟨ghostFinal, ?_, finalErasure⟩
      simp only [Source.eraseRC]
      refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨calleeGhost, result, ?_, ghostRun⟩
      rw [valueEq]
      exact .fullApply
        (erasure.evalArgs (primitives := { primitives with call := counted })
          (primitives' := { primitives with call := erased }) argumentsRun)
        erasedCall
  | @inc fvarId count check persistent next _ ih =>
      obtain ⟨object, state', objectRead, increment, nextRun⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp run
      have step : Increment object count check persistent state state' := increment
      obtain ⟨ghostFinal, ghostRun, finalErasure⟩ :=
        ih (erasure := step.countErasure.trans erasure) (run := nextRun)
      refine ⟨ghostFinal, ?_, finalErasure⟩
      simp only [Source.eraseRC]
      exact ghostRun
  | @dec fvarId count check persistent objects next refinement _ ih =>
      obtain ⟨object, state', objectRead, decrement, nextRun⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp run
      have step : primitives.decrement object count check persistent objects state state' :=
        decrement
      obtain ⟨ghostFinal, ghostRun, finalErasure⟩ :=
        ih (erasure := (refinement.decrement step).countErasure.trans erasure) (run := nextRun)
      refine ⟨ghostFinal, ?_, finalErasure⟩
      simp only [Source.eraseRC]
      exact ghostRun
  | @del fvarId next refinement _ ih =>
      match run with
      | .delete (value := object) (state' := state') objectRead deletion nextRun =>
          have step : primitives.delete object state state' := deletion
          obtain ⟨ghostFinal, ghostRun, finalErasure⟩ :=
            ih (erasure := (refinement.delete step).countErasure.trans erasure) (run := nextRun)
          refine ⟨ghostFinal, ?_, finalErasure⟩
          simp only [Source.eraseRC]
          exact ghostRun
  | ret fvarId =>
      obtain ⟨returned, objectRead, resultEq⟩ := (Exec.return_iff _ _ _ _ _).mp run
      cases resultEq
      refine ⟨ghost, ?_, erasure⟩
      simp only [Source.eraseRC]
      exact .return ((erasure.read _).symm.trans objectRead)

/--
**Closed calls of call-erasable bodies are closed calls of the erased module (compiler IR → C refinement).**
Let `calls` be names that no primitive call of `primitives` answers, and let every declaration of
`P` with such a name have a `CallErasable primitives calls` body. Every closed call of `P` over
`model primitives` of a name `f` with `calls f`, from `state` to `final` with `result`, is
matched, from every state `ghost` related to `state` (`State.CountErasure`), by a closed call of
the erased module `P.map Source.eraseRCDecl` of `f` on the same arguments from `ghost` with the
same result, to a state related to `final`. The proof is the closed-call induction
(`Source.closedCall_induction`), with `CallErasable.eraseRC` at each body.
-/
theorem CallErasable.eraseRC_of_closedCall {primitives : Primitives} {P : List (Decl .impure)}
    {calls : Name → Prop}
    (primitive :
      ∀ name arguments state final result,
        primitives.call name arguments state final result → ¬ calls name)
    (bodies :
      ∀ d ∈ P, calls d.name → ∀ body, d.value = .code body → CallErasable primitives calls body)
    {name : Name} (callable : calls name) {arguments : List Value} {state final : State}
    {result : Value}
    (call :
      Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state final result)
    {ghost : State} (erasure : state.CountErasure ghost) :
    ∃ ghostFinal,
      Source.closedCall (rt := model primitives) (P.map Source.eraseRCDecl) primitives.call
          Source.Model.enter Source.Model.leave name arguments ghost ghostFinal result ∧
        final.CountErasure ghostFinal := by
  refine Source.closedCall_induction
    (T := fun name arguments (state final : State) result =>
      calls name → ∀ ghost : State, State.CountErasure state ghost →
        ∃ ghostFinal : State,
          Source.closedCall (rt := model primitives) (P.map Source.eraseRCDecl) primitives.call
              Source.Model.enter Source.Model.leave name arguments ghost ghostFinal result ∧
            State.CountErasure final ghostFinal)
    (fun name arguments state final result step callable =>
      absurd callable (primitive name arguments state final result step))
    ?_ call callable ghost erasure
  intro R _ inner d member body value callArguments callerState entryState callResult bodyState
    binding execution dCallable callerGhost callerErasure
  obtain ⟨ghostEntry, ghostBinding, entryErasure⟩ :=
    State.CountErasure.bindParams (primitives := primitives) (primitives' := primitives)
      callerErasure.enter binding
  obtain ⟨ghostBody, ghostRun, bodyErasure⟩ :=
    (bodies d member dCallable body value).eraseRC
      (counted := R)
      (erased :=
        Source.closedCall (rt := model primitives) (P.map Source.eraseRCDecl) primitives.call
          Source.Model.enter Source.Model.leave)
      (fun name callable arguments state final result ghost erasure step =>
        inner name arguments state final result step callable ghost erasure)
      .empty entryErasure execution
  refine ⟨Source.Model.leave callerGhost ghostBody, ?_, callerErasure.leave bodyErasure⟩
  have erasedValue : (Source.eraseRCDecl d).value = .code (Source.eraseRC body) := by
    simp only [Source.eraseRCDecl, value]
  exact Source.closedCall_body (d := Source.eraseRCDecl d) (List.mem_map_of_mem member)
    erasedValue ghostBinding ghostRun

end CertiLean.Simulation.Concrete.Heap
