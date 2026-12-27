/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Once.ObjectCold

import all CertiLean.Runtime.Box

/-!
# The initializer of an object once cell from the claim of its closed term

The object cold claim (`OnceCellsCallRefines`,
`Closing.Input.CalleeEntryReady.onceObjectInitCallRefines`) takes the premise
`ObjectInitRefines program initFunction initRun type` on the initializer of the once cell and the
source run `initRun` of its closed term. This module gives it from a claim of the
closed term's own body, for every program:

* `ClosedInitRun declaration code`: the source runs of the body `code` of the declaration
  `declaration` of a closed term, entered in the frame `Source.Model.enter state` in the model of
  the top-half primitives whose calls of `declaration` run its body, and left by
  `Source.Model.leave`;
* `ClosedInitRun.callRun`: under `CallRefines program function declaration code` of a declaration
  without parameters, every such run is a `ClightCallRun` of `function` from no argument;
* `constructorsCheck cells names code`, `constructorsCheck_keeps` and `constructorsCheck_reach`:
  a check that the body builds
  its result from constructor applications, small `Nat` literals, erased values, boxes, fixed-width
  scalar literals and calls without arguments of the functions `cells` only, with increments
  between them, and its soundness: every
  run of such a body from a frame whose locals named in `names` reach only constructors returns a
  value whose reach in the final heap is made of constructors (`ConstructorReach`), at every
  primitives with the literal semantics and the boxes (`BoxEvaluation`) of the 64-bit runtime
  whose calls of `cells` keep the
  locals and the reach of constructors and return a value that reaches only constructors; such a
  run also keeps every value that reaches only constructors in the objects below the next address
  (`constructorsCheck_keeps`, of which `constructorsCheck_reach` is a corollary);
* `ObjectInitRefines.of_callRefines`: the premise `ObjectInitRefines` at `ClosedInitRun` from
  `CallRefines`, the check at the body, and an IR type that the emitter prints as an object.
* `OnceObjectInitialRefines` and `OnceObjectInitialRefines.of_cold`: the object cold claim from
  the initial memory of the program, at every stored object, from the object cold claim and the
  kernel's check `OnceStatics.cellsDefinedCheck` of the slot and the cell at the 64-bit chunk.

The invariant of `constructorsCheck_reach` is stated over the objects below the next address of the
heap (`reachHeap`): the constructors a run allocates are there, and a later allocation, at the
next address, replaces none of them.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- `ConstructorReach` in a heap holds in every heap that has each object of the first at the
same address. -/
theorem ConstructorReach.mono {heap larger : CertiLean.Runtime.Heap}
    (includes : ∀ address object, heap address = some object → larger address = some object)
    {value : SourceValue} (reach : ConstructorReach heap value) :
    ConstructorReach larger value := by
  induction reach with
  | tagged payload => exact .tagged payload
  | constructor lookup payload _ fields => exact .constructor (includes _ _ lookup) payload fields

/-- A value whose reach is made of constructors is a tagged value or a heap address, so it is an
object, and it has the generated type of every IR type that the emitter prints as an object. -/
theorem ConstructorReach.typed {heap : CertiLean.Runtime.Heap} {value : SourceValue}
    {type : Lean.Expr}
    (object : EmitC.Direct.ofImpureType type = .ok EmitC.Surface.CType.leanObjectPointer)
    (reach : ConstructorReach heap value) :
    GeneratedValueType value type ∧ CertiLean.Runtime.Value.IsObject value := by
  cases reach with
  | tagged payload => exact ⟨.tagged payload type object, trivial⟩
  | constructor => exact ⟨.heap _ type object, trivial⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The objects of the heap of `state` at the addresses below its next address. -/
def reachHeap (state : CertiLean.Runtime.State) : CertiLean.Runtime.Heap :=
  fun address => if address < state.next then state.heap address else none

/-- An object of `reachHeap state` is an object of the heap of `state`. -/
theorem reachHeap_some {state : CertiLean.Runtime.State} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} (found : reachHeap state address = some object) :
    state.heap address = some object := by
  unfold reachHeap at found
  split at found
  · exact found
  · cases found

/-- Every local of `state` whose name is in `names` holds a value whose reach in the objects
below the next address (`reachHeap`) is made of constructors. -/
def ReachLocals (names : List Name) (state : CertiLean.Runtime.State) : Prop :=
  ∀ local_ : FVarId, local_.name ∈ names → ∃ value, state.locals local_ = some value ∧
    ConstructorReach (reachHeap state) value

/-- Whether the argument is erased or a local whose name is in `names`. -/
def reachArg (names : List Name) : Arg .impure → Bool
  | .erased => true
  | .fvar local_ => decide (local_.name ∈ names)
  | .type _ _ => false

/-- Whether the body `code` builds its result from constructors only, from a frame whose locals
named in `names` reach only constructors: a chain of `let`s of constructor applications on erased
arguments or such locals, of `Nat` literals below the bound of immediate values of the 64-bit
runtime, of erased values, of calls without arguments of the functions in `cells`, of boxes of
any local and of fixed-width scalar literals (`UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`),
and of increments, that returns such a local. A `let` adds its local to `names`, except a scalar
literal's, and drops every other name it shadows. -/
def constructorsCheck (cells names : List Name) : Code .impure → Bool
  | .let declaration next =>
      let shadowed := names.filter fun name => decide (name ≠ declaration.fvarId.name)
      let kept := declaration.fvarId.name :: shadowed
      match declaration.value with
      | .ctor _ args => args.toList.all (reachArg names) && constructorsCheck cells kept next
      | .lit (.nat value) =>
          decide (value < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64) &&
            constructorsCheck cells kept next
      | .lit (.str _) => false
      | .lit _ => constructorsCheck cells shadowed next
      | .erased => constructorsCheck cells kept next
      | .fap cell args => decide (cell ∈ cells) && args.isEmpty && constructorsCheck cells kept next
      | .box _ _ => constructorsCheck cells kept next
      | _ => false
  | .inc _ _ _ _ next => constructorsCheck cells names next
  | .return local_ => decide (local_.name ∈ names)
  | _ => false

/-- The values of arguments that `reachArg names` accepts, from a frame of `ReachLocals names`,
reach only constructors. -/
theorem reach_of_evalArgs {primitives : CertiLean.Runtime.Primitives}
    {state : (CertiLean.Runtime.model primitives).State} {names : List Name}
    (locals : ReachLocals names state) :
    ∀ {args : List (Arg .impure)} {values : List (CertiLean.Runtime.model primitives).Value},
      EvalArgs (CertiLean.Runtime.model primitives) state args values →
      args.all (reachArg names) = true →
      ∀ value ∈ values, ConstructorReach (reachHeap state) value := by
  intro args
  induction args with
  | nil =>
      intro values evaluated _ value member
      cases evaluated
      cases member
  | cons arg rest ih =>
      intro values evaluated checked value member
      cases evaluated with
      | cons head tail =>
          simp only [List.all_cons, Bool.and_eq_true] at checked
          cases member with
          | head =>
              cases head with
              | erased => exact .tagged 0
              | fvar read =>
                  simp only [reachArg, decide_eq_true_eq] at checked
                  obtain ⟨found, foundRead, reach⟩ := locals _ checked.1
                  have same : found = value := Option.some.inj (foundRead.symm.trans read)
                  exact same ▸ reach
          | tail _ member => exact ih tail checked.2 value member

/-- The objects of `reachHeap state` stay in `reachHeap` after an allocation. -/
theorem reachHeap_allocate {state : CertiLean.Runtime.State}
    {allocated : CertiLean.Runtime.HeapObject} (address : SourceAddress)
    (object : CertiLean.Runtime.HeapObject) (found : reachHeap state address = some object) :
    reachHeap (state.allocate allocated).1 address = some object := by
  unfold reachHeap at found ⊢
  split at found
  · next below =>
      have other : address ≠ state.next := Nat.ne_of_lt below
      simp [CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert, other,
        Nat.lt_succ_of_lt below, found]
  · cases found

/-- A change of the count of an object of the heap keeps `ConstructorReach` in `reachHeap`. -/
theorem reachHeap_replaceObject {state : CertiLean.Runtime.State} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject} (lookup : state.heap address = some object)
    (references : CertiLean.Runtime.RefCount) {value : SourceValue}
    (reach : ConstructorReach (reachHeap state) value) :
    ConstructorReach
      (reachHeap (state.replaceObject address (object.withReferences references))) value := by
  by_cases below : address < state.next
  · have heap : reachHeap (state.replaceObject address (object.withReferences references)) =
        (reachHeap state).insert address (object.withReferences references) := by
      funext candidate
      by_cases same : candidate = address
      · subst same
        simp [reachHeap, CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert, below]
      · simp [reachHeap, CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert, same]
    rw [heap]
    exact ConstructorReach.insert_withReferences (by simp [reachHeap, below, lookup]) _ reach
  · have heap : reachHeap (state.replaceObject address (object.withReferences references)) =
        reachHeap state := by
      funext candidate
      by_cases lt : candidate < state.next
      · have other : candidate ≠ address := fun equal => below (equal ▸ lt)
        simp [reachHeap, CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.insert, other]
      · simp [reachHeap, CertiLean.Runtime.State.replaceObject, lt]
    rw [heap]
    exact reach

/-- A `let` of a value that reaches only constructors in the objects below the next address of
the state after it, from a state with the same locals whose every value that reaches only
constructors there still does in the state after it, keeps `ReachLocals` at the name of the
`let` and at the other names it does not shadow. -/
theorem ReachLocals.write {names : List Name} {state after : CertiLean.Runtime.State}
    (locals : ReachLocals names state)
    (keeps : ∀ value, ConstructorReach (reachHeap state) value →
      ConstructorReach (reachHeap after) value)
    (sameLocals : after.locals = state.locals) {local_ : FVarId} {value : SourceValue}
    (reach : ConstructorReach (reachHeap after) value) :
    ReachLocals (local_.name :: names.filter fun name => decide (name ≠ local_.name))
      (after.write local_ value) := by
  intro other member
  by_cases same : other.name = local_.name
  · exact ⟨value, by simp [CertiLean.Runtime.State.write, same], reach⟩
  · have kept : other.name ∈ names := by
      simp only [List.mem_cons, same, false_or, List.mem_filter] at member
      exact member.1
    obtain ⟨found, foundRead, foundReach⟩ := locals other kept
    refine ⟨found, ?_, keeps _ foundReach⟩
    simp only [CertiLean.Runtime.State.write, same, ite_false]
    rw [sameLocals]
    exact foundRead

/-- An increment keeps `ReachLocals`: it changes at most the count of one object. -/
theorem ReachLocals.increment {names : List Name} {state after : CertiLean.Runtime.State}
    {value : SourceValue} {count : Nat} {check persistent : Bool}
    (locals : ReachLocals names state)
    (increment : CertiLean.Runtime.Increment value count check persistent state after) :
    ReachLocals names after := by
  cases increment with
  | persistent => exact locals
  | taggedChecked => exact locals
  | heap lookup =>
      intro other member
      obtain ⟨found, foundRead, reach⟩ := locals other member
      exact ⟨found, foundRead, reachHeap_replaceObject lookup _ reach⟩

/-- A `let` of any value keeps `ReachLocals` at the names it does not shadow. -/
theorem ReachLocals.shadow {names : List Name} {state : CertiLean.Runtime.State}
    (locals : ReachLocals names state) (local_ : FVarId) (value : SourceValue) :
    ReachLocals (names.filter fun name => decide (name ≠ local_.name))
      (state.write local_ value) := by
  intro other member
  simp only [List.mem_filter, decide_eq_true_eq] at member
  obtain ⟨found, foundRead, reach⟩ := locals other member.1
  refine ⟨found, ?_, reach⟩
  simp only [CertiLean.Runtime.State.write, member.2, ite_false]
  exact foundRead

/-- The address of a newly allocated object whose object fields reach only constructors in the
objects below the next address reaches only constructors in the objects below the next address
after the allocation. Every state and object. -/
theorem ConstructorReach.allocate {state : CertiLean.Runtime.State}
    {object : CertiLean.Runtime.HeapObject} {objectFields : List SourceValue}
    {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (fields : ∀ field ∈ objectFields, ConstructorReach (reachHeap state) field) :
    ConstructorReach (reachHeap (state.allocate object).1) (state.allocate object).2 :=
  .constructor (object := object)
    (by simp [reachHeap, CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert])
    payload fun field member => (fields field member).mono reachHeap_allocate

/--
**A body of constructors keeps and returns constructor values.**

At every primitives `primitives` whose literal semantics is that of the 64-bit runtime, whose
boxes are those of `BoxEvaluation` (a tagged value or a new object without object fields), and
whose calls without arguments of each function in `cells` keep the locals, keep every value that reaches
only constructors in the objects below the next address, and return such a value, every run of a
body `code` that `constructorsCheck cells names` accepts, from a frame `state` of
`ReachLocals names`, that returns `result` in `final` keeps every value whose reach in the objects
of `state` below its next address (`reachHeap`) is made of constructors, and returns such a value
in `final`: allocations, `Nat` literals and erased values add no object below the old next
address, an increment changes one count, and the calls keep the reach by the premise. This holds
for every body, join environment and state; scalar literals bind no name of `names`.
-/
theorem constructorsCheck_keeps {primitives : CertiLean.Runtime.Primitives}
    (literal :
      primitives.literal = CertiLean.Runtime.LiteralEvaluation
        CertiLean.RuntimeLimits.lean64)
    (box : primitives.box = CertiLean.Runtime.BoxEvaluation primitives.byteOrder)
    {cells : List Name}
    (cellsReach : ∀ cell ∈ cells, ∀ {before after : CertiLean.Runtime.State}
      {value : SourceValue}, primitives.call cell [] before after value →
        after.locals = before.locals ∧
        (∀ kept, ConstructorReach (reachHeap before) kept →
          ConstructorReach (reachHeap after) kept) ∧
        ConstructorReach (reachHeap after) value)
    {joins : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure} {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (exec : Exec (CertiLean.Runtime.model primitives) joins state code outcome) :
    ∀ {names : List Name} {result : SourceValue} {final : CertiLean.Runtime.State},
      constructorsCheck cells names code = true → ReachLocals names state →
      outcome = .returned result final →
        (∀ kept, ConstructorReach (reachHeap state) kept →
          ConstructorReach (reachHeap final) kept) ∧
        ConstructorReach (reachHeap final) result := by
  induction exec with
  | letStep hvalue _ ih =>
      intro names result final checked locals returned
      simp only [constructorsCheck] at checked
      split at checked
      · next info args shape =>
          rw [shape] at hvalue
          cases hvalue with
          | constructor hargs halloc =>
              simp only [Bool.and_eq_true] at checked
              have fields := reach_of_evalArgs locals hargs checked.1
              have halloc : CertiLean.Runtime.ConstructorAllocation info _ _ _ _ := halloc
              unfold CertiLean.Runtime.ConstructorAllocation at halloc
              split at halloc
              · obtain ⟨rfl, rfl⟩ := halloc
                exact ih checked.2 (locals.write (fun _ reach => reach) rfl (.tagged _))
                  returned
              · have after_eq := congrArg Prod.fst halloc
                have value_eq := congrArg Prod.snd halloc
                subst after_eq value_eq
                obtain ⟨keeps, reach⟩ := ih checked.2
                  (locals.write (fun _ reach => reach.mono reachHeap_allocate) rfl
                    (.constructor
                      (object := CertiLean.Runtime.HeapObject.initialConstructor info _)
                      (by simp [reachHeap, CertiLean.Runtime.State.allocate,
                        CertiLean.Runtime.Heap.insert]) rfl
                      fun field member => (fields field member).mono reachHeap_allocate))
                  returned
                exact ⟨fun kept held => keeps kept (held.mono reachHeap_allocate), reach⟩
      · next number shape =>
          rw [shape] at hvalue
          cases hvalue with
          | literal hliteral =>
              have hliteral : primitives.literal (.nat number) _ _ _ := hliteral
              rw [literal] at hliteral
              simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
              cases hliteral with
              | natImmediate =>
                  exact ih checked.2 (locals.write (fun _ reach => reach) rfl (.tagged _))
                    returned
              | natMPZ large => exact absurd checked.1 (Nat.not_lt.mpr large)
      · cases checked
      · next value notNat notString shape =>
          rw [shape] at hvalue
          cases hvalue with
          | literal hliteral =>
              have hliteral : primitives.literal value _ _ _ := hliteral
              rw [literal] at hliteral
              cases hliteral
              all_goals first
                | exact ih checked (locals.shadow _ _) returned
                | exact absurd rfl (notNat _)
                | exact absurd rfl (notString _)
      · next shape =>
          rw [shape] at hvalue
          cases hvalue with
          | erased =>
              exact ih checked (locals.write (fun _ reach => reach) rfl (.tagged 0)) returned
      · next cell args shape =>
          rw [shape] at hvalue
          simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
          obtain ⟨⟨member, empty⟩, rest⟩ := checked
          obtain rfl : args = #[] := Array.isEmpty_iff.mp empty
          cases hvalue with
          | fullApply hargs hcall =>
              cases hargs
              obtain ⟨sameLocals, keeps, reach⟩ := cellsReach cell member hcall
              obtain ⟨keepsRest, reachRest⟩ :=
                ih rest (locals.write keeps sameLocals reach) returned
              exact ⟨fun kept held => keepsRest kept (keeps kept held), reachRest⟩
      · next type boxed shape =>
          rw [shape] at hvalue
          cases hvalue with
          | box _ hbox =>
              have hbox : primitives.box _ _ _ _ _ := hbox
              rw [box] at hbox
              cases hbox
              all_goals first
                | exact ih checked (locals.write (fun _ reach => reach) rfl (.tagged _)) returned
                | obtain ⟨keeps, reach⟩ := ih checked
                    (locals.write (fun _ reach => reach.mono reachHeap_allocate) rfl
                      (ConstructorReach.allocate rfl fun _ member => by cases member)) returned
                  exact ⟨fun kept held => keeps kept (held.mono reachHeap_allocate), reach⟩
      · cases checked
  | increment _ hinc _ ih =>
      intro names result final checked locals returned
      simp only [constructorsCheck] at checked
      obtain ⟨keeps, reach⟩ := ih checked (locals.increment hinc) returned
      refine ⟨fun kept held => keeps kept ?_, reach⟩
      cases hinc with
      | persistent => exact held
      | taggedChecked => exact held
      | heap lookup => exact reachHeap_replaceObject lookup _ held
  | «return» hvalue =>
      intro names result final checked locals returned
      cases returned
      simp only [constructorsCheck, decide_eq_true_eq] at checked
      obtain ⟨found, foundRead, reach⟩ := locals _ checked
      obtain rfl := Option.some.inj (foundRead.symm.trans hvalue)
      exact ⟨fun _ held => held, reach⟩
  | _ => intro names result final checked; simp [constructorsCheck] at checked

/--
**The result of a body of constructors reaches only constructors.**

At every primitives `primitives` whose literal semantics is that of the 64-bit runtime, whose
boxes are those of `BoxEvaluation` (a tagged value or a new object without object fields), and
whose calls without arguments of each function in `cells` keep the locals, keep every value that reaches
only constructors in the objects below the next address, and return such a value, every run of a
body `code` that `constructorsCheck cells names` accepts, from a frame of `ReachLocals names`,
that returns `result` in `final` gives a `result` whose reach in the heap of `final` is made of
constructors (`ConstructorReach`). This holds for every body, join environment and state.
-/
theorem constructorsCheck_reach {primitives : CertiLean.Runtime.Primitives}
    (literal :
      primitives.literal = CertiLean.Runtime.LiteralEvaluation
        CertiLean.RuntimeLimits.lean64)
    (box : primitives.box = CertiLean.Runtime.BoxEvaluation primitives.byteOrder)
    {cells : List Name}
    (cellsReach : ∀ cell ∈ cells, ∀ {before after : CertiLean.Runtime.State}
      {value : SourceValue}, primitives.call cell [] before after value →
        after.locals = before.locals ∧
        (∀ kept, ConstructorReach (reachHeap before) kept →
          ConstructorReach (reachHeap after) kept) ∧
        ConstructorReach (reachHeap after) value)
    {joins : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure} {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (exec : Exec (CertiLean.Runtime.model primitives) joins state code outcome) :
    ∀ {names : List Name} {result : SourceValue} {final : CertiLean.Runtime.State},
      constructorsCheck cells names code = true → ReachLocals names state →
      outcome = .returned result final → ConstructorReach final.heap result := by
  intro names result final checked locals returned
  exact (constructorsCheck_keeps literal box cellsReach exec checked locals returned).2.mono
    fun _ _ => reachHeap_some

/-- The source runs of the body `code` of the declaration `declaration` of a closed term: from
`state`, the run of `code` in the frame `Source.Model.enter state` in the model of the top-half
primitives whose calls of `declaration` run its body (`Primitives.closeCalls [declaration]`)
returns `result` in a state `bodyState`, and `initialized` is `Source.Model.leave state
bodyState`. -/
def ClosedInitRun (declaration : Decl .impure) (code : Code .impure) :
    CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop :=
  fun state initialized result => ∃ bodyState,
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration])) .empty
      (Source.Model.enter state) code (.returned result bodyState) ∧
    initialized = Source.Model.leave state bodyState

/-- **A source run of a closed term is a Clight call run of its initializer.** Under the claim
`CallRefines program function declaration code` of a declaration without parameters, every run
of `ClosedInitRun declaration code` from `state` to `initialized` with `result` is a
`ClightCallRun` of `function` in `clightModel program (dispatcher program)` from no argument. -/
theorem ClosedInitRun.callRun {program : CheckedProgram} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (refines : CallRefines program function declaration code)
    (noParams : declaration.params.toList = [])
    {state initialized : CertiLean.Runtime.State} {result : SourceValue}
    (run : ClosedInitRun declaration code state initialized result) :
    ClightCallRun program (dispatcher program) dispatcherIds function (fun _ => True) []
      state initialized result := by
  obtain ⟨bodyState, execution, rfl⟩ := run
  have call := refines [] state (Source.Model.enter state) result bodyState
    (by rw [noParams]; exact .nil) (by rw [noParams]; rfl) execution
  rw [noParams] at call
  exact call.mono fun _ => trivial

/--
**The initializer premise of an object once read from the claim of its closed term.**

For the initializer `function` of a once cell, without parameters, whose closed term has the
declaration `declaration` without parameters and the body `code`, under the claim
`CallRefines program function declaration code`, at an IR type `type` that the emitter prints as
an object, when the body builds its result from constructors only (`constructorsCheck [] [] code`),
the premise `ObjectInitRefines` of the object cold claim holds at the source runs
`ClosedInitRun declaration code`: each is a Clight call run of `function` from no argument
(`ClosedInitRun.callRun`), keeps the locals (`Source.Model.leave`), and returns an object of the
type `type` whose reach in the final heap is made of constructors (`constructorsCheck_reach` from
the empty frame of `Source.Model.enter`). This holds for every program, initializer and closed
term.
-/
theorem ObjectInitRefines.of_callRefines {program : CheckedProgram} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {type : Lean.Expr}
    (parameters : function.parameters = []) (noParams : declaration.params.toList = [])
    (refines : CallRefines program function declaration code)
    (object : Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer)
    (built : constructorsCheck [] [] code = true) :
    ObjectInitRefines program function (ClosedInitRun declaration code) type := by
  refine ⟨parameters, fun {state initialized result} run => ?_⟩
  refine ⟨ClosedInitRun.callRun refines noParams run, ?_⟩
  obtain ⟨bodyState, execution, rfl⟩ := run
  have reach : ConstructorReach bodyState.heap result :=
    constructorsCheck_reach rfl rfl (fun _ member => by cases member) execution built
      (fun _ member => by cases member) rfl
  exact ⟨rfl, (reach.typed object).1, (reach.typed object).2, reach⟩

/-- The object cold claim of a body that reads the once cell `entry` (its closed term, slot and
cell) from the initial memory of the program, at every stored value: for every map `value` of
names to source values whose value at the closed term of `entry` is an object of the IR type
`type`, the program has an initial memory with a world at its frontier and a reserved set of valid
blocks, related to a source state, in which the cell is cold or warm with every source cell empty
(`OnceInitialWith`), and the claim `OnceCellsCallRefines` over the cell at `value` holds. -/
def OnceObjectInitialRefines (program : CheckedProgram)
    (entry : Name × Clight.Ident × Clight.Ident) (type : Lean.Expr)
    (inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ value : Name → SourceValue, GeneratedValueType (value entry.1) type →
    CertiLean.Runtime.Value.IsObject (value entry.1) →
    OnceInitialWith program ⟨[entry], value⟩
      (OnceCellsCallRefines program ⟨[entry], value⟩ inits function declaration code)

/-- **The object cold claim from the initial memory, at every stored value.** For a certify
input whose lowered definitions declare the slot and the cell of `entry` as the C emitter does for
an object closed term (`OnceStatics.cellsDefinedCheck` at the 64-bit chunk of
`static lean_object * c;`), the object cold claim over the cell at every stored object of the IR
type `type` gives `OnceObjectInitialRefines`: the slot of an object is read as a 64-bit word, so
`OnceCellsCallRefines.initial` applies at every such value. This holds for every program, cell
and body. -/
theorem OnceObjectInitialRefines.of_cold {input : Closing.Input}
    {entry : Name × Clight.Ident × Clight.Ident} {type : Lean.Expr}
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (checked : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions [entry]
      (fun _ => .int64) = true)
    (cold : ∀ value : Name → SourceValue, GeneratedValueType (value entry.1) type →
      CertiLean.Runtime.Value.IsObject (value entry.1) →
      OnceCellsCallRefines input.program ⟨[entry], value⟩ inits function declaration code) :
    OnceObjectInitialRefines input.program entry type inits function declaration code :=
  fun value typed stored => OnceCellsCallRefines.initial
    (fun _ member => by
      obtain rfl := List.mem_singleton.mp member
      exact Nat.le_of_eq (congrArg Memory.chunkSize (OnceStatics.slotChunk_of_isObject stored)))
    checked (cold value typed stored)

end CertiLean.EndToEnd
