/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.NestedCalls
public import CertiLean.Simulation.RefCount.RunWithin
public import CertiLean.Source.Claim.TableWithin

/-!
# Which closures a run can apply

A run applies closures that its arguments reach and closures that it builds. If all of these are
closures of functions of a set `N`, then the calls of other functions do not matter to the run:

* `AgreeWithin S N calls others`: a call of `calls` of a function of `N`, from a state within `S`
  and `N` at arguments in `S`, is a call of `others`, and it stays within `S` and `N`;
* `MatchedApplyClosure.within`: then an application of a closure in `S` over `calls` is one over
  `others`, for the closure is one of a function of `N` and its captured arguments are in `S`;
* `bodyRun_within`, `BodyCall.within`, `gradedCalls_within`, `worldCalls_within`: so are the runs of
  the bodies of a module, the calls at every nesting depth and the calls of a set of functions, when
  the modules partially apply only functions of `N`;
* `worldCalls_of_apart`: **with calls `foreign` of functions outside `N` beside them, the calls of
  the functions of a set are calls of the set alone**. No property of the calls `foreign` is used;
* `Source.Model.routePrims_stepsWithin`: the source primitives of the counted route stay in what
  they reach.

All results hold for every module, every set of functions and all primitives. They are about the
source model alone.
-/

@[expose] public section

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

/-- **The steps of the source primitives of the counted route stay in what they reach**, for all
sets of names and all sets of addresses that have the values which other threads store at a call. -/
theorem routePrims_stepsWithin (externs : Externs) (smallTags : Bool) (S : Address → Prop)
    (N : Name → Prop) (given : ∀ value, externs.gives.Stores value → value.In S) :
    (routePrims externs smallTags).StepsWithin (routePrims externs smallTags) S N := by
  have base : (primsAt smallTags).StepsWithin (primsAt smallTags) S N :=
    { byteOrder := rfl
      smallTags := rfl
      literal := fun step within => ⟨step, LiteralEvaluation.stays [] step within nofun⟩
      call := fun step within held => ⟨step, Prim.stays step within held⟩
      partialApply := fun step => step.elim
      applyClosure := fun step => step.elim
      reset := fun step => step.elim
      reuse := fun step => step.elim
      box := fun step within held => ⟨step, BoxEvaluation.stays step within fun _ member =>
        List.mem_singleton.mp member ▸ held⟩
      unbox := fun step within held => ⟨step, UnboxEvaluation.stays step within fun _ member =>
        List.mem_singleton.mp member ▸ held⟩
      decrement := fun step within => ⟨step, within.decrement step⟩
      delete := fun step within => ⟨step, within.delete step⟩ }
  cases externs with
  | none => exact base
  | tables gives =>
      exact { base with
        call := fun step within held =>
          ⟨step, routePrims_stays (externs := .tables gives) (smallTags := smallTags) given step within
            held⟩ }

end CertiLean.Source.Model

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC
open CertiLean.Runtime (Primitives State)

/-- **`AgreeWithin S N calls others`**: every call of `calls` of a function of `N`, from a state
within `S` and `N` at arguments in `S`, is a call of `others`, ends within `S` and `N`, and has a
result in `S`. -/
def AgreeWithin (S : SourceAddress → Prop) (N : Name → Prop) (calls others : SourceCalls) : Prop :=
  ∀ ⦃name : Name⦄ ⦃arguments : List SourceValue⦄ ⦃state later : State⦄ ⦃result : SourceValue⦄,
    N name → calls name arguments state later result → state.Within S N →
      (∀ value ∈ arguments, value.In S) →
        others name arguments state later result ∧ later.Within S N ∧ result.In S

variable {S : SourceAddress → Prop} {N : Name → Prop}

/-- Calls of functions outside `N` agree within `N` with all calls. -/
theorem AgreeWithin.of_apart {calls : SourceCalls} (others : SourceCalls)
    (apart : ∀ ⦃name arguments state later result⦄,
      calls name arguments state later result → ¬ N name) : AgreeWithin S N calls others :=
  fun _ _ _ _ _ named called => (apart called named).elim

/-- **An application of a closure that the run reaches is the call of a function of `N` at arguments
that the run reaches.** So the matched applications over `calls` are those over `others` when the
calls agree within `S` and `N`, and they stay there. -/
theorem MatchedApplyClosure.within {calls others : SourceCalls}
    (agree : AgreeWithin S N calls others) {closure : SourceValue} {arguments : List SourceValue}
    {state later : State} {result : SourceValue}
    (applied : MatchedApplyClosure calls closure arguments state later result)
    (within : state.Within S N) (closureHeld : closure.In S)
    (held : ∀ value ∈ arguments, value.In S) :
    MatchedApplyClosure others closure arguments state later result ∧
      later.Within S N ∧ result.In S := by
  have captured {address : SourceAddress} {object : CertiLean.Runtime.HeapObject} {function : Name}
      {arity : Nat} {fixedArgs : List SourceValue} (member : S address)
      (lookup : state.heap address = some object)
      (payload : object.payload = .closure function arity fixedArgs) :
      N function ∧ ∀ value ∈ fixedArgs ++ arguments, value.In S := by
    have object := within.objects member lookup
    rw [payload] at object
    exact ⟨object.closure rfl, List.forall_mem_append.mpr ⟨object.values, held⟩⟩
  rcases applied with
    ⟨address, object, function, fixedArgs, rfl, lookup, count, payload, positive, bound, run⟩ |
      ⟨⟨address, object, function, fixedArgs, incremented, released, rfl, lookup, count, payload,
        positive, bound, increments, release, run⟩, kept⟩
  · have reached := captured closureHeld lookup payload
    have called := agree reached.1 run (within.erase address) reached.2
    exact ⟨.inl ⟨address, object, function, fixedArgs, rfl, lookup, count, payload, positive, bound,
      called.1⟩, called.2⟩
  · have reached := captured closureHeld lookup payload
    have called := agree reached.1 run ((within.increments increments).release release) reached.2
    exact ⟨.inr ⟨⟨address, object, function, fixedArgs, incremented, released, rfl, lookup, count,
      payload, positive, bound, increments, release, called.1⟩, kept⟩, called.2⟩

/-- The steps with the matched applications of calls that agree within `S` and `N`. -/
theorem _root_.CertiLean.Runtime.Primitives.StepsWithin.withApplyClosure {p q : Primitives}
    (steps : p.StepsWithin q S N) {calls others : SourceCalls}
    (agree : AgreeWithin S N calls others) :
    (p.withApplyClosure (MatchedApplyClosure calls)).StepsWithin
      (q.withApplyClosure (MatchedApplyClosure others)) S N :=
  { steps with
    applyClosure := fun applied within closure held => applied.within agree within closure held }

section Calls

variable {primitives : Primitives} {globals : GlobalInfo} {P : List (Decl .impure)}
  {built : List Name}

/-- **A run of a body applies only closures that it reaches**: over calls that agree within `S` and
`N` it is the same run, from the same values of the parameters, and it stays there, when the module
partially applies only functions of `N`. -/
theorem bodyRun_within (steps : primitives.StepsWithin primitives S N)
    (named : ∀ name ∈ modulePaps P, N name) {applied others : SourceCalls}
    (agree : AgreeWithin S N applied others) {declaration : Decl .impure}
    (declared : declaration ∈ P) {code : Code .impure} (value : declaration.value = .code code)
    {arguments : List SourceValue} {state entryState bodyState : State} {result : SourceValue}
    (binding :
      bindParams
          (CertiLean.Runtime.model
            ((primitives.withApplyClosure (MatchedApplyClosure applied)).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) =
        some entryState)
    (run :
      Exec
        (CertiLean.Runtime.model
          ((primitives.withApplyClosure (MatchedApplyClosure applied)).closeCallsAt globals P))
        .empty entryState code (.returned result bodyState))
    (within : (Source.Model.enter state).Within S N) (held : ∀ value ∈ arguments, value.In S) :
    (bindParams
          (CertiLean.Runtime.model
            ((primitives.withApplyClosure (MatchedApplyClosure others)).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) =
        some entryState ∧
      Exec
        (CertiLean.Runtime.model
          ((primitives.withApplyClosure (MatchedApplyClosure others)).closeCallsAt globals P))
        .empty entryState code (.returned result bodyState)) ∧
      bodyState.Within S N ∧ result.In S := by
  have binding := CertiLean.Runtime.bindParams_within
    (q := (primitives.withApplyClosure (MatchedApplyClosure others)).closeCallsAt globals P)
    binding within held
  have run := Exec.within ((steps.withApplyClosure agree).closeCallsAt globals named) run
    (fun name applied => named name (mem_modulePaps declared value applied))
    (JoinEnv.papsIn_empty N) binding.2
  exact ⟨⟨binding.1, run.1⟩, run.2⟩

/-- **A call that runs a body applies only closures that it reaches** (`bodyRun_within`). -/
theorem BodyCall.within (steps : primitives.StepsWithin primitives S N)
    (named : ∀ name ∈ modulePaps P, N name) {applied others : SourceCalls}
    (agree : AgreeWithin S N applied others) {declaration : Decl .impure}
    (declared : declaration ∈ P) {code : Code .impure} (value : declaration.value = .code code)
    {arguments : List SourceValue} {state finalState : State} {result : SourceValue}
    (run : BodyCall primitives globals P declaration code applied arguments state finalState result)
    (within : state.Within S N) (held : ∀ value ∈ arguments, value.In S) :
    BodyCall primitives globals P declaration code others arguments state finalState result ∧
      finalState.Within S N ∧ result.In S := by
  obtain ⟨typed, entryState, bodyState, binding, run, rfl⟩ := run
  have run := bodyRun_within steps named agree declared value binding run within.enter held
  exact ⟨⟨typed, entryState, bodyState, run.1.1, run.1.2, rfl⟩, within.leave run.2.1, run.2.2⟩

/-- A call of a function outside `built` is a call at its depth. -/
theorem gradedCalls_outside {calls : Nat → SourceCalls} {depth : Nat} {name : Name}
    {arguments : List SourceValue} {state finalState : State} {result : SourceValue}
    (other : name ∉ built) (called : calls depth name arguments state finalState result) :
    gradedCalls primitives globals P built calls depth name arguments state finalState result := by
  cases depth with
  | zero => exact ⟨other, called⟩
  | succ => exact .inl ⟨other, called⟩

/-- **The calls at a nesting depth agree within `S` and `N`** when those of the other functions do
at the depths up to it, and the module partially applies only functions of `N`. -/
theorem gradedCalls_within (steps : primitives.StepsWithin primitives S N)
    (named : ∀ name ∈ modulePaps P, N name) {calls others : Nat → SourceCalls} {depth : Nat}
    (agree : ∀ below ≤ depth, AgreeWithin S N (calls below) (others below)) :
    AgreeWithin S N (gradedCalls primitives globals P built calls depth)
      (gradedCalls primitives globals P built others depth) :=
  fun _ _ _ _ _ inN called within held =>
    gradedCalls_induction
      (holds := fun depth name arguments state later result =>
        N name → state.Within S N → (∀ value ∈ arguments, value.In S) →
          gradedCalls primitives globals P built others depth name arguments state later result ∧
            later.Within S N ∧ result.In S)
      (fun below le _ _ _ _ _ other called inN within held =>
        (agree below le inN called within held).imp_left (gradedCalls_outside other))
      (fun _ _ applied declaration declared member _ value _ _ _ _ object run _ within held =>
        (run.within steps named (fun _ _ _ _ _ inN called within held =>
          applied called inN within held) declared value within held).imp_left fun run =>
            .inr ⟨member, object, declaration, declared, rfl, _, value, run⟩)
      called inN within held

end Calls

section WorldCalls

variable {functions : SourceFunction → Prop} {foreign others : Nat → SourceCalls}

/-- The calls of other functions are among the calls at their depth. -/
theorem worldCalls_foreign {depth : Nat} {name : Name} {arguments : List SourceValue}
    {state finalState : State} {result : SourceValue}
    (called : foreign depth name arguments state finalState result) :
    worldCalls functions foreign depth name arguments state finalState result := by
  cases depth with
  | zero => rwa [worldCalls]
  | succ => rw [worldCalls_succ]; exact .inl called

/-- **The calls of a set of functions agree within `S` and `N`** when those of the other functions
do, and the modules of the set partially apply only functions of `N`. By induction on the nesting
depth (`worldCalls_induction`). -/
theorem worldCalls_within
    (steps : ∀ ⦃f⦄, functions f → f.primitives.StepsWithin f.primitives S N)
    (declared : ∀ ⦃f⦄, functions f → f.declaration ∈ f.P ∧ f.declaration.value = .code f.code)
    (named : ∀ ⦃f⦄, functions f → ∀ name ∈ modulePaps f.P, N name)
    (agree : ∀ depth, AgreeWithin S N (foreign depth) (others depth)) (depth : Nat) :
    AgreeWithin S N (worldCalls functions foreign depth) (worldCalls functions others depth) :=
  fun _ _ _ _ _ inN called within held =>
    worldCalls_induction
      (holds := fun depth name arguments state later result =>
        N name → state.Within S N → (∀ value ∈ arguments, value.In S) →
          worldCalls functions others depth name arguments state later result ∧
            later.Within S N ∧ result.In S)
      (fun depth _ _ _ _ _ called inN within held =>
        (agree depth inN called within held).imp_left worldCalls_foreign)
      (fun depth before f member _ _ _ _ run _ within held => by
        have called := run.2.within (steps member) (named member)
          (gradedCalls_within (steps member) (named member) fun below le _ _ _ _ _ inN called within
            held => before below le called inN within held)
          (declared member).1 (declared member).2 within held
        refine ⟨?_, called.2⟩
        rw [worldCalls_succ]
        exact .inr ⟨f, member, rfl, run.1, called.1⟩)
      depth called inN within held

/-- **The functions outside a set do not matter to runs that reach only closures of the set.** Let
`foreign` give any calls to functions outside `N`. A call of a function of `N`, at a nesting depth,
from a state within `S` and `N` at arguments in `S`, is a call of the set alone. -/
theorem worldCalls_of_apart
    (steps : ∀ ⦃f⦄, functions f → f.primitives.StepsWithin f.primitives S N)
    (declared : ∀ ⦃f⦄, functions f → f.declaration ∈ f.P ∧ f.declaration.value = .code f.code)
    (named : ∀ ⦃f⦄, functions f → ∀ name ∈ modulePaps f.P, N name)
    (apart : ∀ depth ⦃name arguments state later result⦄,
      foreign depth name arguments state later result → ¬ N name) (depth : Nat) :
    AgreeWithin S N (worldCalls functions foreign depth)
      (worldCalls functions (fun _ _ _ _ _ _ => False) depth) :=
  worldCalls_within steps declared named (fun depth => .of_apart _ (apart depth)) depth

end WorldCalls

end CertiLean.CompCert.V318.Concrete.Runtime
