/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ApplicationLet
import CertiLean.Simulation.Concrete.Heap.DeleteGuard

/-!
# The calls of closures at every nesting depth

A body that applies closures runs over primitives with an application relation. The calls that an
application makes are runs of bodies that may apply closures again. `gradedCalls` counts this
nesting for the functions that a module partially applies itself, and takes the calls of all other
functions as one relation per depth:

* `BodyCall`: a call of a function that runs its body, with the applications of given calls;
* `gradedCalls primitives globals P built calls depth`: a call of a function outside `built` is a
  call of `calls depth`; a call of a function of `built` at `depth + 1` is a terminating run of its
  body in `P`, with the applications of the calls at `depth`. At depth 0 there is no call of a
  function of `built`. The calls at `depth` depend on `calls` at the depths up to `depth` only
  (`gradedCalls_congr`);
* `gradedCalls_induction`: what holds of the given calls at each depth and passes from the applied
  calls at a depth to the calls of bodies one depth above holds of the calls at every depth;
* `nestedCalls … call depth`: the same with one relation `call` for all depths;
* `KeepInPlace call`: the calls of `call` keep the locals of the caller, counted objects counted and
  constructors constructors, what the primitives of a counted body must keep
  (`Primitives.KeepsInPlace`);
* `Primitives.KeepsInPlace.withApplyClosure`: the matched applications of such calls keep these
  facts, for the increments, the decrement and the free of `lean_apply_n` do
  (`MatchedApplyClosure.keeps`);
* `BodyCall.keepInPlace`, `keepInPlace_gradedCalls`, `gradedCalls_reads`, `gradedCalls_results`: the
  calls of bodies and the calls at every depth keep these facts, keep the locals of the caller and
  return objects when the given calls do. `keepInPlace_nestedCalls`, `nestedCalls_reads` and
  `nestedCalls_results` are the instances at one relation;
* `worldCalls functions foreign depth`: the calls of a set of functions beside calls `foreign` of
  other functions. The closures that a run of a function applies are those that its module builds or
  calls one depth below, so at depth 0 there are only the calls of `foreign`
  (`worldCalls_induction`, `keepInPlace_worldCalls`, `worldCalls_results`).

All results hold for every module and all primitives. They are about the source model alone.
-/

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- The counted increments of a list of values are a step of every relation of `HeapLaw`. -/
theorem HeapLaw.increments {rel : State → State → Prop} (law : HeapLaw rel) {values : List Value}
    {state later : State} (increments : Increments values state later) : rel state later := by
  induction increments with
  | nil => exact law.refl _
  | cons first _ rest => exact law.trans (Increment.keeps law.refl law.references first) rest

/-- The counted increments of a list of values keep counted objects counted. -/
theorem Increments.keepsCounted {values : List Value} {state later : State}
    (increments : Increments values state later) : state.KeepsCounted later := by
  induction increments with
  | nil => exact State.KeepsCounted.refl _
  | cons first _ rest => exact first.keepsCounted.trans rest

/-- The calls of `call` keep the locals of the caller, counted objects counted and constructors
constructors. -/
def KeepInPlace (call : Name → List Value → State → State → Value → Prop) : Prop :=
  ∀ ⦃name : Name⦄ ⦃arguments : List Value⦄ ⦃state later : State⦄ ⦃result : Value⦄,
    call name arguments state later result →
      state.KeepsCounted later ∧ state.KeepsConstructors later

/-- The calls of primitives that keep the facts of `InPlaceAt` keep them. -/
theorem Primitives.KeepsInPlace.keepInPlace {primitives : Primitives}
    (keeps : primitives.KeepsInPlace) : KeepInPlace primitives.call :=
  fun _ _ _ _ _ called => ⟨keeps.counted.call called, keeps.constructors.call called⟩

/-- A terminating run of the body of a declaration of `P` over the closed calls of `P` is a closed
call of `P`. -/
theorem Primitives.closeCallsAt_call {primitives : Primitives} {globals : GlobalInfo}
    {P : List (Decl .impure)} {declaration : Decl .impure} (declared : declaration ∈ P)
    {body : Code .impure} (value : declaration.value = .code body) {arguments : List Value}
    {state entryState bodyState : State} {result : Value}
    (bound :
      bindParams (model (primitives.closeCallsAt globals P)) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (model (primitives.closeCallsAt globals P)) .empty entryState body
        (.returned result bodyState)) :
    (primitives.closeCallsAt globals P).call declaration.name arguments state
      (Source.Model.leave state bodyState) result :=
  Source.closedCall_body declared value
    ((Source.bindParams_withCall (rt := model (primitives.withPartialApply globals))
      (primitives.closeCallsAt globals P).call _ _ _).symm.trans bound)
    execution

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC
open CertiLean.Runtime
  (HeapLaw Increments KeepInPlace Primitives State SynchronousRelease)

/-- **A matched application is a step of every relation that its parts are steps of**: the
increments of the fixed arguments, the release of the closure, its erasure and the call. -/
theorem MatchedApplyClosure.keeps {rel : State → State → Prop}
    {call : Name → List SourceValue → State → State → SourceValue → Prop}
    (trans : ∀ {first second third : State}, rel first second → rel second third → rel first third)
    (increments :
      ∀ {values : List SourceValue} {state later : State},
        Increments values state later → rel state later)
    (release :
      ∀ {worklist worklist' : List SourceValue} {state later : State},
        SynchronousRelease worklist state worklist' later → rel state later)
    (erase : ∀ (state : State) (address : SourceAddress), rel state (state.eraseObject address))
    (calls :
      ∀ {name : Name} {arguments : List SourceValue} {state later : State} {result : SourceValue},
        call name arguments state later result → rel state later)
    {closure : SourceValue} {arguments : List SourceValue} {state later : State}
    {result : SourceValue}
    (applied : MatchedApplyClosure call closure arguments state later result) :
    rel state later := by
  rcases applied with
    ⟨address, _, _, _, _, _, _, _, _, _, run⟩ |
      ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, incremented, released, run⟩, -⟩
  · exact trans (erase state address) (calls run)
  · exact trans (increments incremented) (trans (release released) (calls run))

/-- A matched application returns the result of a call. -/
theorem MatchedApplyClosure.called
    {call : Name → List SourceValue → State → State → SourceValue → Prop}
    {closure : SourceValue} {arguments : List SourceValue} {state later : State}
    {result : SourceValue}
    (applied : MatchedApplyClosure call closure arguments state later result) :
    ∃ name values entry returned, call name values entry returned result := by
  rcases applied with
    ⟨_, _, _, _, _, _, _, _, _, _, run⟩ |
      ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, run⟩, -⟩
  · exact ⟨_, _, _, _, run⟩
  · exact ⟨_, _, _, _, run⟩

/-- **The matched applications of calls that keep the facts of `InPlaceAt` keep them.** -/
theorem _root_.CertiLean.Runtime.Primitives.KeepsInPlace.withApplyClosure {primitives : Primitives}
    (keeps : primitives.KeepsInPlace)
    {call : Name → List SourceValue → State → State → SourceValue → Prop}
    (calls : KeepInPlace call) :
    (primitives.withApplyClosure (MatchedApplyClosure call)).KeepsInPlace where
  counted :=
    { keeps.counted with
      applyClosure := fun applied =>
        MatchedApplyClosure.keeps (rel := State.KeepsCounted) State.KeepsCounted.trans
          Increments.keepsCounted SynchronousRelease.keepsCounted State.KeepsCounted.eraseObject
          (fun run => (calls run).1) applied }
  constructors :=
    have law := State.keepsConstructors_law
    { keeps.constructors with
      applyClosure := fun applied =>
        MatchedApplyClosure.keeps (rel := State.KeepsConstructors) law.trans law.increments
          law.release law.erase (fun run => (calls run).2) applied }

/-- The calls of functions in the source semantics: the name of the function, the arguments, the
states before and after the call, and the result. -/
abbrev SourceCalls := Name → List SourceValue → State → State → SourceValue → Prop

/-- **A call of the function of `declaration`, a declaration of the module `P`, that runs its body
`code`**: entered with arguments of the parameter types, the body terminates with `result`, over
`primitives` whose closure applications are the matched ones of the calls `applied`, with the
partial applications at the arities `globals` and the calls of `P` closed. -/
def BodyCall (primitives : Primitives) (globals : GlobalInfo) (P : List (Decl .impure))
    (declaration : Decl .impure) (code : Code .impure) (applied : SourceCalls)
    (arguments : List SourceValue) (state finalState : State) (result : SourceValue) : Prop :=
  ParametersTyped declaration.params.toList arguments ∧
    ∃ entryState bodyState,
      bindParams
          (CertiLean.Runtime.model
            ((primitives.withApplyClosure (MatchedApplyClosure applied)).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) =
        some entryState ∧
      Exec
          (CertiLean.Runtime.model
            ((primitives.withApplyClosure (MatchedApplyClosure applied)).closeCallsAt globals P))
          .empty entryState code (.returned result bodyState) ∧
      finalState = Source.Model.leave state bodyState

/-- **The calls of closures at the nesting depth `depth`**, for a module `P` that partially applies
the functions `built` itself, where `calls` gives the calls of all other functions at each depth. A
call of a function outside `built` at `depth` is a call of `calls depth`. A call of a function of
`built` at `depth + 1` is a run of the body of its declaration in `P` with an object result, whose
closure applications are the matched ones of the calls at `depth` (`BodyCall`). At depth 0 there is
no call of a function of `built`. -/
def gradedCalls (primitives : Primitives) (globals : GlobalInfo) (P : List (Decl .impure))
    (built : List Name) (calls : Nat → SourceCalls) : Nat → SourceCalls
  | 0 => fun name arguments state finalState result =>
      name ∉ built ∧ calls 0 name arguments state finalState result
  | depth + 1 => fun name arguments state finalState result =>
      (name ∉ built ∧ calls (depth + 1) name arguments state finalState result) ∨
        (name ∈ built ∧ result.IsObject ∧
          ∃ declaration ∈ P, declaration.name = name ∧
            ∃ body, declaration.value = .code body ∧
              BodyCall primitives globals P declaration body
                (gradedCalls primitives globals P built calls depth) arguments state finalState
                result)

/-- **The calls of closures at the nesting depth `depth`**, for a module `P` that partially applies
the functions `built` itself: `gradedCalls` where the calls of all other functions are those of
`call`, at every depth. -/
def nestedCalls (primitives : Primitives) (globals : GlobalInfo) (P : List (Decl .impure))
    (built : List Name) (call : Name → List SourceValue → State → State → SourceValue → Prop) :
    Nat → Name → List SourceValue → State → State → SourceValue → Prop :=
  gradedCalls primitives globals P built fun _ => call

section NestedCalls

variable {primitives : Primitives} {globals : GlobalInfo} {P : List (Decl .impure)}
  {built : List Name}

/-- **A call that runs a body keeps counted objects counted and constructors constructors** when the
primitives and the calls of the applied closures do: it is a closed call of the module. -/
theorem BodyCall.keepInPlace (keeps : primitives.KeepsInPlace) {applied : SourceCalls}
    (calls : KeepInPlace applied) {declaration : Decl .impure} (declared : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {arguments : List SourceValue}
    {state finalState : State} {result : SourceValue}
    (run :
      BodyCall primitives globals P declaration code applied arguments state finalState result) :
    state.KeepsCounted finalState ∧ state.KeepsConstructors finalState := by
  obtain ⟨-, _, _, bound, execution, rfl⟩ := run
  exact ((Primitives.KeepsInPlace.withPartialApply
      (keeps.withApplyClosure calls) globals).closedCall fun _ _ _ _ _ called => called).keepInPlace
    (Primitives.closeCallsAt_call declared value bound execution)

/-- The calls at `depth` depend on the calls of the other functions at the depths up to `depth`
only. -/
theorem gradedCalls_congr {calls others : Nat → SourceCalls} :
    ∀ depth, (∀ below ≤ depth, calls below = others below) →
      gradedCalls primitives globals P built calls depth =
        gradedCalls primitives globals P built others depth
  | 0, same => by simp only [gradedCalls, same 0 (Nat.le_refl 0)]
  | depth + 1, same => by
      simp only [gradedCalls, same (depth + 1) (Nat.le_refl _),
        gradedCalls_congr depth fun below le => same below (Nat.le_succ_of_le le)]

/-- **Induction on the nesting depth.** Let `holds` hold of the calls of the functions outside
`built` at each depth up to `depth` (`outside`). If at each smaller depth where it holds of all
calls it holds, one depth above, of the calls of the functions of `built` that run their bodies over
the applications of these calls (`bodies`), then it holds of all calls at `depth`. -/
theorem gradedCalls_induction {calls holds : Nat → SourceCalls} {depth : Nat}
    (outside :
      ∀ below ≤ depth, ∀ ⦃name arguments state finalState result⦄, name ∉ built →
        calls below name arguments state finalState result →
          holds below name arguments state finalState result)
    (bodies :
      ∀ below < depth,
        (∀ ⦃name arguments state finalState result⦄,
          gradedCalls primitives globals P built calls below name arguments state finalState
              result →
            holds below name arguments state finalState result) →
          ∀ declaration ∈ P, declaration.name ∈ built →
            ∀ ⦃code : Code .impure⦄, declaration.value = .code code →
              ∀ ⦃arguments state finalState result⦄, result.IsObject →
                BodyCall primitives globals P declaration code
                    (gradedCalls primitives globals P built calls below) arguments state finalState
                    result →
                  holds (below + 1) declaration.name arguments state finalState result) :
    ∀ ⦃name arguments state finalState result⦄,
      gradedCalls primitives globals P built calls depth name arguments state finalState result →
        holds depth name arguments state finalState result := by
  induction depth with
  | zero => exact fun _ _ _ _ _ ⟨other, called⟩ => outside 0 (Nat.le_refl 0) other called
  | succ depth ih =>
    rintro name arguments state finalState result
      (⟨other, called⟩ | ⟨member, object, declaration, declared, rfl, code, value, run⟩)
    · exact outside (depth + 1) (Nat.le_refl _) other called
    · exact bodies depth (Nat.lt_succ_self _)
        (ih (fun below le => outside below (Nat.le_succ_of_le le))
          fun below lt => bodies below (Nat.lt_succ_of_lt lt))
        declaration declared member value object run

/-- **The calls at a depth keep the locals of the caller, counted objects counted and constructors
constructors** when the primitives and the calls of the other functions up to this depth do. -/
theorem keepInPlace_gradedCalls (keeps : primitives.KeepsInPlace) {calls : Nat → SourceCalls}
    {depth : Nat} (given : ∀ below ≤ depth, KeepInPlace (calls below)) :
    KeepInPlace (gradedCalls primitives globals P built calls depth) :=
  gradedCalls_induction
    (holds := fun _ _ _ state later _ => state.KeepsCounted later ∧ state.KeepsConstructors later)
    (fun below le _ _ _ _ _ _ called => given below le called)
    fun _ _ applied _ declared _ _ value _ _ _ _ _ run =>
      run.keepInPlace keeps (fun _ _ _ _ _ called => applied called) declared value

/-- The calls at a depth keep the locals of the caller when those of the other functions do. -/
theorem gradedCalls_reads {calls : Nat → SourceCalls} {depth : Nat}
    (reads :
      ∀ below ≤ depth, ∀ name arguments state finalState result,
        calls below name arguments state finalState result →
          ∀ fvarId, finalState.read fvarId = state.read fvarId) :
    ∀ name arguments state finalState result,
      gradedCalls primitives globals P built calls depth name arguments state finalState result →
        ∀ fvarId, finalState.read fvarId = state.read fvarId :=
  fun _ _ _ _ _ called =>
    gradedCalls_induction
      (holds := fun _ _ _ state later _ => ∀ fvarId, later.read fvarId = state.read fvarId)
      (fun below le _ _ _ _ _ _ called => reads below le _ _ _ _ _ called)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, final⟩ _ => final ▸ rfl) called

/-- The calls at a depth return objects when those of the other functions do. -/
theorem gradedCalls_results {calls : Nat → SourceCalls} {depth : Nat}
    (results :
      ∀ below ≤ depth, ∀ {name : Name} {arguments : List SourceValue} {state finalState : State}
        {result : SourceValue},
        calls below name arguments state finalState result → result.IsObject)
    {name : Name} {arguments : List SourceValue} {state finalState : State} {result : SourceValue}
    (called :
      gradedCalls primitives globals P built calls depth name arguments state finalState result) :
    result.IsObject :=
  gradedCalls_induction (holds := fun _ _ _ _ _ result => result.IsObject)
    (fun below le _ _ _ _ _ _ called => results below le called)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ object _ => object) called

variable {call : Name → List SourceValue → State → State → SourceValue → Prop}

/-- `keepInPlace_gradedCalls` at one relation for all depths. -/
theorem keepInPlace_nestedCalls (keeps : primitives.KeepsInPlace) (calls : KeepInPlace call) :
    ∀ depth, KeepInPlace (nestedCalls primitives globals P built call depth) :=
  fun _ => keepInPlace_gradedCalls keeps fun _ _ => calls

/-- `gradedCalls_reads` at one relation for all depths. -/
theorem nestedCalls_reads
    (reads :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          ∀ fvarId, finalState.read fvarId = state.read fvarId) :
    ∀ depth name arguments state finalState result,
      nestedCalls primitives globals P built call depth name arguments state finalState result →
        ∀ fvarId, finalState.read fvarId = state.read fvarId :=
  fun _ => gradedCalls_reads fun _ _ => reads

/-- `gradedCalls_results` at one relation for all depths. -/
theorem nestedCalls_results
    (results :
      ∀ {name : Name} {arguments : List SourceValue} {state finalState : State}
        {result : SourceValue}, call name arguments state finalState result → result.IsObject) :
    ∀ (depth : Nat) {name : Name} {arguments : List SourceValue} {state finalState : State}
      {result : SourceValue},
      nestedCalls primitives globals P built call depth name arguments state finalState result →
        result.IsObject :=
  fun _ _ _ _ _ _ => gradedCalls_results fun _ _ => results

end NestedCalls

/-- A function with the data of its runs in the source model: the primitives and the arities
`globals` of the partial applications of its module, the declarations `P` of the module, the
functions `built` that the module partially applies itself, its declaration and its body. -/
structure SourceFunction where
  primitives : Primitives
  globals : GlobalInfo
  P : List (Decl .impure)
  built : List Name
  declaration : Decl .impure
  code : Code .impure

/-- **A call of a function that runs its body**, with an object result, where the applied closures
are those that its module builds or calls of `calls` at the depths up to `depth` (`gradedCalls`). -/
def SourceFunction.Call (f : SourceFunction) (calls : Nat → SourceCalls) (depth : Nat)
    (arguments : List SourceValue) (state finalState : State) (result : SourceValue) : Prop :=
  result.IsObject ∧
    BodyCall f.primitives f.globals f.P f.declaration f.code
      (gradedCalls f.primitives f.globals f.P f.built calls depth) arguments state finalState result

/-- **The calls of closures of a set of functions at each nesting depth**, beside the calls
`foreign` of other functions. At depth 0 there are only those of `foreign`. At `depth + 1` a call of
a function of the set runs its body, and the closures that this run applies are those that the
module of the function builds or calls of `worldCalls` at the depths up to `depth`
(`SourceFunction.Call`). -/
def worldCalls (functions : SourceFunction → Prop) (foreign : Nat → SourceCalls) :
    Nat → SourceCalls
  | 0 => foreign 0
  | depth + 1 => fun name arguments state finalState result =>
      foreign (depth + 1) name arguments state finalState result ∨
        ∃ f, functions f ∧ f.declaration.name = name ∧
          f.Call
            (fun below =>
              if below ≤ depth then worldCalls functions foreign below
              else fun _ _ _ _ _ => False)
            depth arguments state finalState result
termination_by depth => depth
decreasing_by omega

section WorldCalls

variable {functions : SourceFunction → Prop} {foreign : Nat → SourceCalls}

/-- The calls at `depth + 1`, without the bound in the definition. -/
theorem worldCalls_succ (depth : Nat) :
    worldCalls functions foreign (depth + 1) = fun name arguments state finalState result =>
      foreign (depth + 1) name arguments state finalState result ∨
        ∃ f, functions f ∧ f.declaration.name = name ∧
          f.Call (worldCalls functions foreign) depth arguments state finalState result := by
  have same : ∀ f : SourceFunction,
      gradedCalls f.primitives f.globals f.P f.built
          (fun below =>
            if below ≤ depth then worldCalls functions foreign below else fun _ _ _ _ _ => False)
          depth =
        gradedCalls f.primitives f.globals f.P f.built (worldCalls functions foreign) depth :=
    fun _ => gradedCalls_congr depth fun _ le => ite_eq_left le
  rw [worldCalls]
  simp only [SourceFunction.Call, same]

/-- **Induction on the nesting depth of the calls of a set of functions.** Let `holds` hold of the
calls of `foreign` at each depth (`outside`). If it holds at `depth + 1` of the calls of the
functions of the set when it holds of all calls at the depths up to `depth` (`bodies`), then it
holds of all calls at every depth. -/
theorem worldCalls_induction {holds : Nat → SourceCalls}
    (outside :
      ∀ depth ⦃name arguments state finalState result⦄,
        foreign depth name arguments state finalState result →
          holds depth name arguments state finalState result)
    (bodies :
      ∀ depth,
        (∀ below ≤ depth, ∀ ⦃name arguments state finalState result⦄,
          worldCalls functions foreign below name arguments state finalState result →
            holds below name arguments state finalState result) →
          ∀ ⦃f⦄, functions f → ∀ ⦃arguments state finalState result⦄,
            f.Call (worldCalls functions foreign) depth arguments state finalState result →
              holds (depth + 1) f.declaration.name arguments state finalState result)
    (depth : Nat) :
    ∀ ⦃name arguments state finalState result⦄,
      worldCalls functions foreign depth name arguments state finalState result →
        holds depth name arguments state finalState result := by
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
  match depth with
  | 0 =>
    rw [worldCalls]
    exact outside 0
  | depth + 1 =>
    rw [worldCalls_succ]
    rintro name arguments state finalState result (called | ⟨f, member, rfl, run⟩)
    · exact outside (depth + 1) called
    · exact bodies depth (fun below le => ih below (Nat.lt_succ_of_le le)) member run

/-- **The calls of a set of functions keep the locals of the caller, counted objects counted and
constructors constructors** when the primitives of each function and the calls of `foreign` do, and
each function runs the body of a declaration of its module. -/
theorem keepInPlace_worldCalls
    (keeps : ∀ ⦃f⦄, functions f → f.primitives.KeepsInPlace)
    (declared : ∀ ⦃f⦄, functions f → f.declaration ∈ f.P ∧ f.declaration.value = .code f.code)
    (given : ∀ depth, KeepInPlace (foreign depth)) (depth : Nat) :
    KeepInPlace (worldCalls functions foreign depth) :=
  worldCalls_induction
    (holds := fun _ _ _ state later _ => state.KeepsCounted later ∧ state.KeepsConstructors later)
    (fun depth _ _ _ _ _ called => given depth called)
    (fun _ before _ member _ _ _ _ run =>
      run.2.keepInPlace (keeps member)
        (keepInPlace_gradedCalls (keeps member) fun below le _ _ _ _ _ called =>
          before below le called)
        (declared member).1 (declared member).2)
    depth

/-- The calls of a set of functions return objects when those of `foreign` do. -/
theorem worldCalls_results
    (results :
      ∀ depth ⦃name arguments state finalState result⦄,
        foreign depth name arguments state finalState result → result.IsObject)
    (depth : Nat) :
    ∀ ⦃name arguments state finalState result⦄,
      worldCalls functions foreign depth name arguments state finalState result →
        result.IsObject :=
  worldCalls_induction (holds := fun _ _ _ _ _ result => result.IsObject) results
    (fun _ _ _ _ _ _ _ _ run => run.1) depth

end WorldCalls

end CertiLean.CompCert.V318.Concrete.Runtime
