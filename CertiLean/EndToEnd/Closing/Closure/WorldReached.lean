/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.World
public import CertiLean.Simulation.Concrete.Closure.CallsWithin

/-!
# Callers whose closures are closures of certified functions

`World.refines` is about the runs whose applied closures are those of a world: a run that applies
another closure does not exist in its source model, so the claim is silent about it. This module
replaces this by a condition on the caller. If every closure that the arguments and the closed terms
reach in the heap of the caller is a closure of a function of the world, then the run applies no
other closure, whatever other functions do:

* `World.Names`: the names of the functions of a world. `World.Closed`: the world has every function
  that the modules of its functions partially apply;
* `World.Roots`: the arguments of a call, the closed terms of the function and of the world, and the values that
  other threads store at a call of these functions;
* `RouteWarmModuleCallRefinesFrom callers`: the claim of the counted route for the calls whose
  arguments and caller state satisfy `callers`;
* `World.refines_reached`: **a certified function refines from every caller whose reachable closures
  are closures of functions of the world**. The source runs are those over the calls of the world
  and any calls `foreign` of all other functions, so no run is left out because of the closures that
  it applies. `World.refines_reached_member` is the case of a function of the world;
* `World.closures_kept`: **every call keeps the condition on the callers**. After it the values of
  the caller and the result reach only closures of functions of the world.

There is no premise on runs. What is left is on the heap of the caller (`State.ClosuresOf`), on the
code map, which is one for the function and the whole world (`World.Named`, `CodePointers`), and on
the names that the modules partially apply, a finite check. The claims are silent where the source
model has no run, and there a callback has the primitives of its own certificate
(`RouteFunction.primitives`).
All results are for every program and every closed world (compiler IR → C refinement).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- **The claim of the counted route for the callers `callers`**: `RouteWarmModuleCallRefinesAt` for
the calls whose arguments and caller state satisfy `callers`. -/
def RouteWarmModuleCallRefinesFrom
    (callers : List SourceValue → CertiLean.Runtime.State → Prop) (codes : Name → Value)
    (globals : GlobalInfo) (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ entry entryHeap arguments state entryState result bodyState,
    callers arguments state →
      RouteWarmCallRefines codes globals need base primitives warm program projectionIds P function
        declaration code (RouteStrings program) entry entryHeap arguments state entryState result
        bodyState

/-- The claim for all callers gives it for every class of callers. -/
theorem RouteWarmModuleCallRefinesAt.from {codes : Name → Value} {globals : GlobalInfo}
    {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines :
      RouteWarmModuleCallRefinesAt codes globals need base primitives warm program projectionIds P
        function declaration code)
    (callers : List SourceValue → CertiLean.Runtime.State → Prop) :
    RouteWarmModuleCallRefinesFrom callers codes globals need base primitives warm program
      projectionIds P function declaration code :=
  fun entry entryHeap arguments state entryState result bodyState _ =>
    refines entry entryHeap arguments state entryState result bodyState

/-- The values of the closed terms that the module of the function reads. -/
def RouteFunction.Stored (f : RouteFunction) (value : SourceValue) : Prop :=
  ∃ name, Closing.tablesStored f.pointers f.cells f.value name = some value

/-- **The values that a run of the function finds besides its arguments**: those of the closed terms that its
module reads, and those that other threads store at a call of the tables. -/
def RouteFunction.Finds (f : RouteFunction) (value : SourceValue) : Prop :=
  f.Stored value ∨ f.externs.gives.Stores value

/-- The source steps of a function stay in what they reach, when that has the values which a run finds besides its
arguments. -/
theorem RouteFunction.primitives_stepsWithin (f : RouteFunction) {S : SourceAddress → Prop}
    {N : Name → Prop} (found : ∀ value, f.Finds value → value.In S) :
    f.primitives.StepsWithin f.primitives S N :=
  (Source.Model.routePrims_stepsWithin f.externs f.smallTags S N fun value given =>
    found value (.inr given)).withWarmCells fun name value stored => found value (.inl ⟨name, stored⟩)

namespace World

variable {need : RouteConfig} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {projectionIds : ProjectionHeaderClight.Identifiers}

/-- `name` is the name of a function of the world. -/
def Names (w : World need base program projectionIds) (name : Name) : Prop :=
  ∃ f, w.functions f ∧ f.declaration.name = name

/-- **A closed world**: it has every function that the modules of its functions partially apply, so
its functions build only closures of the world. -/
def Closed (w : World need base program projectionIds) : Prop :=
  ∀ ⦃f⦄, w.functions f → ∀ name ∈ modulePaps f.P, w.Names name

/-- The values that a call of the function `f` starts from: its arguments, the closed terms that
the modules of `f` and of the functions of the world read, and the values that other threads store at their
calls (`RouteFunction.Finds`). -/
def Roots (w : World need base program projectionIds) (f : RouteFunction)
    (arguments : List SourceValue) (value : SourceValue) : Prop :=
  value ∈ arguments ∨ f.Finds value ∨ ∃ g, w.functions g ∧ g.Finds value

/-- **The closures that a body of `f` applies are called as in the world alone**, at every nesting
depth, from a state within `S` and the names of the closed world `w`: the calls `foreign` are calls
of functions outside `w`. The part `S` has the closed terms that the modules of `f` and of the world
read, and the values that other threads store at their calls. -/
theorem calls_agree (w : World need base program projectionIds) (closed : w.Closed)
    {f : RouteFunction} (applied : ∀ name ∈ modulePaps f.P, w.Names name)
    {foreign : Nat → SourceCalls}
    (apart :
      ∀ depth ⦃name arguments state later result⦄,
        foreign depth name arguments state later result → ¬ w.Names name)
    {S : SourceAddress → Prop} (own : ∀ value, f.Finds value → value.In S)
    (stored : ∀ g, w.functions g → ∀ value, g.Finds value → value.In S) (depth : Nat) :
    AgreeWithin S w.Names
      (gradedCalls f.primitives f.globals f.P f.built (w.callsWith foreign) depth)
      (gradedCalls f.primitives f.globals f.P f.built w.calls depth) :=
  gradedCalls_within (f.primitives_stepsWithin own) applied fun below _ =>
    worldCalls_of_apart (functions := fun source => ∃ g, w.functions g ∧ g.source = source)
      (fun _ ⟨g, member, same⟩ => same ▸ g.primitives_stepsWithin (stored g member))
      (fun _ ⟨_, member, same⟩ =>
        same ▸ ⟨(w.certified member).declared, (w.certified member).isCode⟩)
      (fun _ ⟨_, member, same⟩ => same ▸ closed member) apart below

/-- **Every call keeps the condition on the callers.** Let `roots` be values of a caller, among them
those that a call of `f` starts from (`World.Roots`), and let them reach only closures of functions
of the closed world `w`. After the call they and its result reach only such closures. The call runs
the body of `f` over the calls of `w` and any calls `foreign` of functions outside it. So a caller
that starts without closures, and gets closures only from functions of the world, meets the condition
of `World.refines_reached` at each of its calls. -/
theorem closures_kept (w : World need base program projectionIds) (closed : w.Closed)
    {f : RouteFunction} (declared : f.declaration ∈ f.P)
    (isCode : f.declaration.value = .code f.code)
    (applied : ∀ name ∈ modulePaps f.P, w.Names name) {foreign : Nat → SourceCalls}
    (apart :
      ∀ depth ⦃name arguments state later result⦄,
        foreign depth name arguments state later result → ¬ w.Names name)
    {depth : Nat} {arguments : List SourceValue} {state later : CertiLean.Runtime.State}
    {result : SourceValue} {roots : SourceValue → Prop}
    (starts : ∀ value, w.Roots f arguments value → roots value)
    (closures : state.ClosuresOf roots w.Names) (bounded : state.HeapBelowNext)
    (call :
      BodyCall f.primitives f.globals f.P f.declaration f.code
        (gradedCalls f.primitives f.globals f.P f.built (w.callsWith foreign) depth) arguments state
        later result) :
    later.ClosuresOf (fun value => roots value ∨ value = result) w.Names := by
  have held (value : SourceValue) (root : w.Roots f arguments value) :=
    CertiLean.Runtime.State.Reaches.in (state := state) (starts value root)
  obtain ⟨-, _, _, binding, run, rfl⟩ := call
  have within := bodyRun_within
    (f.primitives_stepsWithin fun value stored => held value (.inr (.inl stored))) applied
    (w.calls_agree closed applied apart (fun value stored => held value (.inr (.inl stored)))
      (fun g member value stored => held value (.inr (.inr ⟨g, member, stored⟩))) depth)
    declared isCode binding run (closures.within bounded) fun value member =>
      held value (.inl member)
  refine CertiLean.Runtime.State.closuresOf_of_objects within.2.1.objects fun value root => ?_
  rcases root with root | rfl
  · exact CertiLean.Runtime.State.Reaches.in root
  · exact within.2.2

/-- **A certified function refines from every caller whose reachable closures are closures of
functions of the world.** Let `w` be a closed world that has the functions which the module of `f`
partially applies, and let `foreign` give any calls, with any behavior, to all functions outside
`w`. At every nesting depth, take a terminating run of the body of `f` over the calls of `w` and of
`foreign`, from a caller state where every closure that the arguments, the closed terms of `f` and
those of the functions of `w` reach (`World.Roots`) is a closure of a function of `w`
(`State.ClosuresOf`). It is a run of the C function of `f` under the counts and the tie. The other
premises are those of `World.refines`: they are on the code map and on the closed terms in the memory
of the caller. There is none on runs. -/
theorem refines_reached (w : World need base program projectionIds) (closed : w.Closed)
    {codes : Name → Value} (named : w.Named codes) {f : RouteFunction}
    (claim : f.Refines need base program projectionIds) (declared : f.declaration ∈ f.P)
    (isCode : f.declaration.value = .code f.code)
    (applied : ∀ name ∈ modulePaps f.P, w.Names name)
    (codePointers : CodePointers program f.context codes)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (own :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        f.Tables program reserved allocation memory)
    (tables :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        w.Tables reserved allocation memory)
    {foreign : Nat → SourceCalls}
    (apart :
      ∀ depth ⦃name arguments state later result⦄,
        foreign depth name arguments state later result → ¬ w.Names name)
    (depth : Nat) :
    RouteWarmModuleCallRefinesFrom
      (fun arguments state => state.ClosuresOf (w.Roots f arguments) w.Names) codes f.globals need
      (nestedRouteBase program base (depth + 1))
      (f.primitives.withApplyClosure
        (MatchedApplyClosure
          (gradedCalls f.primitives f.globals f.P f.built (w.callsWith foreign) depth)))
      warm program projectionIds f.P f.function f.declaration f.code := by
  intro entry entryHeap arguments state entryState result bodyState closures typed binding run
    reserved allocation memory argumentValues caller callerLocals callerTemps continuation temporary
    relation
  have held {value : SourceValue} (root : w.Roots f arguments value) :=
    CertiLean.Runtime.State.Reaches.in (state := state) root
  have agree := w.calls_agree closed applied apart (fun _ stored => held (.inr (.inl stored)))
    (fun g member _ stored => held (.inr (.inr ⟨g, member, stored⟩))) depth
  have within := bodyRun_within
    (f.primitives_stepsWithin fun _ stored => held (.inr (.inl stored))) applied agree declared
    isCode binding run
    (closures.within relation.sourceWellFormed.heapBelowNext) fun _ member => held (.inl member)
  exact w.refines named claim codePointers transport mono own tables depth entry entryHeap arguments
    state entryState result bodyState typed within.1.1 within.1.2 reserved allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary relation

/-- **Every function of a closed world refines from every caller whose reachable closures are
closures of functions of the world**: `World.refines_reached` at a function of the world, from the
callers with the closed terms of the world in place. -/
theorem refines_reached_member (w : World need base program projectionIds) (closed : w.Closed)
    {codes : Name → Value} (named : w.Named codes) {f : RouteFunction} (member : w.functions f)
    {foreign : Nat → SourceCalls}
    (apart :
      ∀ depth ⦃name arguments state later result⦄,
        foreign depth name arguments state later result → ¬ w.Names name)
    (depth : Nat) :
    RouteWarmModuleCallRefinesFrom
      (fun arguments state => state.ClosuresOf (w.Roots f arguments) w.Names) codes f.globals need
      (nestedRouteBase program base (depth + 1))
      (f.primitives.withApplyClosure
        (MatchedApplyClosure
          (gradedCalls f.primitives f.globals f.P f.built (w.callsWith foreign) depth)))
      w.Tables program projectionIds f.P f.function f.declaration f.code :=
  w.refines_reached closed named (w.certified member).refines (w.certified member).declared
    (w.certified member).isCode (closed member) (named member) w.tables_transport w.tables_mono
    (fun _ _ _ held => held member) (fun _ _ _ held => held) apart depth

/-- The world of the functions `names` of one module is closed when these are declarations of the
module with a C function and have every function that the module partially applies. -/
theorem ofModule_closed (tied : (need.drops || need.closures) = true)
    (silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace)
    {context : Direct.Context} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {globals : GlobalInfo} {built : List Name} {P : List (Decl .impure)}
    {externs : Source.Model.Externs} {smallTags : Bool}
    {functions : Name → Option Clight.Function}
    (inPlace : CertiLean.Runtime.declsInPlace P = true)
    (claims :
      ∀ declaration ∈ P, ∀ {code : Code .impure}, declaration.value = .code code →
        ∀ {function : Clight.Function}, functions declaration.name = some function →
          RouteClosuresModuleCallRefines need base program context projectionIds members pointers
            cells value globals built P function declaration code externs smallTags)
    (names : List Name)
    (closureCode :
      ∀ codes, CodePointers program context codes →
        Closing.BuiltCode program Runtime.Interface.empty functions P codes names)
    (applied :
      ∀ name ∈ modulePaps P, name ∈ names ∧
        ∃ declaration ∈ P, declaration.name = name ∧ (∃ code, declaration.value = .code code) ∧
          (functions name).isSome) :
    (ofModule tied silent inPlace claims names closureCode).Closed := by
  rintro _ ⟨_, _, _, _, _, _, _, rfl⟩ name member
  obtain ⟨listed, declaration, declared, rfl, ⟨code, isCode⟩, mapped⟩ := applied name member
  obtain ⟨function, mapped⟩ := Option.isSome_iff_exists.mp mapped
  exact ⟨_, ⟨declaration, declared, listed, code, isCode, function, mapped, rfl⟩, rfl⟩

end World

end CertiLean.EndToEnd
