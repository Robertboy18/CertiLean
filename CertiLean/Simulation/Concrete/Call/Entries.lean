/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Call.Callee

/-!
# The call knot from the arguments that the C functions take

The emitter leaves the void parameters out of the parameters of a C function and the void
arguments out of its calls (`nonvoidEntries`). A function with fewer C parameters than its
declaration has parameters satisfies `ClightCallRun` from all the arguments of a call, since no
argument values are then related to those arguments and cast to its parameters; so `CallsRefine`
tells a caller nothing about a call of a declaration with a void parameter. This module states the
calls of a module from the arguments that the called C function takes, for every module and every
run predicate:

* `EntriesRun run P`: `run` from the non-void entries of the arguments at the parameters of a
  declaration of `P` with the name of the call, or from all the arguments at a name that no
  declaration of `P` has;
* `CallsRefineWith.ofEntries`: calls that refine at `EntriesRun run P` refine at `run` from all
  the arguments when every function of a declaration has one C parameter per non-void parameter
  of it and `run` lifts from the non-void entries (`ClightCallRun.allArguments`);
* `CallsRefineWith.entries`: calls of names that no declaration of the module has refine at
  `EntriesRun`, as the calls of the modeled externs do for a module that declares none of their
  names (`primsCall_outside`);
* `CallsRefineEntries` and `callsRefineEntries_of_moduleCallees`: the closed calls of a module
  whose declarations are module callees refine at `EntriesRun` of `ClightCallRun`, from the
  refining calls of primitives that the module does not declare. The body of each declaration
  refines from the non-void entries of its own parameters (`ModuleCallee.bodyRefines`), so no
  premise on the names of the declarations is needed;
* `EntriesRun.present` and `CallsRefineWith.presentCalls`: at a name that a declaration of `P`
  has, where every declaration of that name has the void parameters of a parameter list
  (`voidMask_of_nodup` when the names of `P` are distinct), calls that refine at `EntriesRun` of
  `ClightCallRunAt good` give a call of an internal C function on the non-void entries of the
  arguments at that parameter list: the `calls` premise of the `let` call route
  `LocatedRecursiveWith.presentCallLetAt_of_lowering` at the void parameters.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The run predicate `run` of a call of `name` from the arguments that its C function takes: from
the non-void entries (`nonvoidEntries`) of `arguments` at the parameters of a declaration of `P`
named `name`, or from all of `arguments` when no declaration of `P` has that name. -/
def EntriesRun
    (run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (P : List (Decl .impure)) (name : Name) (function : Clight.Function)
    (resultTyped : CertiLean.Runtime.Value → Prop) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  (∃ d ∈ P, d.name = name ∧
      run function resultTyped (nonvoidEntries d.params.toList arguments) state finalState
        result) ∨
    ((∀ d ∈ P, d.name ≠ name) ∧ run function resultTyped arguments state finalState result)

/-- `EntriesRun` passes along every implication of run predicates at the same function, states
and result. -/
theorem EntriesRun.imp
    {run run' :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {P : List (Decl .impure)} {name : Name} {function : Clight.Function}
    {resultTyped resultTyped' : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (entries : EntriesRun run P name function resultTyped arguments state finalState result)
    (implies :
      ∀ arguments, run function resultTyped arguments state finalState result →
        run' function resultTyped' arguments state finalState result) :
    EntriesRun run' P name function resultTyped' arguments state finalState result :=
  Or.imp (fun ⟨d, member, named, ran⟩ => ⟨d, member, named, implies _ ran⟩)
    (fun ⟨different, ran⟩ => ⟨different, implies _ ran⟩) entries

/-- At a name that a declaration of `P` has (`declared`), where every declaration of `P` with that
name has the void parameters of `parameters` (`mask`), `EntriesRun run P` is `run` from the
non-void entries of the arguments at `parameters`. -/
theorem EntriesRun.present
    {run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {P : List (Decl .impure)} {name : Name} {parameters : List (Param .impure)}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (declared : ∃ d ∈ P, d.name = name)
    (mask :
      ∀ d ∈ P, d.name = name →
        d.params.toList.map (fun parameter => parameter.type.isVoid) =
          parameters.map fun parameter => parameter.type.isVoid)
    (entries : EntriesRun run P name function resultTyped arguments state finalState result) :
    run function resultTyped (nonvoidEntries parameters arguments) state finalState result := by
  rcases entries with ⟨d, member, named, ran⟩ | ⟨different, _⟩
  · have same : nonvoidEntries d.params.toList arguments = nonvoidEntries parameters arguments := by
      simp only [nonvoidEntries, presentEntries_eq_presentBy]
      rw [mask d member named]
    rw [← same]
    exact ran
  · obtain ⟨d, member, named⟩ := declared
    exact absurd named (different d member)

/-- When the names of the declarations of `P` are distinct, every declaration of `P` with the
name of a declaration `d` of `P` has the void parameters of `d`: the `mask` premise of
`EntriesRun.present` at the parameters of `d`. -/
theorem voidMask_of_nodup {P : List (Decl .impure)} (nodup : (P.map (·.name)).Nodup)
    {d : Decl .impure} (member : d ∈ P) :
    ∀ other ∈ P, other.name = d.name →
      other.params.toList.map (fun parameter => parameter.type.isVoid) =
        d.params.toList.map fun parameter => parameter.type.isVoid :=
  fun _ otherMember named => by
    rw [Source.eq_of_mem_of_name_eq nodup otherMember member named]

/-- Calls that refine from the arguments that the C functions take (`EntriesRun run P`) refine at
`run` from all the arguments, when `run` lifts from the non-void entries of a parameter list to a
list of one argument per parameter at a function with one C parameter per non-void parameter
(`lift`, as `ClightCallRun.allArguments`) and every function that `functions` maps a declaration
of `P` to has one C parameter per non-void parameter of it (`length`). The typed arguments of a
call of a declaration are one per parameter (`ParametersTyped`). -/
theorem CallsRefineWith.ofEntries
    {run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (lift :
      ∀ ⦃parameters : List (Param .impure)⦄ ⦃function resultTyped arguments state finalState
          result⦄,
        parameters.length = arguments.length →
          (parameters.filter fun parameter => !parameter.type.isVoid).length =
              function.parameters.length →
            run function resultTyped (nonvoidEntries parameters arguments) state finalState
                result →
              run function resultTyped arguments state finalState result)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length)
    (refined : CallsRefineWith (fun name => EntriesRun run P name) P functions calls) :
    CallsRefineWith (fun _ => run) P functions calls := by
  intro name arguments state finalState result typed function mapped
  obtain ⟨reads, ran⟩ := refined name arguments state finalState result typed function mapped
  refine ⟨reads, ?_⟩
  rcases ran with ⟨d, member, rfl, ran⟩ | ⟨_, ran⟩
  · obtain ⟨_, binding⟩ :=
      ParametersTyped.bindParams_exists (primitives := Source.Model.prims)
        (typed.1 d member rfl) state
    exact lift (bindParams_length_eq_of_some binding) (length d member function mapped) ran
  · exact ran

/-- Refining calls of names that no declaration of `P` has (`outside`) refine from the arguments
that the C functions take: `EntriesRun` at a name that `P` does not declare is the run from all
the arguments. -/
theorem CallsRefineWith.entries
    {run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (outside :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        ∀ d ∈ P, d.name ≠ name)
    (refined : CallsRefineWith (fun _ => run) P functions calls) :
    CallsRefineWith (fun name => EntriesRun run P name) P functions calls :=
  fun name arguments state finalState result typed function mapped =>
    have ⟨reads, ran⟩ := refined name arguments state finalState result typed function mapped
    ⟨reads, .inr ⟨outside name arguments state finalState result typed.2, ran⟩⟩

/-- The run predicate `run` of a call of `name` both from all the arguments and from the arguments
that its C function takes (`EntriesRun`): a knot at `BothRun` gives the calls in both forms. -/
def BothRun
    (run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (P : List (Decl .impure)) (name : Name) (function : Clight.Function)
    (resultTyped : CertiLean.Runtime.Value → Prop) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  run function resultTyped arguments state finalState result ∧
    EntriesRun run P name function resultTyped arguments state finalState result

/-- `BothRun` of `ClightCallRun` holds at every weaker result predicate (`ClightCallRun.mono`). -/
theorem BothRun.mono {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)} {name : Name}
    {function : Clight.Function} {resultTyped weaker : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (ran :
      BothRun (ClightCallRun program runtime projectionIds) P name function resultTyped arguments
        state finalState result)
    (weaken : resultTyped result → weaker result) :
    BothRun (ClightCallRun program runtime projectionIds) P name function weaker arguments state
      finalState result :=
  ⟨ran.1.mono weaken, ran.2.imp fun _ entry => entry.mono weaken⟩

/-- Refining calls of names that no declaration of `P` has (`outside`) refine in both forms
(`BothRun`): `CallsRefineWith.entries` beside the calls themselves. -/
theorem CallsRefineWith.both
    {run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (outside :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        ∀ d ∈ P, d.name ≠ name)
    (refined : CallsRefineWith (fun _ => run) P functions calls) :
    CallsRefineWith (BothRun run P) P functions calls :=
  fun name arguments state finalState result typed function mapped =>
    have ⟨reads, ran⟩ := refined name arguments state finalState result typed function mapped
    ⟨reads, ran, .inr ⟨outside name arguments state finalState result typed.2, ran⟩⟩

/-- Typed calls for a module `P` none of whose declarations has a void parameter (`nonvoid`) that
refine at the run predicate `run` from all the arguments refine at `EntriesRun run`: a call of the
name of a declaration of `P` runs from the non-void entries of its parameters, which are all the
arguments (`nonvoidEntries_of_nonvoid`), and a call of any other name from all the arguments. -/
theorem CallsRefineWith.entries_of_nonvoid
    {run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (nonvoid : ∀ d ∈ P, ∀ parameter ∈ d.params.toList, parameter.type.isVoid = false)
    (refined : CallsRefineWith (fun _ => run) P functions calls) :
    CallsRefineWith (fun name => EntriesRun run P name) P functions calls :=
  fun name arguments state finalState result typed function mapped =>
    have ⟨reads, ran⟩ := refined name arguments state finalState result typed function mapped
    ⟨reads, by
      by_cases declared : ∃ d ∈ P, d.name = name
      · obtain ⟨d, member, named⟩ := declared
        exact .inl ⟨d, member, named, by
          rw [nonvoidEntries_of_nonvoid (nonvoid d member)]
          exact ran⟩
      · exact .inr ⟨fun d member named => declared ⟨d, member, named⟩, ran⟩⟩

/-- Typed calls for a module `P` that refine at the run predicate `run` from all the arguments
refine at `EntriesRun run` when `functions` maps no declaration of `P` (`unmapped`): a mapped
call is of a name that no declaration of `P` has. -/
theorem CallsRefineWith.entries_of_unmapped
    {run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (unmapped : ∀ d ∈ P, functions d.name = none)
    (refined : CallsRefineWith (fun _ => run) P functions calls) :
    CallsRefineWith (fun name => EntriesRun run P name) P functions calls :=
  fun name arguments state finalState result typed function mapped =>
    have ⟨reads, ran⟩ := refined name arguments state finalState result typed function mapped
    ⟨reads, .inr ⟨fun d member named => (nomatch (named ▸ unmapped d member).symm.trans mapped),
      ran⟩⟩

/-- Typed calls for a module `P` that refine at the run predicate `run` from all the arguments
refine at `EntriesRun run` at every name that no declaration of `checked` has, when every
declaration of `P` with a void parameter whose name `functions` maps has the name of a declaration
of `checked` (`voidChecked`): a mapped call of such a name is a call of a declaration of `P` with
no void parameter, whose non-void entries are all the arguments (`nonvoidEntries_of_nonvoid`), or
of a name that no declaration of `P` has. The premise holds at `checked = P` for every module and
function map, and at every `checked` when `functions` maps no name of `P`. -/
theorem CallsRefineWith.entries_of_voidChecked
    {run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {P checked : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (voidChecked :
      ∀ d ∈ P, (∃ parameter ∈ d.params.toList, parameter.type.isVoid = true) →
        ∀ function, functions d.name = some function → ∃ c ∈ checked, c.name = d.name)
    (refined : CallsRefineWith (fun _ => run) P functions calls) :
    CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        (∀ c ∈ checked, c.name ≠ name) →
          EntriesRun run P name function resultTyped arguments state finalState result)
      P functions calls :=
  fun name arguments state finalState result typed function mapped =>
    have ⟨reads, ran⟩ := refined name arguments state finalState result typed function mapped
    ⟨reads, fun outside => by
      by_cases declared : ∃ d ∈ P, d.name = name
      · obtain ⟨d, member, named⟩ := declared
        have nonvoid : ∀ parameter ∈ d.params.toList, parameter.type.isVoid = false := by
          intro parameter parameterMem
          cases voidness : parameter.type.isVoid
          · rfl
          · obtain ⟨c, checkedMem, sameName⟩ :=
              voidChecked d member ⟨parameter, parameterMem, voidness⟩ function
                (named ▸ mapped)
            exact absurd (sameName.trans named) (outside c checkedMem)
        exact .inl ⟨d, member, named, by
          rw [nonvoidEntries_of_nonvoid nonvoid]
          exact ran⟩
      · exact .inr ⟨fun d member named => declared ⟨d, member, named⟩, ran⟩⟩

/-- A Clight function with one C parameter per non-void parameter of `parameters` (`filtered`)
runs from every list `arguments` with one entry per parameter (`length`) when one of the
parameters is void (`void`): argument values related to `arguments` and cast to the C parameters
would be as many as the parameters and as the parameters that are not void, so there are none. -/
theorem ClightCallRun.of_void {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {parameters : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (length : parameters.length = arguments.length)
    (filtered :
      (parameters.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (void : ∃ parameter ∈ parameters, parameter.type.isVoid = true) :
    ClightCallRun program runtime projectionIds function resultTyped arguments state finalState
      result := by
  intro _ _ _ _ _ _ _ _ _ _ _ related casted
  obtain ⟨parameter, member, isVoid⟩ := void
  have all : (parameters.filter fun parameter => !parameter.type.isVoid).length =
      parameters.length := by
    rw [filtered, length, related.length_eq, ← casted.length_eq, List.length_map]
  exact absurd (List.length_filter_eq_length_iff.1 all parameter member) (by simp [isVoid])

/-- The bodies of a module `P` each of whose declarations has a void parameter (`void`) refine
(`BodiesRefine`) when `functions` maps every declaration to a function with one C parameter per
non-void parameter (`lengths`): every run that `BodiesRefine` asks for is from arguments bound to
the parameters, one per parameter (`bindParams_length_eq_of_some`), so it holds by
`ClightCallRun.of_void`. -/
theorem bodiesRefine_of_void {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (lengths :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length)
    (void : ∀ d ∈ P, ∃ parameter ∈ d.params.toList, parameter.type.isVoid = true) :
    BodiesRefine program runtime projectionIds P primitives functions :=
  fun _ _ _ d member _ _ function mapped _ _ _ _ _ _ bound _ =>
    ClightCallRun.of_void (bindParams_length_eq_of_some bound) (lengths d member function mapped)
      (void d member)

/-- The calls of the modeled externs (`Source.Model.prims`) are calls of names of
`Source.primNames` (`Source.Model.Prim.mem_primNames`), so no declaration of a module that declares
none of those names has their names: the `outside` premise of `CallsRefineWith.entries`. -/
theorem primsCall_outside {P : List (Decl .impure)}
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames) :
    ∀ name arguments state finalState result,
      Source.Model.prims.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name :=
  fun _ _ _ _ _ primitive d member same =>
    undeclared d member (same ▸ Source.Model.Prim.mem_primNames primitive)

/-- Every typed call of the call relation `calls` for the module `P` runs from the arguments that
the C function of its name takes: `CallsRefineWith` at `EntriesRun` of `ClightCallRun`. -/
def CallsRefineEntries (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  CallsRefineWith (fun name => EntriesRun (ClightCallRun program runtime projectionIds) P name) P
    functions calls

/--
A declaration `declaration` of the module `P`, compiled to a generated function of `functions`,
whose body has the framed located recursive simulation at the declaration's result type for every
terminating source run, under every call relation `R` contained in the closed calls of `P` whose
typed calls refine both from all the arguments (`CallsRefine`) and from the arguments that the C
functions take (`CallsRefineEntries`). It is a `ModuleCallee` whose body may also call a
declaration of `P` with a void parameter (`ModuleCallee.entriesCallee` forgets the second form).
-/
structure EntriesCallee (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (declaration : Decl .impure) : Type where
  /-- The generated callee of `declaration`. -/
  callee : GeneratedCallee program runtime
  /-- The callee is the one of `declaration`. -/
  declaration_eq : callee.declaration = declaration
  /-- `functions` maps the name of `declaration` to the lowered function of the callee. -/
  functionLookup : functions declaration.name = some callee.lowered.function
  /-- The framed simulation of the body under the calls that refine in both forms. -/
  recursive :
    ∀ R : Source.CallRel (Runtime.model primitives),
      (∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result) →
      CallsRefine program runtime projectionIds P functions R →
      CallsRefineEntries program runtime projectionIds P functions R →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        (result : Runtime.Value) (bodyState : Runtime.State),
        FramedLocatedRecursive program runtime { primitives with call := R } projectionIds
          callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
          rootMemory declaration.type JoinEnv.empty (.returned result bodyState) callee.code

/-- A `ModuleCallee` is an `EntriesCallee`: its simulation does not use the calls from the
arguments that the C functions take. -/
def ModuleCallee.entriesCallee
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure}
    (moduleCallee : ModuleCallee program runtime projectionIds P primitives functions declaration) :
    EntriesCallee program runtime projectionIds P primitives functions declaration where
  callee := moduleCallee.callee
  declaration_eq := moduleCallee.declaration_eq
  functionLookup := moduleCallee.functionLookup
  recursive R closed refined _ := moduleCallee.recursive R closed refined

/-- The body of an `EntriesCallee` refines from the arguments of its C definition under every call
relation `R` contained in the closed calls of `P` whose typed calls refine in both forms
(`ClightCallRun.of_framedLocatedRecursive` at the primitives of `R`), as `ModuleCallee.bodyRefines`
does at the calls from all the arguments. -/
theorem EntriesCallee.bodyRefines
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure}
    (entriesCallee :
      EntriesCallee program runtime projectionIds P primitives functions declaration)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (entries : CallsRefineEntries program runtime projectionIds P functions R) :
    ∀ body, declaration.value = .code body →
      ∀ function, functions declaration.name = some function →
        ∀ arguments state entryState result bodyState,
          ParametersTyped declaration.params.toList arguments →
          bindParams (Runtime.model primitives) declaration.params.toList arguments
              (Source.Model.enter state) = some entryState →
          Exec (Source.withCall (Runtime.model primitives) R) .empty entryState body
              (.returned result bodyState) →
          ClightCallRun program runtime projectionIds function
            (GeneratedValueType · declaration.type)
            (nonvoidEntries declaration.params.toList arguments) state
            (Source.Model.leave state bodyState) result := by
  intro body value function mapped arguments state entryState result bodyState typed bound
    execution
  obtain ⟨callee, rfl, functionLookup, recursive⟩ := entriesCallee
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  exact ClightCallRun.of_framedLocatedRecursive callee
    (primitives := { primitives with call := R })
    (fun entryLocals rootAllocation reserved rootMemory =>
      recursive R closed refined entries entryLocals rootAllocation reserved rootMemory result
        bodyState)
    ((Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans bound)
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    execution

/-- The function that `functions` maps an `EntriesCallee` to has one C parameter per non-void
parameter of its declaration (`GeneratedCallee.parameters_length`). -/
theorem EntriesCallee.parameters_length
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure}
    (entriesCallee :
      EntriesCallee program runtime projectionIds P primitives functions declaration)
    {function : Clight.Function} (mapped : functions declaration.name = some function) :
    (declaration.params.toList.filter fun parameter => !parameter.type.isVoid).length =
      function.parameters.length := by
  have length := entriesCallee.callee.parameters_length
  rw [entriesCallee.declaration_eq] at length
  rw [← Option.some.inj (entriesCallee.functionLookup.symm.trans mapped)]
  exact length

/--
**The knot from the arguments that the C functions take, at bodies that call them so.** If every
declaration of the module `P` is an `EntriesCallee` of `functions` over the primitives with the
partial applications at the arities of `P`, and the calls of `primitives`, whose names no
declaration of `P` has (`outside`), refine (`primitiveRuns`), then the closed calls of `P`
refine from the arguments that the C functions take (`CallsRefineEntries`):
`callsRefineWith_closeCalls` at `EntriesRun`, where the body of each declaration refines from the
non-void entries of its parameters under the calls in both forms (`EntriesCallee.bodyRefines`,
with the calls from all the arguments of `CallsRefineWith.ofEntries`).
-/
theorem callsRefineEntries_of_entriesCallees
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns : CallsRefine program runtime projectionIds P functions primitives.call)
    (callees :
      ∀ d ∈ P, EntriesCallee program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d) :
    CallsRefineEntries program runtime projectionIds P functions (primitives.closeCalls P).call :=
  callsRefineWith_closeCalls
    (run := fun name => EntriesRun (ClightCallRun program runtime projectionIds) P name)
    (fun _ _ _ _ _ _ _ _ weaken entries => EntriesRun.imp entries fun _ ran => ran.mono weaken)
    (CallsRefineWith.entries (run := ClightCallRun program runtime projectionIds) outside
      primitiveRuns)
    (fun _ closed refined d member body value function mapped arguments state entryState result
        bodyState typed bound execution =>
      .inl ⟨d, member, rfl, (callees d member).bodyRefines closed
        (CallsRefineWith.ofEntries (run := ClightCallRun program runtime projectionIds)
          (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRun.allArguments length filtered ran)
          (fun other otherMember _ otherMapped =>
            (callees other otherMember).parameters_length otherMapped)
          refined)
        refined body value function mapped arguments state entryState result bodyState typed bound
        execution⟩)

/--
**The knot from the arguments that the C functions take.** If every declaration of the module
`P` is a `ModuleCallee` of `functions` over the primitives with the partial applications at the
arities of `P`, and the calls of `primitives`, whose names no declaration of `P` has (`outside`),
refine (`primitiveRuns`), then the closed calls of `P` (`Primitives.closeCalls`) refine from the
arguments that the C functions take (`CallsRefineEntries`): `callsRefineEntries_of_entriesCallees`
at the entries callees of the module callees (`ModuleCallee.entriesCallee`), whose bodies use only
the calls from all the arguments. A call of a declaration with a void parameter then runs from the
arguments that its C function takes, where `CallsRefine` imposes nothing.
-/
theorem callsRefineEntries_of_moduleCallees
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns : CallsRefine program runtime projectionIds P functions primitives.call)
    (callees :
      ∀ d ∈ P, ModuleCallee program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d) :
    CallsRefineEntries program runtime projectionIds P functions (primitives.closeCalls P).call :=
  callsRefineEntries_of_entriesCallees outside primitiveRuns fun d member =>
    (callees d member).entriesCallee

/--
**The calls of a `let` from the arguments that the C function takes.** Typed primitive calls that
refine at `EntriesRun` of `ClightCallRunAt good` give, for a `PresentLetTarget` at the void
parameters whose name `functions` maps to `function` and whose definition is the internal
definition of `function` (`internal`), at a name that a declaration of `P` has (`declared`) and
whose declarations have the void parameters of `target.parameters` (`mask`), the `calls` premise
of `LocatedRecursiveWith.presentCallLetAt_of_lowering` at `pre = post = good`: every typed call
keeps the local reads and runs the internal definition on the non-void entries of its argument
values at `target.parameters` (`EntriesRun.present`), at the parameter types of `function`, which
the definition's type gives (`target.fundefTyped`).
-/
theorem CallsRefineWith.presentCalls
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (refined :
      CallsRefineWith
        (fun name => EntriesRun (ClightCallRunAt good program runtime projectionIds) P name) P
        functions primitives.call)
    {directContext : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    (target :
      PresentLetTarget (fun parameter => parameter.type.isVoid) program directContext caller
        declaration)
    {function : Clight.Function} (found : functions target.name = some function)
    (internal : target.fundef = .internal function)
    (declared : ∃ d ∈ P, d.name = target.name)
    (mask :
      ∀ d ∈ P, d.name = target.name →
        d.params.toList.map (fun parameter => parameter.type.isVoid) =
          target.parameters.map fun parameter => parameter.type.isVoid) :
    ∀ values state finalState result,
      EvalArgs (CertiLean.Runtime.model primitives) state target.arguments.toList values →
      typedCalls P primitives.call target.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          FundefCallRunAt good program runtime projectionIds target.fundef target.parameterTypes
            (ModuleResultTyped P target.name) (nonvoidEntries target.parameters values) state
            finalState result := by
  intro values state finalState result _ typed
  obtain ⟨reads, entries⟩ :=
    refined target.name values state finalState result typed function found
  have typesEq : target.parameterTypes = function.parameters.map Prod.snd := by
    have typedFundef := target.fundefTyped
    rw [internal] at typedFundef
    exact (Clight.CType.function.inj typedFundef).1.symm
  refine ⟨reads, ?_⟩
  rw [internal, typesEq]
  exact ClightCallRunAt.fundefCallRunAt (EntriesRun.present declared mask entries)

end CertiLean.CompCert.V318.Concrete.Runtime
