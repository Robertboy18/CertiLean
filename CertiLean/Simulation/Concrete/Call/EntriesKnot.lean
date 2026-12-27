/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Entries
public import CertiLean.Simulation.Concrete.Call.WarmLet

/-!
# The call knot from the arguments that the C functions take, at every run predicate

A C function has one parameter per non-void parameter of its declaration, so a run of it from all
the arguments of a source call says nothing when a parameter is void (`ClightCallRun.of_void`). A
body that calls a declaration of its module with a void parameter needs the run of the callee from
the arguments that the callee's C function takes (`EntriesRun`). This module closes the calls of
a module at that run, for every run predicate and every module:

* `ClightCallRunAtWarm.allArguments`: a warm run from the non-void entries of the arguments is the
  run from all of them (`BlockAllocation.ArgumentsRelation.nonvoid`), as
  `ClightCallRunAt.allArguments` is for `ClightCallRunAt`;
* `BodiesRefineEntriesWith run P primitives functions`: under every call relation within the
  closed calls of `P` whose typed calls refine at `EntriesRun run P`, the body of each declaration
  of `P` runs its function from the non-void entries of its own arguments;
* `callsRefineEntriesWith_closeCalls`: from primitive calls that refine at `EntriesRun run P`
  (`CallsRefineWith.entries` for primitives whose names no declaration of `P` has) and such
  bodies, the closed calls of `P` refine at `EntriesRun run P` (`callsRefineWith_closeCalls`);
* `BodiesRefineEntriesWith.closedRun`: then the body of a declaration of `P` under the closed
  calls runs its function from all the arguments, when `run` lifts from the non-void entries and
  every function of a declaration has one C parameter per non-void parameter of it.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A run of a Clight function with one C parameter per non-void parameter of `parameters` from
the caller worlds of `good` that satisfy `warm`, from the non-void entries (`nonvoidEntries`) of a
list `arguments` with one entry per parameter, is its run from `arguments`
(`BlockAllocation.ArgumentsRelation.nonvoid`). -/
theorem ClightCallRunAtWarm.allArguments
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {parameters : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (length : parameters.length = arguments.length)
    (filtered : (parameters.filter (!·.type.isVoid)).length = function.parameters.length)
    (run : ClightCallRunAtWarm good warm program runtime projectionIds function resultTyped
      (nonvoidEntries parameters arguments) state finalState result) :
    ClightCallRunAtWarm good warm program runtime projectionIds function resultTyped arguments
      state finalState result := fun _ _ _ _ _ _ _ _ _ relation holds valid warmed related casted =>
  run _ _ _ _ _ _ _ _ _ relation holds valid warmed (related.nonvoid length filtered casted) casted

/--
The bodies of the declarations of `P` over `primitives` refine at the run predicate `run` from the
arguments that their C functions take: for every call relation `R` contained in the closed calls
of `P` whose typed calls refine at `EntriesRun run P`, every declaration `d` of `P` with body
`body` that `functions` maps to `function`, and every terminating run of `body` under `R` from the
caller state `state` with the parameters bound to arguments of their types in the frame
`Source.Model.enter state`, `function` satisfies `run` from the non-void entries of the arguments
at the parameters of `d` (`nonvoidEntries`), from `state` to `Source.Model.leave state bodyState`
with the returned result, at the result predicate of the generated type of `d`'s result type.
-/
def BodiesRefineEntriesWith
    (run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (P : List (Decl .impure)) (primitives : CertiLean.Runtime.Primitives)
    (functions : Name → Option Clight.Function) : Prop :=
  ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
    (∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) →
    CallsRefineWith (fun name => EntriesRun run P name) P functions R →
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        run function (GeneratedValueType · d.type) (nonvoidEntries d.params.toList arguments)
          state (Source.Model.leave state bodyState) result

/-- **The knot from the arguments that the C functions take, at every run predicate.** When `run`
holds at every weaker result predicate (`mono`), the typed calls of `primitives` refine at
`EntriesRun run P` (`primitiveRuns`; `CallsRefineWith.entries` gives them for primitives whose
names no declaration of `P` has) and the bodies of `P` over the primitives with the partial
applications at the arities of `P` refine from the arguments that their C functions take
(`BodiesRefineEntriesWith`), the typed calls of the model of `closeCalls P primitives` refine at
`EntriesRun run P`: `callsRefineWith_closeCalls`, where the run of a body is the one at its own
declaration. -/
theorem callsRefineEntriesWith_closeCalls
    {run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (mono :
      ∀ ⦃function resultTyped weaker arguments state finalState result⦄,
        (resultTyped result → weaker result) →
          run function resultTyped arguments state finalState result →
            run function weaker arguments state finalState result)
    (primitiveRuns :
      CallsRefineWith (fun name => EntriesRun run P name) P functions primitives.call)
    (bodies :
      BodiesRefineEntriesWith run P (primitives.withPartialApply (GlobalInfo.ofDecls P))
        functions) :
    CallsRefineWith (fun name => EntriesRun run P name) P functions
      (primitives.closeCalls P).call :=
  callsRefineWith_closeCalls
    (fun _ _ _ _ _ _ _ _ weaken entries => EntriesRun.imp entries fun _ ran => mono weaken ran)
    primitiveRuns
    (fun _ closed refined d member body value function mapped arguments state entryState result
        bodyState typed bound execution =>
      .inl ⟨d, member, rfl, bodies _ closed refined d member body value function mapped arguments
        state entryState result bodyState typed bound execution⟩)

/-- **A body under the closed calls runs its function from all the arguments.** Under the premises
of `callsRefineEntriesWith_closeCalls`, when `run` lifts from the non-void entries of a parameter
list to a list of one argument per parameter at a function with one C parameter per non-void
parameter (`lift`, as `ClightCallRunAt.allArguments`) and every function that `functions` maps a
declaration of `P` to has one C parameter per non-void parameter of it (`length`), every
terminating run of the body `code` of a declaration `d` of `P` in the model of
`primitives.closeCalls P`, entered with arguments of the parameter types of `d`, is a `run` of the
function that `functions` maps the name of `d` to from all the arguments. -/
theorem BodiesRefineEntriesWith.closedRun
    {run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (bodies :
      BodiesRefineEntriesWith run P (primitives.withPartialApply (GlobalInfo.ofDecls P))
        functions)
    (mono :
      ∀ ⦃function resultTyped weaker arguments state finalState result⦄,
        (resultTyped result → weaker result) →
          run function resultTyped arguments state finalState result →
            run function weaker arguments state finalState result)
    (lift :
      ∀ ⦃parameters : List (Param .impure)⦄ ⦃function resultTyped arguments state finalState
          result⦄,
        parameters.length = arguments.length →
          (parameters.filter fun parameter => !parameter.type.isVoid).length =
              function.parameters.length →
            run function resultTyped (nonvoidEntries parameters arguments) state finalState
                result →
              run function resultTyped arguments state finalState result)
    (length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length)
    (primitiveRuns :
      CallsRefineWith (fun name => EntriesRun run P name) P functions primitives.call)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (isCode : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped d.params.toList arguments →
      bindParams (CertiLean.Runtime.model (primitives.closeCalls P)) d.params.toList arguments
          (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
          (.returned result bodyState) →
      run function (GeneratedValueType · d.type) arguments state
        (Source.Model.leave state bodyState) result := fun arguments state entryState result
          bodyState typed bound execution =>
  lift (bindParams_length_eq_of_some bound) (length d member function mapped)
    (bodies (primitives.closeCalls P).call (fun _ _ _ _ _ call => call)
      (callsRefineEntriesWith_closeCalls mono primitiveRuns bodies) d member code isCode function
      mapped arguments state entryState result bodyState typed
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        (primitives.closeCalls P).call _ _ _).symm.trans bound)
      execution)

end CertiLean.CompCert.V318.Concrete.Runtime
