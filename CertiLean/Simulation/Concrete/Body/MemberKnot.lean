/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Scalar.Member

/-!
# The call knot of the members of a module, from and to a premise

`memberRuns` gives the runs of the calls of a member from one claim per member
(`MemberCallRefinesWith`), which holds of the body under the closed calls of the module. A member
that calls itself, or a member that calls it back, has no such claim before its own. This module
proves the runs of all the members at once, by induction on the closed calls of the module
(`Source.closedCall_induction`):

* `MemberCallsRunWith.closedCall`: the closed calls of `P` have the runs of `MemberCallsRunWith
  pre post … P table signature memberClaims` (every typed call of a name that `table` maps to a
  Clight function, on arguments with the parameter shapes and the parameter claims of the
  declarations of `P` with that name, from a heap below its allocation frontier, is a
  `FundefCallRunWith` from `pre` to `post` of that function) when, for every call relation `R` in
  the closed calls whose calls have them, the body of each mapped declaration under the calls `R`
  runs its function from `pre` to `post`;
* `MemberCallsRunWith.memberCallRefines`: then, when the declarations of `P` have distinct names,
  each mapped declaration has the claim `MemberCallRefinesWith pre post` that `memberRuns` and the
  member-call routes take (`MemberCallRunsWith.memberRuns` takes the runs themselves);
* `MemberCallRefinesWith.ofKnot`: the two together, in the form of the premise `memberRefines` of
  `JoinedCallee.memberRefinesAt`, from the runs of each mapped body under every such `R` (the
  conclusion of `JoinedCallee.memberRunsAt`).

For every program, runtime, module, primitive set, pair of premises, call table, shape signature
and member claims.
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
open CertiLean.Simulation.Concrete.Heap

/--
**The call knot of the members (compiler IR → C refinement).** Let no call of `primitives` answer a name that
`table` maps (`notPrimitive`). Let, for every call relation `R` in the closed calls of `P` over
`primitives` with the partial applications at the arities of `P` whose calls have the runs of
`MemberCallsRunWith`, every run under the calls `R` of the body of a declaration `d` of `P` whose
name `table` maps to `function`, on arguments with its parameter types, shapes and claims, from a
heap below its allocation frontier, give a `FundefCallRunWith` from `pre` to `post` of `function`
with a result of the type of `d` (`bodies`). Then the closed calls of `P` have the runs of
`MemberCallsRunWith`: induction on the closed calls (`Source.closedCall_induction`), whose
primitive calls of mapped names do not occur. For every program, runtime, module, primitive set,
pair of premises, call table, shape signature and member claims.
-/
theorem MemberCallsRunWith.closedCall {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {pre post : BlockAllocation → Runtime.State → Memory.State → Prop}
    {P : List (Decl .impure)} {table : Name → Option Clight.Function}
    {signature : ShapeSignature} {memberClaims : Name → ClaimContext}
    (notPrimitive :
      ∀ name function, table name = some function →
        ∀ values state finalState result, ¬ primitives.call name values state finalState result)
    (bodies :
      ∀ R : Source.CallRel (Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave name arguments state finalState result) →
        MemberCallsRunWith pre post program runtime projectionIds P table signature memberClaims
          R →
        ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, table d.name = some function →
          ∀ arguments state entryState bodyState result,
            ParametersTyped d.params.toList arguments →
            ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
            ParametersClaimed (memberClaims d.name) state.heap d.params.toList arguments →
            state.HeapBelowNext →
            bindParams
                (Runtime.model
                  { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R })
                d.params.toList arguments (Source.Model.enter state) = some entryState →
            Exec
                (Runtime.model
                  { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R })
              .empty entryState body (.returned result bodyState) →
            FundefCallRunWith pre post program runtime projectionIds (.internal function)
              (function.parameters.map Prod.snd) (GeneratedValueType · d.type) arguments state
              (Source.Model.leave state bodyState) result) :
    MemberCallsRunWith pre post program runtime projectionIds P table signature memberClaims
      (Source.closedCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
        Source.Model.leave) := by
  intro name function mapped arguments state finalState result typed shaped claimed below call
  refine Source.closedCall_induction
    (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
    (T := fun (name : Name) (arguments : List Runtime.Value) (state finalState : Runtime.State)
        (result : Runtime.Value) =>
      ∀ function, table name = some function →
        ModuleArgumentsTyped P name arguments →
        ArgumentsShaped P signature name state.heap arguments →
        (∀ d ∈ P, d.name = name →
          ParametersClaimed (memberClaims name) state.heap d.params.toList arguments) →
        state.HeapBelowNext →
        FundefCallRunWith pre post program runtime projectionIds (.internal function)
          (function.parameters.map Prod.snd) (ModuleResultTyped P name) arguments state
          finalState result)
    ?_ ?_ call function mapped typed shaped claimed below
  · intro name _ _ _ _ primitive function mapped
    exact absurd primitive (notPrimitive name function mapped _ _ _ _)
  · intro R closed refined d member body value arguments state entryState result bodyState bound
      execution function mapped typed shaped claimed below
    exact (bodies R closed
        (fun _ _ mapped _ _ _ _ typed shaped claimed below call =>
          refined _ _ _ _ _ call _ mapped typed shaped claimed below)
        d member body value function mapped arguments state entryState bodyState result
        (typed d member rfl) (shaped d member rfl) (claimed d member rfl) below
        ((Source.bindParams_withCall
          (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) R _ _ _).trans
          bound)
        execution).weaken (fun _ _ _ holds => holds) fun typedResult _ =>
      ⟨d, member, rfl, typedResult⟩

/--
**The member claim of a declaration from the runs of the closed calls (compiler IR → C refinement).** Let the
declarations of `P` have distinct names (`distinct`), and let the closed calls of `P` over
`primitives` have the runs of `MemberCallsRunWith` (`runs`, from `MemberCallsRunWith.closedCall`).
Then every declaration `d` of `P` with the body `body` whose name `table` maps to `function`
has the claim `MemberCallRefinesWith pre post` of `function` from the parameter shapes
`signature.locals d.name` and the parameter claims `memberClaims d.name`: the run of its body
under the closed calls is a closed call of its name (`Source.closedCall_body`). For every program,
runtime, module, primitive set, pair of premises, call table, shape signature and member claims.
-/
theorem MemberCallsRunWith.memberCallRefines {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives}
    {pre post : BlockAllocation → Runtime.State → Memory.State → Prop}
    {P : List (Decl .impure)} {table : Name → Option Clight.Function}
    {signature : ShapeSignature} {memberClaims : Name → ClaimContext}
    (distinct : ∀ d ∈ P, ∀ d' ∈ P, d.name = d'.name → d = d')
    (runs :
      MemberCallsRunWith pre post program runtime projectionIds P table signature memberClaims
        (primitives.closeCalls P).call)
    {d : Decl .impure} (member : d ∈ P) {body : Code .impure} (value : d.value = .code body)
    {function : Clight.Function} (mapped : table d.name = some function) :
    MemberCallRefinesWith pre post program runtime projectionIds primitives
      (signature.locals d.name) (memberClaims d.name) P function d body := by
  intro arguments state entryState bodyState result typed shaped claimed below bound execution
  have only : ∀ d' ∈ P, d'.name = d.name → d' = d := fun d' member' named =>
    distinct d' member' d member named
  refine (runs d.name function mapped arguments state _ result
      (fun d' member' named => by cases only d' member' named; exact typed)
      (fun d' member' named => by cases only d' member' named; exact shaped)
      (fun d' member' named => by cases only d' member' named; exact claimed) below
      (Source.closedCall_body member value
        ((Source.bindParams_withCall
          (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
          (primitives.closeCalls P).call _ _ _).symm.trans bound)
        execution)).weaken (fun _ _ _ holds => holds) fun typedResult => ?_
  obtain ⟨d', member', named, typed'⟩ := typedResult ⟨d, member, rfl⟩
  cases only d' member' named
  exact typed'

/--
**The member claims of a module from the call knot (compiler IR → C refinement).** Let the declarations of
`P` have distinct names (`distinct`), let no call of `primitives` answer a name that `table` maps
(`notPrimitive`), let every declaration of `P` whose name `table` maps have a body (`coded`), and
let each mapped body run its function from `pre` to `post` under every call relation `R` in the
closed calls whose calls have the runs of `MemberCallsRunWith` (`bodies`, the conclusion of
`JoinedCallee.memberRunsAt` at each member). Then every declaration of `P` whose name `table` maps
to `function` has a body with the claim `MemberCallRefinesWith pre post` of `function` from the
parameter shapes `signature.locals` and the parameter claims `memberClaims` of its name: the form
of the premise `memberRefines` of `JoinedCallee.memberRefinesAt` and of the member-call join
routes, now for members that call themselves and each other. `MemberCallsRunWith.closedCall`
then `MemberCallsRunWith.memberCallRefines`. For every program, runtime, module, primitive set,
pair of premises, call table, shape signature and member claims.
-/
theorem MemberCallRefinesWith.ofKnot {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {pre post : BlockAllocation → Runtime.State → Memory.State → Prop}
    {P : List (Decl .impure)} {table : Name → Option Clight.Function}
    {signature : ShapeSignature} {memberClaims : Name → ClaimContext}
    (distinct : ∀ d ∈ P, ∀ d' ∈ P, d.name = d'.name → d = d')
    (notPrimitive :
      ∀ name function, table name = some function →
        ∀ values state finalState result, ¬ primitives.call name values state finalState result)
    (coded :
      ∀ name function, table name = some function → ∀ d ∈ P, d.name = name →
        ∃ body, d.value = .code body)
    (bodies :
      ∀ R : Source.CallRel (Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave name arguments state finalState result) →
        MemberCallsRunWith pre post program runtime projectionIds P table signature memberClaims
          R →
        ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, table d.name = some function →
          ∀ arguments state entryState bodyState result,
            ParametersTyped d.params.toList arguments →
            ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
            ParametersClaimed (memberClaims d.name) state.heap d.params.toList arguments →
            state.HeapBelowNext →
            bindParams
                (Runtime.model
                  { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R })
                d.params.toList arguments (Source.Model.enter state) = some entryState →
            Exec
                (Runtime.model
                  { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R })
              .empty entryState body (.returned result bodyState) →
            FundefCallRunWith pre post program runtime projectionIds (.internal function)
              (function.parameters.map Prod.snd) (GeneratedValueType · d.type) arguments state
              (Source.Model.leave state bodyState) result) :
    ∀ name function, table name = some function → ∀ d ∈ P, d.name = name →
      ∃ body, d.value = .code body ∧
        MemberCallRefinesWith pre post program runtime projectionIds primitives
          (signature.locals name) (memberClaims name) P function d body := by
  intro name function mapped d member named
  subst named
  obtain ⟨body, value⟩ := coded _ function mapped d member rfl
  exact ⟨body, value,
    (MemberCallsRunWith.closedCall notPrimitive bodies).memberCallRefines distinct member value
      mapped⟩

/- A concrete instance: the empty call table, whose calls have the runs vacuously, for every
module and primitive set. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)} {signature : ShapeSignature} :
    MemberCallsRunWith ScalarHeapReady ScalarHeapReady program runtime projectionIds P
      (fun _ => none) signature (fun _ _ => [])
      (Source.closedCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
        Source.Model.leave) :=
  MemberCallsRunWith.closedCall (fun _ _ mapped => nomatch mapped)
    fun _ _ _ _ _ _ _ _ mapped => nomatch mapped

/- A concrete instance of the member claims from the knot: the empty call table, which maps no
name, for every module and primitive set. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)} {signature : ShapeSignature}
    (distinct : ∀ d ∈ P, ∀ d' ∈ P, d.name = d'.name → d = d') :
    ∀ name function, (fun _ => none : Name → Option Clight.Function) name = some function →
      ∀ d ∈ P, d.name = name →
        ∃ body, d.value = .code body ∧
          MemberCallRefinesWith ScalarHeapReady ScalarHeapReady program runtime projectionIds
            primitives (signature.locals name) ((fun _ _ => []) name) P function d body :=
  MemberCallRefinesWith.ofKnot distinct (fun _ _ mapped => nomatch mapped)
    (fun _ _ mapped => nomatch mapped) fun _ _ _ _ _ _ _ _ mapped => nomatch mapped

end CertiLean.CompCert.V318.Concrete.Runtime
