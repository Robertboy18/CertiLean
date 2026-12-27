/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Scalar.Member
public import CertiLean.Simulation.Concrete.Jump.Shaped

/-!
# Call tables of members with member claims

A call table whose functions refine the bodies of the members of a module from and to an invariant
`good` (`MemberCallRefinesWith good good` at the shape context without shapes and the claim
context without claims) refines the closed calls of the module at `good` (`CallsRefineAt good`):
the call refinement that the call `let`s of a body with join points ask of the calls of members.

* `MemberCallRefinesWith.callsRefineAt`: for a call table none of whose names a primitive call
  answers (`notPrimitive`) and each of whose functions refines the body of every declaration of the
  module with its name (`members`), the typed closed calls of the module refine at `good`. A closed
  call of such a name runs the body of a declaration of the module (`Source.closedCall_cases`),
  whose claim gives the run of the function.

The results hold for every program, runtime, primitives, invariant, module and call table.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/--
**A call table of member claims refines the closed calls of the module.** Let no call of
`primitives` answer a name that the call table `functions` maps (`notPrimitive`), and let the
function `functions` gives a name refine the body of every declaration of the module `P` with that
name from and to `good`, at the shape context without shapes and the claim context without claims
(`members`, `MemberCallRefinesWith good good`). Then the typed closed calls of `P` over
`primitives` refine over `functions` at `good` (`CallsRefineAt good`): such a call keeps the
caller's locals (`Source.Model.leave`), runs the body of a declaration of `P` named by the call
(`Source.closedCall_cases`), and the claim of that declaration gives the `ClightCallRunAt good` of
the function, with the result type of the declaration. The heap of the caller lies below its
frontier by the source relation (`AllocationStateRelation`). For every program, runtime,
primitives, invariant, module and call table.
-/
theorem MemberCallRefinesWith.callsRefineAt {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives}
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (notPrimitive :
      ∀ name function, functions name = some function →
        ∀ values state finalState result, ¬ primitives.call name values state finalState result)
    (members :
      ∀ name function, functions name = some function → ∀ d ∈ P, d.name = name →
        ∃ body, d.value = .code body ∧
          MemberCallRefinesWith good good program runtime projectionIds primitives
            (fun _ => none) (fun _ => []) P function d body) :
    CallsRefineAt good program runtime projectionIds P functions
      (primitives.closeCalls P).call := by
  intro name values state finalState result ⟨typed, called⟩ function found
  have called :
      Source.closedCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) P
        primitives.call Source.Model.enter Source.Model.leave name values state finalState
        result := called
  rcases Source.closedCall_cases called with
    primitive | ⟨d, member, named, body, value, entryState, bodyState, bound, execution, rfl⟩
  · exact absurd primitive (notPrimitive _ _ found _ _ _ _)
  · refine ⟨fun _ => rfl, ?_⟩
    obtain ⟨body', value', refines⟩ := members name function found d member named
    cases value.symm.trans value'
    intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation ready valid related casted
    exact FundefCallRunWith.weaken (weakerPost := good) (weaker := ModuleResultTyped P name)
      (refines values state entryState bodyState result (typed d member named)
        (ParametersShaped.unclaimed _ _ _ fun _ _ => rfl) (ParametersClaimed.empty _ _ _)
        relation.sourceWellFormed.heapBelowNext
        ((Source.bindParams_withCall
          (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
          (primitives.closeCalls P).call _ _ _).trans bound)
        execution)
      (fun _ _ _ holds => holds) (fun typedResult _ => ⟨d, member, named, typedResult⟩)
      reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation ready valid related casted

/- `MemberCallRefinesWith.callsRefineAt` at the empty call table: both premises hold vacuously. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {good : BlockAllocation → Runtime.State → Memory.State → Prop} {P : List (Decl .impure)} :
    CallsRefineAt good program runtime projectionIds P (fun _ => none)
      (primitives.closeCalls P).call :=
  MemberCallRefinesWith.callsRefineAt (fun _ _ found => nomatch found)
    (fun _ _ found => nomatch found)

end CertiLean.CompCert.V318.Concrete.Runtime
