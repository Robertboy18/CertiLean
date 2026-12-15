/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.OwnedCalls
import CertiLean.Simulation.Concrete.Closure.ObjTagAt

/-!
# The calls of callees that release owned parameters, to the closure blocks

`ClosureOwnedCallsRefine` gives the calls of a module at callees certified by `ClosureCasesReady`
as counted call runs that end at no fact about the closure blocks. This module states them at the
closure heap relation:

* `ClosureOwnedCallsRefineAt`: the calls of `calls` at the generated callees of `P` whose bodies
  are certified by `ClosureCasesReady … paps` at the closure heap relation, and whose code map
  points at the emitted C function of every function, are call runs of their lowered functions
  that start and end at the closure heap relation of the code map.
* `ClosureOwnedCallsRefineAt.of_closedCall`: the closed calls of a module whose closed calls are
  counted runs at the closure heap relation are `ClosureOwnedCallsRefineAt`
  (`ClosureCasesReady.closureCountedCallRunAt`).

All results hold for every program, runtime, module, code map, predicates `keep`, `tagged` and
`shared`, room and closure applications. Claim level (1).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
`ClosureOwnedCallsRefineAt certified program runtime projectionIds P primitives functions code
paps calls`: `ClosureOwnedCallsRefine` at the closure heap relation of `code`.

For every generated callee `callee` whose declaration is a declaration of `P` with distinct
parameter names, emitted in the context of the function section of `certified`, at which `code`
maps every function to the block of its emitted C function, and whose body is certified by
`ClosureCasesReady … paps` at the closure heap relation on the owned locals of the parameters
that `keep` selects, no borrowed local, the room `room` and the locals of the parameters that
`tagged` and `shared` select, every call of `calls` at the callee's name on arguments of its
parameter types, from a state where the arguments that `keep` selects are
`Runtime.ArgumentsReady` at `closures`, the counts have room for `room`, the arguments that
`tagged` selects are constructor values and the arguments that `shared` selects are
`SharedValues`, where `closures` is `false` when `shared` selects a parameter, keeps the caller's
reads and is a `CountedClightCallRunAbove` of the callee's lowered function from headroom 0 to
headroom 0 from and to the closure heap relation of `code`, whose result has the generated type
of the callee's result type.

A definition of the interface, no claim level.
-/
def ClosureOwnedCallsRefineAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (code : Name → Value) (paps : List Name)
    (calls : Source.CallRel (Runtime.model primitives)) : Prop :=
  ∀ (callee : GeneratedCallee program runtime) (keep tagged shared : Param .impure → Bool)
    {room : Nat} {closures : Bool},
    callee.declaration ∈ P →
    (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup →
    callee.baseContext = resolved.context runtimeBoundary →
    (∀ {f : Name} {info : Direct.FunctionInfo}
      (source :
        PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero) →
    ClosureCasesReady certified program runtime projectionIds P primitives functions callee paps
      ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
      ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
      ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code
      (fun code allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory) →
    ∀ {arguments : List Runtime.Value} {state finalState : Runtime.State}
      {result : Runtime.Value},
      calls callee.declaration.name arguments state finalState result →
      ParametersTyped callee.declaration.params.toList arguments →
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures →
      CountsFit room state →
      (∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state →
      (closures = true → ∀ param, shared param = false) →
      (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
        CountedClightCallRunAbove (fun _ _ _ => True)
          (fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
          program runtime projectionIds callee.lowered.function
          (GeneratedValueType · callee.declaration.type) 0 0 arguments state finalState result

namespace ClosureOwnedCallsRefineAt

/--
**The closed calls of a module at callees that release owned parameters before closure
applications refine to the closure blocks (claim level 1).**

Let `program` be assembled from `certified` (`checkedProgramInput`), the closed calls of the
module `P` over `primitives.call` (`Source.closedCall`) be counted runs at headroom 0 from and to
the closure heap relation of `code` of the functions that `functions` maps, from all the
arguments (`refined`) and from the arguments that the C functions take (`entries`), the names of
the declarations of `P` be distinct (`nodup`), no primitive call answer the name of a declaration
of `P` (`primitive`), and the closure applications of `primitives` refine the external call of
`lean_apply_n` at `code` and headroom 0 (`applications`) and return objects (`resultsObjects`).
Then the closed calls of `P` are `ClosureOwnedCallsRefineAt … code paps`: as for
`ClosureOwnedCallsRefine.of_closedCall`, a closed call at the name of a callee is a run of the
callee's body under the closed calls, and `ClosureCasesReady.closureCountedCallRunAt` at those
calls is the run.
-/
theorem of_closedCall
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {code : Name → Value} {paps : List Name}
    (checkedProgramInput : program.input = certified.program)
    (refined :
      CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave))
    (entries :
      CallsRefineWith
        (fun name =>
          EntriesRun
            (ClightCallRunAt
              (WithCounts 0 fun allocation sourceState memory =>
                EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
              program runtime projectionIds)
            P name)
        P functions
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave))
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (nodup : (P.map (·.name)).Nodup)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name) :
    ClosureOwnedCallsRefineAt certified program runtime projectionIds P primitives functions code
      paps
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) := by
  intro callee keep tagged shared room closures member paramsNodup baseContext_eq codePointers
    ready arguments state finalState result call typed entry fits tags sharedArguments
    sharedClosures
  rcases Source.closedCall_cases call with
    called | ⟨d, mem, named, body, value, entryState, bodyState, binding, execution, rfl⟩
  · exact (primitive _ _ _ _ _ called _ member rfl).elim
  obtain rfl := Source.eq_of_mem_of_name_eq nodup mem member named
  have code_eq : DeclValue.code body = .code callee.code := value.symm.trans callee.value
  injection code_eq with body_eq
  subst body_eq
  exact
    ⟨fun _ => rfl,
      ClosureCasesReady.closureCountedCallRunAt (fun _ _ _ => True) checkedProgramInput
        (fun _ _ _ _ _ closed => closed) applications resultsObjects callee baseContext_eq refined
        (fun _ _ => entries) codePointers keep tagged shared ready entry fits tags sharedArguments
        sharedClosures paramsNodup typed
        ((Source.bindParams_withCall (rt := Runtime.model primitives)
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
            Source.Model.leave) _ _ _).trans binding)
        execution⟩

end ClosureOwnedCallsRefineAt

end CertiLean.CompCert.V318.Concrete.Runtime
