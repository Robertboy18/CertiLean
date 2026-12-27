/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.External
public import CertiLean.Simulation.Concrete.Call.Let

/-!
# The generated statement of a call of a function of another module

In the C file of a caller module, a function of another module is an `EF_external` declaration
of the assembled program, so the generated `let x := g arguments` calls it through the runtime.
This file gives the simulation of that `let`, as the instance of the call `let` of a function
definition (`LocatedRecursiveWith.fundefCallLet_of_lowering`) at an external definition.

* `ImportCallsRefine program runtime projectionIds P externals calls`: every typed call of the
  call relation `calls` for the declarations `P` (`typedCalls P calls`) of a name that
  `externals` maps to an external function and its parameter types keeps the caller's local
  reads, and the external call of that function in the runtime refines it (`ExternalCallRunAt`,
  with the result type of the called declaration of `P`, `ModuleResultTyped P name`).
  `importCallsRefine_of_callsRefine` (`EndToEnd/Closing/ImportCall.lean`) gives it from the
  callee module's certificate, with `P` the callee's declarations.
* `ImportCallLet program directContext caller externals declaration`: the compiler side of the
  `let`, a `FundefCallLet` (the emitter's ordinary call of `g`'s global designator) whose
  definition is the external function `external` that `externals` maps `g` to, at the parameter
  types of the definition.
* `ImportCallsRefine.fundefCalls`: the import calls of such a `let` are call runs of its
  definition (`ExternalCallRunAt.fundefCallRunAt`), the `calls` premise of
  `fundefCallLet_of_lowering`. The resolution of `g`'s identifier to the external definition comes
  from the membership of the definition in the assembled program
  (`ProgramGlobalEnvironment.resolveFunction`, in `LocatedEntryRelation.exists_presentLetCall`).
* `LocatedRecursiveWith.importCallLet`: **every recursive simulation of the continuation extends
  to the `let`** under `ImportCallsRefine … P externals primitives.call`, when the arguments have
  the parameter types of every declaration of `P` named `g` and the result type of such a
  declaration is a value of the `let`'s type.

These are statements for every program, caller, external map and declaration list, not one
example. The declarations `P` are the typing context of the call: for an import call they are the
callee module's declarations, which name `g`, not the caller's.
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

/--
`ImportCallsRefine program runtime projectionIds P externals calls`: every typed call of the call
relation `calls` for the module `P` (`typedCalls P calls`) of a name that `externals` maps to an
external function `external` and the parameter types `parameterTypes` keeps every local read of
the caller, and the external call of `external` in `runtime` refines it (`ExternalCallRunAt`, for
every world, source state and memory, with the result of the type of a declaration of `P` named
by the call, `ModuleResultTyped P name`). Names that `externals` does not map impose nothing.
-/
def ImportCallsRefine
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (externals : Name → Option (Clight.ExternalFunction × List Clight.CType))
    (calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Prop :=
  ∀ name arguments state finalState result,
    typedCalls P calls name arguments state finalState result →
      ∀ external parameterTypes, externals name = some (external, parameterTypes) →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          ExternalCallRunAt (fun _ _ _ => True) program runtime projectionIds external
            parameterTypes (ModuleResultTyped P name) arguments state finalState result

/--
`ImportCallLet program directContext caller externals declaration` is the compiler side of the
`let` `declaration` of the generated function `caller` whose value is the ordinary call of a
function of another module: a `FundefCallLet` whose function definition is the external function
`external` at the parameter types, result type and calling convention of the call
(`fundef_eq`), and that `externals` maps the called name to, with those parameter types
(`externalLookup`).
-/
structure ImportCallLet (program : CheckedProgram) (directContext : Direct.Context)
    (caller : Clight.Function)
    (externals : Name → Option (Clight.ExternalFunction × List Clight.CType))
    (declaration : LetDecl .impure) : Type
    extends FundefCallLet program directContext caller declaration where
  external : Clight.ExternalFunction
  fundef_eq : fundef = .external external parameterTypes resultType convention
  externalLookup : externals name = some (external, parameterTypes)

/-- **The import calls of an `ImportCallLet` are call runs of its definition.** Under
`ImportCallsRefine … P externals calls`, every typed call of the called name keeps the local reads
and has a `FundefCallRunAt` of the external definition of the `let`
(`ExternalCallRunAt.fundefCallRunAt`). -/
theorem ImportCallsRefine.fundefCalls {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {externals : Name → Option (Clight.ExternalFunction × List Clight.CType)}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : ImportCallsRefine program runtime projectionIds P externals calls)
    {directContext : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    (call : ImportCallLet program directContext caller externals declaration) :
    ∀ values state finalState result,
      typedCalls P calls call.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          FundefCallRunAt (fun _ _ _ => True) program runtime projectionIds call.fundef
            call.parameterTypes (ModuleResultTyped P call.name) values state finalState result := by
  intro values state finalState result typedCall
  obtain ⟨reads, run⟩ :=
    refines _ values state finalState result typedCall call.external call.parameterTypes
      call.externalLookup
  rw [call.fundef_eq]
  exact ⟨reads, run.fundefCallRunAt call.resultType call.convention⟩

namespace LocatedRecursiveWith

variable
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}

/--
**A call `let` of a function of another module, at every root frame, invariant and result
relation**: `fundefCallLet_of_lowering` at the `ImportCallLet` `call`, emitted as the ordinary
call of the global designator of `call.name` (`FundefCallLet.lowering_setup`), whose import calls
are call runs of its external definition (`ImportCallsRefine.fundefCalls`). Every recursive
simulation `LocatedRecursiveWith` of the continuation `next` extends to the `let`, when the `let`
preserves the invariant (`preserves`), it is not a self tail call (`notTail`), the import calls
of the primitives' call relation refine (`ImportCallsRefine P externals primitives.call`), the
arguments have the parameter types of every declaration of `P` named `call.name`
(`CallParameterTypes`) and a `CallArgumentsSetup` in every state of the `let` (`argumentsSetup`),
and every result of a call of `call.name` with the result type of a declaration of `P` named
`call.name` (`ModuleResultTyped`) is a value of the `let`'s type. For an import call `P` is the
callee module's declarations.
-/
theorem importCallLet
    {P : List (Decl .impure)}
    {externals : Name → Option (Clight.ExternalFunction × List Clight.CType)}
    (calls : ImportCallsRefine program runtime projectionIds P externals primitives.call)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (call : ImportCallLet program directContext lowered.function externals declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = call.name →
        CallParameterTypes directContext call.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList call.parameterTypes)
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call call.name arguments state finalState result →
          ModuleResultTyped P call.name result → GeneratedValueType result declaration.type)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  fundefCallLet_of_lowering call.toFundefLetTarget (calls.fundefCalls call) notTail
    parameterTypes argumentsSetup
    (by
      intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
      exact ⟨_, _, call.toFundefCallLet.lowering_setup destination argumentsEmission
        argumentsLength argumentsLowering fresh⟩)
    resultTyped preserves nextRecursive

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
