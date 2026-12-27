/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.RunTarget

/-!
# Run call targets of the closed model of a module

`RunCallTarget.ofClosed`: for every program, list `P` of declarations with distinct names and
generated function `callee` of a member of `P` whose body passes the strict run check
(`BodyProfile.checkRun … true …`) on its parameters from `headroom` to `finalHeadroom` in the
closed model `Source.Model.prims.closeCallsAt globals P`, the run call target of that model whose
calls are the body runs of `callee` (`RunCallTarget.bodyRuns`). Its four facts are the theorems of
`Body/RunTarget.lean`: `closed_covers`, `bodyRuns_callRun`, `bodyRuns_keeps` and
`bodyRuns_persistent` (with `closeCallsAt_heapBelowNext`). The run check of a caller in the same
model takes such targets as its call table.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean CertiLean.EmitC CertiLean.EmitC.Simulation

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- **The run call target of a function of the module.** For a generated function `callee` whose
declaration is a member of a list `P` of declarations with distinct names, whose name the base
primitives answer only on no arguments, and whose body passes the strict run check on its
parameters from `headroom` to `finalHeadroom` in the closed model `Source.Model.prims.closeCallsAt
globals P`: the run call target of that model from `headroom` to `finalHeadroom` whose calls are
the body runs of `callee`. Its
fields are `closed_covers`, `bodyRuns_callRun`, `bodyRuns_keeps` and `bodyRuns_persistent`
(with `closeCallsAt_heapBelowNext`). It holds for every program, module and callee. -/
noncomputable def RunCallTarget.ofClosed
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)}
    {callee : GeneratedCallee program runtime}
    {runCalls :
      List
        (RunCallTarget program runtime projectionIds
          (Source.Model.prims.closeCallsAt globals P))}
    {profile :
      BodyProfile program runtime projectionIds runtimeHeader
        (Source.Model.prims.closeCallsAt globals P)}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))}
    {witness : BodyWitness} {headroom finalHeadroom : Nat}
    (checked :
      profile.checkRun release decHeader callee [] [] runCalls true finalHeadroom witness headroom
        (callee.declaration.params.toList.map Param.fvarId) [] callee.code = true)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (globalsOk : globalsAbsent program callee.lowered.function = true)
    {identifier : Clight.Ident}
    (member :
      (identifier, .function (.internal callee.lowered.function)) ∈ program.input.definitions)
    (declared : callee.declaration ∈ P) (namesNodup : (P.map (·.name)).Nodup)
    (notPrimitive :
      ∀ {values state finalState result},
        Source.Model.prims.call callee.declaration.name values state finalState result →
          values = []) :
    RunCallTarget program runtime projectionIds (Source.Model.prims.closeCallsAt globals P) where
  declaration := callee.declaration
  identifier := identifier
  function := callee.lowered.function
  member := member
  definitionNamesNodup := definitionNamesNodup_of certified checkedProgramInput
  headroom := headroom
  finalHeadroom := finalHeadroom
  calls :=
    RunCallTarget.bodyRuns (Source.Model.prims.closeCallsAt globals P) callee.declaration
      callee.code
  covers called :=
    RunCallTarget.closed_covers declared callee.value namesNodup notPrimitive called
  keeps :=
    RunCallTarget.bodyRuns_keeps
      (BodyProfile.checkRun_sound (certified := certified) baseContext_eq
        (definitionNamesNodup_of certified checkedProgramInput) _ _ _ _ _
        callee.returnTypesReady checked)
      nodup
  callRun called typed entry :=
    RunCallTarget.bodyRuns_callRun (certified := certified) checked checkedProgramInput
      baseContext_eq nodup globalsOk called typed entry
  callPersistent called below persists :=
    RunCallTarget.bodyRuns_persistent
      (BodyProfile.checkRun_sound (certified := certified) baseContext_eq
        (definitionNamesNodup_of certified checkedProgramInput) _ _ _ _ _
        callee.returnTypesReady checked)
      (fun called below => closeCallsAt_heapBelowNext called below) called below persists

end CertiLean.CompCert.V318.Concrete.Runtime
