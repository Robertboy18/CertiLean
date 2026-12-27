/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Callee
public import CertiLean.Simulation.Concrete.Call.Let

/-!
# The setup of the arguments of a call in a generated function

An erased argument is `lean_box(0)` in the emitted C: a call before the call that takes it.
`JoinedCallee.argumentsSetups` gives the setup of every list of variables and erased arguments in the
body of a generated function (`CallArgumentsSetups`). Only an erased argument asks for the header
with `lean_box`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/-- The arguments `arguments` of a call in the body of the generated function of `callee`, with the
parameter types `types`, have their setup at every source state: one call `lean_box(0)` for each
erased argument, and nothing when every argument is a variable. The certified program resolves
`lean_box` by its header (`erasedBox`), and no local of a generated function has this name. -/
theorem JoinedCallee.argumentsSetups
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} (callee : JoinedCallee program runtime)
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {arguments : List (Arg .impure)} {types : List Clight.CType}
    (programInput : program.input = certified.program)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (functionAllocation :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    (argumentTypes : CallArgumentTypes callee.directContext arguments types)
    (erasedBox :
      Arg.erased ∈ arguments →
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)) :
    CallArgumentsSetups primitives program runtime projectionIds callee.directContext targetLocals
      arguments types := by
  by_cases erased : Arg.erased ∈ arguments
  · obtain ⟨boxHeader⟩ := erasedBox erased
    exact AllocationRemainingFVarReads.callArgumentsSetups boxHeader compatibility
      (fun temps memory =>
        Clight1.BoxCallExecution.resolvedTarget (temps := temps)
          certified boxHeader
          (programInput ▸ Laws.globalEnvironment program runtime memory)
          (Laws.functionClassification program runtime)
          (functionAllocation.elim (·.localAbsent
            (callee.functionNames.runtimeIdentifierAbsent Clight1.BoxHeader.boxName
              boxHeader.boxIdentifier BoxFunctionNames.boxGeneratedNameSeparation
              boxHeader.runtime.initialization.boxIdentifier_eq))))
      argumentTypes
  · exact AllocationRemainingFVarReads.callArgumentsSetups_of_variables argumentTypes
      fun _ member same => erased (same ▸ member)

end CertiLean.CompCert.V318.Concrete.Runtime
