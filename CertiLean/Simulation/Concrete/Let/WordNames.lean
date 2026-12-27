/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Let.Edge
public import CertiLean.Simulation.Names

/-! The word-literal wrapper is absent from generated function locals. -/

@[expose] public section

namespace CertiLean.EmitC.LiteralFunctionNames

/-- The exact word-literal wrapper belongs to none of the generated local-name families. -/
theorem uint64ToNatGeneratedNameSeparation :
    OwnershipIncrementFunctionNames.GeneratedFunctionNameSeparation "lean_uint64_to_nat" :=
  RuntimeFunctionNames.generatedNameSeparation "lean_uint64_to_nat" (by decide)

end CertiLean.EmitC.LiteralFunctionNames

namespace CertiLean.CompCert.V318.Concrete.Runtime.ErasedLetProgramEnvironment

open Lean Lean.Compiler.LCNF CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Exact generated-function naming and allocation discharge wrapper non-shadowing at every lexical root. -/
theorem wordIdentifierAbsent
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified : Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment : ErasedLetProgramEnvironment certified program runtime
      functionDeclaration directContext function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located : LocatedEntryRelation program runtime projectionIds directContext function
      functionStringTable functionContinuation loweringState targetLocals targetTemps
      allocation initialMemory sourceJoins sourceState code clightTail root) :
    targetLocals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none :=
  located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
    (environment.functionNames.runtimeIdentifierAbsent "lean_uint64_to_nat"
      (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat")
      LiteralFunctionNames.uint64ToNatGeneratedNameSeparation rfl))

end CertiLean.CompCert.V318.Concrete.Runtime.ErasedLetProgramEnvironment
