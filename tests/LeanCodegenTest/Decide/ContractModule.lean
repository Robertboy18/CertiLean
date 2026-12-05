/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Runtime.Contract.Module
/-!
# The contract route for a module with members

* `ContractModule.framedLocatedRecursive_mpzTied_checkAtModule`: the statement of
  `CalleeBodyReadyWith.framedLocatedRecursive_mpzTied` with the check of the body at the module `P`,
  in the namespace and with the `open`s of that theorem's file. The theorem checks the body at every
  list `checked`; this statement is its instance at `checked := P`.
* `ContractModule.contractModuleCallRefines_singleton` and
  `ContractModule.headerContractModuleCallRefines_singleton`: the claims of the contract module
  route at the module `[declaration]` are the claims of the contract route, `ContractCallRefines`
  and `HeaderContractCallRefines`, by definition.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

namespace CalleeBodyReadyWith

/-- `CalleeBodyReadyWith.framedLocatedRecursive_mpzTied` with the check of the body at the
module `P`: its instance at `checked := P`. -/
theorem _root_.LeanCodegenTest.Decide.ContractModule.framedLocatedRecursive_mpzTied_checkAtModule
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (LeanCodegen.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := LeanCodegen.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (refined : CallsRefineAt (MpzTied ghost entry) program runtime projectionIds P functions R)
    {code : Code .impure}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        false [] cells code)
    {excluded : List Name} (line : ContractLine.check excluded P code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model { primitives with call := R })}
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (MpzTied ghost entry) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [MpzTied ghost entry] :=
  CalleeBodyReadyWith.framedLocatedRecursive_mpzTied checkedProgramInput baseContext_eq closed
    framed refined ready line returnsReady valueTyped filled onceReads

end CalleeBodyReadyWith

end LeanCodegen.CompCert.V318.Concrete.Runtime

namespace LeanCodegenTest.Decide.ContractModule

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EndToEnd

/-- The claim of the module route at the module `[declaration]` is `ContractCallRefines`. -/
theorem contractModuleCallRefines_singleton (program : Concrete.CheckedProgram)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) :
    ContractModuleCallRefines program [declaration] function declaration code ↔
      ContractCallRefines program function declaration code :=
  Iff.rfl

/-- The claim of the module route at the inline-closure header at the module `[declaration]` is
`HeaderContractCallRefines`. -/
theorem headerContractModuleCallRefines_singleton (program : Concrete.CheckedProgram)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) :
    HeaderContractModuleCallRefines program [declaration] function declaration code ↔
      HeaderContractCallRefines program function declaration code :=
  Iff.rfl

end LeanCodegenTest.Decide.ContractModule
