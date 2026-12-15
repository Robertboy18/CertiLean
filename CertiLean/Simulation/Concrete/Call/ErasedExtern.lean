/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Call.Present
import CertiLean.Simulation.Concrete.Call.Types

/-!
# The `let` of a standard extern call with erased arguments

The emitter of a standard extern drops the void and erased arguments of the call
(`Direct.filterArguments`, `filterArguments_eq_present`). `ErasedExternCallLet` is the compiler side
of such a `let`, and `ErasedExternCallLet.lowering_setup` recovers its emitted and lowered statement
after argument setup, for every standard extern whose `ExternInfo` names a C symbol.
`ErasedExternCallLet.callLowering` is that statement in the shape of the lowering premise of
`LocatedRecursiveWith.presentCallLetAt_of_lowering`, the `let` call route whose callee runs on the
present values, and `ExternCallLet.lowering_setup` (`Call/Let.lean`) is its instance at a callee
with no dropped parameter.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A `let` whose value is the full application of a standard extern with erased
parameters: the emitter emits every argument and passes those at the present parameters. -/
structure ErasedExternCallLet (program : CheckedProgram) (directContext : Direct.Context)
    (caller : Clight.Function) (declaration : LetDecl .impure) : Type
    extends PresentLetTarget DroppedParameter program directContext caller declaration where
  info : Direct.FunctionInfo
  infoRequired : Direct.requireFunction directContext name = .ok info
  cName : String
  callMode : info.callMode = .standardExtern cName
  parameters_eq : parameters = info.signature.params.toList
  surfaceArguments : List Surface.Expr
  argumentsEmission :
    arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments
  infoResult : info.resultType = .ok resultSurfaceType
  identifierResolution : LP64ClightContext.context.identifier cName = some identifier
  functionTypeTranslation :
    ToClight.ofType LP64ClightContext.context
        (.function resultSurfaceType
          ((presentEntries DroppedParameter parameters surfaceArguments).map
            fun argument => argument.typeOf.decayArgument)) =
      .ok (.function parameterTypes resultType convention)
  parameterCount : info.signature.params.size = arguments.size

/-- The emission of the `let` of an `ErasedExternCallLet` is the single assignment of the call of
the runtime designator of `cName` (`Direct.runtimeFunction`) on the arguments at the present
parameters to the `let`'s local, and that assignment lowers to the setup `setup` of those
arguments, the call of the function definition under `cName`'s identifier (of type `.function
parameterTypes resultType convention`) into a fresh temporary of the lowering state after the
arguments, and the store into the local, when the arguments at the present parameters emit to
`surfaceArguments` and lower with the setup `setup`. -/
theorem ErasedExternCallLet.lowering_setup {program : CheckedProgram}
    {directContext : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    (call : ErasedExternCallLet program directContext caller declaration)
    {loweringState argumentState : ToClight.State}
    (destination : LetLocal directContext LP64ClightContext.context loweringState declaration)
    {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
    {clightArguments : List Clight.Expr}
    (emission : (presentEntries DroppedParameter call.parameters call.arguments.toList).mapM
      (Direct.emitArg directContext) = .ok surfaceArguments)
    (lowering : (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run
      loweringState = .ok ((setup, clightArguments), argumentState))
    (fresh : ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
      call.resultType) :
    Direct.emitLet directContext declaration =
        .ok [projectionSurfaceStatement destination
          (Direct.runtimeFunction call.cName call.resultSurfaceType surfaceArguments)
          surfaceArguments call.resultSurfaceType] ∧
      (ToClight.lowerStatement LP64ClightContext.context
          (projectionSurfaceStatement destination
            (Direct.runtimeFunction call.cName call.resultSurfaceType surfaceArguments)
            surfaceArguments call.resultSurfaceType)).run loweringState =
        .ok
          (.sequence
            (.sequence (Clight.Statement.makeSeq setup)
              (.call (some fresh.identifier)
                (.variable call.identifier
                  (.function call.parameterTypes call.resultType call.convention))
                clightArguments))
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (.tempVariable fresh.identifier call.resultType)),
            fresh.finalState) := by
  have resultSurface_eq : destination.destinationSurfaceType = call.resultSurfaceType :=
    Except.ok.inj (destination.typeEmission.symm.trans call.resultEmission)
  have present :=
    mapM_presentEntries (drop := DroppedParameter) (parameters := call.parameters)
      call.argumentsEmission
  obtain rfl :
      surfaceArguments = presentEntries DroppedParameter call.parameters call.surfaceArguments :=
    Except.ok.inj (emission.symm.trans present)
  have arity : call.info.signature.params.toList.length = call.surfaceArguments.length := by
    rw [Array.length_toList, call.parameterCount, ← Array.length_toList,
      CertiLean.EmitC.Readiness.mapM_ok_length call.argumentsEmission]
  have filtered :
      Direct.filterArguments
          (fun parameter => parameter.type.isVoid || parameter.type.isErased)
          call.info.signature.params.toList call.surfaceArguments =
        .ok (presentEntries DroppedParameter call.parameters call.surfaceArguments) := by
    rw [call.parameters_eq]
    exact filterArguments_eq_present arity
  have assignment :
      Direct.assignment declaration
          (Direct.runtimeCall call.cName call.resultSurfaceType
            (presentEntries DroppedParameter call.parameters call.surfaceArguments)) =
        .ok
          (projectionSurfaceStatement destination
            (Direct.runtimeFunction call.cName call.resultSurfaceType
              (presentEntries DroppedParameter call.parameters call.surfaceArguments))
            (presentEntries DroppedParameter call.parameters call.surfaceArguments)
            call.resultSurfaceType) := by
    rw [Direct.assignment, destination.typeEmission]
    rfl
  have arguments : Direct.emitArgs directContext call.arguments = .ok call.surfaceArguments :=
    call.argumentsEmission
  have full :
      Direct.emitFullApplication directContext declaration call.name call.arguments =
        .ok
          [projectionSurfaceStatement destination
            (Direct.runtimeFunction call.cName call.resultSurfaceType
              (presentEntries DroppedParameter call.parameters call.surfaceArguments))
            (presentEntries DroppedParameter call.parameters call.surfaceArguments)
            call.resultSurfaceType] := by
    simp only [Direct.emitFullApplication,
        EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq, call.infoRequired,
        arguments, arity, bne_self_eq_false, call.callMode, filtered, call.infoResult, assignment,
        Bind.bind, Pure.pure, Except.bind, Except.pure]
    rfl
  have emitted :
      Direct.emitLet directContext declaration =
        .ok
          [projectionSurfaceStatement destination
            (Direct.runtimeFunction call.cName call.resultSurfaceType
              (presentEntries DroppedParameter call.parameters call.surfaceArguments))
            (presentEntries DroppedParameter call.parameters call.surfaceArguments)
            call.resultSurfaceType] := by
    unfold Direct.emitLet
    rw [destination.typeEmission]
    simp only [call.value_eq]
    exact full
  have leftLowering :=
    SemanticBridge.lower_local_lvalue LP64ClightContext.context loweringState
      destination.generatedLocal.binding (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType destination.generatedLocal.resolves
      destination.generatedLocal.kind
  have functionLowering :=
    ToClight.lower_global_expression LP64ClightContext.context loweringState call.cName
      (.function call.resultSurfaceType
        ((presentEntries DroppedParameter call.parameters call.surfaceArguments).map
          fun argument => argument.typeOf.decayArgument))
      call.identifier (.function call.parameterTypes call.resultType call.convention)
      call.identifierResolution call.functionTypeTranslation
  have decay :
      ToClight.decayArray
          (.variable call.identifier (.function call.parameterTypes call.resultType
            call.convention)) =
        .variable call.identifier (.function call.parameterTypes call.resultType
          call.convention) := by
    simp [ToClight.decayArray, Clight.Expr.typeOf]
  rw [decay] at functionLowering
  have nonvoid : call.resultSurfaceType ≠ .void := by
    rw [← resultSurface_eq]
    intro isVoid
    rcases Direct.ofImpureType_result_cases destination.typeEmission with
        h | h | h | h | h | h | h | h <;>
      rw [isVoid] at h <;> cases h
  have assignmentLowering :=
    lowerStatement_assign_call_of_argumentSetup nonvoid leftLowering functionLowering
      lowering call.resultTranslation fresh.lower
  exact ⟨emitted, by
    simpa [projectionSurfaceStatement, ToClight.assignLValue, Direct.runtimeFunction]
      using assignmentLowering⟩

/-- The `callLowering` premise of `presentCallLetAt_of_lowering` for a standard extern
with erased parameters, without its hypothesis on the number of the emitted arguments:
`ErasedExternCallLet.lowering_setup`. -/
theorem ErasedExternCallLet.callLowering {program : CheckedProgram}
    {directContext : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    (call : ErasedExternCallLet program directContext caller declaration)
    {loweringState argumentState : ToClight.State}
    (destination : LetLocal directContext LP64ClightContext.context loweringState declaration)
    {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
    {clightArguments : List Clight.Expr}
    (emission : (presentEntries DroppedParameter call.parameters call.arguments.toList).mapM
      (Direct.emitArg directContext) = .ok surfaceArguments)
    (lowering : (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run
      loweringState = .ok ((setup, clightArguments), argumentState))
    (fresh : ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
      call.resultType) :
    ∃ surfaceFunction surfaceResult,
      Direct.emitLet directContext declaration =
          .ok [projectionSurfaceStatement destination surfaceFunction
            surfaceArguments surfaceResult] ∧
        (ToClight.lowerStatement LP64ClightContext.context
            (projectionSurfaceStatement destination surfaceFunction
              surfaceArguments surfaceResult)).run loweringState =
          .ok
            (.sequence
              (.sequence (Clight.Statement.makeSeq setup)
                (.call (some fresh.identifier)
                  (.variable call.identifier
                    (.function call.parameterTypes call.resultType call.convention))
                  clightArguments))
              (.assign (ToClight.localExpr destination.generatedLocal.binding)
                (.tempVariable fresh.identifier call.resultType)),
              fresh.finalState) :=
  ⟨_, _, call.lowering_setup destination emission lowering fresh⟩

end CertiLean.CompCert.V318.Concrete.Runtime
