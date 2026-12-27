/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Present
public import CertiLean.Simulation.Concrete.Call.Types

/-!
# The `let` of an ordinary call with void parameters

The emitter of an ordinary call of a global with a parameter emits every argument and passes the
ones at the parameters that are not void (`Direct.filterArguments` at the void test,
`filterArguments_eq_present`): the world token of `BaseIO`, for example, is not passed.
`OrdinaryCallLet` is the compiler side of such a `let`, a `PresentLetTarget` at the void test, and
`OrdinaryCallLet.lowering_setup` recovers its emitted and lowered statement after argument setup,
for every ordinary call of a global with a parameter, with or without void parameters
(`FundefCallLet.lowering_setup`, `Call/Let.lean`, is its instance at a callee without void
parameters, `FundefCallLet.toOrdinary`). Its conclusion is the `callLowering` premise of
`LocatedRecursiveWith.presentCallLetAt_of_lowering` (`Call/Let.lean`), the `let` call route whose
callee runs on the present values.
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

/-- A `let` whose value is the full application of an ordinary global with a parameter, called
on the arguments at its parameters that are not void: a `PresentLetTarget` at the void test over
the parameters of the emitter's function table entry `info` (an ordinary call of an ordinary
global, one argument per parameter), the emission of every argument, and the global designator
of Surface C type `functionSurfaceType`, which translates to `.function parameterTypes resultType
convention` and resolves to `identifier`. -/
structure OrdinaryCallLet (program : CheckedProgram) (directContext : Direct.Context)
    (caller : Clight.Function) (declaration : LetDecl .impure) : Type
    extends PresentLetTarget (fun parameter => parameter.type.isVoid) program directContext caller
      declaration where
  info : Direct.FunctionInfo
  infoRequired : Direct.requireFunction directContext name = .ok info
  callMode : info.callMode = .ordinary
  referenceMode : info.referenceMode = .ordinary
  parameters_eq : parameters = info.signature.params.toList
  parametersNonempty : parameters ≠ []
  surfaceArguments : List Surface.Expr
  argumentsEmission :
    arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments
  functionSurfaceType : Surface.CType
  globalEmission : Direct.functionGlobal info = .ok (.global info.cName functionSurfaceType)
  identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier
  functionTypeTranslation :
    ToClight.ofType LP64ClightContext.context functionSurfaceType =
      .ok (.function parameterTypes resultType convention)
  parameterCount : info.signature.params.size = arguments.size

/-- The emission of the `let` of an `OrdinaryCallLet` is the single assignment of the call of the
global designator of `info.cName` on the arguments at the parameters that are not void to the
`let`'s local, and that assignment lowers to the setup `setup` of those arguments, the call of
the function definition under the designator's identifier (of type `.function parameterTypes
resultType convention`) into a fresh temporary of the lowering state after the arguments, and the
store into the local, when the arguments at the parameters that are not void emit to
`surfaceArguments` and lower with the setup `setup`. -/
theorem OrdinaryCallLet.lowering_setup {program : CheckedProgram}
    {directContext : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    (call : OrdinaryCallLet program directContext caller declaration)
    {loweringState argumentState : ToClight.State}
    (destination : LetLocal directContext LP64ClightContext.context loweringState declaration)
    {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
    {clightArguments : List Clight.Expr}
    (emission : (nonvoidEntries call.parameters call.arguments.toList).mapM
      (Direct.emitArg directContext) = .ok surfaceArguments)
    (lowering : (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run
      loweringState = .ok ((setup, clightArguments), argumentState))
    (fresh : ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
      call.resultType) :
    Direct.emitLet directContext declaration =
        .ok [projectionSurfaceStatement destination
          (.global call.info.cName call.functionSurfaceType) surfaceArguments
          call.resultSurfaceType] ∧
      (ToClight.lowerStatement LP64ClightContext.context
          (projectionSurfaceStatement destination
            (.global call.info.cName call.functionSurfaceType) surfaceArguments
            call.resultSurfaceType)).run loweringState =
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
    mapM_presentEntries (drop := fun parameter => parameter.type.isVoid)
      (parameters := call.parameters) call.argumentsEmission
  obtain rfl : surfaceArguments = nonvoidEntries call.parameters call.surfaceArguments :=
    Except.ok.inj (emission.symm.trans present)
  have arity : call.info.signature.params.toList.length = call.surfaceArguments.length := by
    rw [Array.length_toList, call.parameterCount, ← Array.length_toList,
      CertiLean.EmitC.Readiness.mapM_ok_length call.argumentsEmission]
  have filtered :
      Direct.filterArguments (fun parameter => parameter.type.isVoid)
          call.info.signature.params.toList call.surfaceArguments =
        .ok (nonvoidEntries call.parameters call.surfaceArguments) := by
    rw [call.parameters_eq]
    exact filterArguments_eq_present arity
  have parameters : call.info.signature.params.isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro empty
    apply call.parametersNonempty
    rw [call.parameters_eq]
    exact List.eq_nil_of_length_eq_zero
      (by rw [Array.length_toList]; exact Array.isEmpty_iff_size_eq_zero.mp empty)
  have nonempty : call.surfaceArguments.isEmpty = false := by
    cases arguments_eq : call.surfaceArguments with
    | nil =>
        rw [arguments_eq] at arity
        exact absurd (call.parameters_eq.trans (List.eq_nil_of_length_eq_zero arity))
          call.parametersNonempty
    | cons _ _ => rfl
  have reference :
      Direct.leanFunctionReference call.info declaration.type =
        .ok (.global call.info.cName call.functionSurfaceType) := by
    unfold Direct.leanFunctionReference
    rw [call.resultEmission]
    simp only [call.referenceMode, parameters]
    exact call.globalEmission
  have assignment :
      Direct.assignment declaration
          (.call (.global call.info.cName call.functionSurfaceType)
            (nonvoidEntries call.parameters call.surfaceArguments) call.resultSurfaceType) =
        .ok
          (projectionSurfaceStatement destination
            (.global call.info.cName call.functionSurfaceType)
            (nonvoidEntries call.parameters call.surfaceArguments) call.resultSurfaceType) := by
    rw [Direct.assignment, destination.typeEmission]
    rfl
  have arguments : Direct.emitArgs directContext call.arguments = .ok call.surfaceArguments :=
    call.argumentsEmission
  have full :
      Direct.emitFullApplication directContext declaration call.name call.arguments =
        .ok
          [projectionSurfaceStatement destination
            (.global call.info.cName call.functionSurfaceType)
            (nonvoidEntries call.parameters call.surfaceArguments) call.resultSurfaceType] := by
    simp only [Direct.emitFullApplication,
        EmitC.Utf8.Expr.bytesIsVoid_eq, call.infoRequired, arguments, arity,
      bne_self_eq_false, call.callMode, reference, nonempty, filtered,
      call.resultEmission, assignment, Bind.bind, Pure.pure, Except.bind, Except.pure]
    rfl
  have emitted :
      Direct.emitLet directContext declaration =
        .ok
          [projectionSurfaceStatement destination
            (.global call.info.cName call.functionSurfaceType)
            (nonvoidEntries call.parameters call.surfaceArguments) call.resultSurfaceType] := by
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
    ToClight.lower_global_expression LP64ClightContext.context loweringState call.info.cName
      call.functionSurfaceType call.identifier
      (.function call.parameterTypes call.resultType call.convention)
      call.identifierResolution call.functionTypeTranslation
  have decay :
      ToClight.decayArray
          (.variable call.identifier
            (.function call.parameterTypes call.resultType call.convention)) =
        .variable call.identifier
          (.function call.parameterTypes call.resultType call.convention) := by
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
    simpa [projectionSurfaceStatement, ToClight.assignLValue] using assignmentLowering⟩

end CertiLean.CompCert.V318.Concrete.Runtime
