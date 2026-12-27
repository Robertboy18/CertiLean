/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Data
public import CertiLean.Simulation.Let.BoxLowering
public import CertiLean.ToClight.Call.RefCount
public import CertiLean.ToClight.Emitted

/-!
# Lowering of `isShared` lets

`emitLet_assignment` is the Surface-C statement that `Direct.emitLet` emits for
`let c := isShared x`: the assignment `c = !lean_is_exclusive(x)` at type `int`.
`lower_assignment` is its checked Clight lowering, a call of `lean_is_exclusive` into a fresh
`_Bool` temporary `t` followed by the store `c = !t`, and `clightStatement` names that
statement. `prefixLowering` joins them for a generated let local `c` and a captured local
argument `x`: the real emission of the `let` is one statement, which lowers to
`clightStatement` with destination `c` and argument `x`.
-/

@[expose] public section

namespace CertiLean.EmitC.IsShared

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open IsSharedHeaderClight

/-- The Surface-C right-hand side `!lean_is_exclusive(x)` of an `isShared` let. -/
def surfaceValue (argument : Surface.Expr) : Surface.Expr :=
  .unary .logicalNot
    (Direct.runtimeCallWithPrototype "lean_is_exclusive" .bool Direct.objectParameterTypes
      [argument])
    (.int .signed)

/-- `emitLet` of an `isShared` binding assigns `!lean_is_exclusive(x)` to the binder. -/
theorem emitLet_assignment
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {fvarId : FVarId}
    {targetType : Surface.CType}
    {value : Surface.Expr}
    (hletValue : declaration.value = .isShared fvarId)
    (htype : Direct.ofImpureType declaration.type = .ok targetType)
    (hlocal : context.local fvarId = .ok value) :
    Direct.emitLet context declaration =
      .ok
        [.assign (.local (Direct.binderName declaration.binderName) targetType)
          (surfaceValue value)] := by
  simp only [Direct.emitLet, htype, hletValue, hlocal,
    Bind.bind, Pure.pure, Except.bind, Except.pure,
    Direct.assignment, surfaceValue]

/-- Lowering a unary expression lowers its operand and keeps the operand's setup. -/
theorem lower_unary
    (context : ToClight.Context)
    (initialState finalState : ToClight.State)
    (operation : Surface.UnaryOperation)
    (operand : Surface.Expr)
    (type : Surface.CType)
    (lowered : ToClight.LoweredExpr)
    (clightType : Clight.CType)
    (hoperand :
      (ToClight.lowerExpr context operand).run initialState = .ok (lowered, finalState))
    (htype : ToClight.ofType context type = .ok clightType) :
    (ToClight.lowerExpr context (.unary operation operand type)).run initialState =
      .ok
        ({ setup := lowered.setup
           value := .unary (ToClight.ofUnaryOperation operation) lowered.value clightType },
          finalState) := by
  rw [ToClight.lowerExpr, StateT.run_bind, hoperand]
  simp only [htype]
  rfl

/-- The Clight statement of an `isShared` let: `t = lean_is_exclusive(x); c = !t;`. -/
def clightStatement (ids : Identifiers) (destination : ToClight.LValue)
    (argument : Clight.Expr) (result : Clight.Ident) : Clight.Statement :=
  .sequence
    (.sequence .skip (.call (some result) (functionExpression ids) [argument]))
    (ToClight.assignLValue destination
      (.unary .notBool (.tempVariable result boolType) signedIntType))

/--
Under the `lean_is_exclusive` chain of the generated runtime header
(`ExclusiveBoundaryCertificate`), the assignment `c = !lean_is_exclusive(x)` lowers to
`clightStatement` when its destination and argument lower without setup statements and the
fresh `_Bool` temporary is `result`.
-/
theorem lower_assignment
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {ids : Identifiers}
    (certificate :
      GeneratedMain.DataRuntimeHeaderClight.ExclusiveBoundaryCertificate context header ids)
    {initialState leftState argumentState finalState : ToClight.State}
    {surfaceLeft surfaceArgument : Surface.Expr}
    {clightLeft : ToClight.LValue}
    {clightArgument : Clight.Expr}
    {result : Clight.Ident}
    (hleft :
      (ToClight.lowerLValue context surfaceLeft).run initialState =
        .ok (([], clightLeft), leftState))
    (hargument :
      (ToClight.lowerExprList context [surfaceArgument]).run leftState =
        .ok (([], [clightArgument]), argumentState))
    (hfresh :
      (ToClight.freshTemporary context boolType).run argumentState =
        .ok (result, finalState)) :
    (ToClight.lowerStatement context (.assign surfaceLeft (surfaceValue surfaceArgument))).run
        initialState =
      .ok (clightStatement ids clightLeft clightArgument result, finalState) := by
  have functionLowering :
      (ToClight.lowerExpr context surfaceFunction).run leftState =
        .ok ({ setup := [], value := functionExpression ids }, leftState) := by
    simpa [surfaceFunction, Direct.runtimeFunctionWithPrototype, functionExpression,
      isExclusiveFunctionExpression, helperFunctionType, ToClight.decayArray,
      Clight.Expr.typeOf] using
      (ToClight.lower_global_expression context leftState "lean_is_exclusive"
        (.function .bool Direct.objectParameterTypes) ids.isExclusive (helperFunctionType ids)
        certificate.isExclusiveIdentifier_eq
        (by
          simp [Direct.objectParameterTypes, helperFunctionType, ToClight.ofType,
            ToClight.ofTypes, Surface.CType.leanObjectPointer, ToClight.pointerType,
            ObjectHeaderIdentifiers.objectPointerType, certificate.leanObjectType, ofType_bool, Bind.bind,
            Pure.pure, Except.bind, Except.pure]))
  rw [ToClight.lowerStatement, StateT.run_bind, hleft]
  change
    (do
      let right' ← ToClight.lowerExpr context
        (.unary .logicalNot (.call surfaceFunction [surfaceArgument] .bool) (.int .signed))
      pure <| Clight.Statement.makeSeq
        ([] ++ right'.setup ++ [ToClight.assignLValue clightLeft right'.value])).run
        leftState = _
  rw [StateT.run_bind,
    lower_unary context leftState finalState .logicalNot _ (.int .signed) _ signedIntType
      (ToClight.lower_call_no_setup context leftState leftState argumentState finalState
        surfaceFunction [surfaceArgument] .bool (functionExpression ids) [clightArgument]
        boolType result (by intro h; cases h) functionLowering
        hargument (ofType_bool context) hfresh)
      (ofType_signedInt context)]
  rfl

/--
For a generated let local `c`, a captured local argument `x` and a fresh `_Bool` temporary `t`,
`Direct.emitLet` of `let c := isShared x` is one assignment, which lowers to
`{ ; t = lean_is_exclusive(x); } c = !t;`.
-/
theorem prefixLowering
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {ids : Identifiers}
    (certificate :
      GeneratedMain.DataRuntimeHeaderClight.ExclusiveBoundaryCertificate context header ids)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {fvarId : FVarId}
    (destination : Simulation.LetLocal directContext context loweringState declaration)
    (argument : Simulation.ScalarBoxingArgument directContext context loweringState fvarId)
    (valueShape : declaration.value = .isShared fvarId)
    (fresh : ToClight.FreshTemporaryCertificate context loweringState boolType) :
    ∃ surfaceStatement,
      Direct.emitLet directContext declaration = .ok [surfaceStatement] ∧
        (ToClight.lowerStatement context surfaceStatement).run loweringState =
          .ok
            (clightStatement ids
              (.variable (ToClight.localExpr destination.generatedLocal.binding))
              (ToClight.decayArray (ToClight.localExpr argument.generatedLocal.binding))
              fresh.identifier,
              fresh.finalState) :=
  ⟨_, emitLet_assignment valueShape destination.typeEmission argument.localEmission,
    lower_assignment certificate
      (SemanticBridge.lower_local_lvalue context loweringState
        destination.generatedLocal.binding (Direct.binderName declaration.binderName)
        destination.destinationSurfaceType destination.generatedLocal.resolves
        destination.generatedLocal.kind)
      argument.lowerSingleton fresh.lower⟩

end CertiLean.EmitC.IsShared
