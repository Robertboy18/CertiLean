/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Let.Erased

/-!
# Source-stage lowering of boxed-scalar lets

A `let` of `◾`, or of a constructor with no runtime field (`size`, `usize` and `ssize` zero),
emits `lean_box(index)`, where `index` is `0` for `◾` and the constructor index otherwise
(`Direct.emitLet`). `BoxedScalarValue index value` names these values; this module records the
emitted assignment and its checked lowering before CompCert's `SimplLocals` pass, for every
index.
-/

@[expose] public section

namespace CertiLean.EmitC.Clight1

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/--
`BoxedScalarValue index value`: the emitter lowers the `let` value `value` to `lean_box(index)`
and the source evaluates it to the boxed scalar `index` in the unchanged state: `◾` at the index
`0`, and a constructor with no runtime field (`size`, `usize` and `ssize` zero) at its constructor
index (`Runtime.ConstructorAllocation.scalar_iff`).
-/
inductive BoxedScalarValue : Nat → LetValue .impure → Prop where
  | erased : BoxedScalarValue 0 .erased
  | constructor {info : CtorInfo} {arguments : Array (Arg .impure)}
      (scalar : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0) :
      BoxedScalarValue info.cidx (.ctor info arguments)

/-- An erased `let` value lowers to `lean_box(0)`. -/
theorem BoxedScalarValue.of_erased {value : LetValue .impure} (valueShape : value = .erased) :
    BoxedScalarValue 0 value := by
  rw [valueShape]
  exact .erased

/-- A `let` of a value that lowers to `lean_box(index)` is not a tail call. -/
theorem BoxedScalarValue.isTailCall_let
    {context : Direct.Context}
    {index : Nat}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (valueShape : BoxedScalarValue index declaration.value) :
    Direct.isTailCall context (.let declaration next) = false := by
  generalize hvalue : declaration.value = value at valueShape
  cases valueShape <;> cases next <;> simp [Direct.isTailCall, hvalue]

/--
A successful emission of a `let` of a value that lowers to `lean_box(index)`
(`BoxedScalarValue index`) is the assignment of `lean_box` of the emitted literal `index` to the
destination.
-/
theorem BoxedScalarValue.emitLet_eq
    {context : Direct.Context}
    {index : Nat}
    {declaration : LetDecl .impure}
    {targetType : Surface.CType}
    {surfacePrefix : List Surface.Statement}
    (valueShape : BoxedScalarValue index declaration.value)
    (htype : Direct.ofImpureType declaration.type = .ok targetType)
    (emission : Direct.emitLet context declaration = .ok surfacePrefix) :
    ∃ literal,
      Direct.natLiteral context index = .ok literal ∧
      Direct.emitLet context declaration =
        .ok
          [.assign
            (.local (Direct.binderName declaration.binderName) targetType)
            (Direct.boxCall literal)] := by
  generalize hvalue : declaration.value = value at valueShape
  cases valueShape with
  | erased =>
      cases zeroEmission : Direct.natLiteral context 0 with
      | error error =>
          simp only [Direct.emitLet, htype, hvalue, Direct.zeroObject, zeroEmission, Bind.bind,
            Except.bind] at emission
          all_goals cases emission
      | ok zero =>
          exact ⟨zero, rfl,
            SemanticBridge.emitLet_erased_assignment hvalue htype zeroEmission⟩
  | @constructor info arguments scalar =>
      obtain ⟨size, usize, ssize⟩ := scalar
      have hscalar : (info.size = 0 && info.usize = 0 && info.ssize = 0) = true := by
        simp [size, usize, ssize]
      cases argumentEmission : Direct.emitArgs context arguments with
      | error error =>
          simp only [Direct.emitLet, htype, hvalue, argumentEmission, Bind.bind,
            Except.bind] at emission
          all_goals cases emission
      | ok surfaceArguments =>
          cases indexEmission : Direct.natLiteral context info.cidx with
          | error error =>
              simp only [Direct.emitLet, htype, hvalue, argumentEmission, hscalar, ite_true,
                indexEmission, Bind.bind, Except.bind] at emission
              all_goals cases emission
          | ok literal =>
              exact ⟨literal, rfl,
                SemanticBridge.emitLet_scalarCtor_assignment hvalue htype argumentEmission
                  hscalar indexEmission⟩

/-- The Surface-C assignment `x = lean_box(indexExpression)` emitted for a boxed-scalar let. -/
def boxedScalarLetSurfaceStatement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (indexExpression : Surface.Expr) : Surface.Statement :=
  .assign
    (.local (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType)
    (Direct.boxCall indexExpression)

/-- The exact source-stage Clight assignment `x = lean_box(index)` of a boxed-scalar let. -/
def boxedScalarLetClightStatement
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (header :
      BoxHeader.HeaderBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext))
    (index : Nat) :
    Clight.Statement :=
  .sequence
    (.sequence .skip
      (.call (some fresh.identifier)
        (Box.functionExpression header)
        [emittedNatLiteralClightExpr clightContext index]))
    (.assign
      (ToClight.localExpr destination.generatedLocal.binding)
      (.tempVariable fresh.identifier
        (RuntimeHeaderClight.objectPointerType clightContext)))

/--
The checked source-stage lowering of one boxed-scalar let `x = lean_box(index)`: the emitted
literal `indexExpression` of `index`, the emitted singleton prefix, and its lowering to
`boxedScalarLetClightStatement` from `loweringState` to the final state of `fresh`.
-/
structure BoxedScalarLetLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (header :
      BoxHeader.HeaderBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext))
    (index : Nat) : Type where
  /-- The emitted Surface-C literal of `index`. -/
  indexExpression : Surface.Expr
  /-- The emission of the literal. -/
  indexEmission :
    Direct.natLiteral directContext index = .ok indexExpression
  /-- The emitted prefix of the `let`. -/
  prefixEmission :
    Direct.emitLet directContext declaration =
      .ok
        [boxedScalarLetSurfaceStatement destination indexExpression]
  /-- The lowering of the emitted assignment. -/
  statementLowering :
    (ToClight.lowerStatement clightContext
      (boxedScalarLetSurfaceStatement destination indexExpression)).run
        loweringState =
      .ok
        (boxedScalarLetClightStatement header destination fresh index,
          fresh.finalState)

namespace BoxedScalarLetLowering

/--
A successful emission of a `let` of a value that lowers to `lean_box(index)`
(`BoxedScalarValue index`) determines the literal and the complete checked source-stage lowering
of the assignment.
-/
theorem ofEmission
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      BoxHeader.HeaderBoundaryCertificate clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {index : Nat}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (valueShape : BoxedScalarValue index declaration.value)
    {surfacePrefix : List Surface.Statement}
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    Nonempty
      (BoxedScalarLetLowering header destination fresh index) := by
  obtain ⟨indexExpression, indexEmission, prefixEmission⟩ :=
    valueShape.emitLet_eq destination.typeEmission emission
  have leftLowering :=
    SemanticBridge.lower_local_lvalue clightContext loweringState
      destination.generatedLocal.binding
      (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType
      destination.generatedLocal.resolves
      destination.generatedLocal.kind
  have functionLowering :=
    Box.lowerFunction header loweringState
  have argumentLowering :=
    Box.lowerNatLiteralArguments directContext clightContext
      compatibility index indexExpression loweringState indexEmission
  have assignmentLowering :=
    ToClight.lower_assignment_call_no_setup
      (context := clightContext)
      (initialState := loweringState)
      (leftState := loweringState)
      (functionState := loweringState)
      (argumentState := loweringState)
      (finalState := fresh.finalState)
      (surfaceLeft :=
        .local (Direct.binderName declaration.binderName)
          destination.destinationSurfaceType)
      (surfaceFunction :=
        Direct.runtimeFunctionWithPrototype
          BoxHeader.boxName .leanObjectPointer
          EmitC.Box.surfaceParameters)
      (surfaceArguments := [indexExpression])
      (surfaceResult := .leanObjectPointer)
      (clightLeft :=
        .variable
          (ToClight.localExpr destination.generatedLocal.binding))
      (clightFunction := Box.functionExpression header)
      (clightArguments :=
        [emittedNatLiteralClightExpr clightContext index])
      (clightResult :=
        RuntimeHeaderClight.objectPointerType clightContext)
      (result := fresh.identifier)
      (by simp [Surface.CType.leanObjectPointer])
      leftLowering functionLowering argumentLowering
      (RuntimeHeaderClight.ofType_leanObjectPointer clightContext)
      fresh.lower
  exact ⟨{
    indexExpression := indexExpression
    indexEmission := indexEmission
    prefixEmission := prefixEmission
    statementLowering := by
      simpa [boxedScalarLetSurfaceStatement,
        boxedScalarLetClightStatement, Direct.boxCall,
        Direct.runtimeCallWithPrototype, EmitC.Box.surfaceParameters,
        Direct.boxParameterTypes, BoxHeader.boxName,
        ToClight.assignLValue] using
        assignmentLowering
  }⟩

/-- Lift the exact assignment lowering to the emitted singleton prefix. -/
theorem prefixLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {header :
      BoxHeader.HeaderBoundaryCertificate clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState
        declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    {index : Nat}
    (certificate :
      BoxedScalarLetLowering header destination fresh index) :
    (ToClight.lowerStatements clightContext
      [boxedScalarLetSurfaceStatement destination
        certificate.indexExpression]).run loweringState =
      .ok
        ([boxedScalarLetClightStatement header destination fresh index],
          fresh.finalState) :=
  SemanticBridge.lowerStatements_singleton certificate.statementLowering

end BoxedScalarLetLowering

end CertiLean.EmitC.Clight1
