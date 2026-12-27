/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Locals.Declared
public import CertiLean.ToClight.Call.Box

/-!
# Lowering of boxing lets

The deterministic lowering of scalar box and unbox lets, after `SimplLocals` and at
Clight1.
-/

@[expose] public section

/-!
## Deterministic lowering of scalar box and unbox lets

This module proves the compiler-only boundary for explicit scalar boxing and
unboxing. Each certificate fixes:

* the exact local expression emitted for the captured source variable;
* the helper name and prototype selected by the finite scalar type table;
* the singleton Surface-C assignment emitted by `Direct.emitLet`;
* the exact Clight call temporary and destination assignment.

Runtime evaluation of the selected helper is not part of this module. In
particular, generic `UInt8` and `UInt16` unboxing retains the
declared `size_t` result here; the narrowing destination conversion belongs to
the target execution proof.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/--
The exact generated local expression emitted for one captured box or unbox
argument.
-/
structure ScalarBoxingArgument
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (fvarId : Lean.FVarId) : Type where
  sourceName : String
  sourceSurfaceType : Surface.CType
  generatedLocal :
    SemanticBridge.GeneratedLocalBindingCertificate
      clightContext loweringState
      sourceSurfaceType sourceName
  localEmission :
    directContext.local fvarId =
      .ok (.local sourceName sourceSurfaceType)

namespace ScalarBoxingArgument

/-- Checked setup-free lowering of the exact captured local expression. -/
theorem lowerExpression
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {fvarId : Lean.FVarId}
    (argument :
      ScalarBoxingArgument directContext clightContext
        loweringState fvarId) :
    (ToClight.lowerExpr clightContext
      (.local argument.sourceName argument.sourceSurfaceType)).run
        loweringState =
      .ok
        ({ setup := []
           value :=
             ToClight.decayArray
               (ToClight.localExpr argument.generatedLocal.binding) },
          loweringState) :=
  SemanticBridge.lower_local_expression clightContext loweringState
    argument.generatedLocal.binding argument.sourceName
    argument.sourceSurfaceType argument.generatedLocal.resolves

/-- Checked setup-free lowering of the singleton captured argument list. -/
theorem lowerSingleton
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {fvarId : Lean.FVarId}
    (argument :
      ScalarBoxingArgument directContext clightContext
        loweringState fvarId) :
    (ToClight.lowerExprList clightContext
      [.local argument.sourceName argument.sourceSurfaceType]).run
        loweringState =
      .ok
        (([],
          [ToClight.decayArray
            (ToClight.localExpr argument.generatedLocal.binding)]),
          loweringState) :=
  ScalarBoxing.lowerExprList_singleton clightContext loweringState
    (.local argument.sourceName argument.sourceSurfaceType)
    (ToClight.decayArray
      (ToClight.localExpr argument.generatedLocal.binding))
    argument.lowerExpression

end ScalarBoxingArgument

/-- Shared Surface-C shape of a nonvoid helper call assigned to a let local. -/
def scalarBoxingSurfaceStatement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (function argument : Surface.Expr)
    (resultType : Surface.CType) : Surface.Statement :=
  .assign
    (.local (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType)
    (.call function [argument] resultType)

/-- Shared Clight shape of the corresponding call and destination assignment. -/
def scalarBoxingClightStatement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (function argument : Clight.Expr)
    (resultType : Clight.CType)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        resultType) : Clight.Statement :=
  .sequence
    (.sequence .skip
      (.call (some fresh.identifier) function [argument]))
    (.assign
      (ToClight.localExpr destination.generatedLocal.binding)
      (.tempVariable fresh.identifier resultType))

end CertiLean.EmitC.Simulation

/-!
## Clight1 lowering of scalar-boxing lets

This module reconnects the `Direct.emitLet` result to the exact
source-stage scalar-boxing designator. The generated statement shape is
shared with the later Clight view, while the selected internal `lean_box`
member is the memory-bound Clight1 function.
-/

namespace CertiLean.EmitC.Clight1.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/-- Compiler certificate for one source-stage scalar-box assignment. -/
structure BoxLetLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {fvarId : Lean.FVarId}
    (type : Correspondence.ScalarBoxingType)
    (header :
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        clightContext runtimeHeader type)
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (argument :
      ScalarBoxingArgument directContext clightContext
        loweringState fvarId)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (ScalarBoxing.boxClightResult clightContext type)) : Type where
  prefixEmission :
    Direct.emitLet directContext declaration =
      .ok
        [scalarBoxingSurfaceStatement destination
          (Direct.runtimeFunctionWithPrototype
            type.boxOperation
            (ScalarBoxing.boxSurfaceResult type)
            (ScalarBoxing.boxSurfaceParameters type))
          (.local argument.sourceName argument.sourceSurfaceType)
          (ScalarBoxing.boxSurfaceResult type)]
  statementLowering :
    (ToClight.lowerStatement clightContext
      (scalarBoxingSurfaceStatement destination
        (Direct.runtimeFunctionWithPrototype
          type.boxOperation
          (ScalarBoxing.boxSurfaceResult type)
          (ScalarBoxing.boxSurfaceParameters type))
        (.local argument.sourceName argument.sourceSurfaceType)
        (ScalarBoxing.boxSurfaceResult type))).run loweringState =
      .ok
        (scalarBoxingClightStatement destination
          (ScalarBoxing.boxFunctionExpression type header)
          (ToClight.decayArray
            (ToClight.localExpr argument.generatedLocal.binding))
          (ScalarBoxing.boxClightResult clightContext type)
          fresh,
          fresh.finalState)

namespace BoxLetLowering

/--
Recover the exact source-stage box assignment and checked Clight1 lowering
from the real emitter.
-/
theorem ofEmission
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {fvarId : Lean.FVarId}
    (type : Correspondence.ScalarBoxingType)
    (header :
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        clightContext runtimeHeader type)
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (argument :
      ScalarBoxingArgument directContext clightContext
        loweringState fvarId)
    (valueShape :
      declaration.value = .box type.expr fvarId)
    {surfacePrefix : List Surface.Statement}
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (ScalarBoxing.boxClightResult clightContext type)) :
    Nonempty
      (BoxLetLowering type header destination argument fresh) := by
  have emissionEq :
      Direct.emitLet directContext declaration =
        .ok
          [scalarBoxingSurfaceStatement destination
            (Direct.runtimeFunctionWithPrototype
              type.boxOperation
              (ScalarBoxing.boxSurfaceResult type)
              (ScalarBoxing.boxSurfaceParameters type))
            (.local argument.sourceName argument.sourceSurfaceType)
            (ScalarBoxing.boxSurfaceResult type)] := by
    have emitted :=
      SemanticBridge.emitLet_box_assignment valueShape
        destination.typeEmission argument.localEmission
    simpa [scalarBoxingSurfaceStatement,
      ScalarBoxing.boxSurfaceResult, Correspondence.ScalarBoxingType.boxResult,
      ScalarBoxing.boxSurfaceParameters,
      CertiLean.EmitC.ScalarBoxing.boxSurfaceResult,
      CertiLean.EmitC.ScalarBoxing.boxSurfaceParameters,
      Direct.runtimeCallWithPrototype] using emitted
  have prefixShape :
      surfacePrefix =
        [scalarBoxingSurfaceStatement destination
          (Direct.runtimeFunctionWithPrototype
            type.boxOperation
            (ScalarBoxing.boxSurfaceResult type)
            (ScalarBoxing.boxSurfaceParameters type))
          (.local argument.sourceName argument.sourceSurfaceType)
          (ScalarBoxing.boxSurfaceResult type)] :=
    Except.ok.inj (emission.symm.trans emissionEq)
  subst surfacePrefix
  have leftLowering :=
    SemanticBridge.lower_local_lvalue clightContext loweringState
      destination.generatedLocal.binding
      (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType
      destination.generatedLocal.resolves
      destination.generatedLocal.kind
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
        Direct.runtimeFunctionWithPrototype type.boxOperation
          (ScalarBoxing.boxSurfaceResult type)
          (ScalarBoxing.boxSurfaceParameters type))
      (surfaceArguments :=
        [.local argument.sourceName argument.sourceSurfaceType])
      (surfaceResult := ScalarBoxing.boxSurfaceResult type)
      (clightLeft :=
        .variable
          (ToClight.localExpr destination.generatedLocal.binding))
      (clightFunction :=
        ScalarBoxing.boxFunctionExpression type header)
      (clightArguments :=
        [ToClight.decayArray
          (ToClight.localExpr argument.generatedLocal.binding)])
      (clightResult := ScalarBoxing.boxClightResult clightContext type)
      (result := fresh.identifier)
      (by
        cases type <;>
          simp [ScalarBoxing.boxSurfaceResult,
            CertiLean.EmitC.ScalarBoxing.boxSurfaceResult,
            Correspondence.ScalarBoxingType.boxResult,
            Surface.CType.leanObjectPointer])
      leftLowering
      (ScalarBoxing.lowerBoxFunction type header loweringState)
      argument.lowerSingleton
      (CertiLean.EmitC.ScalarBoxing.boxResultLowering
        clightContext type)
      fresh.lower
  exact ⟨{
    prefixEmission := emissionEq
    statementLowering := by
      simpa [scalarBoxingSurfaceStatement,
        scalarBoxingClightStatement,
        ToClight.assignLValue] using assignmentLowering
  }⟩

/-- Lift the exact source-stage assignment lowering to its singleton prefix. -/
theorem prefixLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {fvarId : Lean.FVarId}
    {type : Correspondence.ScalarBoxingType}
    {header :
      ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        clightContext runtimeHeader type}
    {destination :
      LetLocal directContext clightContext loweringState
        declaration}
    {argument :
      ScalarBoxingArgument directContext clightContext
        loweringState fvarId}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (ScalarBoxing.boxClightResult clightContext type)}
    (certificate :
      BoxLetLowering type header destination argument fresh) :
    (ToClight.lowerStatements clightContext
      [scalarBoxingSurfaceStatement destination
        (Direct.runtimeFunctionWithPrototype
          type.boxOperation
          (ScalarBoxing.boxSurfaceResult type)
          (ScalarBoxing.boxSurfaceParameters type))
        (.local argument.sourceName argument.sourceSurfaceType)
        (ScalarBoxing.boxSurfaceResult type)]).run loweringState =
      .ok
        ([scalarBoxingClightStatement destination
          (ScalarBoxing.boxFunctionExpression type header)
          (ToClight.decayArray
            (ToClight.localExpr argument.generatedLocal.binding))
          (ScalarBoxing.boxClightResult clightContext type)
          fresh],
          fresh.finalState) :=
  SemanticBridge.lowerStatements_singleton certificate.statementLowering

end BoxLetLowering

end CertiLean.EmitC.Clight1.Simulation
