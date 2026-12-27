/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Call.Ctor
public import CertiLean.Simulation.Locals.Declared

/-!
# Lowering of constructor allocation

The deterministic lowering of the allocation statement of a reference-constructor
let, and its packaging with the allocation execution as one generated-statement
step.
-/

@[expose] public section

/-!
## Deterministic lowering of reference-constructor allocation

This module isolates the first generated statement of a reference-constructor
let. A successful `emitLet` run determines:

* the emitted constructor arguments and indexed setter suffix;
* the exact tag, field-count, and scalar-byte allocation expressions; and
* the checked Clight allocation call followed by the destination assignment.

Setter lowering and execution are intentionally separate. Their recursive
certificate starts from the translator state produced by this allocation
statement and handles captured and erased source arguments independently.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Surface-C allocation assignment emitted for a reference constructor. -/
def referenceConstructorAllocationSurfaceStatement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (tagExpression sizeExpression scalarSizeExpression : Surface.Expr) :
    Surface.Statement :=
  .assign
    (.local (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType)
    (Direct.runtimeCallWithPrototype
      "lean_alloc_ctor" .leanObjectPointer Direct.allocCtorParameterTypes
      [tagExpression, sizeExpression, scalarSizeExpression])

/-- Checked Clight allocation assignment for a reference constructor. -/
def referenceConstructorAllocationClightStatement
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {ids : InitializationHeaderClight.Identifiers}
    (header :
      ConstructorAllocation.HeaderBoundaryCertificate
        clightContext runtimeHeader ids)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (info : CtorInfo)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    Clight.Statement :=
  .sequence
    (.sequence .skip
      (.call (some fresh.identifier)
        (ConstructorAllocation.functionExpression header)
        [emittedNatLiteralClightExpr clightContext info.cidx,
          emittedNatLiteralClightExpr clightContext info.size,
          ConstructorAllocation.clightScalarSizeExpression clightContext
            info.usize info.ssize]))
    (.assign
      (ToClight.localExpr destination.generatedLocal.binding)
      (.tempVariable fresh.identifier
        (RuntimeHeaderClight.objectPointerType clightContext)))

/--
Emission and checked lowering of the allocation statement beginning a
reference-constructor let.

The setter suffix remains Surface C here. A later recursive certificate lowers
that suffix from `fresh.finalState`, including the temporary introduced when an
erased argument is materialized by `lean_box(0)`.
-/
structure ReferenceConstructorAllocationLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {ids : InitializationHeaderClight.Identifiers}
    (header :
      ConstructorAllocation.HeaderBoundaryCertificate
        clightContext runtimeHeader ids)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    (info : CtorInfo)
    (arguments : Array (Arg .impure))
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) : Type where
  surfaceArguments : List Surface.Expr
  setterStatements : List Surface.Statement
  argumentsEmission :
    Direct.emitArgs directContext arguments = .ok surfaceArguments
  reference :
    ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)
  tagExpression : Surface.Expr
  sizeExpression : Surface.Expr
  scalarSizeExpression : Surface.Expr
  tagEmission :
    Direct.natLiteral directContext info.cidx = .ok tagExpression
  sizeEmission :
    Direct.natLiteral directContext info.size = .ok sizeExpression
  scalarSizeEmission :
    Direct.scalarSizeExpression directContext info.usize info.ssize =
      .ok scalarSizeExpression
  setterEmission :
    Direct.ctorSetStatements directContext
      (.local (Direct.binderName declaration.binderName)
        destination.destinationSurfaceType)
      surfaceArguments =
        .ok setterStatements
  prefixEmission :
    Direct.emitLet directContext declaration =
      .ok
        (referenceConstructorAllocationSurfaceStatement destination
          tagExpression sizeExpression scalarSizeExpression ::
          setterStatements)
  statementLowering :
    (ToClight.lowerStatement clightContext
      (referenceConstructorAllocationSurfaceStatement destination
        tagExpression sizeExpression scalarSizeExpression)).run
        loweringState =
      .ok
        (referenceConstructorAllocationClightStatement header
          destination info fresh,
          fresh.finalState)

namespace ReferenceConstructorAllocationLowering

/--
Recover the exact allocation statement, setter suffix, and checked lowering
from a successful emission of a reference constructor.
-/
theorem ofEmission
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {ids : InitializationHeaderClight.Identifiers}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      ConstructorAllocation.HeaderBoundaryCertificate
        clightContext runtimeHeader ids)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState
        declaration)
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference :
      ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {surfacePrefix : List Surface.Statement}
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    Nonempty
      (ReferenceConstructorAllocationLowering header destination
        info arguments fresh) := by
  cases argumentsEmission :
      Direct.emitArgs directContext arguments with
  | error error =>
      simp only [Direct.emitLet, destination.typeEmission, valueShape,
        argumentsEmission, Bind.bind, Except.bind] at emission
      cases emission
  | ok surfaceArguments =>
      cases tagEmission :
          Direct.natLiteral directContext info.cidx with
      | error error =>
          simp only [Direct.emitLet, destination.typeEmission, valueShape,
            argumentsEmission, reference, Bool.false_eq_true, ite_false,
            Direct.ctorAllocation, tagEmission, Bind.bind, Except.bind]
            at emission
          cases emission
      | ok tagExpression =>
          cases sizeEmission :
              Direct.natLiteral directContext info.size with
          | error error =>
              simp only [Direct.emitLet, destination.typeEmission, valueShape,
                argumentsEmission, reference, Bool.false_eq_true, ite_false,
                Direct.ctorAllocation, tagEmission, sizeEmission, Bind.bind,
                Except.bind] at emission
              cases emission
          | ok sizeExpression =>
              cases scalarSizeEmission :
                  Direct.scalarSizeExpression directContext info.usize
                    info.ssize with
              | error error =>
                  simp only [Direct.emitLet, destination.typeEmission,
                    valueShape, argumentsEmission, reference,
                    Bool.false_eq_true, ite_false, Direct.ctorAllocation,
                    tagEmission, sizeEmission, scalarSizeEmission, Bind.bind,
                    Except.bind] at emission
                  cases emission
              | ok scalarSizeExpression =>
                  cases setterEmission :
                      Direct.ctorSetStatements directContext
                        (.local
                          (Direct.binderName declaration.binderName)
                          destination.destinationSurfaceType)
                        surfaceArguments with
                  | error error =>
                      simp only [Direct.emitLet, destination.typeEmission,
                        valueShape, argumentsEmission, reference,
                        Bool.false_eq_true, ite_false, Direct.ctorAllocation,
                        tagEmission, sizeEmission, scalarSizeEmission,
                        setterEmission, Direct.assignment, Bind.bind,
                        Pure.pure, Except.bind, Except.pure] at emission
                      cases emission
                  | ok setterStatements =>
                      have leftLowering :=
                        SemanticBridge.lower_local_lvalue clightContext
                          loweringState destination.generatedLocal.binding
                          (Direct.binderName declaration.binderName)
                          destination.destinationSurfaceType
                          destination.generatedLocal.resolves
                          destination.generatedLocal.kind
                      have functionLowering :=
                        ConstructorAllocation.lowerFunction header
                          loweringState
                      have tagLowering :=
                        lowerEmittedNatLiteral directContext clightContext
                          compatibility info.cidx tagExpression loweringState
                          tagEmission
                      have sizeLowering :=
                        lowerEmittedNatLiteral directContext clightContext
                          compatibility info.size sizeExpression loweringState
                          sizeEmission
                      have scalarSizeLowering :=
                        ConstructorAllocation.lowerScalarSizeExpression
                          directContext clightContext compatibility info.usize
                          info.ssize scalarSizeExpression loweringState
                          scalarSizeEmission
                      have argumentLowering :=
                        USizeSet.lower_three_expression_list clightContext
                          loweringState tagExpression sizeExpression
                          scalarSizeExpression
                          (emittedNatLiteralClightExpr clightContext info.cidx)
                          (emittedNatLiteralClightExpr clightContext info.size)
                          (ConstructorAllocation.clightScalarSizeExpression
                            clightContext info.usize info.ssize)
                          tagLowering sizeLowering scalarSizeLowering
                      have allocationEmission :=
                        SemanticBridge.ctorAllocation_call tagEmission
                          sizeEmission scalarSizeEmission
                      have assignmentLowering :=
                        ToClight.lower_assignment_call_no_setup
                          (context := clightContext)
                          (initialState := loweringState)
                          (leftState := loweringState)
                          (functionState := loweringState)
                          (argumentState := loweringState)
                          (finalState := fresh.finalState)
                          (surfaceLeft :=
                            .local
                              (Direct.binderName declaration.binderName)
                              destination.destinationSurfaceType)
                          (surfaceFunction :=
                            Direct.runtimeFunctionWithPrototype
                              "lean_alloc_ctor" .leanObjectPointer
                              Direct.allocCtorParameterTypes)
                          (surfaceArguments :=
                            [tagExpression, sizeExpression,
                              scalarSizeExpression])
                          (surfaceResult := .leanObjectPointer)
                          (clightLeft :=
                            .variable
                              (ToClight.localExpr
                                destination.generatedLocal.binding))
                          (clightFunction :=
                            ConstructorAllocation.functionExpression header)
                          (clightArguments :=
                            [emittedNatLiteralClightExpr clightContext
                                info.cidx,
                              emittedNatLiteralClightExpr clightContext
                                info.size,
                              ConstructorAllocation.clightScalarSizeExpression
                                clightContext info.usize info.ssize])
                          (clightResult :=
                            RuntimeHeaderClight.objectPointerType
                              clightContext)
                          (result := fresh.identifier)
                          (by simp [Surface.CType.leanObjectPointer])
                          leftLowering functionLowering argumentLowering
                          (RuntimeHeaderClight.ofType_leanObjectPointer
                            clightContext)
                          fresh.lower
                      exact ⟨{
                        surfaceArguments
                        setterStatements
                        argumentsEmission
                        reference
                        tagExpression
                        sizeExpression
                        scalarSizeExpression
                        tagEmission
                        sizeEmission
                        scalarSizeEmission
                        setterEmission
                        prefixEmission :=
                          SemanticBridge.emitLet_referenceCtor_statements
                            valueShape destination.typeEmission
                            argumentsEmission reference allocationEmission
                            setterEmission
                        statementLowering := by
                          simpa [
                            referenceConstructorAllocationSurfaceStatement,
                            referenceConstructorAllocationClightStatement,
                            Direct.runtimeCallWithPrototype,
                            ToClight.assignLValue] using assignmentLowering
                      }⟩

end ReferenceConstructorAllocationLowering

end CertiLean.EmitC.Simulation

/-!
## Reference-constructor allocation step

This module joins the two independently checked halves of the first statement
in a reference-constructor let:

* `ReferenceConstructorAllocationLowering` determines the exact
  Surface-C statement, Clight statement, fresh temporary, and lowering state;
* `ConstructorAllocationExecution.CallAssignmentExecution` resolves and
  executes the exact `lean_alloc_ctor` call and assignment.

The result is the `GeneratedStatementStep` of the allocation statement.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

namespace ReferenceConstructorAllocationLowering

/--
Package exact lowering and execution of the generated reference-constructor
allocation assignment as one reusable generated-statement resource.
-/
def toGeneratedStatementStep
    {model : ClightSemantics.Model}
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {ids : InitializationHeaderClight.Identifiers}
    {header :
      ConstructorAllocation.HeaderBoundaryCertificate
        clightContext runtimeHeader ids}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState
        declaration}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    (lowering :
      ReferenceConstructorAllocationLowering header destination
        info arguments fresh)
    (execution :
      ConstructorAllocationExecution.CallAssignmentExecution
        header destination.generatedLocal info fresh targetLocals
        targetTemps initialMemory finalMemory) :
    SemanticBridge.GeneratedStatementStep model clightContext
      loweringState fresh.finalState
      targetLocals targetLocals
      targetTemps
        (targetTemps.set fresh.identifier execution.resultValue)
      initialMemory finalMemory
      (referenceConstructorAllocationSurfaceStatement destination
        lowering.tagExpression lowering.sizeExpression
        lowering.scalarSizeExpression) where
  clightStatement :=
    referenceConstructorAllocationClightStatement header
      destination info fresh
  traces :=
    [model.emptyTrace, model.emptyTrace, model.emptyTrace,
      model.emptyTrace, execution.trace, model.emptyTrace,
      model.emptyTrace, model.emptyTrace]
  lowering := lowering.statementLowering
  nonSkip := by
    intro equality
    cases equality
  execution := by
    intro functionEntry function continuation
    simpa [referenceConstructorAllocationClightStatement] using
      execution.steps functionEntry function continuation

end ReferenceConstructorAllocationLowering

end CertiLean.EmitC.Simulation
