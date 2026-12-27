/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Framed

/-!
# Framed step of erased lets

`framedErasedLetRecursive` extends a framed located recursive simulation on the states of an
invariant (`FramedLocatedRecursiveOn`) of the continuation of an erased `let` with an
object-represented destination to the `let`, when the `let` preserves the invariant
(`LetPreserves`, `Recursive.lean`). It is `LocatedRecursiveWith.boxedScalarLet`
(`StraightLine.lean`) at the index `0`, whose step runs the source-stage `lean_box(0)`; the steps
of boxed-scalar and small-natural lets at every root frame and invariant are
`LocatedRecursiveWith.boxedScalarLet` and `LocatedRecursiveWith.naturalLet`. At the trivial
invariant (`letPreserves_true` and `FramedLocatedRecursive.of_onTrue`) it is a step of
`FramedLocatedRecursive`.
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

namespace LocatedEntryRelation

/--
An erased `let` with an object-represented destination extends a framed recursive simulation of
its continuation code on the states of `invariant`, which the `let` preserves (`preserves`), to
the `let`, under the same execution continuation: `LocatedRecursiveWith.boxedScalarLet` at the
index `0` (`Clight1.BoxedScalarValue.of_erased`), whose step runs the source-stage `lean_box(0)`
exposed by `boxHeader`.
-/
theorem framedErasedLetRecursive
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (valueShape : declaration.value = .erased)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult next) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult (.let declaration next) :=
  LocatedRecursiveWith.boxedScalarLet environment boxHeader literalRefinement
    (.of_erased valueShape) (by decide) objectType preserves nextRecursive

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
