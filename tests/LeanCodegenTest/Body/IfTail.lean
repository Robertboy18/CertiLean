/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Call.Framed
import LeanCodegen.Simulation.Concrete.Cases.If

/-!
# The retired tail forms of the optimized byte `if`

The optimized `if` on a `UInt8` discriminant is proved once at every Clight tail, root
frame, invariant and result relation (`LocatedRecursiveWith.scalarIf` and
`LocatedRecursiveWith.scalarTwoConstructor`, `Simulation/Concrete/Cases/If.lean`), with arms at
the empty tail under the continuation of the `if` followed by the tail. This replaces the tail forms
at the result relations of `LocatedRecursive` and `FramedLocatedRecursiveOn`, which name the call
continuation. Each `example` below is the statement of one retired theorem, copied with its
binders and conclusion, proved by the generic step: an arm under
`afterSourceSeq clightTail executionContinuation` has the call continuation of
`executionContinuation` (`Continuation.callContinuation_afterSourceSeq`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/--
The statement of the retired `LocatedEntryRelation.scalarTwoConstructorTailRecursive`,
proved by `LocatedRecursiveWith.scalarTwoConstructor`.
A two-constructor `cases` block on a byte, followed by the Clight statements `clightTail`, has
`LocatedRecursive` when both arms emit no nested join point and have it at the empty tail, under
the continuation of the `if` followed by `clightTail`.
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (armsJoins :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        LocatedRecursive program runtime primitives projectionIds
          directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail
            executionContinuation)
          targetLocals rootAllocation sourceJoins sourceResult alt.getCode [] root) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (.cases
        (.mk typeName resultType discriminant
          ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
      clightTail root :=
  LocatedRecursiveWith.scalarTwoConstructor (frame := none) (invariant := none) compatibility
    discriminantType armsJoins
    fun alt member => by
      rw [← ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
        executionContinuation]
      exact armsRecursive alt member

section Framed

variable {invariant : Runtime.State → Prop} {program : CheckedProgram}
  {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation executionContinuation :
    ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {sourceJoins : JoinEnv}
  {sourceResult : ExecResult (Runtime.model primitives)}

/--
The statement of the retired `FramedLocatedRecursiveOn.scalarIf`,
proved by `LocatedRecursiveWith.scalarIf`.
An optimized `if` on a byte, followed by the Clight statements `clightTail`, has the framed
recursion at `clightTail` and `root` when every arm emits no nested join point and has it at
the empty tail and the same root, under `afterSourceSeq clightTail executionContinuation`.
-/
example {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)} {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
          directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
          alt.getCode [] root) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) clightTail root :=
  LocatedRecursiveWith.scalarIf compatibility discriminantType route armsJoins
    fun alt member => by
      rw [← ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
        executionContinuation]
      exact armsRecursive alt member

/--
The statement of the retired `FramedLocatedRecursiveOn.scalarTwoConstructor`,
proved by `LocatedRecursiveWith.scalarTwoConstructor`.
A two-constructor `cases` block on a byte, followed by the Clight statements `clightTail`, has
the framed recursion at `clightTail` and `root` when both arms emit no nested join point and have
it at the empty tail and the same root, under `afterSourceSeq clightTail executionContinuation`.
-/
example {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo} {firstBody secondBody : Code .impure}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (armsJoins :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
          directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
          alt.getCode [] root) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult
      (.cases
        (.mk typeName resultType discriminant
          ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
      clightTail root :=
  LocatedRecursiveWith.scalarTwoConstructor compatibility discriminantType armsJoins
    fun alt member => by
      rw [← ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
        executionContinuation]
      exact armsRecursive alt member

end Framed

end LeanCodegen.CompCert.V318.Concrete.Runtime
