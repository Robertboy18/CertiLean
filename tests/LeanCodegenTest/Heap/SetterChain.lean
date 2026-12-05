/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.ScalarSet

/-!
# Setter chains at every root frame

`ScalarSetChain.writableRecursive` (`Data/ScalarSetInternal.lean`) takes a writable simulation of
the chain's tail at every root frame `frame`, so it covers the retired framed twin
`ScalarSetChain.writableFramedRecursive`. The `example`s below state the unframed form, from a
`DataLocatedRecursive` tail, and the retired twin, each proved by one application of the general
theorem: the unframed one at frame `none` from `WritableLocatedRecursive.of_dataLocatedRecursive`,
the framed one at the frame of `WritableFramedLocatedRecursive.of_framed`.
-/

open Lean
open Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Correspondence
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.GeneratedMain

namespace LeanCodegenTest.Heap.SetterChain

/--
`ScalarSetChain.writableRecursive` from a `DataLocatedRecursive` tail, at no root frame.
-/
example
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
    {readback : Bool}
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {target : FVarId}
    {tail code : Code .impure}
    (chain : ScalarSetChain target tail code)
    (tailRecursive :
      DataLocatedRecursive readback program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult tail) :
    WritableLocatedRecursive readback program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult target code :=
  ScalarSetChain.writableRecursive (frame := none) includes environment setters littleEndian chain
    (WritableLocatedRecursive.of_dataLocatedRecursive target tailRecursive)

/--
The statement of the retired `ScalarSetChain.writableFramedRecursive`, from a framed tail.
-/
example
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
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {target : FVarId}
    {tail code : Code .impure}
    (chain : ScalarSetChain target tail code)
    (tailRecursive :
      FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        returnType sourceJoins sourceResult tail) :
    WritableFramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult target code :=
  ScalarSetChain.writableRecursive includes environment setters littleEndian chain
    (WritableFramedLocatedRecursive.of_framed target tailRecursive)

end LeanCodegenTest.Heap.SetterChain
