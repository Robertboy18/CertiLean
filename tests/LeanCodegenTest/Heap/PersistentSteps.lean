/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.Run

/-!
# The retired framed persistent reference-count steps

The persistent `inc x n c true` and `dec x n c true k` steps are proved once each, as
`LocatedEntryRelation.persistentIncRecursive` and `persistentDecRecursive`
(`Simulation.Concrete.Heap.Counted`), at every root frame, invariant, result relation and Clight
tail of `LocatedRecursiveWith`. They cover the retired framed steps over `FramedLocatedRecursive`
and `FramedLocatedRecursiveOn`, which are its instances, and the retired counted framed steps over
`CountedFramedLocatedRecursive`, which are `countedPersistentIncRecursive` and
`countedPersistentDecRecursive` (`Heap/Run.lean`) at the framed result relation. Each `example`
below is the statement of one retired theorem, copied with its binders and conclusion, proved by
the general step.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.OwnershipIncrement
open LeanCodegen.EmitC.OwnershipIncrementExecution
open LeanCodegen.EmitC.OwnershipIncrementFunctionNames
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

namespace LocatedEntryRelation

/--
The statement of the retired `LocatedEntryRelation.framedPersistentIncRecursive`,
proved by `persistentIncRecursive`.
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    (nextRecursive :
      FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        returnType sourceJoins sourceResult next) :
    FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult (.inc objectId count check true next) :=
  persistentIncRecursive nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedPersistentIncFactRecursive`,
proved by `countedPersistentIncRecursive`.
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    (nextRecursive :
      CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult headroom fact next) :
    CountedFramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom fact (.inc objectId count check true next) :=
  countedPersistentIncRecursive nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedPersistentDecRecursive`,
proved by `persistentDecRecursive`.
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (nextRecursive :
      FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        returnType sourceJoins sourceResult next) :
    FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult (.dec objectId count check true objects next) :=
  persistentDecRecursive decrementRefinement nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedPersistentDecFactRecursive`,
proved by `countedPersistentDecRecursive`.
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (nextRecursive :
      CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult headroom fact next) :
    CountedFramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom fact
      (.dec objectId count check true objects next) :=
  countedPersistentDecRecursive decrementRefinement nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedPersistentIncRecursiveOn`,
proved by `persistentIncRecursive`.
-/
example
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult next) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult (.inc objectId count check true next) :=
  persistentIncRecursive nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedPersistentDecRecursiveOn`,
proved by `persistentDecRecursive`.
-/
example
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult next) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult
      (.dec objectId count check true objects next) :=
  persistentDecRecursive decrementRefinement nextRecursive

end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
