/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.Counted

/-!
# The retired unframed and framed counted reference-count steps

The nonpersistent `inc x n c false`, `dec x 1 false false none` and `dec x 1 true false none`
steps are proved once each, as `LocatedEntryRelation.countedIncRecursive`, `countedDecRecursive`
and `countedCheckedDecRecursive` (`Simulation.Concrete.Heap.Counted`), at every root frame, fact
and result relation. They cover the retired unframed steps over `FactLocatedRecursive` and
`CountedLocatedRecursive`, their framed twins over `CountedFramedLocatedRecursive` and the
instances of both at the fact `CountsAbove floor`. Each
`example` below is the statement of one retired theorem, copied with its binders and conclusion,
proved by the counted step: at no reserved block and the root memory `Memory.empty`, through
`FactLocatedRecursive.countedLocatedRecursiveWith` and
`FactLocatedRecursive.of_countedLocatedRecursiveWith`, for the unframed statements, and at the
framed result relation of `CountedFramedLocatedRecursive` for the framed ones.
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
The statement of the retired `LocatedEntryRelation.incFactRecursive`, proved by
`countedIncRecursive` at no reserved block.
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
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {check : Bool}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          LeanCodegen.Runtime.Increment value 1 check false source later →
            CountsFit 1 source → nextFact later)
    (nextRecursive :
      FactLocatedRecursive program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult headroom nextFact
        next) :
    FactLocatedRecursive program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult (headroom + 1) fact
      (.inc objectId 1 check false next) :=
  FactLocatedRecursive.of_countedLocatedRecursiveWith
    (countedIncRecursive (certified := certified) includes checkedProgramInput header
      directTarget functionNames (count := 1) (by decide) transport
      (FactLocatedRecursive.countedLocatedRecursiveWith nextRecursive _ _))

/--
The statement of the retired `LocatedEntryRelation.incRecursive`, proved by
`countedIncRecursive` at no reserved block.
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
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {check : Bool}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    (nextRecursive :
      CountedLocatedRecursive program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult headroom floor next) :
    CountedLocatedRecursive program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult (headroom + 1) floor
      (.inc objectId 1 check false next) :=
  FactLocatedRecursive.of_countedLocatedRecursiveWith
    (countedIncRecursive (certified := certified) includes checkedProgramInput header
      directTarget functionNames (count := 1) (fact := CountsAbove floor)
      (nextFact := CountsAbove floor) (by decide)
      (fun above _ step room => CountsAbove.increment above step room)
      (FactLocatedRecursive.countedLocatedRecursiveWith nextRecursive _ _))

/--
The statement of the retired `LocatedEntryRelation.framedIncFactRecursive`, proved by
`countedIncRecursive` at the framed result relation.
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
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (small : count ≤ 0x10000)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          LeanCodegen.Runtime.Increment value count check false source later →
            CountsFit count source → nextFact later)
    (nextRecursive :
      CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult headroom nextFact next) :
    CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult (headroom + count) fact
      (.inc objectId count check false next) :=
  countedIncRecursive (certified := certified) includes checkedProgramInput header
    directTarget functionNames small transport nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedIncRecursive`, proved by
`countedIncRecursive` at the framed result relation.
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
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    (small : count ≤ 0x10000)
    (nextRecursive :
      CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult headroom (CountsAbove floor)
        next) :
    CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult (headroom + count)
      (CountsAbove floor) (.inc objectId count check false next) :=
  countedIncRecursive (certified := certified) includes checkedProgramInput header
    directTarget functionNames small
    (fun above _ step room => CountsAbove.increment above step room) nextRecursive

/--
The statement of the retired `LocatedEntryRelation.decRecursive`, proved by
`countedDecRecursive` at no reserved block.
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
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    (positive : 0 < floor objectId)
    (nextRecursive :
      CountedLocatedRecursive program runtime primitives ids.projection
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult headroom
        (fun fvarId => floor fvarId - 1) next) :
    CountedLocatedRecursive program runtime primitives ids.projection
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult headroom floor
      (.dec objectId 1 false false none next) :=
  FactLocatedRecursive.of_countedLocatedRecursiveWith
    (countedDecRecursive (certified := certified) decrementRefinement checkedProgramInput
      release objectLayout namesNodup functionNames (fact := CountsAbove floor)
      (nextFact := CountsAbove fun fvarId => floor fvarId - 1) positive (fun _ above => above)
      (fun above _ step => above.decrementNonfinal step)
      (FactLocatedRecursive.countedLocatedRecursiveWith nextRecursive _ _))

/--
The statement of the retired `LocatedEntryRelation.framedDecFactRecursive`, proved by
`countedDecRecursive` at the framed result relation.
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
    {ids : CtorReleaseHeaderClight.Identifiers}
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
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {fact nextFact : Runtime.State → Prop}
    (positive : 0 < floor objectId)
    (above : ∀ source, fact source → CountsAbove floor source)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          LeanCodegen.Runtime.DecrementNonfinal value false false none source later →
            nextFact later)
    (nextRecursive :
      CountedFramedLocatedRecursive program runtime primitives ids.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult headroom nextFact next) :
    CountedFramedLocatedRecursive program runtime primitives ids.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult headroom fact
      (.dec objectId 1 false false none next) :=
  countedDecRecursive (certified := certified) decrementRefinement checkedProgramInput release
    objectLayout namesNodup functionNames positive above transport nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedDecRecursive`, proved by
`countedDecRecursive` at the framed result relation.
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
    {ids : CtorReleaseHeaderClight.Identifiers}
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
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    (positive : 0 < floor objectId)
    (nextRecursive :
      CountedFramedLocatedRecursive program runtime primitives ids.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult headroom
        (CountsAbove fun fvarId => floor fvarId - 1) next) :
    CountedFramedLocatedRecursive program runtime primitives ids.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult headroom (CountsAbove floor)
      (.dec objectId 1 false false none next) :=
  countedDecRecursive (certified := certified) decrementRefinement checkedProgramInput release
    objectLayout namesNodup functionNames positive (fun _ above => above)
    (fun above _ step => above.decrementNonfinal step) nextRecursive

/--
The statement of the retired `LocatedEntryRelation.checkedDecRecursive`, proved by
`countedCheckedDecRecursive` at no reserved block.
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
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    (positive : 0 < floor objectId)
    (nextRecursive :
      CountedLocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives ids.projection
        directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult headroom
        (fun fvarId => floor fvarId - 1) next) :
    CountedLocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives ids.projection
      directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult headroom floor
      (.dec objectId 1 true false none next) :=
  FactLocatedRecursive.of_countedLocatedRecursiveWith
    (countedCheckedDecRecursive (certified := certified) decrementRefinement checkedProgramInput
      release objectLayout namesNodup functionNames (fact := CountsAbove floor)
      (nextFact := CountsAbove fun fvarId => floor fvarId - 1) positive (fun _ above => above)
      (fun above _ step => above.decrementNonfinal step)
      (FactLocatedRecursive.countedLocatedRecursiveWith nextRecursive _ _))

/--
The statement of the retired `LocatedEntryRelation.framedCheckedDecFactRecursive`, proved by
`countedCheckedDecRecursive` at the framed result relation.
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
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {fact nextFact : Runtime.State → Prop}
    (positive : 0 < floor objectId)
    (above : ∀ source, fact source → CountsAbove floor source)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          LeanCodegen.Runtime.DecrementNonfinal value true false none source later →
            nextFact later)
    (nextRecursive :
      CountedFramedLocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives
        ids.projection directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult headroom
        nextFact next) :
    CountedFramedLocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives
      ids.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult headroom
      fact (.dec objectId 1 true false none next) :=
  countedCheckedDecRecursive (certified := certified) decrementRefinement checkedProgramInput
    release objectLayout namesNodup functionNames positive above transport nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedCheckedDecRecursive`, proved by
`countedCheckedDecRecursive` at the framed result relation.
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
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    (positive : 0 < floor objectId)
    (nextRecursive :
      CountedFramedLocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult headroom
        (CountsAbove fun fvarId => floor fvarId - 1) next) :
    CountedFramedLocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives ids.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult headroom (CountsAbove floor)
      (.dec objectId 1 true false none next) :=
  countedCheckedDecRecursive (certified := certified) decrementRefinement checkedProgramInput
    release objectLayout namesNodup functionNames positive (fun _ above => above)
    (fun above _ step => above.decrementNonfinal step) nextRecursive
end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
