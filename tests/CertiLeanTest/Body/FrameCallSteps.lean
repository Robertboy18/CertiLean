/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.FlipLoop.Body
import CertiLean.EndToEnd.ToneOf.Execution
import CertiLean.Simulation.Concrete.Call.Let
import CertiLean.Simulation.Concrete.SelfTail.Let

/-!
# The retired framed and unframed located recursion steps of calls

The call `let`s of a module function and of an extern (`Call/Let.lean`) and the self tail call
(`SelfTail/Let.lean`) are proved once, as `LocatedRecursiveWith.<step>`
(`Simulation.Concrete.Recursive`), at every root frame and invariant. They replace the unframed
`LocatedRecursive` step, its framed twin at `FramedLocatedRecursive` and the
`FramedLocatedRecursiveOn` form. Each `example` below is the statement of one retired theorem,
copied with its binders and conclusion, proved by the generic step at the frame and invariant of
its predicate: `(frame := none) (invariant := none)` with `trivial` frame facts for
`LocatedRecursive`, the root frame `⟨reserved, rootMemory, returnType⟩` for
`FramedLocatedRecursive`, and the invariant as well for `FramedLocatedRecursiveOn`. The restart of
a self tail call and the closed runs of a self tail recursive function from `_start`
(`SelfTailCallee.restart`, `SelfTailCallee.startRuns`, `SelfTail/Closed.lean`) are proved
once at every root frame as well; their unframed and framed forms are the `SelfTailFunction`
examples below, followed by the retired framed bodies of `toneOf` and `flipLoop`. The retired
straight-line steps are in `CertiLeanTest.Body.FrameSteps`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace LocatedEntryRelation

/--
The statement of the retired `LocatedEntryRelation.callLetRecursive_of_lowering`,
proved by `LocatedRecursiveWith.callLet_of_lowering`.
**The recursive simulation step of a call `let`, from its lowering.**

For a `let` of the generated function `lowered.function` with the `CallLetTarget` `target`, every
recursive body simulation of the continuation `next` extends to the `let`, if the `let` is not a
self tail call (`notTail`; the callee may be the current function), every typed call of the
primitives' call relation refines (`CallsRefine P functions primitives.call`), the arguments have
the parameter types of every declaration of `P` named `target.name` (`CallParameterTypes`) and a
`CallArgumentsSetup` in every state of the `let` (`argumentsSetup`), every result of a call of
`target.name` with the result type of a declaration of `P` named `target.name` (`ModuleResultTyped`)
is a value of the `let`'s type, and `callLowering` gives, for argument expressions that emit, one
for each parameter of `target.function`, and lower to a setup and argument expressions, the emission
of the `let` as the assignment of a call that lowers to the setup followed by the call of
`target.identifier` through a fresh temporary of the lowering state after the arguments and the
store into the local. `callLetRecursive` (module functions) and `externCallLetRecursive` (standard
externs) are its instances.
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
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (calls : CallsRefine program runtime projectionIds P functions primitives.call)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (target : CallLetTarget program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = target.name →
        CallParameterTypes directContext target.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        target.arguments.toList (target.function.parameters.map Prod.snd))
    (callLowering :
      ∀ {loweringState argumentState : ToClight.State}
        (destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration)
        {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
        {clightArguments : List Clight.Expr},
        target.arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments →
        surfaceArguments.length = target.function.parameters.length →
        (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
          .ok ((setup, clightArguments), argumentState) →
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
            target.function.returnType,
          ∃ surfaceFunction surfaceResult,
            Direct.emitLet directContext declaration =
                .ok [projectionSurfaceStatement destination surfaceFunction
                  surfaceArguments surfaceResult] ∧
              (ToClight.lowerStatement LP64ClightContext.context
                  (projectionSurfaceStatement destination surfaceFunction
                    surfaceArguments surfaceResult)).run loweringState =
                .ok
                  (.sequence
                    (.sequence (Clight.Statement.makeSeq setup)
                      (.call (some fresh.identifier)
                        (.variable target.identifier
                          (ClightSemantics.functionType target.function))
                        clightArguments))
                    (.assign (ToClight.localExpr destination.generatedLocal.binding)
                      (.tempVariable fresh.identifier target.function.returnType)),
                    fresh.finalState))
    (resultTyped :
      ∀ values state finalState result,
        primitives.call target.name values state finalState result →
          ModuleResultTyped P target.name result → GeneratedValueType result declaration.type)
    (nextRecursive :
      LocatedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult next [] root) :
    LocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult (.let declaration next) [] root :=
  LocatedRecursiveWith.callLet_of_lowering (frame := none) (invariant := none) calls target notTail
    parameterTypes argumentsSetup callLowering resultTyped trivial nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedCallLetRecursive_of_lowering`,
proved by `LocatedRecursiveWith.callLet_of_lowering`.
**The framed recursive simulation step of a call let, for every lowering of the call.**

For a `let` of the generated function `lowered.function` with the `CallLetTarget` `target`, every
framed recursive body simulation of the continuation `next` on the states of `invariant`
(`FramedLocatedRecursiveOn`), which the `let` preserves (`preserves`), extends to the `let`, if the
`let` is not a self tail call (`notTail`; the callee may be the current function), every typed call
of the primitives' call relation refines (`CallsRefine P functions primitives.call`), the arguments
have the parameter types of every declaration of `P` named `target.name` (`CallParameterTypes`) and
a `CallArgumentsSetup` in every state of the `let` (`argumentsSetup`), every result of a call of
`target.name` with the result type of a declaration of `P` named `target.name` (`ModuleResultTyped`)
is a value of the `let`'s type, and `callLowering` gives the emission and lowering of the `let` as
in `callLetRecursive_of_lowering`. The setup preserves every valid block, so it keeps the `reserved`
blocks; the callee's `ClightCallRun` is used with the caller's locals and the `reserved` blocks,
which the world after the setup avoids, so the call keeps both; the result is then stored in the
destination local, whose block is not reserved. `framedCallLetRecursiveOn` (module functions) and
`framedExternCallLetRecursive` (standard externs) are its instances.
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
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (calls : CallsRefine program runtime projectionIds P functions primitives.call)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (target : CallLetTarget program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = target.name →
        CallParameterTypes directContext target.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        target.arguments.toList (target.function.parameters.map Prod.snd))
    (callLowering :
      ∀ {loweringState argumentState : ToClight.State}
        (destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration)
        {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
        {clightArguments : List Clight.Expr},
        target.arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments →
        surfaceArguments.length = target.function.parameters.length →
        (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
          .ok ((setup, clightArguments), argumentState) →
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
            target.function.returnType,
          ∃ surfaceFunction surfaceResult,
            Direct.emitLet directContext declaration =
                .ok [projectionSurfaceStatement destination surfaceFunction
                  surfaceArguments surfaceResult] ∧
              (ToClight.lowerStatement LP64ClightContext.context
                  (projectionSurfaceStatement destination surfaceFunction
                    surfaceArguments surfaceResult)).run loweringState =
                .ok
                  (.sequence
                    (.sequence (Clight.Statement.makeSeq setup)
                      (.call (some fresh.identifier)
                        (.variable target.identifier
                          (ClightSemantics.functionType target.function))
                        clightArguments))
                    (.assign (ToClight.localExpr destination.generatedLocal.binding)
                      (.tempVariable fresh.identifier target.function.returnType)),
                    fresh.finalState))
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call target.name arguments state finalState result →
          ModuleResultTyped P target.name result → GeneratedValueType result declaration.type)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult next) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory
      returnType sourceJoins sourceResult (.let declaration next) :=
  LocatedRecursiveWith.callLet_of_lowering calls target notTail parameterTypes argumentsSetup
    callLowering resultTyped preserves nextRecursive

/--
The statement of the retired `FramedLocatedRecursiveOn.callLet_of_lowering`,
proved by `LocatedRecursiveWith.callLet_of_lowering`.
**A call `let`, for every lowering of the call, at a Clight tail and a lexical root.** The form
of `LocatedEntryRelation.framedCallLetRecursive_of_lowering` at every Clight tail
`clightTail` and root `root`: for a `let` of the generated function `lowered.function` with the
`CallLetTarget` `target`, followed by `clightTail`, every framed simulation of the continuation
`next` at `clightTail` and `root` on the states of `invariant`, which the `let` preserves
(`preserves`), extends to the `let`, under the premises of the calls (`calls`), that the `let`
is not a self tail call (`notTail`), the parameter types (`parameterTypes`), the argument setups
(`argumentsSetup`), the result types (`resultTyped`) and the emission and lowering of the call
(`callLowering`). The setup, the call and the store of the result keep the `reserved` blocks as in
the empty-tail step.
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
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (calls : CallsRefine program runtime projectionIds P functions primitives.call)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (target : CallLetTarget program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = target.name →
        CallParameterTypes directContext target.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        target.arguments.toList (target.function.parameters.map Prod.snd))
    (callLowering :
      ∀ {loweringState argumentState : ToClight.State}
        (destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration)
        {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
        {clightArguments : List Clight.Expr},
        target.arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments →
        surfaceArguments.length = target.function.parameters.length →
        (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
          .ok ((setup, clightArguments), argumentState) →
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
            target.function.returnType,
          ∃ surfaceFunction surfaceResult,
            Direct.emitLet directContext declaration =
                .ok [projectionSurfaceStatement destination surfaceFunction
                  surfaceArguments surfaceResult] ∧
              (ToClight.lowerStatement LP64ClightContext.context
                  (projectionSurfaceStatement destination surfaceFunction
                    surfaceArguments surfaceResult)).run loweringState =
                .ok
                  (.sequence
                    (.sequence (Clight.Statement.makeSeq setup)
                      (.call (some fresh.identifier)
                        (.variable target.identifier
                          (ClightSemantics.functionType target.function))
                        clightArguments))
                    (.assign (ToClight.localExpr destination.generatedLocal.binding)
                      (.tempVariable fresh.identifier target.function.returnType)),
                    fresh.finalState))
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call target.name arguments state finalState result →
          ModuleResultTyped P target.name result → GeneratedValueType result declaration.type)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult next clightTail root) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory
      returnType sourceJoins sourceResult (.let declaration next) clightTail root :=
  LocatedRecursiveWith.callLet_of_lowering calls target notTail parameterTypes argumentsSetup
    callLowering resultTyped preserves nextRecursive

/--
The statement of the retired `LocatedEntryRelation.callLetRecursive`, proved
by `LocatedRecursiveWith.callLet`.
**The recursive simulation step of a call of a module function.**

For a `let` of the generated function `lowered.function` whose compiler side is the `CallLet` `call`
of the module declaration `call.name` with Clight function `call.function`, every recursive body
simulation of the continuation `next` extends to the `let`, if the `let` is not a self tail call
(`notTail`; the callee may be the current function), every call of the primitives' call relation on
arguments of the callee's parameter types refines (`CallsRefine P functions primitives.call`: it
keeps the caller's local reads and the mapped Clight function has a `ClightCallRun` for it), the
arguments have the parameter types of every declaration of `P` named `call.name`
(`CallParameterTypes`) and a `CallArgumentsSetup` in every state of the `let` (`argumentsSetup`:
`callArgumentsSetups_of_variables` for variables, `callArgumentsSetups` with the `lean_box` target
for erased arguments), and every result of a call of `call.name` with the result type of a
declaration of `P` named `call.name` (`ModuleResultTyped`) is a value of the `let`'s type. The setup
runs first; the callee then runs its own Clight function from the caller's memory after it through
Clight1's internal-call semantics.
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
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (calls : CallsRefine program runtime projectionIds P functions primitives.call)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = call.name →
        CallParameterTypes directContext call.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call call.name arguments state finalState result →
          ModuleResultTyped P call.name result → GeneratedValueType result declaration.type)
    (nextRecursive :
      LocatedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult next [] root) :
    LocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult (.let declaration next) [] root :=
  LocatedRecursiveWith.callLet (frame := none) (invariant := none) calls call notTail parameterTypes
    argumentsSetup resultTyped trivial nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedCallLetRecursive`,
proved by `LocatedRecursiveWith.callLet`.
**The framed recursive simulation step of a call of a module function.**

For a `let` of the generated function `lowered.function` whose compiler side is the `CallLet` `call`
of the module declaration `call.name` with Clight function `call.function`, every framed recursive
body simulation of the continuation `next` (`FramedLocatedRecursive`) extends to the `let`, if the
`let` is not a self tail call (`notTail`; the callee may be the current function), every typed call
of the primitives' call relation refines (`CallsRefine P functions primitives.call`), the arguments
have the parameter types of every declaration of `P` named `call.name` (`CallParameterTypes`) and a
`CallArgumentsSetup` in every state of the `let` (`argumentsSetup`), and every result of a call of
`call.name` with the result type of a declaration of `P` named `call.name` (`ModuleResultTyped`) is
a value of the `let`'s type (`framedCallLetRecursiveOn` on the trivial invariant).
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
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (calls : CallsRefine program runtime projectionIds P functions primitives.call)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = call.name →
        CallParameterTypes directContext call.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call call.name arguments state finalState result →
          ModuleResultTyped P call.name result → GeneratedValueType result declaration.type)
    (nextRecursive :
      FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
          returnType
        sourceJoins sourceResult next) :
    FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        returnType
      sourceJoins sourceResult (.let declaration next) :=
  LocatedRecursiveWith.callLet calls call notTail parameterTypes argumentsSetup resultTyped trivial
    nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedCallLetRecursiveOn`,
proved by `LocatedRecursiveWith.callLet`.
**The framed recursive simulation step of a call of a module function, on the states of an
invariant.**

For a `let` of the generated function `lowered.function` whose compiler side is the `CallLet` `call`
of the module declaration `call.name` with Clight function `call.function`, every framed recursive
body simulation of the continuation `next` on the states of `invariant`
(`FramedLocatedRecursiveOn`), which the `let` preserves (`preserves`), extends to the `let`, if the
`let` is not a self tail call (`notTail`; the callee may be the current function), every typed call
of the primitives' call relation refines (`CallsRefine P functions primitives.call`), the arguments
have the parameter types of every declaration of `P` named `call.name` (`CallParameterTypes`) and a
`CallArgumentsSetup` in every state of the `let` (`argumentsSetup`), and every result of a call of
`call.name` with the result type of a declaration of `P` named `call.name` (`ModuleResultTyped`) is
a value of the `let`'s type (`framedCallLetRecursive_of_lowering` with `CallLet.lowering_setup`).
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
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (calls : CallsRefine program runtime projectionIds P functions primitives.call)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = call.name →
        CallParameterTypes directContext call.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call call.name arguments state finalState result →
          ModuleResultTyped P call.name result → GeneratedValueType result declaration.type)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult next) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory
      returnType sourceJoins sourceResult (.let declaration next) :=
  LocatedRecursiveWith.callLet calls call notTail parameterTypes argumentsSetup resultTyped
    preserves nextRecursive

/--
The statement of the retired `FramedLocatedRecursiveOn.callLet`, proved by
`LocatedRecursiveWith.callLet`.
**A call `let` of a module function, at a Clight tail and a lexical root**: `callLet_of_lowering`
at the `CallLet` `call` (`CallLet.lowering_setup`), the form of
`LocatedEntryRelation.framedCallLetRecursiveOn` at every Clight tail and root.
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
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (calls : CallsRefine program runtime projectionIds P functions primitives.call)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = call.name →
        CallParameterTypes directContext call.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call call.name arguments state finalState result →
          ModuleResultTyped P call.name result → GeneratedValueType result declaration.type)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult next clightTail root) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory
      returnType sourceJoins sourceResult (.let declaration next) clightTail root :=
  LocatedRecursiveWith.callLet calls call notTail parameterTypes argumentsSetup resultTyped
    preserves nextRecursive

/--
The statement of the retired `LocatedEntryRelation.externCallLetRecursive`,
proved by `LocatedRecursiveWith.externCallLet`.
**The recursive simulation step of a call of a standard extern.**

For a `let` of the generated function `lowered.function` whose compiler side is the `ExternCallLet`
`call` of `call.name`, emitted as the call of the C function `call.cName` with Clight function
`call.function`, every recursive body simulation of the continuation `next` extends to the `let`, if
the `let` is not a self tail call (`notTail`; the callee may be the current function), every typed
call of the primitives' call relation refines (`CallsRefine P functions primitives.call`), the
arguments have the parameter types of every declaration of `P` named `call.name`
(`CallParameterTypes`; nothing when no declaration of `P` has that name) and a `CallArgumentsSetup`
in every state of the `let` (`argumentsSetup`), and every result of a call of `call.name` with the
result type of a declaration of `P` named `call.name` (`ModuleResultTyped`) is a value of the
`let`'s type. The callee runs `call.function` from the caller's memory after the setup through
Clight1's internal-call semantics.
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
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (calls : CallsRefine program runtime projectionIds P functions primitives.call)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (call : ExternCallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = call.name →
        CallParameterTypes directContext call.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call call.name arguments state finalState result →
          ModuleResultTyped P call.name result → GeneratedValueType result declaration.type)
    (nextRecursive :
      LocatedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult next [] root) :
    LocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult (.let declaration next) [] root :=
  LocatedRecursiveWith.externCallLet (frame := none) (invariant := none) calls call notTail
    parameterTypes argumentsSetup resultTyped trivial nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedExternCallLetRecursive`,
proved by `LocatedRecursiveWith.externCallLet`.
**The framed recursive simulation step of a call of a standard extern.**

For a `let` of the generated function `lowered.function` whose compiler side is the `ExternCallLet`
`call` of `call.name`, emitted as the call of the C function `call.cName` with Clight function
`call.function`, every framed recursive body simulation of the continuation `next` on the states of
`invariant` (`FramedLocatedRecursiveOn`), which the `let` preserves (`preserves`), extends to the
`let`, if the `let` is not a self tail call (`notTail`; the callee may be the current function),
every typed call of the primitives' call relation refines (`CallsRefine P functions
primitives.call`), the arguments have the parameter types of every declaration of `P` named
`call.name` (`CallParameterTypes`; nothing when no declaration of `P` has that name) and a
`CallArgumentsSetup` in every state of the `let` (`argumentsSetup`), and every result of a call of
`call.name` with the result type of a declaration of `P` named `call.name` (`ModuleResultTyped`) is
a value of the `let`'s type (`framedCallLetRecursive_of_lowering` with
`ExternCallLet.lowering_setup`).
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
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (calls : CallsRefine program runtime projectionIds P functions primitives.call)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (call : ExternCallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = call.name →
        CallParameterTypes directContext call.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call call.name arguments state finalState result →
          ModuleResultTyped P call.name result → GeneratedValueType result declaration.type)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult next) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory
      returnType sourceJoins sourceResult (.let declaration next) :=
  LocatedRecursiveWith.externCallLet calls call notTail parameterTypes argumentsSetup resultTyped
    preserves nextRecursive

/--
The statement of the retired `FramedLocatedRecursiveOn.externCallLet`,
proved by `LocatedRecursiveWith.externCallLet`.
**A call `let` of a standard extern, at a Clight tail and a lexical root**: `callLet_of_lowering`
at the `ExternCallLet` `call` (`ExternCallLet.lowering_setup`), the form of
`LocatedEntryRelation.framedExternCallLetRecursive` at every Clight tail and root.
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
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (calls : CallsRefine program runtime projectionIds P functions primitives.call)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (call : ExternCallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = call.name →
        CallParameterTypes directContext call.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call call.name arguments state finalState result →
          ModuleResultTyped P call.name result → GeneratedValueType result declaration.type)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult next clightTail root) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory
      returnType sourceJoins sourceResult (.let declaration next) clightTail root :=
  LocatedRecursiveWith.externCallLet calls call notTail parameterTypes argumentsSetup resultTyped
    preserves nextRecursive

/--
The statement of the retired `LocatedEntryRelation.selfTailLetRecursive`,
proved by `LocatedRecursiveWith.selfTailLet`. Its restart premise `SelfTailRestart` takes the
root frame, here `none`.
**The located step of a self tail call.** In the complete-program environment of the current
function, a self tail call `site` has a recursive simulation, followed by any Clight tail, under
the execution continuation of `placement`, at every root.

This is `selfTailSimulation` at the world-indexed result relation rooted at `rootAllocation`. What
happens after the jump is the hypothesis `restart` (`SelfTailRestart`): from the target frame
after the assignments, the function body at `_start` runs to a state related to the source
result of the `let`. A module discharges `restart` by induction on its closed calls.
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {declaration : LetDecl .impure}
    {next rootCode : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (site : SelfTailSite directContext declaration next)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode LP64ClightContext.context
        lowered executionContinuation)
    (entryName_eq : placement.entryName = "_start")
    (restart :
      SelfTailRestart none primitives projectionIds targetLocals rootAllocation placement
        site.argumentArray declaration.fvarId) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.let declaration next) clightTail root :=
  LocatedRecursiveWith.selfTailLet (frame := none) (invariant := none) environment header site
    placement entryName_eq restart

/--
The statement of the retired `LocatedEntryRelation.framedSelfTailLetRecursive`,
proved by `LocatedRecursiveWith.selfTailLet`. Its restart premise,
the retired `FramedSelfTailRestart`, is `SelfTailRestart` at the root frame `⟨reserved, rootMemory,
returnType⟩`.
**The framed located step of a self tail call.** In the complete-program environment of the
current function, a self tail call `site` has a framed recursive simulation
(`FramedLocatedRecursive`) under the execution continuation of `placement`, when its framed
restart `restart` holds. This is `selfTailSimulation` at the framed result relation: the jump
assignments write only blocks of the function's locals, which are not reserved
(`AllocationJumpArgumentsResult.reservedPreservation`), so the memory after them preserves
the `reserved` blocks of `rootMemory`.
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
    {primitives : CertiLean.Runtime.Primitives}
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
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {declaration : LetDecl .impure}
    {next rootCode : Code .impure}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (site : SelfTailSite directContext declaration next)
    (placement :
      EmittedFunctionStartPlacement directContext rootCode LP64ClightContext.context
        lowered executionContinuation)
    (entryName_eq : placement.entryName = "_start")
    (restart :
      SelfTailRestart (some ⟨reserved, rootMemory, returnType⟩) primitives projectionIds
        targetLocals rootAllocation placement site.argumentArray declaration.fvarId) :
    FramedLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult (.let declaration next) :=
  LocatedRecursiveWith.selfTailLet environment header site placement entryName_eq restart

end LocatedEntryRelation

namespace SelfTailFunction

/-!
The statements of the retired `SelfTailFunction.framedRestart` and
`SelfTailFunction.framedStartRuns`, and the unframed statements of `SelfTailCallee.restart` and
`SelfTailCallee.startRuns`, which are generic in the root frame (`SelfTail/Closed.lean`). The
retired definitions they use are spelled out: the unframed `StartRuns f projectionIds` is
`StartRuns f none f.basePrimitives projectionIds`, whose frame parts are `True`; the retired
`FramedStartRuns f primitives projectionIds` is `StartRuns` at the root frame
`⟨reserved, rootMemory, f.callee.declaration.type⟩`, for every `reserved` and `rootMemory`; and the
retired `FramedBody f primitives` gives the body the restarts `SelfTailRestart`, which do not
depend on the Clight statements after the call. Each
`example` is proved by one application of the generic theorem at the frame of the retired
statement.
-/

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/-- The unframed statement of `SelfTailCallee.restart`, proved by
`SelfTailCallee.restart` at `none`. -/
example (f : SelfTailFunction program runtime)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model f.basePrimitives)}
    (runs :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result →
          name = f.callee.declaration.name →
          ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
            (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
            (targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
            (allocation rootAllocation : BlockAllocation) (targetMemory : Memory.State)
            (entryState : CertiLean.Runtime.State),
            bindParams (CertiLean.Runtime.model f.basePrimitives)
                f.callee.declaration.params.toList arguments (Source.Model.enter state) =
              some entryState →
            GeneratedFunctionStateRelation projectionIds program.composites targetLocals
              allocation entryState targetMemory →
            ScopedCapturedReadBoundary program runtime f.callee.directContext
              (Scope.empty.addParams
                (f.callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid))
              f.startState targetLocals targetTemps allocation targetMemory entryState →
            JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
              f.callee.directContext f.callee.lowered.function f.startState targetLocals →
            SourceStateTyped f.callee.directContext entryState →
            rootAllocation.Extends allocation →
            ∃ traces targetValue finalMemory,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.executing f.callee.lowered.function
                    (Clight.Statement.sourceSeq (f.placement continuation).bodyStatements)
                    continuation targetLocals targetTemps targetMemory)
                  traces (.returning targetValue continuation.callContinuation finalMemory) ∧
                ∃ finalAllocation,
                  rootAllocation.Extends finalAllocation ∧
                    AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                      finalState finalMemory ∧
                    finalAllocation.ValueRelation result targetValue)
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    (argumentArray : Array (Arg .impure)) (resultId : FVarId) :
    SelfTailRestart none (f.primitivesWith calls) projectionIds targetLocals rootAllocation
      (f.placement continuation) argumentArray resultId :=
  f.restart (frame := none)
    (fun name arguments state finalState result call same continuation targetLocals targetTemps
        allocation rootAllocation targetMemory entryState bound relation reads localEntry typed
        extension _ _ =>
      let ⟨traces, targetValue, finalMemory, steps, rest⟩ :=
        runs name arguments state finalState result call same continuation targetLocals
          targetTemps allocation rootAllocation targetMemory entryState bound relation reads
          localEntry typed extension
      ⟨traces, targetValue, finalMemory, steps, rest, trivial, trivial⟩)
    argumentArray resultId

/-- The unframed statement of `SelfTailCallee.startRuns`, proved by
`SelfTailCallee.startRuns` at `none` over the module `[f.callee.declaration]`. -/
example (f : SelfTailFunction program runtime)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call : f.closedPrimitives.call name arguments state finalState result) :
    name = f.callee.declaration.name →
    ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (allocation rootAllocation : BlockAllocation) (targetMemory : Memory.State)
      (entryState : CertiLean.Runtime.State),
      bindParams (CertiLean.Runtime.model f.basePrimitives)
          f.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
        allocation entryState targetMemory →
      ScopedCapturedReadBoundary program runtime f.callee.directContext
        (Scope.empty.addParams
          (f.callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid))
        f.startState targetLocals targetTemps allocation targetMemory entryState →
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        f.callee.directContext f.callee.lowered.function f.startState targetLocals →
      SourceStateTyped f.callee.directContext entryState →
      rootAllocation.Extends allocation →
      ∃ traces targetValue finalMemory,
        ClightSemantics.Steps (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            (.executing f.callee.lowered.function
              (Clight.Statement.sourceSeq (f.placement continuation).bodyStatements)
              continuation targetLocals targetTemps targetMemory)
            traces (.returning targetValue continuation.callContinuation finalMemory) ∧
          ∃ finalAllocation,
            rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                finalState finalMemory ∧
              finalAllocation.ValueRelation result targetValue := by
  intro same continuation targetLocals targetTemps allocation rootAllocation targetMemory
    entryState bound relation reads localEntry typed extension
  obtain ⟨traces, targetValue, finalMemory, steps, rest, -⟩ :=
    f.startRuns (frame := none) (primitives := f.basePrimitives) (projectionIds := projectionIds)
      (P := [f.callee.declaration]) (fun restart => f.body restart)
      (fun _ _ _ _ primitive => f.notPrimitive (Source.Model.Prim.mem_primNames primitive))
      (fun _ member _ => List.mem_singleton.mp member) call same continuation targetLocals
      targetTemps allocation rootAllocation targetMemory entryState bound relation reads localEntry
      typed extension trivial trivial
  exact ⟨traces, targetValue, finalMemory, steps, rest⟩

/-- The statement of the retired `SelfTailFunction.framedRestart`, proved by
`SelfTailCallee.restart` at the root frame `⟨reserved, rootMemory, f.callee.declaration.type⟩`
for a function with no `void` parameter (`nonvoid`), which the retired statement assumed. -/
example (f : SelfTailFunction program runtime)
    (nonvoid : ∀ parameter ∈ f.callee.declaration.params.toList, parameter.type.isVoid = false)
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    (runs :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result →
          name = f.callee.declaration.name →
          ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
            (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
            (targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
            (allocation rootAllocation : BlockAllocation) (targetMemory : Memory.State)
            (entryState : CertiLean.Runtime.State) (reserved : Block → Prop)
            (rootMemory : Memory.State),
            bindParams (CertiLean.Runtime.model primitives)
                f.callee.declaration.params.toList arguments (Source.Model.enter state) =
              some entryState →
            GeneratedFunctionStateRelation projectionIds program.composites targetLocals
              allocation entryState targetMemory →
            ScopedCapturedReadBoundary program runtime f.callee.directContext
              (Scope.empty.addParams f.callee.declaration.params.toList) f.startState targetLocals
              targetTemps allocation targetMemory entryState →
            JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
              f.callee.directContext f.callee.lowered.function f.startState targetLocals →
            SourceStateTyped f.callee.directContext entryState →
            rootAllocation.Extends allocation →
            (∀ block, reserved block → rootMemory.validBlock block) →
            rootAllocation.embedding.Avoids reserved →
            rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat →
            (∀ {identifier block type},
              targetLocals identifier = some (block, type) → ¬ reserved block) →
            rootMemory.PreservesReservedBlocks reserved targetMemory →
            ∃ traces targetValue finalMemory,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.executing f.callee.lowered.function
                    (Clight.Statement.sourceSeq (f.placement continuation).bodyStatements)
                    continuation targetLocals targetTemps targetMemory)
                  traces (.returning targetValue continuation.callContinuation finalMemory) ∧
                (∃ finalAllocation,
                  rootAllocation.Extends finalAllocation ∧
                    AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                      finalState finalMemory ∧
                    finalAllocation.ValueRelation result targetValue) ∧
                rootMemory.PreservesReservedBlocks reserved finalMemory ∧
                GeneratedValueType result f.callee.declaration.type)
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    (argumentArray : Array (Arg .impure)) (resultId : FVarId) :
    SelfTailRestart (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
      { primitives with call := calls } projectionIds targetLocals rootAllocation
      (f.placement continuation) argumentArray resultId :=
  f.restart (frame := some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
    (fun name arguments state finalState result call same continuation targetLocals targetTemps
        allocation rootAllocation targetMemory entryState bound relation reads localEntry typed
        extension premises preserved =>
      runs name arguments state finalState result call same continuation targetLocals targetTemps
        allocation rootAllocation targetMemory entryState reserved rootMemory bound relation
        (by rwa [filter_nonvoid_of_nonvoid nonvoid] at reads) localEntry typed extension
        premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 preserved)
    argumentArray resultId

/-- The statement of the retired `SelfTailFunction.framedStartRuns`, proved by
`SelfTailCallee.startRuns` at the root frame `⟨reserved, rootMemory, f.callee.declaration.type⟩`
of the call, from the retired framed body, for a function with no `void` parameter (`nonvoid`),
which the retired statement assumed. -/
example (f : SelfTailFunction program runtime)
    (nonvoid : ∀ parameter ∈ f.callee.declaration.params.toList, parameter.type.isVoid = false)
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    (framedBody :
      ∀ {projectionIds : ProjectionHeaderClight.Identifiers}
        {calls : Source.CallRel (CertiLean.Runtime.model primitives)}
        {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
        {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := calls })},
        (∀ argumentArray resultId,
          SelfTailRestart (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
            { primitives with call := calls } projectionIds targetLocals rootAllocation
            (f.placement continuation) argumentArray resultId) →
        FramedLocatedRecursive program runtime { primitives with call := calls } projectionIds
          f.callee.directContext f.callee.lowered continuation continuation targetLocals
          rootAllocation reserved rootMemory f.callee.declaration.type JoinEnv.empty sourceResult f.callee.code)
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (unique : ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (closed :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) :
    name = f.callee.declaration.name →
    ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (allocation rootAllocation : BlockAllocation) (targetMemory : Memory.State)
      (entryState : CertiLean.Runtime.State) (reserved : Block → Prop)
      (rootMemory : Memory.State),
      bindParams (CertiLean.Runtime.model primitives)
          f.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
        allocation entryState targetMemory →
      ScopedCapturedReadBoundary program runtime f.callee.directContext
        (Scope.empty.addParams f.callee.declaration.params.toList) f.startState targetLocals
        targetTemps allocation targetMemory entryState →
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        f.callee.directContext f.callee.lowered.function f.startState targetLocals →
      SourceStateTyped f.callee.directContext entryState →
      rootAllocation.Extends allocation →
      (∀ block, reserved block → rootMemory.validBlock block) →
      rootAllocation.embedding.Avoids reserved →
      rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat →
      (∀ {identifier block type},
        targetLocals identifier = some (block, type) → ¬ reserved block) →
      rootMemory.PreservesReservedBlocks reserved targetMemory →
      ∃ traces targetValue finalMemory,
        ClightSemantics.Steps (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            (.executing f.callee.lowered.function
              (Clight.Statement.sourceSeq (f.placement continuation).bodyStatements)
              continuation targetLocals targetTemps targetMemory)
            traces (.returning targetValue continuation.callContinuation finalMemory) ∧
          (∃ finalAllocation,
            rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                finalState finalMemory ∧
              finalAllocation.ValueRelation result targetValue) ∧
          rootMemory.PreservesReservedBlocks reserved finalMemory ∧
          GeneratedValueType result f.callee.declaration.type := by
  intro same continuation targetLocals targetTemps allocation rootAllocation targetMemory
    entryState reserved rootMemory bound relation reads localEntry typed extension valid avoids
    below unreserved preserved
  exact
    f.startRuns (frame := some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
      (fun restart => framedBody fun argumentArray resultId => restart argumentArray resultId)
      primitiveCalls unique closed same continuation targetLocals targetTemps allocation
      rootAllocation targetMemory entryState bound relation
      (by rwa [filter_nonvoid_of_nonvoid nonvoid]) localEntry typed extension
      ⟨valid, avoids, below, unreserved⟩ preserved

end SelfTailFunction

end CertiLean.CompCert.V318.Concrete.Runtime

/-! ## The retired framed bodies of `toneOf` and `flipLoop`

`ToneOf.recursive` and `FlipLoop.bodyRecursive` are at every root frame, with the readiness
of the returned local at that frame. The retired unframed statements and the retired framed
`ToneOf.framedRecursive` and `FlipLoop.framedBodyRecursive` are the `example`s below, the framed
restart `FramedSelfTailRestart` written as `SelfTailRestart` at the root frame
`⟨reserved, rootMemory, declaration.type⟩`.
-/

namespace CertiLean.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The retired statement of `ToneOf.recursive`, proved by `recursive` at the root frame
`none`. -/
example
    {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (calls : CallsRefine checked runtime projectionIds [internalToneDeclaration] functions
      primitives.call)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    (entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime))
    (rootAllocation : BlockAllocation)
    (sourceResult : ExecResult (CertiLean.Runtime.model primitives)) :
    LocatedRecursive checked runtime primitives projectionIds toneOfContext
      toneOfLowered continuation continuation entryLocals rootAllocation JoinEnv.empty
      sourceResult code :=
  recursive (frame := none) calls continuation entryLocals rootAllocation sourceResult trivial

/--
The statement of the retired `ToneOf.framedRecursive`, proved by `recursive` at the root
frame `⟨reserved, rootMemory, internalToneOfDeclaration.type⟩`. The framed recursive body
simulation of `toneOf`'s body (`FramedLocatedRecursive`): the framed call step of `toneCall`
followed by the framed `return`, for every set `reserved` of blocks and root memory.
-/
example
    {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (calls : CallsRefine checked runtime projectionIds [internalToneDeclaration] functions
      primitives.call)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    (entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime))
    (rootAllocation : BlockAllocation)
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (sourceResult : ExecResult (CertiLean.Runtime.model primitives)) :
    FramedLocatedRecursive checked runtime primitives projectionIds toneOfContext
      toneOfLowered continuation continuation entryLocals rootAllocation reserved rootMemory
      internalToneOfDeclaration.type JoinEnv.empty sourceResult code :=
  recursive (frame := some ⟨reserved, rootMemory, internalToneOfDeclaration.type⟩) calls
    continuation entryLocals rootAllocation sourceResult
    (functionSectionCertificate.codeReturnTypesReady declaration_mem
      value_eq).letDecl_next.returned

end CertiLean.EndToEnd.ToneOf

namespace CertiLean.EndToEnd.FlipLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The retired statement of `FlipLoop.bodyRecursive`, proved by `bodyRecursive` at the root
frame `none`. -/
example
    {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {root : Option LexicalRoot}
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (restart :
      SelfTailRestart none primitives projectionIds targetLocals rootAllocation
        (placement executionContinuation) site.argumentArray (uniqFVarId 4)) :
    LocatedRecursive checked runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult code [] root :=
  bodyRecursive (frame := none) literalRefinement trivial restart

/--
The statement of the retired `FlipLoop.framedBodyRecursive`, proved by `bodyRecursive` at
the root frame `⟨reserved, rootMemory, declaration.type⟩`. The framed body of `flipLoop`, at
every root, under every continuation: every return state of the simulation preserves the
`reserved` blocks of `rootMemory` and every returned value has the generated type of `flipLoop`'s
result type.
-/
example
    {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (restart :
      SelfTailRestart (some ⟨reserved, rootMemory, declaration.type⟩) primitives projectionIds
        targetLocals rootAllocation (placement executionContinuation) site.argumentArray
        (uniqFVarId 4)) :
    FramedLocatedRecursive checked runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory declaration.type sourceJoins sourceResult code :=
  bodyRecursive literalRefinement x_returnReady restart

end CertiLean.EndToEnd.FlipLoop
