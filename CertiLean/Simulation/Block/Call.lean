/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Block.Let
public import CertiLean.Simulation.Block.Store

/-!
# Basic-block simulations of runtime calls

Recursive simulation steps for the impure LCNF instructions whose emitted C calls the
runtime. Erased values and zero-payload constructors become `lean_box` calls, and
reference constructors become `lean_alloc_ctor` followed by their field setters, either
through a statement-prefix certificate or through one
`ReferenceConstructorCallExecution` for the whole call sequence.

The terminal
`lean_internal_panic_unreachable` call (`unreachableExternalCall`) executes only up to
the Clight state that calls that noreturn external function. `returnSimulation`
handles the return instruction, preserving the cross-language value
relation.
-/

@[expose] public section

namespace CertiLean.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

open CertiLean.CompCert.V318

/--
Constructor-complete recursive simulation for erased values. The
source `EvalLet.erased` step is pure, while the emitted C obtains the canonical
zero object through `lean_box(0)` and stores that call result.
-/
def BasicBlockSimulation.erasedExternalCall
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState leftLoweringState
      functionLoweringState argumentLoweringState
      middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory callMemory finalMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {supported : Correspondence.SupportedType}
    {surfaceZero : Surface.Expr}
    {clightLeft clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {result : Clight.Ident}
    {argumentTypes : List Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue resultValue converted : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (hdeclarationType :
      declaration.type = supported.expr)
    (hdeclarationValue :
      declaration.value = .erased)
    (hsurfaceZero :
      Direct.natLiteral directContext 0 = .ok surfaceZero)
    (hlowerLeft :
      (ToClight.lowerLValue clightContext
        (.local (Direct.binderName declaration.binderName)
          supported.surface)).run initialLoweringState =
        .ok
          (([], .variable clightLeft), leftLoweringState))
    (hlowerFunction :
      (ToClight.lowerExpr clightContext
        (Direct.runtimeFunctionWithPrototype
          "lean_box" .leanObjectPointer
          Direct.boxParameterTypes)).run leftLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (hlowerArguments :
      (ToClight.lowerExprList clightContext [surfaceZero]).run
          functionLoweringState =
        .ok
          (([], clightArguments), argumentLoweringState))
    (hlowerResult :
      ToClight.ofType clightContext .leanObjectPointer =
        .ok clightResult)
    (hfresh :
      (ToClight.freshTemporary clightContext clightResult).run
          argumentLoweringState =
        .ok (result, middleLoweringState))
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals (targetTemps.set result resultValue) finalMemory
        sourceJoins
        (rt.write sourceState declaration.fvarId rt.erased)
        next sourceResult)
    (hclassify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, clightResult, convention))
    (hevalFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightFunction functionValue)
    (hevalArguments :
      ClightSemantics.EvalExprList model targetLocals targetTemps
        targetMemory clightArguments argumentTypes argumentValues)
    (hfind :
      model.findFunction functionValue =
        some
          (.external external argumentTypes clightResult convention))
    (hexternal :
      model.externalCall external argumentValues targetMemory
        trace resultValue callMemory)
    (hlvalue :
      ClightSemantics.EvalLValue model targetLocals
        (targetTemps.set result resultValue)
        callMemory clightLeft block offset bitfield)
    (hcast :
      model.cast resultValue clightResult clightLeft.typeOf
          callMemory =
        some converted)
    (hassign :
      model.assign clightLeft.typeOf callMemory
        block offset bitfield converted finalMemory)
    (hsuffix :
      Clight.Statement.sourceSeq simulation.clightStatements ≠
        .skip) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.let declaration next) sourceResult :=
  BasicBlockSimulation.ordinaryLetExternalCallVariableAssignment
    (by
      cases next <;>
        simp [Direct.isTailCall, hdeclarationValue])
    (by
      have htype :
          Direct.ofImpureType declaration.type =
            .ok supported.surface := by
        simpa only [hdeclarationType] using
          supported.ofImpureType_eq_ok
      simpa only [Direct.boxCall,
        Direct.runtimeCallWithPrototype] using
        emitLet_erased_assignment hdeclarationValue htype
          hsurfaceZero)
    (by
      simp [Surface.CType.leanObjectPointer])
    hlowerLeft
    hlowerFunction
    hlowerArguments
    hlowerResult
    hfresh
    (by
      rw [hdeclarationValue]
      exact .erased)
    simulation
    hclassify
    hevalFunction
    hevalArguments
    hfind
    hexternal
    hlvalue
    hcast
    hassign
    hsuffix

/--
Constructor-complete recursive simulation for the zero-payload constructor
branch. This is the branch that emits `lean_box(tag)` instead of
allocating a constructor object and filling its fields.
-/
def BasicBlockSimulation.scalarConstructorExternalCall
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState leftLoweringState
      functionLoweringState argumentLoweringState
      middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory callMemory finalMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : rt.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {sourceArguments : List rt.Value}
    {supported : Correspondence.SupportedType}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {surfaceArguments : List Surface.Expr}
    {surfaceTag : Surface.Expr}
    {clightLeft clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {result : Clight.Ident}
    {argumentTypes : List Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue resultValue converted : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (hdeclarationType :
      declaration.type = supported.expr)
    (hdeclarationValue :
      declaration.value = .ctor info arguments)
    (hsurfaceArguments :
      Direct.emitArgs directContext arguments =
        .ok surfaceArguments)
    (hscalar :
      info.size = 0 && info.usize = 0 && info.ssize = 0)
    (hsurfaceTag :
      Direct.natLiteral directContext info.cidx =
        .ok surfaceTag)
    (hsourceArguments :
      EvalArgs rt sourceState arguments.toList sourceArguments)
    (hallocation :
      rt.allocCtor info sourceArguments sourceState evaluatedState
        sourceValue)
    (hlowerLeft :
      (ToClight.lowerLValue clightContext
        (.local (Direct.binderName declaration.binderName)
          supported.surface)).run initialLoweringState =
        .ok
          (([], .variable clightLeft), leftLoweringState))
    (hlowerFunction :
      (ToClight.lowerExpr clightContext
        (Direct.runtimeFunctionWithPrototype
          "lean_box" .leanObjectPointer
          Direct.boxParameterTypes)).run leftLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (hlowerArguments :
      (ToClight.lowerExprList clightContext [surfaceTag]).run
          functionLoweringState =
        .ok
          (([], clightArguments), argumentLoweringState))
    (hlowerResult :
      ToClight.ofType clightContext .leanObjectPointer =
        .ok clightResult)
    (hfresh :
      (ToClight.freshTemporary clightContext clightResult).run
          argumentLoweringState =
        .ok (result, middleLoweringState))
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals (targetTemps.set result resultValue) finalMemory
        sourceJoins
        (rt.write evaluatedState declaration.fvarId sourceValue)
        next sourceResult)
    (hclassify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, clightResult, convention))
    (hevalFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightFunction functionValue)
    (hevalArguments :
      ClightSemantics.EvalExprList model targetLocals targetTemps
        targetMemory clightArguments argumentTypes argumentValues)
    (hfind :
      model.findFunction functionValue =
        some
          (.external external argumentTypes clightResult convention))
    (hexternal :
      model.externalCall external argumentValues targetMemory
        trace resultValue callMemory)
    (hlvalue :
      ClightSemantics.EvalLValue model targetLocals
        (targetTemps.set result resultValue)
        callMemory clightLeft block offset bitfield)
    (hcast :
      model.cast resultValue clightResult clightLeft.typeOf
          callMemory =
        some converted)
    (hassign :
      model.assign clightLeft.typeOf callMemory
        block offset bitfield converted finalMemory)
    (hsuffix :
      Clight.Statement.sourceSeq simulation.clightStatements ≠
        .skip) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.let declaration next) sourceResult :=
  BasicBlockSimulation.ordinaryLetExternalCallVariableAssignment
    (by
      cases next <;>
        simp [Direct.isTailCall, hdeclarationValue])
    (by
      have htype :
          Direct.ofImpureType declaration.type =
            .ok supported.surface := by
        simpa only [hdeclarationType] using
          supported.ofImpureType_eq_ok
      simpa only [Direct.boxCall,
        Direct.runtimeCallWithPrototype] using
        emitLet_scalarCtor_assignment hdeclarationValue htype
          hsurfaceArguments hscalar hsurfaceTag)
    (by
      simp [Surface.CType.leanObjectPointer])
    hlowerLeft
    hlowerFunction
    hlowerArguments
    hlowerResult
    hfresh
    (by
      rw [hdeclarationValue]
      exact .constructor hsourceArguments hallocation)
    simulation
    hclassify
    hevalFunction
    hevalArguments
    hfind
    hexternal
    hlvalue
    hcast
    hassign
    hsuffix

/--
Constructor-complete recursive simulation for the reference constructor
branch. The source performs one `EvalLet.constructor` step, while
`emitLet` generates the allocation assignment followed by every constructor
field setter. The target prefix certificate therefore covers the exact
lowered multi-statement list and hands its resulting state to the recursively
verified suffix.
-/
def BasicBlockSimulation.referenceConstructor
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals targetLocals' :
      ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : rt.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {sourceArguments : List rt.Value}
    {supported : Correspondence.SupportedType}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {surfaceArguments : List Surface.Expr}
    {surfaceAllocation : Surface.Expr}
    {surfaceSetters : List Surface.Statement}
    {clightPrefix : List Clight.Statement}
    {prefixTraces : List model.Trace}
    (hdeclarationType :
      declaration.type = supported.expr)
    (hdeclarationValue :
      declaration.value = .ctor info arguments)
    (hsurfaceArguments :
      Direct.emitArgs directContext arguments =
        .ok surfaceArguments)
    (hreference :
      ¬ (info.size = 0 && info.usize = 0 && info.ssize = 0))
    (hsurfaceAllocation :
      Direct.ctorAllocation directContext info =
        .ok surfaceAllocation)
    (hsurfaceSetters :
      Direct.ctorSetStatements directContext
        (.local (Direct.binderName declaration.binderName)
          supported.surface)
        surfaceArguments = .ok surfaceSetters)
    (hsourceArguments :
      EvalArgs rt sourceState arguments.toList sourceArguments)
    (hallocation :
      rt.allocCtor info sourceArguments sourceState evaluatedState
        sourceValue)
    (hlowering :
      (ToClight.lowerStatements clightContext
        (.assign
          (.local (Direct.binderName declaration.binderName)
            supported.surface)
          surfaceAllocation :: surfaceSetters)).run
          initialLoweringState =
        .ok (clightPrefix, middleLoweringState))
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals' targetTemps' targetMemory'
        sourceJoins
        (rt.write evaluatedState declaration.fvarId sourceValue)
        next sourceResult)
    (hprefix :
      ClightSemantics.Steps model functionEntry
        (.executing function
          (Clight.Statement.sourceSeq
            (clightPrefix ++ simulation.clightStatements))
          continuation targetLocals targetTemps targetMemory)
        prefixTraces
        (.executing function
          (Clight.Statement.sourceSeq simulation.clightStatements)
          continuation targetLocals' targetTemps' targetMemory')) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.let declaration next) sourceResult :=
  BasicBlockSimulation.ordinaryLet (prefixTraces := prefixTraces)
    (by
      cases next <;>
        simp [Direct.isTailCall, hdeclarationValue])
    (by
      have htype :
          Direct.ofImpureType declaration.type =
            .ok supported.surface := by
        simpa only [hdeclarationType] using
          supported.ofImpureType_eq_ok
      exact emitLet_referenceCtor_statements
        hdeclarationValue htype hsurfaceArguments hreference
        hsurfaceAllocation hsurfaceSetters)
    hlowering
    (by
      rw [hdeclarationValue]
      exact .constructor hsourceArguments hallocation)
    simulation
    (by
      simpa only [List.append_nil] using hprefix)

/--
Reference-constructor simulation driven by a structured statement-prefix
certificate. Such a certificate is assembled with
`StatementPrefixExecution.prependExternalCallAssignment` for the allocation
and `StatementPrefixExecution.prependVoidExternalCall` for each generated
field setter.
-/
def BasicBlockSimulation.referenceConstructorFromPrefix
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals targetLocals' :
      ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : rt.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {sourceArguments : List rt.Value}
    {supported : Correspondence.SupportedType}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {surfaceArguments : List Surface.Expr}
    {surfaceAllocation : Surface.Expr}
    {surfaceSetters : List Surface.Statement}
    (hdeclarationType :
      declaration.type = supported.expr)
    (hdeclarationValue :
      declaration.value = .ctor info arguments)
    (hsurfaceArguments :
      Direct.emitArgs directContext arguments =
        .ok surfaceArguments)
    (hreference :
      ¬ (info.size = 0 && info.usize = 0 && info.ssize = 0))
    (hsurfaceAllocation :
      Direct.ctorAllocation directContext info =
        .ok surfaceAllocation)
    (hsurfaceSetters :
      Direct.ctorSetStatements directContext
        (.local (Direct.binderName declaration.binderName)
          supported.surface)
        surfaceArguments = .ok surfaceSetters)
    (hsourceArguments :
      EvalArgs rt sourceState arguments.toList sourceArguments)
    (hallocation :
      rt.allocCtor info sourceArguments sourceState evaluatedState
        sourceValue)
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals' targetTemps' targetMemory'
        sourceJoins
        (rt.write evaluatedState declaration.fvarId sourceValue)
        next sourceResult)
    (certificate :
      StatementPrefixExecution model clightContext
        initialLoweringState middleLoweringState
        functionEntry function continuation
        targetLocals targetTemps targetMemory
        targetLocals' targetTemps' targetMemory'
        (.assign
          (.local (Direct.binderName declaration.binderName)
            supported.surface)
          surfaceAllocation :: surfaceSetters)
        simulation.clightStatements) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.let declaration next) sourceResult := by
  exact BasicBlockSimulation.referenceConstructor
    hdeclarationType hdeclarationValue hsurfaceArguments hreference
    hsurfaceAllocation hsurfaceSetters hsourceArguments hallocation
    certificate.lowering simulation certificate.execution

/--
Reference-constructor simulation with the allocation statement discharged as
the actual `lean_alloc_ctor` external call. The remaining certificate starts
exactly at the generated setter list, after the allocation result has been
stored in the constructor local.
-/
def BasicBlockSimulation.referenceConstructorExternalAllocation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState leftLoweringState
      functionLoweringState argumentLoweringState
      setterLoweringState middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals targetLocals' :
      ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {targetMemory callMemory allocationMemory targetMemory' :
      model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : rt.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {sourceArguments : List rt.Value}
    {supported : Correspondence.SupportedType}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {surfaceArguments : List Surface.Expr}
    {surfaceTag surfaceSize surfaceScalarSize : Surface.Expr}
    {surfaceSetters : List Surface.Statement}
    {clightLeft clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {result : Clight.Ident}
    {argumentTypes : List Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue resultValue converted : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (hdeclarationType :
      declaration.type = supported.expr)
    (hdeclarationValue :
      declaration.value = .ctor info arguments)
    (hsurfaceArguments :
      Direct.emitArgs directContext arguments =
        .ok surfaceArguments)
    (hreference :
      ¬ (info.size = 0 && info.usize = 0 && info.ssize = 0))
    (hsurfaceTag :
      Direct.natLiteral directContext info.cidx =
        .ok surfaceTag)
    (hsurfaceSize :
      Direct.natLiteral directContext info.size =
        .ok surfaceSize)
    (hsurfaceScalarSize :
      Direct.scalarSizeExpression directContext info.usize info.ssize =
        .ok surfaceScalarSize)
    (hsurfaceSetters :
      Direct.ctorSetStatements directContext
        (.local (Direct.binderName declaration.binderName)
          supported.surface)
        surfaceArguments = .ok surfaceSetters)
    (hsourceArguments :
      EvalArgs rt sourceState arguments.toList sourceArguments)
    (hallocation :
      rt.allocCtor info sourceArguments sourceState evaluatedState
        sourceValue)
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals' targetTemps' targetMemory'
        sourceJoins
        (rt.write evaluatedState declaration.fvarId sourceValue)
        next sourceResult)
    (setterCertificate :
      StatementPrefixExecution model clightContext
        setterLoweringState middleLoweringState
        functionEntry function continuation
        targetLocals (targetTemps.set result resultValue)
        allocationMemory targetLocals' targetTemps' targetMemory'
        surfaceSetters simulation.clightStatements)
    (hlowerLeft :
      (ToClight.lowerLValue clightContext
        (.local (Direct.binderName declaration.binderName)
          supported.surface)).run initialLoweringState =
        .ok
          (([], .variable clightLeft), leftLoweringState))
    (hlowerFunction :
      (ToClight.lowerExpr clightContext
        (Direct.runtimeFunctionWithPrototype
          "lean_alloc_ctor" .leanObjectPointer
          Direct.allocCtorParameterTypes)).run
          leftLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (hlowerArguments :
      (ToClight.lowerExprList clightContext
        [surfaceTag, surfaceSize, surfaceScalarSize]).run
          functionLoweringState =
        .ok
          (([], clightArguments), argumentLoweringState))
    (hlowerResult :
      ToClight.ofType clightContext .leanObjectPointer =
        .ok clightResult)
    (hfresh :
      (ToClight.freshTemporary clightContext clightResult).run
          argumentLoweringState =
        .ok (result, setterLoweringState))
    (hclassify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, clightResult, convention))
    (hevalFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightFunction functionValue)
    (hevalArguments :
      ClightSemantics.EvalExprList model targetLocals targetTemps
        targetMemory clightArguments argumentTypes argumentValues)
    (hfind :
      model.findFunction functionValue =
        some
          (.external external argumentTypes clightResult convention))
    (hexternal :
      model.externalCall external argumentValues targetMemory
        trace resultValue callMemory)
    (hlvalue :
      ClightSemantics.EvalLValue model targetLocals
        (targetTemps.set result resultValue)
        callMemory clightLeft block offset bitfield)
    (hcast :
      model.cast resultValue clightResult clightLeft.typeOf
          callMemory =
        some converted)
    (hassign :
      model.assign clightLeft.typeOf callMemory
        block offset bitfield converted allocationMemory)
    (htail :
      Clight.Statement.sourceSeq
        (setterCertificate.clightStatements ++
          simulation.clightStatements) ≠ .skip) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.let declaration next) sourceResult :=
  BasicBlockSimulation.referenceConstructorFromPrefix
    hdeclarationType hdeclarationValue hsurfaceArguments hreference
    (ctorAllocation_call hsurfaceTag hsurfaceSize hsurfaceScalarSize)
    hsurfaceSetters hsourceArguments hallocation simulation
    (StatementPrefixExecution.prependExternalCallAssignment
      setterCertificate
      (by
        simp [Surface.CType.leanObjectPointer])
      hlowerLeft hlowerFunction hlowerArguments hlowerResult hfresh
      hclassify hevalFunction hevalArguments hfind hexternal
      hlvalue hcast hassign htail)

/--
The complete checked target execution of the C calls emitted for one
reference constructor. Intermediate lowering states, temporary identifiers,
Clight values, and memories are existential data of the certificate rather
than independent arguments to the source-level simulation theorem.
-/
structure ReferenceConstructorCallExecution
    (model : ClightSemantics.Model)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialLoweringState finalLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (initialLocals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory)
    (finalLocals : ClightSemantics.LocalEnvironment model)
    (finalTemps : ClightSemantics.TempEnvironment model)
    (finalMemory : model.Memory)
    (surfaceTarget surfaceTag surfaceSize surfaceScalarSize :
      Surface.Expr)
    (surfaceArguments : List Surface.Expr)
    (clightSuffix : List Clight.Statement) : Type where
  leftLoweringState : ToClight.State
  functionLoweringState : ToClight.State
  argumentLoweringState : ToClight.State
  setterLoweringState : ToClight.State
  callMemory : model.Memory
  allocationMemory : model.Memory
  clightLeft : Clight.Expr
  clightFunction : Clight.Expr
  clightArguments : List Clight.Expr
  clightResult : Clight.CType
  result : Clight.Ident
  argumentTypes : List Clight.CType
  convention : Clight.CallingConvention
  external : Clight.ExternalFunction
  functionValue : model.Value
  resultValue : model.Value
  converted : model.Value
  argumentValues : List model.Value
  trace : model.Trace
  block : model.Block
  offset : model.Offset
  bitfield : model.Bitfield
  setterExecution :
    ConstructorSetterExecution model directContext clightContext
      setterLoweringState finalLoweringState
      functionEntry function continuation
      initialLocals (initialTemps.set result resultValue)
      allocationMemory finalLocals finalTemps finalMemory
      surfaceTarget surfaceArguments.zipIdx clightSuffix
  lowerLeft :
    (ToClight.lowerLValue clightContext surfaceTarget).run
        initialLoweringState =
      .ok
        (([], .variable clightLeft), leftLoweringState)
  lowerFunction :
    (ToClight.lowerExpr clightContext
      (Direct.runtimeFunctionWithPrototype
        "lean_alloc_ctor" .leanObjectPointer
        Direct.allocCtorParameterTypes)).run
        leftLoweringState =
      .ok
        ({ setup := [], value := clightFunction },
          functionLoweringState)
  lowerArguments :
    (ToClight.lowerExprList clightContext
      [surfaceTag, surfaceSize, surfaceScalarSize]).run
        functionLoweringState =
      .ok
        (([], clightArguments), argumentLoweringState)
  lowerResult :
    ToClight.ofType clightContext .leanObjectPointer =
      .ok clightResult
  fresh :
    (ToClight.freshTemporary clightContext clightResult).run
        argumentLoweringState =
      .ok (result, setterLoweringState)
  classify :
    model.classifyFunction clightFunction.typeOf =
      some (argumentTypes, clightResult, convention)
  evalFunction :
    ClightSemantics.EvalExpr model initialLocals initialTemps
      initialMemory clightFunction functionValue
  evalArguments :
    ClightSemantics.EvalExprList model initialLocals initialTemps
      initialMemory clightArguments argumentTypes argumentValues
  findFunction :
    model.findFunction functionValue =
      some
        (.external external argumentTypes clightResult convention)
  externalCall :
    model.externalCall external argumentValues initialMemory
      trace resultValue callMemory
  evalLeft :
    ClightSemantics.EvalLValue model initialLocals
      (initialTemps.set result resultValue)
      callMemory clightLeft block offset bitfield
  cast :
    model.cast resultValue clightResult clightLeft.typeOf
        callMemory =
      some converted
  assign :
    model.assign clightLeft.typeOf callMemory
      block offset bitfield converted allocationMemory
  suffixNonempty :
    Clight.Statement.sourceSeq
      (setterExecution.statementPrefix.clightStatements ++
        clightSuffix) ≠ .skip

/--
Reference-constructor simulation whose target side is one indivisible
certificate for the actual allocation call and the exact
`surfaceArguments.zipIdx` setter sequence emitted by Lean.
-/
def BasicBlockSimulation.referenceConstructorExternalCalls
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals targetLocals' :
      ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : rt.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {sourceArguments : List rt.Value}
    {supported : Correspondence.SupportedType}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {surfaceArguments : List Surface.Expr}
    {surfaceTag surfaceSize surfaceScalarSize : Surface.Expr}
    (hdeclarationType :
      declaration.type = supported.expr)
    (hdeclarationValue :
      declaration.value = .ctor info arguments)
    (hsurfaceArguments :
      Direct.emitArgs directContext arguments =
        .ok surfaceArguments)
    (hreference :
      ¬ (info.size = 0 && info.usize = 0 && info.ssize = 0))
    (hsurfaceTag :
      Direct.natLiteral directContext info.cidx =
        .ok surfaceTag)
    (hsurfaceSize :
      Direct.natLiteral directContext info.size =
        .ok surfaceSize)
    (hsurfaceScalarSize :
      Direct.scalarSizeExpression directContext info.usize info.ssize =
        .ok surfaceScalarSize)
    (hsourceArguments :
      EvalArgs rt sourceState arguments.toList sourceArguments)
    (hallocation :
      rt.allocCtor info sourceArguments sourceState evaluatedState
        sourceValue)
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals' targetTemps' targetMemory'
        sourceJoins
        (rt.write evaluatedState declaration.fvarId sourceValue)
        next sourceResult)
    (targetExecution :
      ReferenceConstructorCallExecution model directContext
        clightContext initialLoweringState middleLoweringState
        functionEntry function continuation
        targetLocals targetTemps targetMemory
        targetLocals' targetTemps' targetMemory'
        (.local (Direct.binderName declaration.binderName)
          supported.surface)
        surfaceTag surfaceSize surfaceScalarSize surfaceArguments
        simulation.clightStatements) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.let declaration next) sourceResult :=
  BasicBlockSimulation.referenceConstructorExternalAllocation
    hdeclarationType hdeclarationValue hsurfaceArguments hreference
    hsurfaceTag hsurfaceSize hsurfaceScalarSize
    targetExecution.setterExecution.ctorSetStatements
    hsourceArguments hallocation simulation
    targetExecution.setterExecution.statementPrefix
    targetExecution.lowerLeft targetExecution.lowerFunction
    targetExecution.lowerArguments targetExecution.lowerResult
    targetExecution.fresh targetExecution.classify
    targetExecution.evalFunction targetExecution.evalArguments
    targetExecution.findFunction targetExecution.externalCall
    targetExecution.evalLeft targetExecution.cast
    targetExecution.assign targetExecution.suffixNonempty

/--
Terminal unreachable instruction. Lean emits exactly one
`lean_internal_panic_unreachable` call; this certificate lowers that call and
executes the emitted block up to the Clight state that calls the external
function, with no recursively verified suffix. The runtime function is
noreturn, so the target state is the call itself and nothing is assumed about
its return.
-/
def BasicBlockSimulation.unreachableExternalCall
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialLoweringState functionLoweringState
      finalLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (type : Lean.Expr)
    (clightFunction : Clight.Expr)
    (clightArguments : List Clight.Expr)
    (argumentTypes : List Clight.CType)
    (resultType : Clight.CType)
    (convention : Clight.CallingConvention)
    (external : Clight.ExternalFunction)
    (functionValue : model.Value)
    (argumentValues : List model.Value)
    (hlowerFunction :
      (ToClight.lowerExpr clightContext
        (Direct.runtimeFunction
          "lean_internal_panic_unreachable" .void [])).run
          initialLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (hlowerArguments :
      (ToClight.lowerExprList clightContext []).run
          functionLoweringState =
        .ok (([], clightArguments), finalLoweringState))
    (hclassify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, resultType, convention))
    (hevalFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightFunction functionValue)
    (hevalArguments :
      ClightSemantics.EvalExprList model targetLocals targetTemps
        targetMemory clightArguments argumentTypes argumentValues)
    (hfind :
      model.findFunction functionValue =
        some
          (.external external argumentTypes resultType convention))
    (hresult :
      resultRelation (.unreachable sourceState)
        (.calling (.external external argumentTypes resultType convention)
          argumentValues
          (.call none function targetLocals targetTemps continuation)
          targetMemory)) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.unreach type)
      (.unreachable sourceState) where
  surfaceStatements :=
    [.expression
      (Direct.runtimeCall
        "lean_internal_panic_unreachable" .void [])]
  clightStatements :=
    [.sequence .skip
      (.call none clightFunction clightArguments)]
  finalLoweringState :=
    finalLoweringState
  traces :=
    [model.emptyTrace, model.emptyTrace, model.emptyTrace]
  targetState :=
    .calling (.external external argumentTypes resultType convention)
      argumentValues
      (.call none function targetLocals targetTemps continuation)
      targetMemory
  emission := by
    simp only [Direct.emitBasicBlock]
    rfl
  lowering :=
    lower_single_void_call clightContext
      initialLoweringState functionLoweringState finalLoweringState
      (Direct.runtimeFunction
        "lean_internal_panic_unreachable" .void [])
      [] clightFunction clightArguments
      hlowerFunction hlowerArguments
  sourceExecution :=
    .unreachable
  targetExecution :=
    .cons .sequence
      (.cons .skipSequence
        (.cons (.call hclassify hevalFunction hevalArguments hfind rfl)
          (.refl _)))
  resultRelated :=
    hresult

/-- The basic-block simulation of `return x`: the emitter's `return x;` of the local `x`, lowered
to `skip; return x`, evaluates `x`, casts it to the function's return type and frees the locals,
ending in a state that `resultRelation` relates to the source return of the value of `x`. -/
def returnSimulation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (binding : ToClight.LocalBinding)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (clightTail : List Clight.Statement := [])
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory targetMemory' : model.Memory)
    (fvarId : FVarId)
    (sourceName : String)
    (sourceType : Surface.CType)
    (sourceValue : rt.Value)
    (expressionValue targetValue : model.Value)
    (hsource :
      rt.read sourceState fvarId = some sourceValue)
    (hemitterLocal :
      directContext.local fvarId =
        .ok (.local sourceName sourceType))
    (hloweringLocal :
      ToClight.findLocal? sourceName loweringState.locals =
        some binding)
    (heval :
      ClightSemantics.EvalExpr model
        targetLocals targetTemps targetMemory
        (ToClight.decayArray (ToClight.localExpr binding))
        expressionValue)
    (hcast :
      model.cast expressionValue
          (ToClight.decayArray
            (ToClight.localExpr binding)).typeOf
          function.returnType targetMemory =
        some targetValue)
    (hfree :
      model.freeLocals
        (model.blocksOfLocals targetLocals)
        targetMemory targetMemory')
    (hresult :
      resultRelation
        (.returned sourceValue sourceState)
        (.returning targetValue
          continuation.callContinuation targetMemory')) :
    BasicBlockSimulation resultRelation
      directContext clightContext loweringState
      functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.return fvarId)
      (.returned sourceValue sourceState)
      clightTail where
  surfaceStatements :=
    [.return (some (.local sourceName sourceType))]
  clightStatements :=
    [.sequence .skip
      (.return
        (some
          (ToClight.decayArray
            (ToClight.localExpr binding))))]
  finalLoweringState := loweringState
  traces :=
    ClightSemantics.sourceSeqHeadTraces model clightTail
      [model.emptyTrace, model.emptyTrace, model.emptyTrace]
  targetState :=
    .returning targetValue
      continuation.callContinuation targetMemory'
  emission :=
    emit_return directContext fvarId _ hemitterLocal
  lowering :=
    lower_single_local_return clightContext loweringState binding
      sourceName sourceType hloweringLocal
  sourceExecution :=
    .return hsource
  targetExecution := by
    simpa only [List.singleton_append] using
      ClightSemantics.Steps.sourceSeq_head
        function
        (.sequence .skip
          (.return
            (some
              (ToClight.decayArray
                (ToClight.localExpr binding)))))
        clightTail continuation targetLocals targetTemps
        targetMemory
        [model.emptyTrace, model.emptyTrace, model.emptyTrace]
        (.returning targetValue
          continuation.callContinuation targetMemory')
        (by
          intro hequality
          cases hequality)
        (by
          simpa only [
            ClightSemantics.Continuation.callContinuation_afterSourceSeq]
            using
              ClightSemantics.Steps.sequence_skip_return_some
                function
                (ToClight.decayArray
                  (ToClight.localExpr binding))
                (ClightSemantics.Continuation.afterSourceSeq
                  clightTail continuation)
                targetLocals targetTemps
                targetMemory targetMemory' expressionValue targetValue
                heval hcast hfree)
  resultRelated := hresult

end CertiLean.EmitC.SemanticBridge
