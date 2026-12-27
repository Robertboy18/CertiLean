/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Block.Prefix
public import CertiLean.ToClight.Entry

import all CertiLean.Simulation.Block.Prefix

/-!
# Boxed-argument stores and constructor setters

Statement-prefix executions for two emitted statement sequences.
`BoxedArgumentListExecution` certifies a whole boxed-argument prefix: it is built store by store, every lowered store uses the same `_args` binding,
and it is packaged as execution of the output of `boxedArgumentDeclarations`.

For constructors, `StatementPrefixExecution.prependVoidExternalCall` and
`prependConstructorSetter` prepend void runtime calls, and
`ConstructorCorrespondence.emitCtorSetEntry` is one entry of the `List.mapM` in
`Direct.ctorSetStatements`
(`ctorSetStatements_eq_mapM`). `ConstructorSetterExecution` certifies exactly the
setters emitted for a list of indexed arguments, of any arity.
`prependExternalCallAssignment` prepends a non-void call assigned to a local, the form
used by `lean_alloc_ctor`.
-/

@[expose] public section

namespace CertiLean.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

open CertiLean.CompCert.V318

/--
Checked lowering and Clight execution of every declaration in a
boxed-argument prefix. Scalar stores preserve the local and temporary
environments while threading the memory produced by each assignment.
-/
structure BoxedArgumentListExecution
    (directContext : Direct.Context)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (initialLoweringState finalLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (entries : List (Param .impure × Nat))
    (surfaceStatements : List Surface.Statement)
    (clightSuffix : List Clight.Statement) : Type where
  statementPrefix :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      locals temps initialMemory
      locals temps finalMemory
      surfaceStatements clightSuffix
  entryLowering :
    BoxedArgumentListLowering directContext clightContext
      entries surfaceStatements initialLoweringState
      statementPrefix.clightStatements finalLoweringState

/-- The empty boxed-argument prefix execution: no entries and no statements, with unchanged lowering state and memory.
-/
def BoxedArgumentListExecution.nil
    {model : ClightSemantics.Model}
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightSuffix : List Clight.Statement) :
    BoxedArgumentListExecution directContext model clightContext
      loweringState loweringState functionEntry function continuation
      locals temps memory memory [] [] clightSuffix where
  statementPrefix :=
    StatementPrefixExecution.nil clightContext loweringState
      functionEntry function continuation locals temps memory
      clightSuffix
  entryLowering := .nil loweringState

/--
Prepend one boxed-argument store to an executed tail.
The semantic premises are precisely the four CompCert assignment premises.
-/
@[no_expose] def BoxedArgumentListExecution.cons
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState
      finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory middleMemory finalMemory : model.Memory}
    {entry : Param .impure × Nat}
    {entries : List (Param .impure × Nat)}
    {surfaceStatement : Surface.Statement}
    {surfaceStatements : List Surface.Statement}
    {clightLeft clightRight : Clight.Expr}
    {clightSuffix : List Clight.Statement}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    {rightValue converted : model.Value}
    (tail :
      BoxedArgumentListExecution directContext model clightContext
        middleLoweringState finalLoweringState
        functionEntry function continuation locals temps
        middleMemory finalMemory entries surfaceStatements
        clightSuffix)
    (head :
      BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialLoweringState
        middleLoweringState
        (.sequence .skip (.assign clightLeft clightRight)))
    (hlowering :
      (ToClight.lowerStatement clightContext
        surfaceStatement).run initialLoweringState =
        .ok
          (.sequence .skip (.assign clightLeft clightRight),
            middleLoweringState))
    (hlvalue :
      ClightSemantics.EvalLValue model locals temps initialMemory
        clightLeft block offset bitfield)
    (hrvalue :
      ClightSemantics.EvalExpr model locals temps initialMemory
        clightRight rightValue)
    (hcast :
      model.cast rightValue clightRight.typeOf
          clightLeft.typeOf initialMemory =
        some converted)
    (hassign :
      model.assign clightLeft.typeOf initialMemory
        block offset bitfield converted middleMemory)
    (htail :
      Clight.Statement.sourceSeq
        (tail.statementPrefix.clightStatements ++ clightSuffix) ≠
          .skip) :
    BoxedArgumentListExecution directContext model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation locals temps
      initialMemory finalMemory (entry :: entries)
      (surfaceStatement :: surfaceStatements) clightSuffix where
  statementPrefix :=
    StatementPrefixExecution.prependScalarStore tail.statementPrefix
      hlowering hlvalue hrvalue hcast hassign htail
  entryLowering := .cons head tail.entryLowering

/--
Package an executed prefix as execution of the declarations emitted by the
actual `boxedArgumentDeclarations` function.
-/
def BoxedArgumentListExecution.ofBoxedArgumentDeclarations
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {declaration : Decl .impure}
    {surfaceStatements : List Surface.Statement}
    {clightSuffix : List Clight.Statement}
    (hemission :
      Direct.boxedArgumentDeclarations directContext declaration =
        .ok surfaceStatements)
    (statementPrefix :
      StatementPrefixExecution model clightContext
        initialLoweringState finalLoweringState
        functionEntry function continuation
        locals temps initialMemory
        locals temps finalMemory
        surfaceStatements clightSuffix) :
    BoxedArgumentListExecution directContext model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation locals temps
      initialMemory finalMemory
      declaration.params.toList.zipIdx surfaceStatements
      clightSuffix where
  statementPrefix := statementPrefix
  entryLowering :=
    boxedArgumentDeclarations_lowering
      hemission statementPrefix.lowering

/--
Prepend the exact checked lowering and execution of a void-valued external
call to a certified statement prefix.
-/
@[no_expose] def StatementPrefixExecution.prependVoidExternalCall
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState functionLoweringState
      middleLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {finalLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {finalTemps : ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' finalMemory : model.Memory}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {surfaceStatements : List Surface.Statement}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightSuffix : List Clight.Statement}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue resultValue : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    (tail :
      StatementPrefixExecution model clightContext
        middleLoweringState finalLoweringState
        functionEntry function continuation
        targetLocals targetTemps targetMemory'
        finalLocals finalTemps finalMemory
        surfaceStatements clightSuffix)
    (hlowerFunction :
      (ToClight.lowerExpr clightContext surfaceFunction).run
          initialLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (hlowerArguments :
      (ToClight.lowerExprList clightContext surfaceArguments).run
          functionLoweringState =
        .ok (([], clightArguments), middleLoweringState))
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
    (hexternal :
      model.externalCall external argumentValues targetMemory
        trace resultValue targetMemory')
    (htail :
      Clight.Statement.sourceSeq
        (tail.clightStatements ++ clightSuffix) ≠ .skip) :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      targetLocals targetTemps targetMemory
      finalLocals finalTemps finalMemory
      (.expression
        (.call surfaceFunction surfaceArguments .void) ::
          surfaceStatements)
      clightSuffix :=
  StatementPrefixExecution.cons tail
    (lower_void_call clightContext initialLoweringState
      functionLoweringState middleLoweringState
      surfaceFunction surfaceArguments
      clightFunction clightArguments
      hlowerFunction hlowerArguments)
    (by
      clight_steps [hclassify, hevalFunction, hevalArguments, hfind,
        hexternal])
    (by
      intro hequality
      cases hequality)
    htail

/--
Prepend one `lean_ctor_set` call to an existing constructor-setter
certificate.
-/
def StatementPrefixExecution.prependConstructorSetter
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState functionLoweringState
      middleLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {targetTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' finalMemory : model.Memory}
    {surfaceTarget surfaceIndex surfaceArgument : Surface.Expr}
    {surfaceStatements : List Surface.Statement}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightSuffix : List Clight.Statement}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue resultValue : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    (tail :
      StatementPrefixExecution model clightContext
        middleLoweringState finalLoweringState
        functionEntry function continuation
        targetLocals targetTemps targetMemory'
        finalLocals finalTemps finalMemory
        surfaceStatements clightSuffix)
    (hlowerFunction :
      (ToClight.lowerExpr clightContext
        (Direct.runtimeFunctionWithPrototype "lean_ctor_set" .void
          Direct.objectSetParameterTypes)).run
          initialLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (hlowerArguments :
      (ToClight.lowerExprList clightContext
        [surfaceTarget, surfaceIndex, surfaceArgument]).run
          functionLoweringState =
        .ok (([], clightArguments), middleLoweringState))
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
    (hexternal :
      model.externalCall external argumentValues targetMemory
        trace resultValue targetMemory')
    (htail :
      Clight.Statement.sourceSeq
        (tail.clightStatements ++ clightSuffix) ≠ .skip) :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      targetLocals targetTemps targetMemory
      finalLocals finalTemps finalMemory
      (.expression
        (Direct.runtimeCallWithPrototype "lean_ctor_set" .void
          Direct.objectSetParameterTypes
          [surfaceTarget, surfaceIndex, surfaceArgument]) ::
        surfaceStatements)
      clightSuffix :=
  StatementPrefixExecution.prependVoidExternalCall tail
    hlowerFunction hlowerArguments
    hclassify hevalFunction hevalArguments hfind hexternal htail

/-- `Direct.ctorSetStatements context target arguments` is the `List.mapM` of
`ConstructorCorrespondence.emitCtorSetEntry context target` over `arguments.zipIdx`. -/
theorem ctorSetStatements_eq_mapM
    (context : Direct.Context)
    (target : Surface.Expr)
    (arguments : List Surface.Expr) :
    Direct.ctorSetStatements context target arguments =
      arguments.zipIdx.mapM
        (ConstructorCorrespondence.emitCtorSetEntry context target) := by
  rfl

/--
Checked lowering and Clight execution of exactly the constructor setters
generated for a list of `(argument, index)` entries. The `emission` field
prevents the semantic certificate from naming any statement list other than
the one returned by the setter emitter.
-/
structure ConstructorSetterExecution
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
    (target : Surface.Expr)
    (entries : List (Surface.Expr × Nat))
    (clightSuffix : List Clight.Statement) : Type where
  surfaceStatements : List Surface.Statement
  emission :
    entries.mapM (ConstructorCorrespondence.emitCtorSetEntry directContext target) =
      .ok surfaceStatements
  statementPrefix :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      initialLocals initialTemps initialMemory
      finalLocals finalTemps finalMemory
      surfaceStatements clightSuffix

/-- The empty constructor-setter execution: no indexed arguments and no statements, with unchanged lowering state, local
and temporary environments, and memory. -/
def ConstructorSetterExecution.nil
    {model : ClightSemantics.Model}
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (target : Surface.Expr)
    (clightSuffix : List Clight.Statement) :
    ConstructorSetterExecution model directContext clightContext
      loweringState loweringState
      functionEntry function continuation
      locals temps memory locals temps memory
      target [] clightSuffix where
  surfaceStatements := []
  emission := rfl
  statementPrefix :=
    StatementPrefixExecution.nil clightContext loweringState
      functionEntry function continuation locals temps memory
      clightSuffix

/--
Prepend the checked lowering and external-call execution of one actual
constructor-setter entry. Repeating this constructor proves arbitrary setter
arity while retaining the precise indices produced by `List.zipIdx`.
-/
def ConstructorSetterExecution.cons
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState functionLoweringState
      middleLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {targetTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory targetMemory' finalMemory : model.Memory}
    {surfaceTarget surfaceArgument surfaceIndex : Surface.Expr}
    {index : Nat}
    {entries : List (Surface.Expr × Nat)}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightSuffix : List Clight.Statement}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue resultValue : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    (tail :
      ConstructorSetterExecution model directContext clightContext
        middleLoweringState finalLoweringState
        functionEntry function continuation
        targetLocals targetTemps targetMemory'
        finalLocals finalTemps finalMemory
        surfaceTarget entries clightSuffix)
    (hliteral :
      Direct.natLiteral directContext index = .ok surfaceIndex)
    (hlowerFunction :
      (ToClight.lowerExpr clightContext
        (Direct.runtimeFunctionWithPrototype "lean_ctor_set" .void
          Direct.objectSetParameterTypes)).run
          initialLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (hlowerArguments :
      (ToClight.lowerExprList clightContext
        [surfaceTarget, surfaceIndex, surfaceArgument]).run
          functionLoweringState =
        .ok (([], clightArguments), middleLoweringState))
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
    (hexternal :
      model.externalCall external argumentValues targetMemory
        trace resultValue targetMemory')
    (htail :
      Clight.Statement.sourceSeq
        (tail.statementPrefix.clightStatements ++ clightSuffix) ≠ .skip) :
    ConstructorSetterExecution model directContext clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      targetLocals targetTemps targetMemory
      finalLocals finalTemps finalMemory
      surfaceTarget ((surfaceArgument, index) :: entries)
      clightSuffix where
  surfaceStatements :=
    .expression
      (Direct.runtimeCallWithPrototype "lean_ctor_set" .void
        Direct.objectSetParameterTypes
        [surfaceTarget, surfaceIndex, surfaceArgument]) ::
      tail.surfaceStatements
  emission := by
    simp only [List.mapM_cons, ConstructorCorrespondence.emitCtorSetEntry, hliteral,
      Bind.bind, Pure.pure, Except.bind, Except.pure,
      tail.emission]
  statementPrefix :=
    StatementPrefixExecution.prependConstructorSetter
      tail.statementPrefix
      hlowerFunction hlowerArguments hclassify hevalFunction
      hevalArguments hfind hexternal htail

/-- A constructor-setter execution for `arguments.zipIdx` certifies the emitter's output:
`Direct.ctorSetStatements directContext target arguments` returns exactly its `surfaceStatements`. -/
theorem ConstructorSetterExecution.ctorSetStatements
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {target : Surface.Expr}
    {arguments : List Surface.Expr}
    {clightSuffix : List Clight.Statement}
    (execution :
      ConstructorSetterExecution model directContext clightContext
        initialLoweringState finalLoweringState
        functionEntry function continuation
        initialLocals initialTemps initialMemory
        finalLocals finalTemps finalMemory
        target arguments.zipIdx clightSuffix) :
    Direct.ctorSetStatements directContext target arguments =
      .ok execution.surfaceStatements := by
  rw [ctorSetStatements_eq_mapM]
  exact execution.emission

/--
Prepend the exact checked lowering and execution of a nonvoid external call
assigned to a local variable. This is the shape used by
`lean_alloc_ctor` in a reference-constructor let.
-/
@[no_expose] def StatementPrefixExecution.prependExternalCallAssignment
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState leftLoweringState
      functionLoweringState argumentLoweringState
      middleLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {finalLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {finalTemps : ClightSemantics.TempEnvironment model}
    {targetMemory callMemory assignmentMemory finalMemory :
      model.Memory}
    {surfaceLeft surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {surfaceResult : Surface.CType}
    {surfaceStatements : List Surface.Statement}
    {clightLeft clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {clightResult : Clight.CType}
    {clightSuffix : List Clight.Statement}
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
    (tail :
      StatementPrefixExecution model clightContext
        middleLoweringState finalLoweringState
        functionEntry function continuation
        targetLocals (targetTemps.set result resultValue)
        assignmentMemory finalLocals finalTemps finalMemory
        surfaceStatements clightSuffix)
    (hnonvoid : surfaceResult ≠ .void)
    (hlowerLeft :
      (ToClight.lowerLValue clightContext surfaceLeft).run
          initialLoweringState =
        .ok
          (([], .variable clightLeft), leftLoweringState))
    (hlowerFunction :
      (ToClight.lowerExpr clightContext surfaceFunction).run
          leftLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (hlowerArguments :
      (ToClight.lowerExprList clightContext surfaceArguments).run
          functionLoweringState =
        .ok
          (([], clightArguments), argumentLoweringState))
    (hlowerResult :
      ToClight.ofType clightContext surfaceResult =
        .ok clightResult)
    (hfresh :
      (ToClight.freshTemporary clightContext clightResult).run
          argumentLoweringState =
        .ok (result, middleLoweringState))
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
        block offset bitfield converted assignmentMemory)
    (htail :
      Clight.Statement.sourceSeq
        (tail.clightStatements ++ clightSuffix) ≠ .skip) :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      targetLocals targetTemps targetMemory
      finalLocals finalTemps finalMemory
      (.assign surfaceLeft
        (.call surfaceFunction surfaceArguments surfaceResult) ::
          surfaceStatements)
      clightSuffix :=
  StatementPrefixExecution.cons tail
    (ToClight.lower_assignment_call_no_setup
      clightContext initialLoweringState leftLoweringState
      functionLoweringState argumentLoweringState
      middleLoweringState surfaceLeft surfaceFunction
      surfaceArguments surfaceResult (.variable clightLeft)
      clightFunction clightArguments clightResult result
      hnonvoid hlowerLeft hlowerFunction hlowerArguments
      hlowerResult hfresh)
    (by
      clight_steps [hclassify, hevalFunction, hevalArguments, hfind,
        hexternal, hlvalue, hcast, hassign])
    (by
      intro hequality
      cases hequality)
    htail

end CertiLean.EmitC.SemanticBridge
