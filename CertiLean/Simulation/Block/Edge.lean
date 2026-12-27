/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Block.Let
public import CertiLean.Simulation.Block.Store

/-!
# Edges of the recursive basic-block simulation

The structural classification of impure LCNF code as `emitBasicBlock` sees it, and the
resources of each recursive edge. `BasicBlockSuccessor` lists the continuation-bearing
constructors with their exact successor.

In the `BasicBlockSuccessor` namespace, `SourceStep` is one source step to the named
successor and `Resources` bundles the compiler and target-execution facts of one edge,
whose emitted prefix may be empty. Its constructors cover ordinary lets, setup-free
external calls, single lowered statements, nonpersistent and persistent increments and
decrements, `lean_del_object`, `lean_ctor_set_tag`, `lean_ctor_set`,
`lean_ctor_set_usize` and scalar-byte updates, and `Resources.toSimulation` composes an
edge with its verified suffix. The `BasicBlockJump` namespace does the same for
jumps.
-/

@[expose] public section

namespace CertiLean.EmitC.RecursiveSimulation

open Lean

open Lean.Compiler.LCNF

open CertiLean.CompCert.V318

open CertiLean.EmitC.SemanticBridge

/--
The exact recursive successor of every continuation-bearing impure LCNF
constructor.

An ordinary `let` carries the negative self-tail test used by the
emitter. Reference-counting operations retain their `persistent` flag because
that flag determines whether their Surface-C prefix is empty.
-/
inductive BasicBlockSuccessor
    (context : Direct.Context) :
    Code .impure → Code .impure → Type where
  | ordinaryLet
      (notTail :
        Direct.isTailCall context (.let declaration next) = false) :
      BasicBlockSuccessor context (.let declaration next) next
  | objectSet :
      BasicBlockSuccessor context
        (.oset objectId index argument next) next
  | usizeSet :
      BasicBlockSuccessor context
        (.uset objectId index valueId next) next
  | scalarSet :
      BasicBlockSuccessor context
        (.sset objectId wordIndex offset valueId type next) next
  | setTag :
      BasicBlockSuccessor context (.setTag objectId tag next) next
  | increment :
      BasicBlockSuccessor context
        (.inc objectId count check persistent next) next
  | decrement :
      BasicBlockSuccessor context
        (.dec objectId count check persistent objects next) next
  | delete :
      BasicBlockSuccessor context (.del objectId next) next

namespace BasicBlockSuccessor

/--
One source-semantic step from a continuation-bearing code node to the exact
successor named by `BasicBlockSuccessor`.

The child and parent `Exec` proofs are indices, so a recursive target proof
cannot accidentally be paired with a different source continuation.
-/
inductive SourceStep
    (rt : RuntimeModel) :
    {context : Direct.Context} →
    {code next : Code .impure} →
    (shape : BasicBlockSuccessor context code next) →
    {joins : JoinEnv} →
    {childState parentState : rt.State} →
    {result : ExecResult rt} →
    Exec rt joins childState next result →
    Exec rt joins parentState code result →
    Type where
  | ordinaryLet
      (notTail :
        Direct.isTailCall context (.let declaration next) = false)
      (valueStep :
        EvalLet rt state declaration.type declaration.value
          evaluatedState value)
      (nextExecution :
        Exec rt joins
          (rt.write evaluatedState declaration.fvarId value)
          next result) :
      SourceStep rt (.ordinaryLet notTail)
        nextExecution (.letStep valueStep nextExecution)
  | objectSet
      (objectRead :
        rt.read state objectId = some object)
      (argumentEvaluation :
        EvalArg rt state argument value)
      (setStep :
        rt.objectSet object index value state state')
      (nextExecution :
        Exec rt joins state' next result) :
      SourceStep rt
        (BasicBlockSuccessor.objectSet
          (context := context)
          (objectId := objectId)
          (index := index)
          (argument := argument)
          (next := next))
        nextExecution
        (.objectSet objectRead argumentEvaluation setStep nextExecution)
  | usizeSet
      (objectRead :
        rt.read state objectId = some object)
      (valueRead :
        rt.read state valueId = some value)
      (setStep :
        rt.usizeSet object index value state state')
      (nextExecution :
        Exec rt joins state' next result) :
      SourceStep rt
        (BasicBlockSuccessor.usizeSet
          (context := context)
          (objectId := objectId)
          (index := index)
          (valueId := valueId)
          (next := next))
        nextExecution
        (.usizeSet objectRead valueRead setStep nextExecution)
  | scalarSet
      (objectRead :
        rt.read state objectId = some object)
      (valueRead :
        rt.read state valueId = some value)
      (setStep :
        rt.scalarSet object wordIndex offset value type state state')
      (nextExecution :
        Exec rt joins state' next result) :
      SourceStep rt
        (BasicBlockSuccessor.scalarSet
          (context := context)
          (objectId := objectId)
          (wordIndex := wordIndex)
          (offset := offset)
          (valueId := valueId)
          (type := type)
          (next := next))
        nextExecution
        (.scalarSet objectRead valueRead setStep nextExecution)
  | setTag
      (objectRead :
        rt.read state objectId = some object)
      (setStep :
        rt.setTag object tag state state')
      (nextExecution :
        Exec rt joins state' next result) :
      SourceStep rt
        (BasicBlockSuccessor.setTag
          (context := context)
          (objectId := objectId)
          (tag := tag)
          (next := next))
        nextExecution
        (.setTag objectRead setStep nextExecution)
  | increment
      (valueRead :
        rt.read state objectId = some value)
      (incrementStep :
        rt.increment value count check persistent state state')
      (nextExecution :
        Exec rt joins state' next result) :
      SourceStep rt
        (BasicBlockSuccessor.increment
          (context := context)
          (objectId := objectId)
          (count := count)
          (check := check)
          (persistent := persistent)
          (next := next))
        nextExecution
        (.increment valueRead incrementStep nextExecution)
  | decrement
      (valueRead :
        rt.read state objectId = some value)
      (decrementStep :
        rt.decrement value count check persistent objects state state')
      (nextExecution :
        Exec rt joins state' next result) :
      SourceStep rt
        (BasicBlockSuccessor.decrement
          (context := context)
          (objectId := objectId)
          (count := count)
          (check := check)
          (persistent := persistent)
          (objects := objects)
          (next := next))
        nextExecution
        (.decrement valueRead decrementStep nextExecution)
  | delete
      (valueRead :
        rt.read state objectId = some value)
      (deleteStep :
        rt.delete value state state')
      (nextExecution :
        Exec rt joins state' next result) :
      SourceStep rt
        (BasicBlockSuccessor.delete
          (context := context)
          (objectId := objectId)
          (next := next))
        nextExecution
        (.delete valueRead deleteStep nextExecution)

/--
Compiler and target-execution resources for one recursive basic-block
edge.

The prefix may be empty, which covers join points and persistent reference
counting operations. Nonpersistent operations and ordinary lets provide their
actual emitted statement list.
-/
structure Resources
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
    {initialLocals childLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps childTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory childMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {parentState childState : rt.State}
    {code next : Code .impure}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    (shape : BasicBlockSuccessor directContext code next)
    (child :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        childLocals childTemps childMemory
        sourceJoins childState next sourceResult clightTail)
    (sourceExecution :
      Exec rt sourceJoins parentState code sourceResult) : Type where
  surfacePrefix : List Surface.Statement
  clightPrefix : List Clight.Statement
  prefixTraces : List model.Trace
  sourceStep :
    SourceStep rt shape child.sourceExecution sourceExecution
  emission :
    Direct.emitBasicBlock directContext code =
      .ok (surfacePrefix ++ child.surfaceStatements)
  lowering :
    (ToClight.lowerStatements clightContext surfacePrefix).run
        initialLoweringState =
      .ok (clightPrefix, middleLoweringState)
  targetPrefix :
    ClightSemantics.Steps model functionEntry
      (.executing function
        (Clight.Statement.sourceSeq
          ((clightPrefix ++ child.clightStatements) ++ clightTail))
        continuation initialLocals initialTemps initialMemory)
      prefixTraces
      (.executing function
        (Clight.Statement.sourceSeq
          (child.clightStatements ++ clightTail))
        continuation childLocals childTemps childMemory)

/--
Build one recursive resource edge for the non-tail `let` route.

This is the derivation-level counterpart of
`BasicBlockSimulation.ordinaryLet`; the source-step field additionally records
that the child derivation begins in the exact written source state.
-/
def Resources.ordinaryLet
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
    {initialLocals childLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps childTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory childMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : rt.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {surfacePrefix : List Surface.Statement}
    {clightPrefix : List Clight.Statement}
    {prefixTraces : List model.Trace}
    {clightTail : List Clight.Statement}
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (emission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (lowering :
      (ToClight.lowerStatements clightContext surfacePrefix).run
          initialLoweringState =
        .ok (clightPrefix, middleLoweringState))
    (valueStep :
      EvalLet rt sourceState declaration.type declaration.value
        evaluatedState sourceValue)
    (child :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        childLocals childTemps childMemory
        sourceJoins
        (rt.write evaluatedState declaration.fvarId sourceValue)
        next sourceResult clightTail)
    (targetPrefix :
      ClightSemantics.Steps model functionEntry
        (.executing function
          (Clight.Statement.sourceSeq
            ((clightPrefix ++ child.clightStatements) ++ clightTail))
          continuation initialLocals initialTemps initialMemory)
        prefixTraces
        (.executing function
          (Clight.Statement.sourceSeq
            (child.clightStatements ++ clightTail))
          continuation childLocals childTemps childMemory)) :
    Resources
      (initialLoweringState := initialLoweringState)
      (initialLocals := initialLocals)
      (initialTemps := initialTemps)
      (initialMemory := initialMemory)
      (.ordinaryLet notTail) child
      (.letStep valueStep child.sourceExecution) where
  surfacePrefix := surfacePrefix
  clightPrefix := clightPrefix
  prefixTraces := prefixTraces
  sourceStep :=
    .ordinaryLet notTail valueStep child.sourceExecution
  emission := by
    simp only [Direct.emitBasicBlock, notTail, Bool.false_eq_true,
      ite_false]
    rw [emission, child.emission]
    rfl
  lowering := lowering
  targetPrefix := targetPrefix

/--
Build one recursive resource edge for a void-valued runtime call whose
function and arguments lower without setup statements.

The generated Clight call runs under the exact continuation containing the
already verified suffix. This version retains an arbitrary `clightTail`, so it
can be used inside larger generated statement sequences rather than only at a
top-level basic-block boundary.
-/
def Resources.externalCall
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState functionLoweringState
      middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory childMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {parentState childState : rt.State}
    {code next : Code .impure}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    {shape : BasicBlockSuccessor directContext code next}
    {sourceExecution :
      Exec rt sourceJoins parentState code sourceResult}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue resultValue : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    (child :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals targetTemps childMemory
        sourceJoins childState next sourceResult clightTail)
    (sourceStep :
      SourceStep rt shape child.sourceExecution sourceExecution)
    (emission :
      Direct.emitBasicBlock directContext code =
        .ok
          (.expression
            (.call surfaceFunction surfaceArguments .void) ::
              child.surfaceStatements))
    (lowerFunction :
      (ToClight.lowerExpr clightContext surfaceFunction).run
          initialLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (lowerArguments :
      (ToClight.lowerExprList clightContext surfaceArguments).run
          functionLoweringState =
        .ok (([], clightArguments), middleLoweringState))
    (classify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, resultType, convention))
    (evalFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightFunction functionValue)
    (evalArguments :
      ClightSemantics.EvalExprList model targetLocals targetTemps
        targetMemory clightArguments argumentTypes argumentValues)
    (findFunction :
      model.findFunction functionValue =
        some
          (.external external argumentTypes resultType convention))
    (call :
      model.externalCall external argumentValues targetMemory
        trace resultValue childMemory)
    (suffixNonempty :
      Clight.Statement.sourceSeq
        (child.clightStatements ++ clightTail) ≠ .skip) :
    Resources
      (initialLoweringState := initialLoweringState)
      (initialLocals := targetLocals)
      (initialTemps := targetTemps)
      (initialMemory := targetMemory)
      shape child sourceExecution where
  surfacePrefix :=
    [.expression
      (.call surfaceFunction surfaceArguments .void)]
  clightPrefix :=
    [.sequence .skip
      (.call none clightFunction clightArguments)]
  prefixTraces :=
    model.emptyTrace ::
      [model.emptyTrace, model.emptyTrace, model.emptyTrace,
        trace, model.emptyTrace] ++
        model.emptyTrace :: []
  sourceStep := sourceStep
  emission := by
    simpa only [List.singleton_append] using emission
  lowering := by
    exact lowerStatements_singleton <|
      lower_void_call clightContext initialLoweringState
        functionLoweringState middleLoweringState
        surfaceFunction surfaceArguments clightFunction
        clightArguments lowerFunction lowerArguments
  targetPrefix := by
    clight_steps [classify, evalFunction, evalArguments, findFunction,
      call]

/--
Build one recursive resource edge from an exact singleton Surface-C statement,
its checked Clight lowering, and execution of the resulting Clight statement.

Unlike `externalCall`, this constructor does not constrain the statement to a
setup-free call. It therefore covers generated expressions whose lowering
contains internal helper calls before the final operation.
-/
def Resources.singleStatement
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
    {initialLocals childLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps childTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory childMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {parentState childState : rt.State}
    {code next : Code .impure}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    {shape : BasicBlockSuccessor directContext code next}
    {sourceExecution :
      Exec rt sourceJoins parentState code sourceResult}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    {statementTraces : List model.Trace}
    (child :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        childLocals childTemps childMemory
        sourceJoins childState next sourceResult clightTail)
    (sourceStep :
      SourceStep rt shape child.sourceExecution sourceExecution)
    (emission :
      Direct.emitBasicBlock directContext code =
        .ok (surfaceStatement :: child.surfaceStatements))
    (lowering :
      (ToClight.lowerStatement clightContext surfaceStatement).run
          initialLoweringState =
        .ok (clightStatement, middleLoweringState))
    (statementExecution :
      ClightSemantics.Steps model functionEntry
        (.executing function clightStatement
          (.sequence
            (Clight.Statement.sourceSeq
              (child.clightStatements ++ clightTail))
            continuation)
          initialLocals initialTemps initialMemory)
        statementTraces
        (.executing function .skip
          (.sequence
            (Clight.Statement.sourceSeq
              (child.clightStatements ++ clightTail))
            continuation)
          childLocals childTemps childMemory))
    (statementNonempty :
      clightStatement ≠ .skip)
    (suffixNonempty :
      Clight.Statement.sourceSeq
        (child.clightStatements ++ clightTail) ≠ .skip) :
    Resources
      (initialLoweringState := initialLoweringState)
      (initialLocals := initialLocals)
      (initialTemps := initialTemps)
      (initialMemory := initialMemory)
      shape child sourceExecution where
  surfacePrefix := [surfaceStatement]
  clightPrefix := [clightStatement]
  prefixTraces :=
    model.emptyTrace ::
      statementTraces ++ model.emptyTrace :: []
  sourceStep := sourceStep
  emission := by
    simpa only [List.singleton_append] using emission
  lowering :=
    SemanticBridge.lowerStatements_singleton lowering
  targetPrefix := by
    clight_steps [statementExecution]

/--
Build the exact recursive edge for a nonpersistent reference increment.
-/
def Resources.nonpersistentIncrement
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState functionLoweringState
      middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory childMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState childState : rt.State}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {clightTail : List Clight.Statement}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue resultValue : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    (valueRead :
      rt.read sourceState objectId = some sourceValue)
    (incrementStep :
      rt.increment sourceValue count check false
        sourceState childState)
    (emission :
      Direct.emitIncrement directContext objectId count check =
        .ok
          (.expression
            (.call surfaceFunction surfaceArguments .void)))
    (lowerFunction :
      (ToClight.lowerExpr clightContext surfaceFunction).run
          initialLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (lowerArguments :
      (ToClight.lowerExprList clightContext surfaceArguments).run
          functionLoweringState =
        .ok (([], clightArguments), middleLoweringState))
    (child :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals targetTemps childMemory
        sourceJoins childState next sourceResult clightTail)
    (classify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, resultType, convention))
    (evalFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightFunction functionValue)
    (evalArguments :
      ClightSemantics.EvalExprList model targetLocals targetTemps
        targetMemory clightArguments argumentTypes argumentValues)
    (findFunction :
      model.findFunction functionValue =
        some
          (.external external argumentTypes resultType convention))
    (call :
      model.externalCall external argumentValues targetMemory
        trace resultValue childMemory)
    (suffixNonempty :
      Clight.Statement.sourceSeq
        (child.clightStatements ++ clightTail) ≠ .skip) :
    Resources
      (initialLoweringState := initialLoweringState)
      (initialLocals := targetLocals)
      (initialTemps := targetTemps)
      (initialMemory := targetMemory)
      (.increment
        (context := directContext)
        (objectId := objectId)
        (count := count)
        (check := check)
        (persistent := false)
        (next := next))
      child
      (.increment valueRead incrementStep child.sourceExecution) :=
  Resources.externalCall child
    (.increment valueRead incrementStep child.sourceExecution)
    (by
      simp only [Direct.emitBasicBlock]
      rw [emission, child.emission]
      rfl)
    lowerFunction lowerArguments classify evalFunction evalArguments
    findFunction call suffixNonempty

/--
Build the exact recursive edge for the generated `lean_ctor_set_usize` call.
-/
def Resources.usizeSet
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState functionLoweringState
      middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory childMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState childState : rt.State}
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceObject sourceValue : rt.Value}
    {clightTail : List Clight.Statement}
    {surfaceObject indexExpression surfaceValue : Surface.Expr}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue resultValue : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    (objectRead :
      rt.read sourceState objectId = some sourceObject)
    (valueRead :
      rt.read sourceState valueId = some sourceValue)
    (setStep :
      rt.usizeSet sourceObject index sourceValue
        sourceState childState)
    (objectEmission :
      directContext.local objectId = .ok surfaceObject)
    (valueEmission :
      directContext.local valueId = .ok surfaceValue)
    (indexEmission :
      Direct.natLiteral directContext index = .ok indexExpression)
    (lowerFunction :
      (ToClight.lowerExpr clightContext
        (Direct.runtimeFunctionWithPrototype "lean_ctor_set_usize" .void
          Direct.usizeSetParameterTypes)).run
          initialLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (lowerArguments :
      (ToClight.lowerExprList clightContext
        [surfaceObject, indexExpression, surfaceValue]).run
          functionLoweringState =
        .ok (([], clightArguments), middleLoweringState))
    (child :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals targetTemps childMemory
        sourceJoins childState next sourceResult clightTail)
    (classify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, resultType, convention))
    (evalFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightFunction functionValue)
    (evalArguments :
      ClightSemantics.EvalExprList model targetLocals targetTemps
        targetMemory clightArguments argumentTypes argumentValues)
    (findFunction :
      model.findFunction functionValue =
        some
          (.external external argumentTypes resultType convention))
    (call :
      model.externalCall external argumentValues targetMemory
        trace resultValue childMemory)
    (suffixNonempty :
      Clight.Statement.sourceSeq
        (child.clightStatements ++ clightTail) ≠ .skip) :
    Resources
      (initialLoweringState := initialLoweringState)
      (initialLocals := targetLocals)
      (initialTemps := targetTemps)
      (initialMemory := targetMemory)
      (.usizeSet
        (context := directContext)
        (objectId := objectId)
        (index := index)
        (valueId := valueId)
        (next := next))
      child
      (.usizeSet objectRead valueRead setStep child.sourceExecution) :=
  Resources.externalCall child
    (.usizeSet objectRead valueRead setStep child.sourceExecution)
    (by
      simp only [Direct.emitBasicBlock]
      rw [objectEmission, valueEmission, indexEmission,
        child.emission]
      rfl)
    lowerFunction lowerArguments classify evalFunction evalArguments
    findFunction call suffixNonempty

/--
Build the exact recursive edge for the scalar-byte update call.
-/
def Resources.scalarSet
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState functionLoweringState
      middleLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory childMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState childState : rt.State}
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Lean.Expr}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceObject sourceValue : rt.Value}
    {clightTail : List Clight.Statement}
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    {functionValue resultValue : model.Value}
    {argumentValues : List model.Value}
    {trace : model.Trace}
    (objectRead :
      rt.read sourceState objectId = some sourceObject)
    (valueRead :
      rt.read sourceState valueId = some sourceValue)
    (setStep :
      rt.scalarSet sourceObject wordIndex offset sourceValue type
        sourceState childState)
    (emission :
      Direct.emitScalarUpdate directContext objectId wordIndex offset
          valueId type =
        .ok
          (.expression
            (.call surfaceFunction surfaceArguments .void)))
    (lowerFunction :
      (ToClight.lowerExpr clightContext surfaceFunction).run
          initialLoweringState =
        .ok
          ({ setup := [], value := clightFunction },
            functionLoweringState))
    (lowerArguments :
      (ToClight.lowerExprList clightContext surfaceArguments).run
          functionLoweringState =
        .ok (([], clightArguments), middleLoweringState))
    (child :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        targetLocals targetTemps childMemory
        sourceJoins childState next sourceResult clightTail)
    (classify :
      model.classifyFunction clightFunction.typeOf =
        some (argumentTypes, resultType, convention))
    (evalFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightFunction functionValue)
    (evalArguments :
      ClightSemantics.EvalExprList model targetLocals targetTemps
        targetMemory clightArguments argumentTypes argumentValues)
    (findFunction :
      model.findFunction functionValue =
        some
          (.external external argumentTypes resultType convention))
    (call :
      model.externalCall external argumentValues targetMemory
        trace resultValue childMemory)
    (suffixNonempty :
      Clight.Statement.sourceSeq
        (child.clightStatements ++ clightTail) ≠ .skip) :
    Resources
      (initialLoweringState := initialLoweringState)
      (initialLocals := targetLocals)
      (initialTemps := targetTemps)
      (initialMemory := targetMemory)
      (.scalarSet
        (context := directContext)
        (objectId := objectId)
        (wordIndex := wordIndex)
        (offset := offset)
        (valueId := valueId)
        (type := type)
        (next := next))
      child
      (.scalarSet objectRead valueRead setStep child.sourceExecution) :=
  Resources.externalCall child
    (.scalarSet objectRead valueRead setStep child.sourceExecution)
    (by
      simp only [Direct.emitBasicBlock]
      rw [emission, child.emission]
      rfl)
    lowerFunction lowerArguments classify evalFunction evalArguments
    findFunction call suffixNonempty

/--
Build the empty emitted-prefix edge for a persistent reference increment.
-/
def Resources.persistentIncrement
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState sourceState' : rt.State}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {clightTail : List Clight.Statement}
    (valueRead :
      rt.read sourceState objectId = some sourceValue)
    (incrementStep :
      rt.increment sourceValue count check true
        sourceState sourceState')
    (child :
      BasicBlockSimulation resultRelation directContext clightContext
        loweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState' next sourceResult clightTail) :
    Resources
      (initialLoweringState := loweringState)
      (initialLocals := targetLocals)
      (initialTemps := targetTemps)
      (initialMemory := targetMemory)
      (.increment
        (context := directContext)
        (objectId := objectId)
        (count := count)
        (check := check)
        (persistent := true)
        (next := next))
      child
      (.increment valueRead incrementStep child.sourceExecution) where
  surfacePrefix := []
  clightPrefix := []
  prefixTraces := []
  sourceStep :=
    .increment valueRead incrementStep child.sourceExecution
  emission := by
    simpa only [Direct.emitBasicBlock, ite_true, List.nil_append] using
      child.emission
  lowering := by
    rw [ToClight.lowerStatements]
    rfl
  targetPrefix := by
    simpa only [List.nil_append] using
      (ClightSemantics.Steps.refl
        (.executing function
          (Clight.Statement.sourceSeq
            (child.clightStatements ++ clightTail))
          continuation targetLocals targetTemps targetMemory))

/--
Build the empty emitted-prefix edge for a persistent reference decrement.
-/
def Resources.persistentDecrement
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState sourceState' : rt.State}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    {sourceResult : ExecResult rt}
    {sourceValue : rt.Value}
    {clightTail : List Clight.Statement}
    (valueRead :
      rt.read sourceState objectId = some sourceValue)
    (decrementStep :
      rt.decrement sourceValue count check true objects
        sourceState sourceState')
    (child :
      BasicBlockSimulation resultRelation directContext clightContext
        loweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState' next sourceResult clightTail) :
    Resources
      (initialLoweringState := loweringState)
      (initialLocals := targetLocals)
      (initialTemps := targetTemps)
      (initialMemory := targetMemory)
      (.decrement
        (context := directContext)
        (objectId := objectId)
        (count := count)
        (check := check)
        (persistent := true)
        (objects := objects)
        (next := next))
      child
      (.decrement valueRead decrementStep child.sourceExecution) where
  surfacePrefix := []
  clightPrefix := []
  prefixTraces := []
  sourceStep :=
    .decrement valueRead decrementStep child.sourceExecution
  emission := by
    simpa only [Direct.emitBasicBlock, ite_true, List.nil_append] using
      child.emission
  lowering := by
    rw [ToClight.lowerStatements]
    rfl
  targetPrefix := by
    simpa only [List.nil_append] using
      (ClightSemantics.Steps.refl
        (.executing function
          (Clight.Statement.sourceSeq
            (child.clightStatements ++ clightTail))
          continuation targetLocals targetTemps targetMemory))

/-- Compose one exact recursive edge with its already verified suffix. -/
def Resources.toSimulation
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
    {initialLocals childLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps childTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory childMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {parentState childState : rt.State}
    {code next : Code .impure}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    {shape : BasicBlockSuccessor directContext code next}
    {child :
      BasicBlockSimulation resultRelation directContext clightContext
        middleLoweringState functionEntry function continuation
        childLocals childTemps childMemory
        sourceJoins childState next sourceResult clightTail}
    {sourceExecution :
      Exec rt sourceJoins parentState code sourceResult}
    (resources :
      Resources
        (initialLoweringState := initialLoweringState)
        (initialLocals := initialLocals)
        (initialTemps := initialTemps)
        (initialMemory := initialMemory)
        shape child sourceExecution) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      initialLocals initialTemps initialMemory
      sourceJoins parentState code sourceResult clightTail :=
  BasicBlockSimulation.prependStatements
    (initialLoweringState := initialLoweringState)
    (middleLoweringState := middleLoweringState)
    (targetLocals := initialLocals)
    (targetLocals' := childLocals)
    (targetTemps := initialTemps)
    (targetTemps' := childTemps)
    (targetMemory := initialMemory)
    (targetMemory' := childMemory)
    (sourceJoins := sourceJoins)
    (sourceState := parentState)
    (sourceState' := childState)
    (code := code)
    (next := next)
    (surfacePrefix := resources.surfacePrefix)
    (clightPrefix := resources.clightPrefix)
    (prefixTraces := resources.prefixTraces)
    child resources.emission resources.lowering sourceExecution
    resources.targetPrefix

end BasicBlockSuccessor

namespace BasicBlockJump

/--
Source lookup, argument binding, checked assignment lowering, resolved
Clight label transfer, and recursively simulated join body for a
jump.
-/
structure Resources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState
      bodyLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals bodyLocals :
      ClightSemantics.LocalEnvironment model}
    {targetTemps bodyTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory bodyMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState boundState : rt.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {join : FunDecl .impure}
    {sourceArguments : List rt.Value}
    {surfaceArguments : List Surface.Expr}
    {assignments : List Surface.Statement}
    {sourceResult : ExecResult rt}
    {bodyStatements : List Clight.Statement}
    {clightTail bodyTail : List Clight.Statement}
    (body :
      BasicBlockSimulation resultRelation directContext clightContext
        bodyLoweringState functionEntry function bodyContinuation
        bodyLocals bodyTemps bodyMemory
        sourceJoins boundState join.value sourceResult bodyTail) : Type where
  emission :
    Direct.emitBasicBlock directContext (.jmp fvarId arguments) =
      .ok
        (assignments ++
          [Surface.Statement.goto
            (Direct.binderName join.binderName)])
  sourceJoin :
    sourceJoins fvarId = some join
  evaluatedArguments :
    EvalArgs rt sourceState arguments.toList sourceArguments
  binding :
    bindParams rt join.params.toList sourceArguments sourceState =
      some boundState
  target :
    JumpTargetExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation bodyContinuation
      targetLocals bodyLocals targetTemps bodyTemps
      targetMemory bodyMemory assignments
      (Direct.binderName join.binderName)
      clightTail
      bodyStatements
      (body.clightStatements ++ bodyTail)

/-- Assemble the complete jump simulation from its exact recursive resources. -/
def Resources.toSimulation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState
      bodyLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals bodyLocals :
      ClightSemantics.LocalEnvironment model}
    {targetTemps bodyTemps :
      ClightSemantics.TempEnvironment model}
    {targetMemory bodyMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState boundState : rt.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {join : FunDecl .impure}
    {sourceArguments : List rt.Value}
    {surfaceArguments : List Surface.Expr}
    {assignments : List Surface.Statement}
    {sourceResult : ExecResult rt}
    {bodyStatements : List Clight.Statement}
    {clightTail bodyTail : List Clight.Statement}
    {body :
      BasicBlockSimulation resultRelation directContext clightContext
        bodyLoweringState functionEntry function bodyContinuation
        bodyLocals bodyTemps bodyMemory
        sourceJoins boundState join.value sourceResult bodyTail}
    (resources :
      Resources
        (initialLoweringState := initialLoweringState)
        (finalLoweringState := finalLoweringState)
        (bodyLoweringState := bodyLoweringState)
        (functionEntry := functionEntry)
        (function := function)
        (continuation := continuation)
        (bodyContinuation := bodyContinuation)
        (targetLocals := targetLocals)
        (bodyLocals := bodyLocals)
        (targetTemps := targetTemps)
        (bodyTemps := bodyTemps)
        (targetMemory := targetMemory)
        (bodyMemory := bodyMemory)
        (sourceJoins := sourceJoins)
        (sourceState := sourceState)
        (boundState := boundState)
        (fvarId := fvarId)
        (arguments := arguments)
        (join := join)
        (sourceArguments := sourceArguments)
        (surfaceArguments := surfaceArguments)
        (assignments := assignments)
        (sourceResult := sourceResult)
        (bodyStatements := bodyStatements)
        (clightTail := clightTail)
        (bodyTail := bodyTail)
        body) :
    BasicBlockSimulation resultRelation directContext clightContext
      initialLoweringState functionEntry function continuation
      targetLocals targetTemps targetMemory
      sourceJoins sourceState (.jmp fvarId arguments) sourceResult
      clightTail :=
  BasicBlockSimulation.jumpEmitted
    resources.emission resources.sourceJoin resources.evaluatedArguments
    resources.binding body resources.target.lowering
    resources.target.targetExecution

end BasicBlockJump

end CertiLean.EmitC.RecursiveSimulation
