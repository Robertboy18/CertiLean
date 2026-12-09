/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Call.Types

/-!
# The generated statement of a call of a module function

The generated statement of `let x := g arguments` for a declaration `g` of the module is
`{ ; t = g(arguments); } x = t;`, with the global designator of `g`'s Clight function.
`GeneratedFunctionStateRelation.fundefCallAssignment_after_of_avoids` runs it on
`Concrete.clightModel`, after the setup statement, for a designator that evaluates to a function
value of a function definition, internal or external, with one `FundefCallRunAt good` of it;
`GeneratedFunctionStateRelation.moduleCallAssignment_after_of_avoids` is its instance at an
internal function of the module:
from the caller's block-world relation and a `LetCall` (one `FundefCallRunAt good` of the
callee's definition for the source call from a world, source state and memory that satisfy
`good`, the resolution of `g`'s identifier to that definition, and the evaluation of the arguments
to values related to the source arguments), the statement steps to `skip` with the result in
`t` and a `LetCallOutcome`, at whose world, source state after the call and memory after the call
`good` holds.

`CallLetTarget` is the compiler side of one such `let` in a generated function that every call
mode shares: the callee's Clight function in the assembled program and the types of the arguments
and the result (`CallParameterTypes` and `CallResultType`, `Call/Types.lean`). `CallLet` extends
`CallLetTarget` for a function of the module (the emitter's function table entry of `g` and its
global designator), and `ExternCallLet` for a declaration that the emitter
calls as a standard extern. `CallLet.lowering_setup` and `ExternCallLet.lowering_setup` recover
the emitted and lowered statement after argument setup, which `moduleCallAssignment_after_of_avoids`
runs, `AllocationRemainingFVarReads.callArguments` the
emitted, lowered and evaluated arguments from the caller's reads when they are variables, which
`callArgumentsSetups_of_variables` turns into the `CallArgumentsSetups` of `Call.Arguments` (whose
`callArgumentsSetups` runs the `lean_box(0)` setup of erased arguments), and
`LocatedRecursiveWith.callLetAt_of_lowering` extends a recursive body simulation of the
continuation of the `let` at every root frame, invariant and result relation, at the entry
premise `good`, to the `let`, for every call relation of the primitives whose typed calls refine
under the call invariant `good` of the world, the source state and the memory (`CallsRefineAt
good`), when the argument setup (`setupKeeps`) and the store of the result (`storeKeeps`) keep
`good`; `LocatedRecursiveWith.callLet_of_lowering` is its instance at `good := fun _ _ _ => True`,
with no entry premise (`LocatedRecursiveWith.drop_entryPremise`), for calls that refine
(`CallsRefine`), and `LocatedRecursiveWith.callLet` and `LocatedRecursiveWith.externCallLet` are
its two instances.
`FundefLetTarget` and `FundefCallLet` are the same compiler sides for a callee that is any
function definition of the assembled program, internal or external; `FundefCallLet.lowering_setup`,
`LocatedEntryRelation.exists_letCall`, `LocatedRecursiveWith.fundefCallLetAt_of_lowering` and
`LocatedRecursiveWith.fundefCallLet_of_lowering` are proved once for them, for every call relation
whose typed calls have a `FundefCallRunAt` of the definition. The statements for internal
functions are their instances (`CallLetTarget.toFundef`, `CallLet.toFundef`,
`CallsRefineAt.fundefCalls`); `Call/ImportLet.lean` gives the instance at an external definition.
The call keeps the reserved blocks of the frame, which the caller's world avoids
(`GeneratedFunctionStateRelation.moduleCallAssignment_after_of_rootFrame`, from
`moduleCallAssignment_after_of_avoids`). The step takes the `LetCall` of the `let` from its
located entry (`LocatedEntryRelation.exists_letCall`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-- The values of an evaluated argument list are fixed by the cast to their formal types: each
is the result of a successful cast to its formal type (CompCert's `Cop.cast_idempotent`). -/
theorem evalExprList_casted
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {expressions : List Clight.Expr} {types : List Clight.CType} {values : List Value}
    (evaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory expressions
        types values) :
    ArgumentsCasted program runtime memory types values :=
  match evaluation with
  | .nil => .nil
  | .cons _ cast tail =>
      .cons ((castIdempotence program runtime).castIdempotent cast) (evalExprList_casted tail)

/--
`LetCall program runtime projectionIds good locals temps world source evaluated memory fundef
parameterTypes resultType convention identifier clightArguments destination fresh result` is the
call of the generated statement `{ ; t = g(arguments); } x = t;` of `let x := g arguments`, with
the destination local `destination` of `x` and the temporary `fresh` of `t`, from the source state
`source` and the memory `memory`, for a callee that is the function definition `fundef`, internal
or external, of type `.function parameterTypes resultType convention`: the source call from
`source` to `evaluated` keeps the local reads and has a `FundefCallRunAt good` of `fundef` on
`arguments` with result `result`, and `allocation`, `source` and `memory` satisfy `good`; `g`'s
identifier `identifier` resolves to `fundef` (`GlobalFundefResolution`); the argument expressions
`clightArguments` evaluate (with the casts to `parameterTypes`) to values related in `allocation`
to `arguments`; and the destination local is a by-value local of type `resultType` to which every
target value related to `result` is cast.
-/
structure LetCall (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation) (source evaluated : LeanCodegen.Runtime.State) (memory : Memory.State)
    (fundef : Clight.Fundef) (parameterTypes : List Clight.CType) (resultType : Clight.CType)
    (convention : Clight.CallingConvention)
    (identifier : Clight.Ident) (clightArguments : List Clight.Expr)
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState resultType)
    (result : LeanCodegen.Runtime.Value) : Type where
  arguments : List LeanCodegen.Runtime.Value
  run :
    FundefCallRunAt good program runtime projectionIds fundef parameterTypes (fun _ => True)
      arguments source evaluated result
  goodNow : good allocation source memory
  reads : ∀ fvarId, evaluated.read fvarId = source.read fvarId
  resolution :
    LeanObjectTagClight.GlobalFundefResolution (clightModel program runtime) locals memory
      identifier fundef
  fundefTyped :
    ClightSemantics.fundefType fundef = .function parameterTypes resultType convention
  argumentValues : List Value
  argumentEvaluation :
    ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory
      clightArguments parameterTypes argumentValues
  argumentsRelated : allocation.ArgumentsRelation arguments argumentValues
  destinationType : destination.generatedLocal.binding.type = resultType
  block : Block
  destinationLookup :
    locals destination.generatedLocal.binding.identifier =
      some (block, destination.generatedLocal.binding.type)
  byValue : ClightSemantics.ByValueType destination.generatedLocal.binding.type
  resultCasted : ∀ (laterAllocation : BlockAllocation) (value : Value),
    laterAllocation.ValueRelation result value →
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type value

namespace GeneratedFunctionStateRelation

/--
The statement `{ setup; t = g(arguments); } x = t;` of `let x := g arguments`, whose setup
statement `setup` runs from `setupTemps` and `setupMemory` to `temps` and `memory`, runs under
every continuation to `skip` with `t` holding the outcome's result value and the outcome's final
memory, when the designator `g` of type `functionType` (a function type with the parameter types
`parameterTypes`, the result type `resultType` and the calling convention `convention`) evaluates
to a function value of the function definition `fundef` of that type, the call has a
`FundefCallRunAt good` of `fundef` for the source call from `source` to `evaluated`, which keeps
the local reads, from the world `allocation`, `source` and the memory `memory` after the setup,
which `relation` relates and which satisfy `good`, the arguments evaluate at `parameterTypes` to
values related to the source arguments, and the destination local is a by-value local of type
`resultType` to which every target value related to the result is cast. The call keeps every
block of a set `reserved` that `allocation` avoids and whose blocks are valid in `memory`, and
`good` holds at the outcome's world, `evaluated` and the memory after the call.
-/
theorem fundefCallAssignment_after_of_avoids
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {caller : Clight.Function}
    {fundef : Clight.Fundef}
    {parameterTypes : List Clight.CType}
    {resultType functionType : Clight.CType}
    {convention : Clight.CallingConvention}
    {functionValue : Value}
    {reserved : Block → Prop}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {setupTemps temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source evaluated : LeanCodegen.Runtime.State}
    {setupMemory memory : Memory.State}
    {setup : Clight.Statement}
    (setupRuns :
      StatementRuns program runtime caller locals setup setupTemps setupMemory temps memory)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites locals allocation source
        memory)
    {identifier : Clight.Ident}
    {clightArguments : List Clight.Expr}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState resultType}
    {result : LeanCodegen.Runtime.Value}
    {arguments : List LeanCodegen.Runtime.Value}
    {argumentValues : List Value}
    {block : Block}
    {resultTyped : LeanCodegen.Runtime.Value → Prop}
    (run :
      FundefCallRunAt good program runtime projectionIds fundef parameterTypes resultTyped
        arguments source evaluated result)
    (goodNow : good allocation source memory)
    (reads : ∀ fvarId, evaluated.read fvarId = source.read fvarId)
    (classify :
      (clightModel program runtime).classifyFunction functionType =
        some (parameterTypes, resultType, convention))
    (functionEvaluation :
      ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory
        (.variable identifier functionType) functionValue)
    (findFunction : (clightModel program runtime).findFunction functionValue = some fundef)
    (fundefTyped :
      ClightSemantics.fundefType fundef = .function parameterTypes resultType convention)
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory
        clightArguments parameterTypes argumentValues)
    (argumentsRelated : allocation.ArgumentsRelation arguments argumentValues)
    (destinationType : destination.generatedLocal.binding.type = resultType)
    (destinationLookup :
      locals destination.generatedLocal.binding.identifier =
        some (block, destination.generatedLocal.binding.type))
    (byValue : ClightSemantics.ByValueType destination.generatedLocal.binding.type)
    (resultCasted : ∀ (laterAllocation : BlockAllocation) (value : Value),
      laterAllocation.ValueRelation result value →
        ClightSemantics.CastedValue (clightModel program runtime)
          destination.generatedLocal.binding.type value)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (avoids : allocation.embedding.Avoids reserved)
    (reservedValid : ∀ block, reserved block → memory.validBlock block) :
    ∃ outcome : LetCallOutcome program runtime projectionIds locals allocation source evaluated
        memory destination result,
      memory.PreservesReservedBlocks reserved outcome.callMemory ∧
      good outcome.laterAllocation evaluated outcome.callMemory ∧
      ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.executing caller
            (.sequence
              (.sequence setup
                (.call (some fresh.identifier) (.variable identifier functionType)
                  clightArguments))
              (.assign (ToClight.localExpr destination.generatedLocal.binding)
                (.tempVariable fresh.identifier resultType)))
            continuation locals setupTemps setupMemory)
          traces
          (.executing caller .skip continuation locals
            (temps.set fresh.identifier outcome.resultValue) outcome.finalMemory) := by
  obtain ⟨outcome, frame, finalGood, traces, calleeSteps⟩ :=
    LetCallOutcome.nonempty_of_fundefRun_of_avoids relation run goodNow argumentsRelated
      (evalExprList_casted argumentEvaluation) reads
      destinationLookup byValue resultCasted caller temps
      (.sequence
        (.assign (ToClight.localExpr destination.generatedLocal.binding)
          (.tempVariable fresh.identifier resultType))
        continuation)
      fresh.identifier avoids reservedValid
  have destinationExprType :
      (ToClight.localExpr destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destination.generatedLocal.kind]
    rfl
  have lvalue :
      ClightSemantics.EvalLValue (clightModel program runtime) locals
        (temps.set fresh.identifier outcome.resultValue) outcome.callMemory
        (ToClight.localExpr destination.generatedLocal.binding) outcome.block
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind] using
      (ClightSemantics.EvalLValue.local
        (temps := temps.set fresh.identifier outcome.resultValue)
        (memory := outcome.callMemory) outcome.destinationLookup)
  have cast :
      (clightModel program runtime).cast outcome.resultValue resultType
          (ToClight.localExpr destination.generatedLocal.binding).typeOf outcome.callMemory =
        some outcome.resultValue := by
    rw [destinationExprType, ← destinationType]
    exact outcome.casted outcome.callMemory
  have assignment :
      (clightModel program runtime).assign
          (ToClight.localExpr destination.generatedLocal.binding).typeOf outcome.callMemory
          outcome.block (clightModel program runtime).zeroOffset
          (clightModel program runtime).fullBitfield outcome.resultValue outcome.finalMemory := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind, Clight.Expr.typeOf,
      clightModel] using outcome.assignment
  obtain ⟨setupTraces, setupSteps⟩ :=
    setupRuns
      (.sequence
        (.call (some fresh.identifier)
          (.variable identifier functionType) clightArguments)
        (.sequence
          (.assign (ToClight.localExpr destination.generatedLocal.binding)
            (.tempVariable fresh.identifier resultType))
          continuation))
  exact ⟨outcome, frame, finalGood, _,
    ClightSemantics.Steps.sequence_then caller _ _ continuation locals locals setupTemps
      (temps.set fresh.identifier outcome.resultValue) setupMemory outcome.callMemory _ _ _
      (ClightSemantics.Steps.sequence_then caller _ _ _ locals locals setupTemps temps
        setupMemory memory _ _ _ setupSteps
        (.cons (.call classify functionEvaluation argumentEvaluation findFunction
          fundefTyped) calleeSteps))
      (.single (.assign lvalue (.temp (by simp [ClightSemantics.TempEnvironment.set])) cast
        assignment))⟩

/--
The statement `{ setup; t = g(arguments); } x = t;` of `let x := g arguments`, whose setup
statement `setup` runs from `setupTemps` and `setupMemory` to `temps` and `memory`, runs under
every continuation to `skip` with `t` holding the outcome's result value and the outcome's final
memory, if its call is a `LetCall` `call` from the source state `source` and the memory
`memory` after the setup, which `relation` relates in `allocation`. The call keeps every block of a set
`reserved` that `allocation` avoids and whose blocks are valid in `memory`, and the call
invariant `good` of `call` holds at the outcome's world, `evaluated` and the memory after the call.
-/
theorem moduleCallAssignment_after_of_avoids
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {caller : Clight.Function}
    {fundef : Clight.Fundef}
    {parameterTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {reserved : Block → Prop}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {setupTemps temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source evaluated : LeanCodegen.Runtime.State}
    {setupMemory memory : Memory.State}
    {setup : Clight.Statement}
    (setupRuns :
      StatementRuns program runtime caller locals setup setupTemps setupMemory temps memory)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites locals allocation source
        memory)
    {identifier : Clight.Ident}
    {clightArguments : List Clight.Expr}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState resultType}
    {result : LeanCodegen.Runtime.Value}
    (call :
      LetCall program runtime projectionIds good locals temps allocation source evaluated memory
        fundef parameterTypes resultType convention identifier clightArguments destination
        fresh result)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (avoids : allocation.embedding.Avoids reserved)
    (reservedValid : ∀ block, reserved block → memory.validBlock block) :
    ∃ outcome : LetCallOutcome program runtime projectionIds locals allocation source evaluated
        memory destination result,
      memory.PreservesReservedBlocks reserved outcome.callMemory ∧
      good outcome.laterAllocation evaluated outcome.callMemory ∧
      ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.executing caller
            (.sequence
              (.sequence setup
                (.call (some fresh.identifier)
                  (.variable identifier (.function parameterTypes resultType convention))
                  clightArguments))
              (.assign (ToClight.localExpr destination.generatedLocal.binding)
                (.tempVariable fresh.identifier resultType)))
            continuation locals setupTemps setupMemory)
          traces
          (.executing caller .skip continuation locals
            (temps.set fresh.identifier outcome.resultValue) outcome.finalMemory) := by
  obtain ⟨arguments, run, goodNow, reads, resolution, fundefTyped, argumentValues,
    argumentEvaluation, argumentsRelated, destinationType, block, destinationLookup, byValue,
    resultCasted⟩ := call
  exact fundefCallAssignment_after_of_avoids setupRuns relation run goodNow reads
    rfl (fundefTyped ▸ resolution.evaluation temps) resolution.findFunction fundefTyped
    argumentEvaluation
    argumentsRelated destinationType destinationLookup byValue resultCasted continuation avoids
    reservedValid

end GeneratedFunctionStateRelation

/-! ## The compiler side of a call of a module function -/

/--
`CallLetTarget program directContext caller functions declaration` is the call side of the `let`
`declaration` of the generated function `caller` that every call mode shares: the value of the
`let` is the full application of `name` to `arguments`; `functions name = some function`, and the
assembled program (with distinct definition names) defines `function` as an internal function under
`identifier`, which is not a parameter or variable of `caller`; the arguments have the types of
`function`'s parameters (`CallArgumentTypes`); and the `let`'s type emits to `resultSurfaceType`,
which translates to `function`'s return type. `CallLet` and `ExternCallLet` extend it with the
emission of the call.
-/
structure CallLetTarget (program : CheckedProgram) (directContext : Direct.Context)
    (caller : Clight.Function) (functions : Name → Option Clight.Function)
    (declaration : LetDecl .impure) : Type where
  name : Name
  arguments : Array (Arg .impure)
  value_eq : declaration.value = .fap name arguments
  identifier : Clight.Ident
  function : Clight.Function
  functionLookup : functions name = some function
  member : (identifier, .function (.internal function)) ∈ program.input.definitions
  definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup
  identifierAbsent : identifier ∉ (caller.parameters ++ caller.variables).map Prod.fst
  argumentTypes :
    CallArgumentTypes directContext arguments.toList (function.parameters.map Prod.snd)
  resultSurfaceType : Surface.CType
  resultEmission : Direct.ofImpureType declaration.type = .ok resultSurfaceType
  resultTranslation :
    ToClight.ofType LP64ClightContext.context resultSurfaceType = .ok function.returnType

/--
`FundefLetTarget program directContext caller declaration` is the call side of the `let`
`declaration` of the generated function `caller` for a callee that is a function definition
`fundef` of the assembled program, internal or external: the value of the `let` is the full
application of `name` to `arguments`; `fundef` has the type `.function parameterTypes resultType
convention` and the assembled program (with distinct definition names) defines it under
`identifier`, which is not a parameter or variable of `caller`; the arguments have the types
`parameterTypes` (`CallArgumentTypes`); and the `let`'s type emits to `resultSurfaceType`, which
translates to `resultType`. `CallLetTarget.toFundef` is its instance at an internal function of
the module; an `EF_external` declaration of a function of another module is its other instance
(`ImportCallLet`, `Call/ImportLet.lean`).
-/
structure FundefLetTarget (program : CheckedProgram) (directContext : Direct.Context)
    (caller : Clight.Function) (declaration : LetDecl .impure) : Type where
  name : Name
  arguments : Array (Arg .impure)
  value_eq : declaration.value = .fap name arguments
  identifier : Clight.Ident
  fundef : Clight.Fundef
  parameterTypes : List Clight.CType
  resultType : Clight.CType
  convention : Clight.CallingConvention
  fundefTyped : ClightSemantics.fundefType fundef = .function parameterTypes resultType convention
  member : (identifier, .function fundef) ∈ program.input.definitions
  definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup
  identifierAbsent : identifier ∉ (caller.parameters ++ caller.variables).map Prod.fst
  argumentTypes : CallArgumentTypes directContext arguments.toList parameterTypes
  resultSurfaceType : Surface.CType
  resultEmission : Direct.ofImpureType declaration.type = .ok resultSurfaceType
  resultTranslation :
    ToClight.ofType LP64ClightContext.context resultSurfaceType = .ok resultType

/-- The `FundefLetTarget` of a `CallLetTarget`: the internal definition of its Clight function, at
that function's parameter types, return type and calling convention. -/
def CallLetTarget.toFundef {program : CheckedProgram} {directContext : Direct.Context}
    {caller : Clight.Function} {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure}
    (target : CallLetTarget program directContext caller functions declaration) :
    FundefLetTarget program directContext caller declaration where
  name := target.name
  arguments := target.arguments
  value_eq := target.value_eq
  identifier := target.identifier
  fundef := .internal target.function
  parameterTypes := target.function.parameters.map Prod.snd
  resultType := target.function.returnType
  convention := target.function.callingConvention
  fundefTyped := rfl
  member := target.member
  definitionNamesNodup := target.definitionNamesNodup
  identifierAbsent := target.identifierAbsent
  argumentTypes := target.argumentTypes
  resultSurfaceType := target.resultSurfaceType
  resultEmission := target.resultEmission
  resultTranslation := target.resultTranslation

/-- A `let` of a full application of a function other than the current one is never selected as a
self tail call. -/
theorem isTailCall_let_fap
    {context : Direct.Context} {declaration : LetDecl .impure} {next : Code .impure} {name : Name}
    {arguments : Array (Arg .impure)} (value_eq : declaration.value = .fap name arguments)
    (notCurrent : (context.currentFunction == name) = false) :
    Direct.isTailCall context (.let declaration next) = false := by
  cases next <;> simp [Direct.isTailCall, value_eq, beq_eq_false_iff_ne.mp notCurrent]

/--
`CallLet program directContext caller functions declaration` is the compiler side of the `let`
`declaration` of the generated function `caller`, when its value is the full application of a
module declaration: its `CallLetTarget`, the emitter's function table entry `info` of `name` (an
ordinary call of an ordinary global with no `void` parameter), its global designator of Surface C
type `functionSurfaceType`, which translates to the type of `function` and resolves to
`identifier`, and the nonempty parameter list of `function`, one for each parameter of `info`.
-/
structure CallLet (program : CheckedProgram) (directContext : Direct.Context)
    (caller : Clight.Function) (functions : Name → Option Clight.Function)
    (declaration : LetDecl .impure) : Type
    extends CallLetTarget program directContext caller functions declaration where
  info : Direct.FunctionInfo
  infoRequired : Direct.requireFunction directContext name = .ok info
  callMode : info.callMode = .ordinary
  referenceMode : info.referenceMode = .ordinary
  parametersPresent : ∀ parameter ∈ info.signature.params.toList, parameter.type.isVoid = false
  functionSurfaceType : Surface.CType
  globalEmission : Direct.functionGlobal info = .ok (.global info.cName functionSurfaceType)
  identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier
  functionTypeTranslation :
    ToClight.ofType LP64ClightContext.context functionSurfaceType =
      .ok (ClightSemantics.functionType function)
  parameterCount : info.signature.params.size = function.parameters.length
  parametersNonempty : function.parameters ≠ []

/--
`FundefCallLet program directContext caller declaration` is the compiler side of the `let`
`declaration` of the generated function `caller` whose value is the ordinary call of a function
definition of the assembled program, internal or external: its `FundefLetTarget`, the emitter's
function table entry `info` of `name` (an ordinary call of an ordinary global with no `void`
parameter), its global designator of Surface C type `functionSurfaceType`, which translates to
`.function parameterTypes resultType convention` and resolves to `identifier`, and the nonempty
parameter types, one for each parameter of `info`. `CallLet.toFundef` is its instance at an
internal function of the module.
-/
structure FundefCallLet (program : CheckedProgram) (directContext : Direct.Context)
    (caller : Clight.Function) (declaration : LetDecl .impure) : Type
    extends FundefLetTarget program directContext caller declaration where
  info : Direct.FunctionInfo
  infoRequired : Direct.requireFunction directContext name = .ok info
  callMode : info.callMode = .ordinary
  referenceMode : info.referenceMode = .ordinary
  parametersPresent : ∀ parameter ∈ info.signature.params.toList, parameter.type.isVoid = false
  functionSurfaceType : Surface.CType
  globalEmission : Direct.functionGlobal info = .ok (.global info.cName functionSurfaceType)
  identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier
  functionTypeTranslation :
    ToClight.ofType LP64ClightContext.context functionSurfaceType =
      .ok (.function parameterTypes resultType convention)
  parameterCount : info.signature.params.size = parameterTypes.length
  parametersNonempty : parameterTypes ≠ []

/-- The `FundefCallLet` of a `CallLet`: its `CallLetTarget.toFundef` with its emission facts. -/
def CallLet.toFundef {program : CheckedProgram} {directContext : Direct.Context}
    {caller : Clight.Function} {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure}
    (call : CallLet program directContext caller functions declaration) :
    FundefCallLet program directContext caller declaration where
  toFundefLetTarget := call.toCallLetTarget.toFundef
  info := call.info
  infoRequired := call.infoRequired
  callMode := call.callMode
  referenceMode := call.referenceMode
  parametersPresent := call.parametersPresent
  functionSurfaceType := call.functionSurfaceType
  globalEmission := call.globalEmission
  identifierResolution := call.identifierResolution
  functionTypeTranslation := call.functionTypeTranslation
  parameterCount := by
    simpa [CallLetTarget.toFundef] using call.parameterCount
  parametersNonempty := by
    simpa [CallLetTarget.toFundef] using call.parametersNonempty

/-- Dropping the parameters that satisfy `drop` keeps every argument when no parameter satisfies
it. -/
theorem filterArguments_of_present {drop : Param .impure → Bool} :
    ∀ {parameters : List (Param .impure)} {arguments : List Surface.Expr},
      (∀ parameter ∈ parameters, drop parameter = false) →
      parameters.length = arguments.length →
      Direct.filterArguments drop parameters arguments =
        .ok arguments := by
  have kept : ∀ (parameters : List (Param .impure)) (arguments : List Surface.Expr),
      (∀ parameter ∈ parameters, drop parameter = false) →
      parameters.length = arguments.length →
      (parameters.zip arguments).filterMap
          (fun (parameter, argument) =>
            if drop parameter then none else some argument) =
        arguments := by
    intro parameters
    induction parameters with
    | nil =>
        intro arguments _ length
        cases arguments with
        | nil => rfl
        | cons _ _ => simp at length
    | cons parameter parameters ih =>
        intro arguments present length
        cases arguments with
        | nil => simp at length
        | cons argument arguments =>
            have head : drop parameter = false := present parameter (by simp)
            simp only [List.zip_cons_cons, List.filterMap_cons, head, Bool.false_eq_true,
              ite_false]
            rw [ih arguments (fun other member => present other (by simp [member]))
              (by simpa using length)]
  intro parameters arguments present length
  simp [Direct.filterArguments, length, kept parameters arguments present length]
  rfl

namespace AllocationRemainingFVarReads

/--
The caller's reads of the arguments of a call whose argument types are `types` and whose arguments
are variables: the arguments emit to Surface C expressions, one for each type, that lower without
setup and without changing the lowering state to Clight expressions that evaluate, with the casts
to `types`, to values related to the source arguments. `callArgumentsSetup` covers erased
arguments as well.
-/
theorem callArguments
    {primitives : Runtime.Primitives}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {sourceState : Runtime.State}
    (sourceTyped : SourceStateTyped directContext sourceState)
    {arguments : List (Arg .impure)}
    {types : List Clight.CType}
    (argumentTypes : CallArgumentTypes directContext arguments types) :
    ∀ {values : List Runtime.Value},
      (∀ argument ∈ arguments, argument ≠ .erased) →
      EvalArgs (Runtime.model primitives) sourceState arguments values →
      AllocationRemainingFVarReads program runtime directContext loweringState targetLocals
        targetTemps allocation memory arguments values →
      ∃ surfaceArguments clightArguments argumentValues,
        arguments.mapM (Direct.emitArg directContext) = .ok surfaceArguments ∧
        surfaceArguments.length = types.length ∧
        (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
          .ok (([], clightArguments), loweringState) ∧
        ClightSemantics.EvalExprList (clightModel program runtime) targetLocals targetTemps
          memory clightArguments types argumentValues ∧
        allocation.ArgumentsRelation values argumentValues := by
  induction argumentTypes with
  | nil =>
      intro values _ evaluation _
      cases values with
      | nil =>
          refine ⟨[], [], [], rfl, rfl, ?_, .nil, .nil⟩
          rw [ToClight.lowerExprList]
          rfl
      | cons _ _ =>
          have length := evaluation.length_eq
          simp at length
  | @cons fvarId sourceType surfaceType type arguments types typeLookup surfaceEmission
      typeTranslation _ ih =>
      intro values variables evaluation reads
      cases values with
      | nil =>
          have length := evaluation.length_eq
          simp at length
      | cons value values =>
          have headEvaluation := evaluation.head
          have tailEvaluation := evaluation.tail
          let read :
              AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
                targetTemps allocation memory fvarId value := reads.1
          obtain ⟨surfaceTail, clightTail, valuesTail, emissionTail, lengthTail, loweringTail,
              evaluationTail, relatedTail⟩ :=
            ih (fun argument member => variables argument (List.mem_cons_of_mem _ member))
              tailEvaluation reads.2
          have sourceRead : sourceState.read fvarId = some value := headEvaluation.fvar_read
          have actualEmission : Direct.ofImpureType sourceType = .ok read.sourceSurfaceType :=
            Direct.Context.local_type read.argumentEmission typeLookup
          have surface_eq : read.sourceSurfaceType = surfaceType :=
            Except.ok.inj (actualEmission.symm.trans surfaceEmission)
          have type_eq : read.sourceBinding.type = type := by
            have translation := read.sourceTypeTranslation
            rw [surface_eq, typeTranslation] at translation
            exact (Except.ok.inj translation).symm
          have decay :
              ToClight.decayArray (ToClight.localExpr read.sourceBinding) =
                ToClight.localExpr read.sourceBinding := by
            simpa only [AllocationCapturedLocalRead.generatedLocalBindingCertificate,
              SemanticBridge.GeneratedLocalBindingCertificate.ofResolution] using
              RuntimeRefinement.generatedLocal_decay_of_impureType
                read.generatedLocalBindingCertificate
                actualEmission
          have expressionType :
              (ToClight.decayArray (ToClight.localExpr read.sourceBinding)).typeOf = type := by
            rw [decay]
            simpa [ToClight.localExpr, read.sourceKind, Clight.Expr.typeOf] using type_eq
          have canonical : Scalar.CanonicalFor read.sourceBinding.type read.targetValue :=
            (sourceTyped.generatedAt sourceRead typeLookup).canonicalFor actualEmission
              read.sourceTypeTranslation read.valueRelated.representation
          have cast :
              (clightModel program runtime).cast read.targetValue
                  (ToClight.decayArray (ToClight.localExpr read.sourceBinding)).typeOf type
                  memory =
                some read.targetValue := by
            rw [expressionType, ← type_eq]
            exact Scalar.cast_canonical (Memory.scalarContext program.composites) canonical
          refine ⟨.local read.sourceName read.sourceSurfaceType :: surfaceTail,
            ToClight.decayArray (ToClight.localExpr read.sourceBinding) :: clightTail,
            read.targetValue :: valuesTail, ?_, by simp [lengthTail], ?_,
            .cons read.evaluation cast evaluationTail, .cons read.valueRelated relatedTail⟩
          · rw [List.mapM_cons]
            simp only [Direct.emitArg, read.argumentEmission, emissionTail]
            rfl
          · rw [ToClight.lowerExprList, StateT.run_bind, read.lowerExpression]
            change
              (do
                let tail ← ToClight.lowerExprList LP64ClightContext.context surfaceTail
                pure (([] : List Clight.Statement) ++ tail.1,
                  ToClight.decayArray (ToClight.localExpr read.sourceBinding) :: tail.2)).run
                  loweringState = _
            rw [StateT.run_bind, loweringTail]
            rfl
  | erased _ _ =>
      intro values variables _ _
      exact absurd rfl (variables .erased (by simp))

/-- Variable arguments have `CallArgumentsSetups` with the empty setup: `callArguments` at every
typed source state. -/
theorem callArgumentsSetups_of_variables
    {primitives : Runtime.Primitives}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {arguments : List (Arg .impure)}
    {types : List Clight.CType}
    (argumentTypes : CallArgumentTypes directContext arguments types)
    (variables : ∀ argument ∈ arguments, argument ≠ .erased) :
    CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
      arguments types := by
  intro sourceState loweringState targetTemps allocation memory values sourceTyped evaluation
    relation reads
  obtain ⟨surfaceArguments, clightArguments, argumentValues, emission, length, lowering,
      argumentEvaluation, argumentsRelated⟩ :=
    callArguments sourceTyped argumentTypes variables evaluation reads
  exact ⟨{
    surfaceArguments
    setup := []
    clightArguments
    finalState := loweringState
    finalTemps := targetTemps
    finalMemory := memory
    laterAllocation := allocation
    argumentValues
    emission
    length
    lowering
    locals_eq := rfl
    variables_eq := rfl
    labelsEmpty := rfl
    setupRuns := fun _ _ _ _ runs => runs
    preservation := Memory.State.PreservesExistingBlocks.refl memory
    allocationExtension := BlockAllocation.Extends.refl allocation
    sourceFrontier := rfl
    finalRelation := relation
    argumentEvaluation
    argumentsRelated
    tempsKept := fun _ _ => rfl }⟩

end AllocationRemainingFVarReads

namespace FundefCallLet

/--
The emission of the `let` of a `FundefCallLet` is the single assignment of the call of `g`'s
global designator to the `let`'s local, and that assignment lowers to the setup `setup` of the
arguments, the call of the designator of `g`'s function definition (of type `.function
parameterTypes resultType convention`) into a fresh temporary of the lowering state after the
arguments, and the store into the local, for argument expressions that emit, one for each
parameter, and lower with the setup `setup`. `CallLet.lowering_setup` is its instance at an
internal function of the module.
-/
theorem lowering_setup
    {program : CheckedProgram}
    {directContext : Direct.Context}
    {caller : Clight.Function}
    {declaration : LetDecl .impure}
    (call : FundefCallLet program directContext caller declaration)
    {loweringState : ToClight.State}
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    {argumentState : ToClight.State}
    {surfaceArguments : List Surface.Expr}
    {setup : List Clight.Statement}
    {clightArguments : List Clight.Expr}
    (argumentsEmission :
      call.arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments)
    (argumentsLength : surfaceArguments.length = call.parameterTypes.length)
    (argumentsLowering :
      (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
        .ok ((setup, clightArguments), argumentState))
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
        call.resultType) :
    Direct.emitLet directContext declaration =
        .ok
          [projectionSurfaceStatement destination
            (.global call.info.cName call.functionSurfaceType) surfaceArguments
            destination.destinationSurfaceType] ∧
      (ToClight.lowerStatement LP64ClightContext.context
        (projectionSurfaceStatement destination
          (.global call.info.cName call.functionSurfaceType) surfaceArguments
          destination.destinationSurfaceType)).run loweringState =
        .ok
          (.sequence
            (.sequence (Clight.Statement.makeSeq setup)
              (.call (some fresh.identifier)
                (.variable call.identifier
                  (.function call.parameterTypes call.resultType call.convention))
                clightArguments))
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (.tempVariable fresh.identifier call.resultType)),
            fresh.finalState) := by
  have resultSurface_eq : destination.destinationSurfaceType = call.resultSurfaceType :=
    Except.ok.inj (destination.typeEmission.symm.trans call.resultEmission)
  have arity : call.info.signature.params.toList.length = surfaceArguments.length := by
    rw [argumentsLength, ← call.parameterCount, Array.length_toList]
  have filtered :
      Direct.filterArguments (fun parameter => parameter.type.isVoid)
          call.info.signature.params.toList surfaceArguments =
        .ok surfaceArguments :=
    filterArguments_of_present call.parametersPresent arity
  have nonempty : surfaceArguments.isEmpty = false := by
    cases surfaceArguments with
    | nil =>
        exact absurd (List.eq_nil_of_length_eq_zero argumentsLength.symm)
          call.parametersNonempty
    | cons _ _ => rfl
  have parameters : call.info.signature.params.isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro hisEmpty
    apply call.parametersNonempty
    apply List.eq_nil_of_length_eq_zero
    rw [← call.parameterCount]
    exact Array.isEmpty_iff_size_eq_zero.mp hisEmpty
  have reference :
      Direct.leanFunctionReference call.info declaration.type =
        .ok (.global call.info.cName call.functionSurfaceType) := by
    unfold Direct.leanFunctionReference
    rw [destination.typeEmission]
    simp only [call.referenceMode, parameters]
    exact call.globalEmission
  have assignment :
      Direct.assignment declaration
          (.call (.global call.info.cName call.functionSurfaceType) surfaceArguments
            destination.destinationSurfaceType) =
        .ok
          (projectionSurfaceStatement destination
            (.global call.info.cName call.functionSurfaceType) surfaceArguments
            destination.destinationSurfaceType) := by
    rw [Direct.assignment, destination.typeEmission]
    rfl
  have arguments : Direct.emitArgs directContext call.arguments = .ok surfaceArguments :=
    argumentsEmission
  have full :
      Direct.emitFullApplication directContext declaration call.name call.arguments =
        .ok
          [projectionSurfaceStatement destination
            (.global call.info.cName call.functionSurfaceType) surfaceArguments
            destination.destinationSurfaceType] := by
    simp only [Direct.emitFullApplication,
        EmitC.Utf8.Expr.bytesIsVoid_eq, call.infoRequired, arguments, arity,
      bne_self_eq_false, call.callMode, reference, nonempty, filtered,
      destination.typeEmission, assignment, Bind.bind, Pure.pure, Except.bind, Except.pure]
    rfl
  have emission :
      Direct.emitLet directContext declaration =
        .ok
          [projectionSurfaceStatement destination
            (.global call.info.cName call.functionSurfaceType) surfaceArguments
            destination.destinationSurfaceType] := by
    unfold Direct.emitLet
    rw [destination.typeEmission]
    simp only [call.value_eq]
    exact full
  have leftLowering :=
    SemanticBridge.lower_local_lvalue LP64ClightContext.context loweringState
      destination.generatedLocal.binding (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType destination.generatedLocal.resolves
      destination.generatedLocal.kind
  have functionLowering :=
    ToClight.lower_global_expression LP64ClightContext.context loweringState call.info.cName
      call.functionSurfaceType call.identifier
      (.function call.parameterTypes call.resultType call.convention)
      call.identifierResolution call.functionTypeTranslation
  have decay :
      ToClight.decayArray
          (.variable call.identifier
            (.function call.parameterTypes call.resultType call.convention)) =
        .variable call.identifier
          (.function call.parameterTypes call.resultType call.convention) := by
    simp [ToClight.decayArray, Clight.Expr.typeOf]
  rw [decay] at functionLowering
  have resultLowering :
      ToClight.ofType LP64ClightContext.context destination.destinationSurfaceType =
        .ok call.resultType := by
    rw [resultSurface_eq]
    exact call.resultTranslation
  have nonvoid : destination.destinationSurfaceType ≠ .void := by
    intro isVoid
    rcases Direct.ofImpureType_result_cases destination.typeEmission with
        h | h | h | h | h | h | h | h <;>
      rw [isVoid] at h <;> cases h
  have assignmentLowering :=
    lowerStatement_assign_call_of_argumentSetup nonvoid leftLowering functionLowering
      argumentsLowering resultLowering fresh.lower
  exact ⟨emission, by
    simpa [projectionSurfaceStatement, ToClight.assignLValue] using
      assignmentLowering⟩

end FundefCallLet

namespace CallLet

/--
The emission of the `let` of a `CallLet` is the single assignment of the call of `g`'s global
designator to the `let`'s local, and that assignment lowers to the setup `setup` of the
arguments, the call of `g`'s Clight function into a fresh temporary of the lowering state after
the arguments, and the store into the local, for argument expressions that emit, one for each
parameter, and lower with the setup `setup`: `FundefCallLet.lowering_setup` at
`CallLet.toFundef`.
-/
theorem lowering_setup
    {program : CheckedProgram}
    {directContext : Direct.Context}
    {caller : Clight.Function}
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure}
    (call : CallLet program directContext caller functions declaration)
    {loweringState : ToClight.State}
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    {argumentState : ToClight.State}
    {surfaceArguments : List Surface.Expr}
    {setup : List Clight.Statement}
    {clightArguments : List Clight.Expr}
    (argumentsEmission :
      call.arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments)
    (argumentsLength : surfaceArguments.length = call.function.parameters.length)
    (argumentsLowering :
      (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
        .ok ((setup, clightArguments), argumentState))
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
        call.function.returnType) :
    Direct.emitLet directContext declaration =
        .ok
          [projectionSurfaceStatement destination
            (.global call.info.cName call.functionSurfaceType) surfaceArguments
            destination.destinationSurfaceType] ∧
      (ToClight.lowerStatement LP64ClightContext.context
        (projectionSurfaceStatement destination
          (.global call.info.cName call.functionSurfaceType) surfaceArguments
          destination.destinationSurfaceType)).run loweringState =
        .ok
          (.sequence
            (.sequence (Clight.Statement.makeSeq setup)
              (.call (some fresh.identifier)
                (.variable call.identifier (ClightSemantics.functionType call.function))
                clightArguments))
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (.tempVariable fresh.identifier call.function.returnType)),
            fresh.finalState) :=
  call.toFundef.lowering_setup destination argumentsEmission
    (by simpa [CallLet.toFundef, CallLetTarget.toFundef] using argumentsLength) argumentsLowering
    fresh

end CallLet

/--
`ExternCallLet program directContext caller functions declaration` is the compiler side of the
`let` `declaration` of the generated function `caller`, when its value is the full application of
a declaration that the emitter calls as the standard extern `cName`: its `CallLetTarget`, the
emitter's function table entry `info` of `name` (with no `void` or erased parameter, one for each
parameter of `function`), the emitted arguments `surfaceArguments`, the result type
`resultSurfaceType` of `info`, and the resolution of `cName` to `identifier`, whose function has
the type of the emitted designator of `cName`.
-/
structure ExternCallLet (program : CheckedProgram) (directContext : Direct.Context)
    (caller : Clight.Function) (functions : Name → Option Clight.Function)
    (declaration : LetDecl .impure) : Type
    extends CallLetTarget program directContext caller functions declaration where
  info : Direct.FunctionInfo
  infoRequired : Direct.requireFunction directContext name = .ok info
  cName : String
  callMode : info.callMode = .standardExtern cName
  parametersPresent :
    ∀ parameter ∈ info.signature.params.toList,
      (parameter.type.isVoid || parameter.type.isErased) = false
  surfaceArguments : List Surface.Expr
  argumentsEmission :
    arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments
  infoResult : info.resultType = .ok resultSurfaceType
  identifierResolution : LP64ClightContext.context.identifier cName = some identifier
  functionTypeTranslation :
    ToClight.ofType LP64ClightContext.context
        (.function resultSurfaceType
          (surfaceArguments.map fun argument => argument.typeOf.decayArgument)) =
      .ok (ClightSemantics.functionType function)
  parameterCount : info.signature.params.size = function.parameters.length

namespace ExternCallLet

/--
The emission of the `let` of an `ExternCallLet` is the single assignment of the call of the
runtime designator of `cName` (`Direct.runtimeFunction`) to the `let`'s local, and that assignment
lowers to the setup `setup` of the arguments, the call of the Clight function `function` defined
under `cName`'s identifier into a fresh temporary of the lowering state after the arguments, and
the store into the local, when the emitted arguments, one for each parameter, lower with the setup
`setup`.
-/
theorem lowering_setup
    {program : CheckedProgram}
    {directContext : Direct.Context}
    {caller : Clight.Function}
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure}
    (call : ExternCallLet program directContext caller functions declaration)
    {loweringState : ToClight.State}
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    {argumentState : ToClight.State}
    {setup : List Clight.Statement}
    {clightArguments : List Clight.Expr}
    (argumentsLength : call.surfaceArguments.length = call.function.parameters.length)
    (argumentsLowering :
      (ToClight.lowerExprList LP64ClightContext.context call.surfaceArguments).run
          loweringState =
        .ok ((setup, clightArguments), argumentState))
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
        call.function.returnType) :
    Direct.emitLet directContext declaration =
        .ok
          [projectionSurfaceStatement destination
            (Direct.runtimeFunction call.cName call.resultSurfaceType call.surfaceArguments)
            call.surfaceArguments call.resultSurfaceType] ∧
      (ToClight.lowerStatement LP64ClightContext.context
        (projectionSurfaceStatement destination
          (Direct.runtimeFunction call.cName call.resultSurfaceType call.surfaceArguments)
          call.surfaceArguments call.resultSurfaceType)).run loweringState =
        .ok
          (.sequence
            (.sequence (Clight.Statement.makeSeq setup)
              (.call (some fresh.identifier)
                (.variable call.identifier (ClightSemantics.functionType call.function))
                clightArguments))
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (.tempVariable fresh.identifier call.function.returnType)),
            fresh.finalState) := by
  have resultSurface_eq : destination.destinationSurfaceType = call.resultSurfaceType :=
    Except.ok.inj (destination.typeEmission.symm.trans call.resultEmission)
  have arity : call.info.signature.params.toList.length = call.surfaceArguments.length := by
    rw [argumentsLength, ← call.parameterCount, Array.length_toList]
  have filtered :
      Direct.filterArguments
          (fun parameter => parameter.type.isVoid || parameter.type.isErased)
          call.info.signature.params.toList call.surfaceArguments =
        .ok call.surfaceArguments :=
    filterArguments_of_present call.parametersPresent arity
  have assignment :
      Direct.assignment declaration
          (Direct.runtimeCall call.cName call.resultSurfaceType call.surfaceArguments) =
        .ok
          (projectionSurfaceStatement destination
            (Direct.runtimeFunction call.cName call.resultSurfaceType call.surfaceArguments)
            call.surfaceArguments call.resultSurfaceType) := by
    rw [Direct.assignment, destination.typeEmission]
    rfl
  have arguments : Direct.emitArgs directContext call.arguments = .ok call.surfaceArguments :=
    call.argumentsEmission
  have full :
      Direct.emitFullApplication directContext declaration call.name call.arguments =
        .ok
          [projectionSurfaceStatement destination
            (Direct.runtimeFunction call.cName call.resultSurfaceType call.surfaceArguments)
            call.surfaceArguments call.resultSurfaceType] := by
    simp only [Direct.emitFullApplication,
        EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq, call.infoRequired, arguments, arity,
      bne_self_eq_false, call.callMode, filtered, call.infoResult, assignment, Bind.bind,
      Pure.pure, Except.bind, Except.pure]
    rfl
  have emission :
      Direct.emitLet directContext declaration =
        .ok
          [projectionSurfaceStatement destination
            (Direct.runtimeFunction call.cName call.resultSurfaceType call.surfaceArguments)
            call.surfaceArguments call.resultSurfaceType] := by
    unfold Direct.emitLet
    rw [destination.typeEmission]
    simp only [call.value_eq]
    exact full
  have leftLowering :=
    SemanticBridge.lower_local_lvalue LP64ClightContext.context loweringState
      destination.generatedLocal.binding (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType destination.generatedLocal.resolves
      destination.generatedLocal.kind
  have functionLowering :=
    ToClight.lower_global_expression LP64ClightContext.context loweringState call.cName
      (.function call.resultSurfaceType
        (call.surfaceArguments.map fun argument => argument.typeOf.decayArgument))
      call.identifier (ClightSemantics.functionType call.function)
      call.identifierResolution call.functionTypeTranslation
  have decay :
      ToClight.decayArray
          (.variable call.identifier (ClightSemantics.functionType call.function)) =
        .variable call.identifier (ClightSemantics.functionType call.function) := by
    simp [ToClight.decayArray, Clight.Expr.typeOf, ClightSemantics.functionType]
  rw [decay] at functionLowering
  have nonvoid : call.resultSurfaceType ≠ .void := by
    rw [← resultSurface_eq]
    intro isVoid
    rcases Direct.ofImpureType_result_cases destination.typeEmission with
        h | h | h | h | h | h | h | h <;>
      rw [isVoid] at h <;> cases h
  have assignmentLowering :=
    lowerStatement_assign_call_of_argumentSetup nonvoid leftLowering functionLowering
      argumentsLowering call.resultTranslation fresh.lower
  exact ⟨emission, by
    simpa [projectionSurfaceStatement, ToClight.assignLValue, Direct.runtimeFunction]
      using assignmentLowering⟩

end ExternCallLet

namespace LocatedEntryRelation

/--
The call of a call `let` from its located entry: for a `let` `declaration` of the generated function
`lowered.function` with the `FundefLetTarget` `target` (a callee that is a function definition of
the assembled program, internal or external), whose value steps from the typed source state
`sourceState` to `evaluatedState` with result `value`, if every typed call of `target.name` of the
primitives' call relation keeps the local reads and has a `FundefCallRunAt good` of
`target.fundef` (`calls`), every world that extends the entry world with the same source
frontier and every memory that keeps the existing blocks of the entry memory satisfy `good` with
`sourceState` (`goodAt`), the arguments have the parameter types
of every declaration of `P` named `target.name` (`CallParameterTypes`) and every result of a call of
`target.name` with the result type of a declaration of `P` named `target.name` (`ModuleResultTyped`)
is a value of the `let`'s type, then `value` is a value of the `let`'s type, and the arguments have
a `CallArgumentsSetup` `setup` (from `argumentsSetup`), after which the call of the argument
expressions into the destination local `destination` through every fresh temporary `fresh` of the
lowering state after the arguments is a `LetCall`.
-/
theorem exists_letCall
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : LeanCodegen.Runtime.State}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {value : LeanCodegen.Runtime.Value}
    (located :
      LocatedEntryRelation program runtime projectionIds directContext
        lowered.function lowered.stringTable functionContinuation loweringState targetLocals
        targetTemps allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail
        root)
    (target : FundefLetTarget program directContext lowered.function declaration)
    (calls :
      ∀ values state finalState result,
        typedCalls P primitives.call target.name values state finalState result →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            FundefCallRunAt good program runtime projectionIds target.fundef
              target.parameterTypes (ModuleResultTyped P target.name) values state finalState
              result)
    (goodAt :
      ∀ later memory, allocation.Extends later → later.sourceNext = allocation.sourceNext →
        targetMemory.PreservesExistingBlocks memory → good later sourceState memory)
    (parameterTypes :
      ∀ d ∈ P, d.name = target.name →
        CallParameterTypes directContext target.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        target.arguments.toList target.parameterTypes)
    (resultTyped :
      ∀ values state finalState result,
        primitives.call target.name values state finalState result →
          ModuleResultTyped P target.name result → GeneratedValueType result declaration.type)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
        evaluatedState value)
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration) :
    GeneratedValueType value declaration.type ∧
      ∃ (values : List LeanCodegen.Runtime.Value)
        (setup :
          CallArgumentsSetup program runtime projectionIds directContext loweringState
            targetLocals targetTemps allocation sourceState targetMemory target.arguments.toList
            target.parameterTypes values),
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context setup.finalState
            target.resultType,
          Nonempty
            (LetCall program runtime projectionIds good targetLocals setup.finalTemps
              setup.laterAllocation sourceState evaluatedState setup.finalMemory target.fundef
              target.parameterTypes target.resultType target.convention target.identifier
              setup.clightArguments (setup.rebaseDestination destination) fresh value) := by
  rcases target with ⟨name, arguments, value_eq, identifier, fundef, calleeTypes, resultType,
    convention, fundefTyped, member, definitionNamesNodup, identifierAbsent, argumentTypes,
    resultSurfaceType, resultEmission, resultTranslation⟩
  have callStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.fap name arguments) evaluatedState value := by
    simpa only [value_eq] using valueStep
  obtain ⟨values, sourceArguments, sourceCall⟩ :
      ∃ values,
        EvalArgs (Runtime.model primitives) sourceState arguments.toList values ∧
          primitives.call name values sourceState evaluatedState value := by
    have invert :
        ∀ {model : RuntimeModel} {state finalState : model.State} {type : Lean.Expr}
          {name : Name} {arguments : Array (Arg .impure)} {result : model.Value},
          EvalLet model state type (.fap name arguments) finalState result →
            ∃ values, EvalArgs model state arguments.toList values ∧
              model.call name values state finalState result := by
      intro model state finalState type name arguments result evaluation
      cases evaluation with
      | fullApply arguments calling => exact ⟨_, arguments, calling⟩
    exact invert callStep
  obtain ⟨keepsReads, run⟩ :=
    calls values sourceState evaluatedState value
      (CallParameterTypes.typedCall parameterTypes sourceTyped sourceArguments sourceCall)
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have argumentsReady : Every (ArgReady lexicalEntry.scope) arguments.toList := by
    have letReady := LeanCodegen.CodeReady.letDecl_value lexicalEntry.ready
    rw [value_eq] at letReady
    exact letReady.2
  obtain ⟨setup⟩ :=
    argumentsSetup sourceTyped sourceArguments located.entry.invariant.state
      (lexicalEntry.capturedReads.evalArgsRemainingFVarReads argumentsReady
        sourceArguments)
  obtain ⟨destinationBlock, destinationLookup⟩ := located.letTargetLookup destination
  have destinationType : destination.generatedLocal.binding.type = resultType := by
    have translation :
        ToClight.ofType LP64ClightContext.context resultSurfaceType =
          .ok destination.generatedLocal.binding.type :=
      (congrArg (ToClight.ofType LP64ClightContext.context)
        (Except.ok.inj (destination.typeEmission.symm.trans resultEmission))).symm.trans
        destination.generatedLocal.typeTranslation
    exact Except.ok.inj (translation.symm.trans resultTranslation)
  have byValue :=
    generatedLocal_byValue_of_impureType destination.generatedLocal destination.typeEmission
  have goodNow : good setup.laterAllocation sourceState setup.finalMemory :=
    goodAt _ _ setup.allocationExtension setup.sourceFrontier setup.preservation
  have valueTyped : GeneratedValueType value declaration.type := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, typed⟩ :=
      run (LocalBlock targetLocals) setup.laterAllocation setup.finalMemory _ lowered.function
        targetLocals setup.finalTemps .stop identifier setup.finalRelation.runtime goodNow
        (fun _ member => by
          obtain ⟨_, _, lookup⟩ := member
          exact setup.finalRelation.callerLocals.blockValid lookup)
        setup.argumentsRelated (evalExprList_casted setup.argumentEvaluation)
    exact resultTyped values sourceState evaluatedState value sourceCall typed
  have untypedRun :
      FundefCallRunAt good program runtime projectionIds fundef calleeTypes (fun _ => True)
        values sourceState evaluatedState value := by
    intro reserved laterAllocation memory argumentValues caller callerLocals callerTemps
      continuation temporary relation holds valid related casted
    obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        kept, valueRelated, -⟩ :=
      run reserved laterAllocation memory argumentValues caller callerLocals callerTemps
        continuation temporary relation holds valid related casted
    exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      kept, valueRelated, trivial⟩
  have resultCasted :
      ∀ (laterAllocation : BlockAllocation) (target : Value), laterAllocation.ValueRelation value target →
        ClightSemantics.CastedValue (clightModel program runtime)
          destination.generatedLocal.binding.type target := by
    intro laterAllocation target related memory
    exact Scalar.cast_canonical (Memory.scalarContext program.composites)
      (valueTyped.canonicalFor destination.typeEmission destination.generatedLocal.typeTranslation
        related.representation)
  let resolution :=
    ((Laws.globalEnvironment program runtime setup.finalMemory).toProgramGlobalEnvironment
        definitionNamesNodup).resolveFunction targetLocals identifier fundef
      (ClightSemantics.FunctionEntry1LocalAllocation.localAbsent
        located.entry.invariant.localEntry.functionAllocation identifierAbsent)
      member
  exact ⟨valueTyped, values, setup, fun _ =>
    ⟨⟨_, untypedRun, goodNow, keepsReads, resolution, fundefTyped, _, setup.argumentEvaluation,
      setup.argumentsRelated,
      destinationType, _, destinationLookup, byValue, resultCasted⟩⟩⟩

end LocatedEntryRelation

/--
The statement `{ setup; t = g(arguments); } x = t;` of `let x := g arguments` runs as in
`moduleCallAssignment_after_of_avoids`, and the memory of its outcome preserves the root frame
`frame` (`RootFrame.Preserves`, `True` at `none`) when the memory `memory` after the setup does,
under the root premises of `frame` (`RootFrame.Premises`) and a world `allocation` that the root
allocation `rootAllocation` extends: the call keeps the reserved blocks, which `allocation`
avoids and which are valid in `memory`, and the store writes the destination local, whose block
is not reserved. The call invariant `good` of `call` holds at the outcome's world, `evaluated` and
the memory after the call.
-/
theorem GeneratedFunctionStateRelation.moduleCallAssignment_after_of_rootFrame
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {frame : Option RootFrame}
    {caller : Clight.Function}
    {fundef : Clight.Fundef}
    {parameterTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {setupTemps temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {source evaluated : LeanCodegen.Runtime.State}
    {setupMemory memory : Memory.State}
    {setup : Clight.Statement}
    (premises : RootFrame.Premises frame locals rootAllocation)
    (extension : rootAllocation.Extends allocation)
    (preserved : RootFrame.Preserves frame memory)
    (setupRuns :
      StatementRuns program runtime caller locals setup setupTemps setupMemory temps memory)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites locals allocation source
        memory)
    {identifier : Clight.Ident}
    {clightArguments : List Clight.Expr}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState resultType}
    {result : LeanCodegen.Runtime.Value}
    (call :
      LetCall program runtime projectionIds good locals temps allocation source evaluated memory
        fundef parameterTypes resultType convention identifier clightArguments destination
        fresh result)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)) :
    ∃ outcome : LetCallOutcome program runtime projectionIds locals allocation source evaluated
        memory destination result,
      RootFrame.Preserves frame outcome.finalMemory ∧
      good outcome.laterAllocation evaluated outcome.callMemory ∧
      ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.executing caller
            (.sequence
              (.sequence setup
                (.call (some fresh.identifier)
                  (.variable identifier (.function parameterTypes resultType convention))
                  clightArguments))
              (.assign (ToClight.localExpr destination.generatedLocal.binding)
                (.tempVariable fresh.identifier resultType)))
            continuation locals setupTemps setupMemory)
          traces
          (.executing caller .skip continuation locals
            (temps.set fresh.identifier outcome.resultValue) outcome.finalMemory) := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · obtain ⟨outcome, _, finalGood, steps⟩ :=
      moduleCallAssignment_after_of_avoids (reserved := fun _ => False) setupRuns relation call
        continuation (fun _ _ impossible => impossible) (fun _ impossible => impossible.elim)
    exact ⟨outcome, trivial, finalGood, steps⟩
  · have reservedValid : ∀ block, reserved block → rootMemory.validBlock block := premises.1
    have preservedReserved : rootMemory.PreservesReservedBlocks reserved memory := preserved
    obtain ⟨outcome, callFrame, finalGood, steps⟩ :=
      moduleCallAssignment_after_of_avoids setupRuns relation call continuation
        (extension.avoids premises.2.1 fun block isReserved =>
          Nat.lt_of_lt_of_le (reservedValid block isReserved) premises.2.2.1)
        (fun block isReserved => preservedReserved.validBlock (reservedValid block isReserved))
    exact ⟨outcome,
      (preservedReserved.trans callFrame).assignLocation (assignedMemory := outcome.finalMemory)
        (premises.2.2.2 outcome.destinationLookup) outcome.assignment,
      finalGood, steps⟩

/-- The calls of a `CallLetTarget` under `CallsRefineAt good`: every typed call of its name keeps
the local reads and has a `FundefCallRunAt good` of the internal definition of its function
(`ClightCallRunAt.fundefCallRunAt`), the `calls` premise of `fundefCallLetAt_of_lowering` at
`CallLetTarget.toFundef`. -/
theorem CallsRefineAt.fundefCalls
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List LeanCodegen.Runtime.Value → LeanCodegen.Runtime.State →
        LeanCodegen.Runtime.State → LeanCodegen.Runtime.Value → Prop}
    (refines : CallsRefineAt good program runtime projectionIds P functions calls)
    {directContext : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    (target : CallLetTarget program directContext caller functions declaration) :
    ∀ values state finalState result,
      typedCalls P calls target.toFundef.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          FundefCallRunAt good program runtime projectionIds target.toFundef.fundef
            target.toFundef.parameterTypes (ModuleResultTyped P target.toFundef.name) values
            state finalState result := fun values state finalState result typed =>
  let ⟨reads, run⟩ :=
    refines target.name values state finalState result typed target.function
      target.functionLookup
  ⟨reads, run.fundefCallRunAt⟩

namespace LocatedRecursiveWith

/-- `LocatedRecursiveWith` at the one entry premise `premise` holds when, from the root premises
of the frame (`RootFrame.Premises`), every located entry at which `premise` holds on the entry
world, source state and target memory, with a typed source state satisfying the invariant
(`InvariantHolds`), a world that the root allocation extends and a memory preserving the frame
(`RootFrame.Preserves`), has the recursive simulation of every source execution. -/
theorem intro_entryPremise
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {premise : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    (recursive :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : LeanCodegen.Runtime.State},
        RootFrame.Premises frame targetLocals rootAllocation →
        LocatedEntryRelation program runtime projectionIds directContext lowered.function
            lowered.stringTable functionContinuation loweringState targetLocals targetTemps
            allocation targetMemory sourceJoins sourceState code clightTail root →
        premise allocation sourceState targetMemory →
        SourceStateTyped directContext sourceState →
        InvariantHolds invariant sourceState →
        rootAllocation.Extends allocation →
        RootFrame.Preserves frame targetMemory →
        Exec (Runtime.model primitives) sourceJoins sourceState code sourceResult →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation
            (PinnedResultRelation resultRelation sourceResult)
            directContext LP64ClightContext.context loweringState
            (Clight1FunctionEntry program runtime) lowered.function
            executionContinuation targetLocals targetTemps targetMemory
            sourceJoins sourceState code sourceResult clightTail)) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root [premise] := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
    rcases invariant with _ | invariant
  · exact fun located entry typed extension execution =>
      recursive trivial located entry typed trivial extension trivial execution
  · exact fun located entry typed holds extension execution =>
      recursive trivial located entry typed holds extension trivial execution
  · intro valid avoids below unreserved _ _ _ _ _ located entry typed extension preserved execution
    exact recursive ⟨valid, avoids, below, unreserved⟩ located entry typed trivial extension
      preserved execution
  · intro valid avoids below unreserved _ _ _ _ _ located entry typed holds extension preserved
      execution
    exact recursive ⟨valid, avoids, below, unreserved⟩ located entry typed holds extension
      preserved execution

/-- `LocatedRecursiveWith` at the one entry premise `premise` gives, under the root premises of the
frame (`RootFrame.Premises`), the recursive simulation of every source execution from a located
entry at which `premise` holds, with a typed source state satisfying the invariant
(`InvariantHolds`), a world that the root allocation extends and a memory preserving the frame
(`RootFrame.Preserves`). -/
theorem elim_entryPremise
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {premise : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code clightTail root [premise])
    (premises : RootFrame.Premises frame targetLocals rootAllocation)
    {loweringState : ToClight.State}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State}
    {sourceState : LeanCodegen.Runtime.State}
    (located :
      LocatedEntryRelation program runtime projectionIds directContext lowered.function
        lowered.stringTable functionContinuation loweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState code clightTail root)
    (entry : premise allocation sourceState targetMemory)
    (typed : SourceStateTyped directContext sourceState)
    (holds : InvariantHolds invariant sourceState)
    (extension : rootAllocation.Extends allocation)
    (preserved : RootFrame.Preserves frame targetMemory)
    (execution : Exec (Runtime.model primitives) sourceJoins sourceState code sourceResult) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation resultRelation sourceResult)
        directContext LP64ClightContext.context loweringState
        (Clight1FunctionEntry program runtime) lowered.function
        executionContinuation targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult clightTail) := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
    rcases invariant with _ | invariant
  · exact recursive located entry typed extension execution
  · exact recursive located entry typed holds extension execution
  · exact recursive premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 located entry typed
      extension preserved execution
  · exact recursive premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 located entry typed holds
      extension preserved execution

/-- An entry premise `premise` that holds at every world that the root allocation extends and every
source state of the invariant, at every memory (`discharge`), can be dropped: a
`LocatedRecursiveWith` at the one entry premise `premise` is one with no entry premise. -/
theorem drop_entryPremise
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {premise : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    (discharge :
      ∀ allocation sourceState targetMemory, rootAllocation.Extends allocation →
        InvariantHolds invariant sourceState → premise allocation sourceState targetMemory)
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code clightTail root [premise]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root :=
  intro fun premises located typed holds extension preserved execution =>
    recursive.elim_entryPremise premises located (discharge _ _ _ extension holds) typed holds
      extension preserved execution

/--
**A call `let` of a function definition, internal or external, for every lowering of the call,
at every root frame, invariant, result relation and call invariant `good` of the world, the
source state and the memory, at the entry premise `good`.**

For a `let` of the generated function `lowered.function` with the `FundefLetTarget` `target`,
followed by the Clight tail `clightTail`, every recursive simulation `LocatedRecursiveWith` of the
continuation `next` at `clightTail`, the root `root` and the entry premise `good` extends to the
`let` at the entry premise `good`, when the `let` preserves the invariant (`preserves`,
`LetPreservesWith`, `True` at `none`), it is not a self tail call (`notTail`; the callee may be the
current function), every typed call of `target.name` of the primitives' call relation keeps the
local reads and has a `FundefCallRunAt good` of `target.fundef` (`calls`), the argument setup
keeps `good` (`setupKeeps`: from a related world, source state and memory of the invariant, in a
world that `rootAllocation` extends, to every world that extends it with the same source frontier
and every memory that keeps its existing blocks), the store of the call's result keeps `good`
(`storeKeeps`: from the world, the source state and the memory after the call of a
`LetCallOutcome` to its final memory and the source state with the result written, in a world that
`rootAllocation` extends, when that state satisfies the invariant), the arguments have the
parameter types of every declaration of `P` named `target.name` (`CallParameterTypes`) and a
`CallArgumentsSetup` in every state of the `let` (`argumentsSetup`), every result of a call of
`target.name` with the result type of a declaration of `P` named `target.name`
(`ModuleResultTyped`) is a value of the `let`'s type, and `callLowering` gives, for argument
expressions that emit, one for each of `target.parameterTypes`, and lower to a setup and
argument expressions, the emission of the `let` as the assignment of a call that lowers to the
setup followed by the call of `target.identifier` through a fresh temporary of the lowering state
after the arguments and the store into the local. The setup preserves every existing block, so it
keeps the frame and, by `setupKeeps`, `good`; the callee's `FundefCallRunAt good` is used, at the
world, the source state of the `let` and the memory after the setup, with the caller's locals and
the reserved blocks, which the world after the setup avoids, so the call keeps them and ends in
`good`; the result is then stored in the destination local, whose block is not reserved
(`GeneratedFunctionStateRelation.moduleCallAssignment_after_of_rootFrame`), and `storeKeeps`
gives `good` at the entry of the continuation. `callLetAt_of_lowering` is its instance at an
internal function of the module, and `fundefCallLet_of_lowering` its instance at
`good := fun _ _ _ => True`.
-/
theorem fundefCallLetAt_of_lowering
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    (setupKeeps :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄ ⦃sourceState : LeanCodegen.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄,
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
            sourceState memory →
          rootAllocation.Extends allocation → InvariantHolds invariant sourceState →
          allocation.Extends laterAllocation →
          laterAllocation.sourceNext = allocation.sourceNext →
          memory.PreservesExistingBlocks laterMemory →
          good allocation sourceState memory → good laterAllocation sourceState laterMemory)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (storeKeeps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : LeanCodegen.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : LeanCodegen.Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        rootAllocation.Extends outcome.laterAllocation →
          InvariantHolds invariant (evaluatedState.write declaration.fvarId result) →
          good outcome.laterAllocation evaluatedState outcome.callMemory →
          good outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    (target : FundefLetTarget program directContext lowered.function declaration)
    (calls :
      ∀ values state finalState result,
        typedCalls P primitives.call target.name values state finalState result →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            FundefCallRunAt good program runtime projectionIds target.fundef
              target.parameterTypes (ModuleResultTyped P target.name) values state finalState
              result)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = target.name →
        CallParameterTypes directContext target.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        target.arguments.toList target.parameterTypes)
    (callLowering :
      ∀ {loweringState argumentState : ToClight.State}
        (destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration)
        {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
        {clightArguments : List Clight.Expr},
        target.arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments →
        surfaceArguments.length = target.parameterTypes.length →
        (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
          .ok ((setup, clightArguments), argumentState) →
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
            target.resultType,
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
                          (.function target.parameterTypes target.resultType target.convention))
                        clightArguments))
                    (.assign (ToClight.localExpr destination.generatedLocal.binding)
                      (.tempVariable fresh.identifier target.resultType)),
                    fresh.finalState))
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call target.name arguments state finalState result →
          ModuleResultTyped P target.name result → GeneratedValueType result declaration.type)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [good]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root [good] := by
  refine intro_entryPremise fun premises located entryGood sourceTyped holds rootExtension preserved
    sourceExecution => ?_
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨valueTyped, _, setup, letCalls⟩ :=
    located.exists_letCall target calls
      (fun _ _ extension frontier preservation =>
        setupKeeps located.entry.invariant.state rootExtension holds extension frontier preservation
          entryGood)
      parameterTypes argumentsSetup
      resultTyped sourceTyped valueStep destination
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate setup.finalState target.resultType
  obtain ⟨letCall⟩ := letCalls fresh
  obtain ⟨_, _, prefixEmission, statementLowering⟩ :=
    callLowering destination setup.emission (by simpa using setup.length) setup.lowering fresh
  obtain ⟨_, childStatements, _, childEmission, _⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  let childClight : List Clight.Statement :=
    match (ToClight.lowerStatements LP64ClightContext.context childStatements).run
        fresh.finalState with
    | .ok (statements, _) => statements
    | .error _ => []
  obtain ⟨outcome, childFrame, callGood, _, steps⟩ :=
    GeneratedFunctionStateRelation.moduleCallAssignment_after_of_rootFrame
      (caller := lowered.function) premises (rootExtension.trans setup.allocationExtension)
      (preserved.existing premises setup.preservation)
      (setup.setup_runs lowered.function) setup.finalRelation letCall
      (.sequence (Clight.Statement.sourceSeq (childClight ++ clightTail)) executionContinuation)
  have evaluatedTyped : SourceStateTyped directContext evaluatedState :=
    fun read => sourceTyped ((letCall.reads _).symm.trans read)
  have childTyped :
      SourceStateTyped directContext
        (evaluatedState.write declaration.fvarId value) :=
    evaluatedTyped.writeEmitted destination.localEmission destination.typeEmission valueTyped
  have childExtension : rootAllocation.Extends outcome.laterAllocation :=
    (rootExtension.trans setup.allocationExtension).trans outcome.allocationExtension
  have childHolds := preserves.holds holds valueStep
  obtain ⟨child⟩ :=
    nextRecursive.elim_entryPremise premises
      (located.afterSetupLetCall (targetTemps := setup.finalTemps) notTail prefixEmission
        statementLowering
        (by
          simp [Clight.StatementList.declaredLabels, Clight.Statement.declaredLabels,
            Clight.Statement.declaredLabels_makeSeq, setup.labelsEmpty])
        setup.variables_eq setup.allocationExtension setup.preservation outcome)
      (storeKeeps outcome childExtension childHolds callGood)
      childTyped childHolds childExtension childFrame nextExecution
  have childClight_eq : child.simulation.clightStatements = childClight := by
    have surface_eq : child.simulation.surfaceStatements = childStatements :=
      Except.ok.inj (child.simulation.emission.symm.trans childEmission)
    have childLowering := child.simulation.lowering
    rw [surface_eq] at childLowering
    simp only [childClight, childLowering]
  rw [← childClight_eq] at steps
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail prefixEmission child.simulation.emission)
      statementLowering steps (by simp)
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

/--
**A call `let`, for every lowering of the call, at every root frame, invariant, result relation
and call invariant `good` of the world, the source state and the memory, at the entry premise
`good`.**

For a `let` of the generated function `lowered.function` with the `CallLetTarget` `target`,
followed by the Clight tail `clightTail`, every recursive simulation `LocatedRecursiveWith` of the
continuation `next` at `clightTail`, the root `root` and the entry premise `good` extends to the
`let` at the entry premise `good`, when the `let` preserves the invariant (`preserves`,
`LetPreservesWith`, `True` at `none`), it is not a self tail call (`notTail`; the callee may be the
current function), every typed call of the primitives' call relation refines under `good`
(`CallsRefineAt good P functions primitives.call`), the argument setup keeps `good`
(`setupKeeps`: from a related world, source state and memory of the invariant, in a world that
`rootAllocation` extends, to every world that extends it with the same source frontier and every
memory that keeps its existing blocks), the store of the call's result keeps `good`
(`storeKeeps`: from the world, the source state and the memory after the call of a
`LetCallOutcome` to its final memory and the source state with the result written, in a world that
`rootAllocation` extends, when that state satisfies the invariant), the arguments have the
parameter types of every declaration of `P` named `target.name` (`CallParameterTypes`) and a
`CallArgumentsSetup` in every state of the `let` (`argumentsSetup`), every result of a call of
`target.name` with the result type of a declaration of `P` named `target.name`
(`ModuleResultTyped`) is a value of the `let`'s type, and `callLowering` gives, for argument
expressions that emit, one for each parameter of `target.function`, and lower to a setup and
argument expressions, the emission of the `let` as the assignment of a call that lowers to the
setup followed by the call of `target.identifier` through a fresh temporary of the lowering state
after the arguments and the store into the local. The setup preserves every existing block, so it
keeps the frame and, by `setupKeeps`, `good`; the callee's `ClightCallRunAt good` is used, at the
world, the source state of the `let` and the memory after the setup, with the caller's locals and
the reserved blocks, which the world after the setup avoids, so the call keeps them and ends in
`good`; the result is then stored in the destination local, whose block is not reserved
(`GeneratedFunctionStateRelation.moduleCallAssignment_after_of_rootFrame`), and `storeKeeps`
gives `good` at the entry of the continuation. This is `fundefCallLetAt_of_lowering` at the internal
definition of `target.function` (`CallLetTarget.toFundef`, `CallsRefineAt.fundefCalls`).
-/
theorem callLetAt_of_lowering
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    (calls : CallsRefineAt good program runtime projectionIds P functions primitives.call)
    (setupKeeps :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄ ⦃sourceState : LeanCodegen.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄,
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
            sourceState memory →
          rootAllocation.Extends allocation → InvariantHolds invariant sourceState →
          allocation.Extends laterAllocation →
          laterAllocation.sourceNext = allocation.sourceNext →
          memory.PreservesExistingBlocks laterMemory →
          good allocation sourceState memory → good laterAllocation sourceState laterMemory)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (storeKeeps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : LeanCodegen.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : LeanCodegen.Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        rootAllocation.Extends outcome.laterAllocation →
          InvariantHolds invariant (evaluatedState.write declaration.fvarId result) →
          good outcome.laterAllocation evaluatedState outcome.callMemory →
          good outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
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
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [good]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root [good] :=
  fundefCallLetAt_of_lowering setupKeeps storeKeeps target.toFundef (calls.fundefCalls target)
    notTail parameterTypes argumentsSetup
    (fun {_ _} destination {_ _ _} argumentsEmission argumentsLength argumentsLowering fresh =>
      callLowering destination argumentsEmission
        (by simpa [CallLetTarget.toFundef] using argumentsLength) argumentsLowering fresh)
    resultTyped preserves nextRecursive

/--
**A call `let` of a function definition, internal or external, for every lowering of the call, at
every root frame, invariant and result relation**: `fundefCallLetAt_of_lowering` at
`good := fun _ _ _ => True`, with its entry premise added to `nextRecursive`
(`append_entryPremises`) and dropped (`drop_entryPremise`). For a `let` with the
`FundefLetTarget` `target`, every recursive simulation of the continuation extends to the `let`
when every typed call of `target.name` keeps the local reads and has a `FundefCallRunAt` of
`target.fundef` (`calls`), with the other premises of `fundefCallLetAt_of_lowering`.
`callLet_of_lowering` (internal functions) and `importCallLet` (`EF_external` declarations of the
functions of other modules, `Call/ImportLet.lean`) are its instances.
-/
theorem fundefCallLet_of_lowering
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (target : FundefLetTarget program directContext lowered.function declaration)
    (calls :
      ∀ values state finalState result,
        typedCalls P primitives.call target.name values state finalState result →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            FundefCallRunAt (fun _ _ _ => True) program runtime projectionIds target.fundef
              target.parameterTypes (ModuleResultTyped P target.name) values state finalState
              result)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = target.name →
        CallParameterTypes directContext target.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        target.arguments.toList target.parameterTypes)
    (callLowering :
      ∀ {loweringState argumentState : ToClight.State}
        (destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration)
        {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
        {clightArguments : List Clight.Expr},
        target.arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments →
        surfaceArguments.length = target.parameterTypes.length →
        (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
          .ok ((setup, clightArguments), argumentState) →
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
            target.resultType,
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
                          (.function target.parameterTypes target.resultType target.convention))
                        clightArguments))
                    (.assign (ToClight.localExpr destination.generatedLocal.binding)
                      (.tempVariable fresh.identifier target.resultType)),
                    fresh.finalState))
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call target.name arguments state finalState result →
          ModuleResultTyped P target.name result → GeneratedValueType result declaration.type)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  drop_entryPremise (fun _ _ _ _ _ => trivial)
    (fundefCallLetAt_of_lowering (good := fun _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
      target calls notTail parameterTypes argumentsSetup callLowering resultTyped preserves
      (nextRecursive.append_entryPremises [fun _ _ _ => True]))

/--
**A call `let`, for every lowering of the call, at every root frame, invariant and result
relation.**

For a `let` of the generated function `lowered.function` with the `CallLetTarget` `target`,
followed by the Clight tail `clightTail`, every recursive simulation `LocatedRecursiveWith` of the
continuation `next` at `clightTail` and the root `root` extends to the `let`, when the `let`
preserves the invariant (`preserves`, `LetPreservesWith`, `True` at `none`), it is not a self tail
call (`notTail`; the callee may be the current function), every typed call of the primitives' call
relation refines (`CallsRefine P functions primitives.call`), the arguments have the parameter
types of every declaration of `P` named `target.name` (`CallParameterTypes`) and a
`CallArgumentsSetup` in every state of the `let` (`argumentsSetup`), every result of a call of
`target.name` with the result type of a declaration of `P` named `target.name`
(`ModuleResultTyped`) is a value of the `let`'s type, and `callLowering` gives, for argument
expressions that emit, one for each parameter of `target.function`, and lower to a setup and
argument expressions, the emission of the `let` as the assignment of a call that lowers to the
setup followed by the call of `target.identifier` through a fresh temporary of the lowering state
after the arguments and the store into the local. The setup preserves every existing block, so it
keeps the frame; the callee's `ClightCallRun` is used with the caller's locals and the reserved
blocks, which the world after the setup avoids, so the call keeps them; the result is then stored
in the destination local, whose block is not reserved
(`GeneratedFunctionStateRelation.moduleCallAssignment_after_of_rootFrame`). This is
`fundefCallLet_of_lowering` at the internal definition of `target.function`
(`CallLetTarget.toFundef`); `callLet` (module functions) and `externCallLet` (standard externs)
are its instances.
-/
theorem callLet_of_lowering
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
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
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  fundefCallLet_of_lowering target.toFundef
    (CallsRefineAt.fundefCalls (calls.when (good := fun _ _ => True) (by intros; trivial))
      target)
    notTail parameterTypes argumentsSetup
    (fun {_ _} destination {_ _ _} argumentsEmission argumentsLength argumentsLowering fresh =>
      callLowering destination argumentsEmission
        (by simpa [CallLetTarget.toFundef] using argumentsLength) argumentsLowering fresh)
    resultTyped preserves nextRecursive

/--
**A call `let` of a module function, at every root frame, invariant and result relation**:
`callLet_of_lowering` at the `CallLet` `call` of the module declaration `call.name` with Clight
function `call.function` (`CallLet.lowering_setup`). Every recursive simulation
`LocatedRecursiveWith` of the continuation `next` at the Clight tail `clightTail` and the root
`root` extends to the `let`, when the `let` preserves the invariant (`preserves`), it is not a self
tail call (`notTail`; the callee may be the current function), every call of the primitives' call
relation on arguments of the callee's parameter types refines (`CallsRefine P functions
primitives.call`: it keeps the caller's local reads and the mapped Clight function has a
`ClightCallRun` for it), the arguments have the parameter types of every declaration of `P` named
`call.name` (`CallParameterTypes`) and a `CallArgumentsSetup` in every state of the `let`
(`argumentsSetup`: `callArgumentsSetups_of_variables` for variables, `callArgumentsSetups` with the
`lean_box` target for erased arguments), and every result of a call of `call.name` with the result
type of a declaration of `P` named `call.name` (`ModuleResultTyped`) is a value of the `let`'s
type. The setup runs first; the callee then runs its own Clight function from the caller's memory
after it through Clight1's internal-call semantics.
-/
theorem callLet
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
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
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  callLet_of_lowering calls call.toCallLetTarget notTail parameterTypes argumentsSetup
    (by
      intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
      exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
        argumentsLowering fresh⟩)
    resultTyped preserves nextRecursive

/--
**A call `let` of a standard extern, at every root frame, invariant and result relation**:
`callLet_of_lowering` at the `ExternCallLet` `call` of `call.name`, emitted as the call of the C
function `call.cName` with Clight function `call.function` (`ExternCallLet.lowering_setup`). Every
recursive simulation `LocatedRecursiveWith` of the continuation `next` at the Clight tail
`clightTail` and the root `root` extends to the `let`, when the `let` preserves the invariant
(`preserves`), it is not a self tail call (`notTail`), every typed call of the primitives' call
relation refines (`CallsRefine P functions primitives.call`), the arguments have the parameter
types of every declaration of `P` named `call.name` (`CallParameterTypes`; nothing when no
declaration of `P` has that name) and a `CallArgumentsSetup` in every state of the `let`
(`argumentsSetup`), and every result of a call of `call.name` with the result type of a
declaration of `P` named `call.name` (`ModuleResultTyped`) is a value of the `let`'s type.
-/
theorem externCallLet
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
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
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  callLet_of_lowering calls call.toCallLetTarget notTail parameterTypes argumentsSetup
    (by
      intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength
        argumentsLowering fresh
      obtain rfl : surfaceArguments = call.surfaceArguments :=
        Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
      exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
    resultTyped preserves nextRecursive

end LocatedRecursiveWith

end LeanCodegen.CompCert.V318.Concrete.Runtime

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the `congr_simp`
lemmas below. -/
attribute [local simp] LeanCodegen.CompCert.V318.Concrete.Runtime.CallLet.mk.congr_simp
  LeanCodegen.CompCert.V318.Concrete.Runtime.CallLetTarget.mk.congr_simp
