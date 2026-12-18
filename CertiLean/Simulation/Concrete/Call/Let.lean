/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Call.ErasedExtern
import CertiLean.Simulation.Concrete.Call.Ordinary
import CertiLean.Simulation.Concrete.Call.Types

/-!
# The generated statement of a call of a module function

The generated statement of `let x := g arguments` for a declaration `g` of the module is
`{ ; t = g(arguments); } x = t;`, with the global designator of `g`'s Clight function.
`GeneratedFunctionStateRelation.fundefCallAssignment_after_of_avoids` runs it on
`Concrete.clightModel`, after the setup statement, for a designator that evaluates to a function
value of a function definition, internal or external, with one `FundefCallRunWith pre post` of it;
`GeneratedFunctionStateRelation.moduleCallAssignment_after_of_avoids` is its instance at an
internal function of the module:
from the caller's block-world relation and a `LetCall` (one `FundefCallRunWith pre post` of the
callee's definition for the source call from a world, source state and memory that satisfy
`pre`, the resolution of `g`'s identifier to that definition, and the evaluation of the arguments
to values related to the source arguments), the statement steps to `skip` with the result in
`t` and a `LetCallOutcome`, at whose world, source state after the call and memory after the call
`post` holds.

`CallLetTarget` is the compiler side of one such `let` in a generated function that every call
mode shares: the callee's Clight function in the assembled program and the types of the arguments
and the result (`CallParameterTypes` and `CallResultType`, `Call/Types.lean`). `CallLet` extends
`CallLetTarget` for a function of the module (the emitter's function table entry of `g` and its
global designator), and `ExternCallLet` for a declaration that the emitter
calls as a standard extern. `CallLet.lowering_setup` and `ExternCallLet.lowering_setup` recover
the emitted and lowered statement after argument setup (the latter is the instance of
`ErasedExternCallLet.lowering_setup`, `Call/ErasedExtern.lean`, at a callee that drops no
parameter), which `moduleCallAssignment_after_of_avoids`
runs, `AllocationRemainingFVarReads.callArguments` the
emitted, lowered and evaluated arguments from the caller's reads when they are variables, which
`callArgumentsSetups_of_variables` turns into the `CallArgumentsSetups` of `Call.Arguments` (whose
`callArgumentsSetups` runs the `lean_box(0)` setup of erased arguments), and
`LocatedRecursiveWith.callLetAt_of_lowering` extends a recursive body simulation of the
continuation of the `let` at every root frame, invariant and result relation, at the entry
premise `good`, to the `let`, for every call relation of the primitives whose typed calls of the
callee refine, from the source states of the invariant, under the call invariant `good` of the
world, the source state and the memory (`CallLetTarget.RefinesAt`, which `CallsRefineAt good`
gives by `CallsRefineAt.callLetRefinesAt`), when the argument setup (`setupKeeps`) and the store
of the result (`storeKeeps`) keep `good`; `LocatedRecursiveWith.callLet_of_lowering`, for calls
that refine (`CallsRefine`), is its instance at `good := fun _ _ _ => True` with no entry premise
(`LocatedRecursiveWith.drop_entryPremise`), and `LocatedRecursiveWith.callLet` and
`LocatedRecursiveWith.externCallLet` are its two instances.
`FundefLetTarget` and `FundefCallLet` are the same compiler sides for a callee that is any
function definition of the assembled program, internal or external; `FundefCallLet.lowering_setup`
and `LocatedRecursiveWith.fundefCallLet_of_lowering` are proved once for them, for every call
relation whose typed calls have a `FundefCallRunAt` of the definition.
`LocatedEntryRelation.exists_presentLetCall` and `LocatedRecursiveWith.presentCallLetAt_of_lowering`
are proved once at a `PresentLetTarget` (`Call/Present.lean`), whose callee is called on the
arguments at the parameters that a test `drop` does not mark (`presentEntries`; `DroppedParameter`
at the call of a standard extern with erased parameters, the void test at the ordinary call of a
global with void parameters, whose emitted and lowered statement is
`OrdinaryCallLet.lowering_setup`, `Call/Ordinary.lean`); `LocatedEntryRelation.exists_letCall` and
`LocatedRecursiveWith.fundefCallLetAt_of_lowering` are their instances at a `FundefLetTarget`,
which drops no parameter (`FundefLetTarget.toPresent`). The statements for internal
functions are their instances (`CallLetTarget.toFundef`, `CallLet.toFundef`,
`CallsRefineAt.fundefCalls`); `Call/ImportLet.lean` gives the instance at an external definition.
The call keeps the reserved blocks of the frame, which the caller's world avoids
(`GeneratedFunctionStateRelation.moduleCallAssignment_after_of_rootFrame`, from
`moduleCallAssignment_after_of_avoids`). The step takes the `LetCall` of the `let` from its
located entry (`LocatedEntryRelation.exists_letCall`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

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
`LetCall program runtime projectionIds pre post locals temps world source evaluated memory
fundef parameterTypes resultType convention identifier clightArguments destination fresh
result` is the
call of the generated statement `{ ; t = g(arguments); } x = t;` of `let x := g arguments`, with
the destination local `destination` of `x` and the temporary `fresh` of `t`, from the source state
`source` and the memory `memory`, for a callee that is the function definition `fundef`, internal
or external, of type `.function parameterTypes resultType convention`: the source call from
`source` to `evaluated` keeps the local reads and has a `FundefCallRunWith pre post` of `fundef`
on `arguments` with result `result`, and `allocation`, `source` and `memory` satisfy `pre`; `g`'s
identifier `identifier` resolves to `fundef` (`GlobalFundefResolution`); the argument expressions
`clightArguments` evaluate (with the casts to `parameterTypes`) to values related in `allocation`
to `arguments`; and the destination local is a by-value local of type `resultType` to which every
target value related to `result` is cast.
-/
structure LetCall (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (pre post : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation) (source evaluated : CertiLean.Runtime.State) (memory : Memory.State)
    (fundef : Clight.Fundef) (parameterTypes : List Clight.CType) (resultType : Clight.CType)
    (convention : Clight.CallingConvention)
    (identifier : Clight.Ident) (clightArguments : List Clight.Expr)
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState resultType)
    (result : CertiLean.Runtime.Value) : Type where
  arguments : List CertiLean.Runtime.Value
  run :
    FundefCallRunWith pre post program runtime projectionIds fundef parameterTypes (fun _ => True)
      arguments source evaluated result
  goodNow : pre allocation source memory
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
`FundefCallRunWith pre post` of `fundef` for the source call from `source` to `evaluated`, which
keeps
the local reads, from the world `allocation`, `source` and the memory `memory` after the setup,
which `relation` relates and which satisfy `pre`, the arguments evaluate at `parameterTypes` to
values related to the source arguments, and the destination local is a by-value local of type
`resultType` to which every target value related to the result is cast. The call keeps every
block of a set `reserved` that `allocation` avoids and whose blocks are valid in `memory`, and
`post` holds at the outcome's world, `evaluated` and the memory after the call.
-/
theorem fundefCallAssignment_after_of_avoids
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {pre post : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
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
    {source evaluated : CertiLean.Runtime.State}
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
    {result : CertiLean.Runtime.Value}
    {arguments : List CertiLean.Runtime.Value}
    {argumentValues : List Value}
    {block : Block}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    (run :
      FundefCallRunWith pre post program runtime projectionIds fundef parameterTypes resultTyped
        arguments source evaluated result)
    (goodNow : pre allocation source memory)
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
      post outcome.laterAllocation evaluated outcome.callMemory ∧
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
`reserved` that `allocation` avoids and whose blocks are valid in `memory`, and the
postcondition `post` of `call` holds at the outcome's world, `evaluated` and the memory after
the call.
-/
theorem moduleCallAssignment_after_of_avoids
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {pre post : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {caller : Clight.Function}
    {fundef : Clight.Fundef}
    {parameterTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {reserved : Block → Prop}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {setupTemps temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {source evaluated : CertiLean.Runtime.State}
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
    {result : CertiLean.Runtime.Value}
    (call :
      LetCall program runtime projectionIds pre post locals temps allocation source evaluated
        memory fundef parameterTypes resultType convention identifier clightArguments destination
        fresh result)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (avoids : allocation.embedding.Avoids reserved)
    (reservedValid : ∀ block, reserved block → memory.validBlock block) :
    ∃ outcome : LetCallOutcome program runtime projectionIds locals allocation source evaluated
        memory destination result,
      memory.PreservesReservedBlocks reserved outcome.callMemory ∧
      post outcome.laterAllocation evaluated outcome.callMemory ∧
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

/-- The `PresentLetTarget` of a `FundefLetTarget`: no parameter is dropped (`parameters := []`,
at which `presentEntries` keeps every entry, under any `drop`; here the one that marks none). -/
def FundefLetTarget.toPresent {program : CheckedProgram} {directContext : Direct.Context}
    {caller : Clight.Function} {declaration : LetDecl .impure}
    (target : FundefLetTarget program directContext caller declaration) :
    PresentLetTarget (fun _ => false) program directContext caller declaration where
  name := target.name
  arguments := target.arguments
  value_eq := target.value_eq
  parameters := []
  identifier := target.identifier
  fundef := target.fundef
  parameterTypes := target.parameterTypes
  resultType := target.resultType
  convention := target.convention
  fundefTyped := target.fundefTyped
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

/-- Reuse the ordinary call emitted at a fixed global identifier when another program defines
that identifier at the same Clight function type. The caller and its local bindings do not change. -/
def FundefCallLet.atDefinition {program other : CheckedProgram} {context : Direct.Context}
    {caller : Clight.Function} {declaration : LetDecl .impure}
    (call : FundefCallLet program context caller declaration) (fundef : Clight.Fundef)
    (typed : ClightSemantics.fundefType fundef = ClightSemantics.fundefType call.fundef)
    (member : (call.identifier, .function fundef) ∈ other.input.definitions)
    (distinct : (other.input.definitions.map Prod.fst).Nodup) :
    FundefCallLet other context caller declaration :=
  { call with
    fundef := fundef
    fundefTyped := typed.trans call.fundefTyped
    member := member
    definitionNamesNodup := distinct }

/-- Dropping the parameters that satisfy `drop` keeps every argument when no parameter satisfies
it: `filterArguments_eq_present` at `presentEntries_of_present`. -/
theorem filterArguments_of_present {drop : Param .impure → Bool}
    {parameters : List (Param .impure)} {arguments : List Surface.Expr}
    (present : ∀ parameter ∈ parameters, drop parameter = false)
    (length : parameters.length = arguments.length) :
    Direct.filterArguments drop parameters arguments = .ok arguments := by
  rw [filterArguments_eq_present length, presentEntries_of_present present]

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
            simpa only [RuntimeRefinement.CapturedLocalReadWith.toTargetRead,
              RuntimeRefinement.CapturedLocalTargetRead.generatedLocalBindingCertificate,
              SemanticBridge.GeneratedLocalBindingCertificate.ofResolution] using
              RuntimeRefinement.generatedLocal_decay_of_impureType
                read.toTargetRead.generatedLocalBindingCertificate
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
          · exact Readiness.mapM_cons_of_ok read.argumentEmission emissionTail
          · rw [ToClight.lowerExprList, StateT.run_bind]
            erw [read.toTargetRead.lowerExpression]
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

/-- The `OrdinaryCallLet` of a `FundefCallLet` whose arguments emit to `surfaceArguments`, one for
each parameter type: no parameter of `info` is void, so the arguments at the parameters that are
not void are all the arguments (`presentEntries_of_present`). -/
def toOrdinary {program : CheckedProgram} {directContext : Direct.Context}
    {caller : Clight.Function} {declaration : LetDecl .impure}
    (call : FundefCallLet program directContext caller declaration)
    {surfaceArguments : List Surface.Expr}
    (argumentsEmission :
      call.arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments)
    (argumentsLength : surfaceArguments.length = call.parameterTypes.length) :
    OrdinaryCallLet program directContext caller declaration where
  name := call.name
  arguments := call.arguments
  value_eq := call.value_eq
  parameters := call.info.signature.params.toList
  identifier := call.identifier
  fundef := call.fundef
  parameterTypes := call.parameterTypes
  resultType := call.resultType
  convention := call.convention
  fundefTyped := call.fundefTyped
  member := call.member
  definitionNamesNodup := call.definitionNamesNodup
  identifierAbsent := call.identifierAbsent
  argumentTypes := by
    rw [presentEntries_of_present (drop := fun parameter => parameter.type.isVoid)
      call.parametersPresent]
    exact call.argumentTypes
  resultSurfaceType := call.resultSurfaceType
  resultEmission := call.resultEmission
  resultTranslation := call.resultTranslation
  info := call.info
  infoRequired := call.infoRequired
  callMode := call.callMode
  referenceMode := call.referenceMode
  parameters_eq := rfl
  parametersNonempty := fun empty =>
    call.parametersNonempty
      (List.eq_nil_of_length_eq_zero
        (by rw [← call.parameterCount, ← Array.length_toList, empty, List.length_nil]))
  surfaceArguments := surfaceArguments
  argumentsEmission := argumentsEmission
  functionSurfaceType := call.functionSurfaceType
  globalEmission := call.globalEmission
  identifierResolution := call.identifierResolution
  functionTypeTranslation := call.functionTypeTranslation
  parameterCount := by
    rw [call.parameterCount, ← argumentsLength, ← Array.length_toList,
      CertiLean.EmitC.Readiness.mapM_ok_length argumentsEmission]

/--
The emission of the `let` of a `FundefCallLet` is the single assignment of the call of `g`'s
global designator to the `let`'s local, and that assignment lowers to the setup `setup` of the
arguments, the call of the designator of `g`'s function definition (of type `.function
parameterTypes resultType convention`) into a fresh temporary of the lowering state after the
arguments, and the store into the local, for argument expressions that emit, one for each
parameter, and lower with the setup `setup`: `OrdinaryCallLet.lowering_setup` (`Call/Ordinary.lean`)
at `FundefCallLet.toOrdinary`. `CallLet.lowering_setup` is its instance at an internal function of
the module.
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
  have emission : (presentEntries (fun parameter => parameter.type.isVoid)
      call.info.signature.params.toList call.arguments.toList).mapM
        (Direct.emitArg directContext) = .ok surfaceArguments := by
    rw [presentEntries_of_present call.parametersPresent]
    exact argumentsEmission
  have run := (call.toOrdinary argumentsEmission argumentsLength).lowering_setup destination
    emission argumentsLowering fresh
  have resultSurface_eq :
      (call.toOrdinary argumentsEmission argumentsLength).resultSurfaceType =
        destination.destinationSurfaceType :=
    (Except.ok.inj (destination.typeEmission.symm.trans call.resultEmission)).symm
  rw [resultSurface_eq] at run
  exact run

end FundefCallLet

namespace CallLet

/-- An ordinary call on the listed locals has an argument setup in every related caller state. -/
theorem argumentSetups {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives} {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {caller : Clight.Function}
    {functions : Name → Option Clight.Function} {declaration : LetDecl .impure}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (call : CallLet program directContext caller functions declaration) {ids : List FVarId}
    (variables : call.arguments.toList = ids.map (fun id => (.fvar id : Arg .impure))) :
    CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
      call.arguments.toList (call.function.parameters.map Prod.snd) := by
  apply AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
  intro argument member erased
  rw [variables] at member
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  cases erased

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
`setup`: `ErasedExternCallLet.lowering_setup` (`Call/ErasedExtern.lean`) at a callee that drops no
parameter (`presentEntries_of_present`).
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
  have kept : ∀ {α : Type} (entries : List α),
      presentEntries DroppedParameter call.info.signature.params.toList entries = entries :=
    fun _ =>
    presentEntries_of_present call.parametersPresent
  exact ErasedExternCallLet.lowering_setup
    (call :=
      { call.toCallLetTarget.toFundef.toPresent with
        parameters := call.info.signature.params.toList
        argumentTypes := by
          rw [kept]
          exact call.argumentTypes
        info := call.info
        infoRequired := call.infoRequired
        cName := call.cName
        callMode := call.callMode
        parameters_eq := rfl
        surfaceArguments := call.surfaceArguments
        argumentsEmission := call.argumentsEmission
        infoResult := call.infoResult
        identifierResolution := call.identifierResolution
        functionTypeTranslation := by
          rw [kept]
          exact call.functionTypeTranslation
        parameterCount := by
          rw [call.parameterCount, ← argumentsLength, ← Array.length_toList]
          exact CertiLean.EmitC.Readiness.mapM_ok_length call.argumentsEmission })
    destination (by simp only [kept]; exact call.argumentsEmission) argumentsLowering fresh

end ExternCallLet

namespace LocatedEntryRelation

section ExistsPresentLetCall

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {pre post : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : CertiLean.Runtime.State}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {value : CertiLean.Runtime.Value}

/--
The call of a call `let` from its located entry: for a `let` `declaration` of the generated function
`lowered.function` with the `PresentLetTarget` `target` (a callee that is a function definition of
the assembled program, internal or external, called on the arguments at the parameters
`target.parameters` that `drop` does not mark), whose value steps from the typed source state
`sourceState` to `evaluatedState` with result `value`, if every typed call of `target.name` of the
primitives' call relation on values to which the arguments evaluate keeps the local reads and has
a `FundefCallRunWith pre post` of `target.fundef` on the present values (`presentEntries
target.parameters`, `calls`), every world that extends the entry world with the same source
frontier and every memory that keeps the existing blocks of the entry memory satisfy `pre` with
`sourceState` (`goodAt`), the arguments
have the parameter types of every declaration of `P` named `target.name` (`CallParameterTypes`)
and every result of a call of `target.name` with the result type of a declaration of `P` named
`target.name` (`ModuleResultTyped`) is a value of the `let`'s type, then `value` is a value of the
`let`'s type, and the present arguments have a `CallArgumentsSetup` `setup` (from
`argumentsSetup`), after which the call of the argument expressions into the destination local
`destination` through every fresh temporary `fresh` of the lowering state after the arguments is a
`LetCall`. The source call evaluates every argument. `exists_letCall` is its instance at a callee
that drops no parameter.
-/
theorem exists_presentLetCall
    (located :
      LocatedEntryRelation program runtime projectionIds directContext
        lowered.function lowered.stringTable functionContinuation loweringState targetLocals
        targetTemps allocation targetMemory sourceJoins sourceState (.let declaration next)
        clightTail
        root)
    {drop : Param .impure → Bool}
    (target : PresentLetTarget drop program directContext lowered.function declaration)
    (calls :
      ∀ values state finalState result,
        EvalArgs (Runtime.model primitives) state target.arguments.toList values →
        typedCalls P primitives.call target.name values state finalState result →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            FundefCallRunWith pre post program runtime projectionIds target.fundef
              target.parameterTypes (ModuleResultTyped P target.name)
              (presentEntries drop target.parameters values) state finalState result)
    (goodAt :
      ∀ later memory, allocation.Extends later → later.sourceNext = allocation.sourceNext →
        targetMemory.PreservesExistingBlocks memory → pre later sourceState memory)
    (parameterTypes :
      ∀ d ∈ P, d.name = target.name →
        CallParameterTypes directContext target.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        (presentEntries drop target.parameters target.arguments.toList)
        target.parameterTypes)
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
      ∃ (values : List CertiLean.Runtime.Value)
        (setup :
          CallArgumentsSetup program runtime projectionIds directContext loweringState
            targetLocals targetTemps allocation sourceState targetMemory
            (presentEntries drop target.parameters target.arguments.toList)
            target.parameterTypes
            values),
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context setup.finalState
            target.resultType,
          Nonempty
            (LetCall program runtime projectionIds pre post targetLocals setup.finalTemps
              setup.laterAllocation sourceState evaluatedState setup.finalMemory target.fundef
              target.parameterTypes target.resultType target.convention target.identifier
              setup.clightArguments (setup.rebaseDestination destination) fresh value) := by
  rcases target with ⟨name, arguments, value_eq, parameters, identifier, fundef, calleeTypes,
    resultType, convention, fundefTyped, member, definitionNamesNodup, identifierAbsent,
    argumentTypes, resultSurfaceType, resultEmission, resultTranslation⟩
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
    calls values sourceState evaluatedState value sourceArguments
      (CallParameterTypes.typedCall parameterTypes sourceTyped sourceArguments sourceCall)
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have argumentsReady : Every (ArgReady lexicalEntry.scope) arguments.toList := by
    have letReady := CertiLean.CodeReady.letDecl_value lexicalEntry.ready
    rw [value_eq] at letReady
    exact letReady.2
  obtain ⟨setup⟩ :=
    argumentsSetup sourceTyped (EvalArgs.present sourceArguments drop parameters)
      located.entry.invariant.state
      (lexicalEntry.capturedReads.argReads
        (EvalArgs.present sourceArguments drop parameters)
        (every_presentEntries argumentsReady))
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
  have goodNow : pre setup.laterAllocation sourceState setup.finalMemory :=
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
      FundefCallRunWith pre post program runtime projectionIds fundef calleeTypes (fun _ => True)
        (presentEntries drop parameters values) sourceState evaluatedState value := by
    intro reserved laterAllocation memory argumentValues caller callerLocals callerTemps
      continuation temporary relation holds valid related casted
    obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        kept, valueRelated, -⟩ :=
      run reserved laterAllocation memory argumentValues caller callerLocals callerTemps
        continuation temporary relation holds valid related casted
    exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      kept, valueRelated, trivial⟩
  have resultCasted :
      ∀ (laterAllocation : BlockAllocation) (target : Value),
        laterAllocation.ValueRelation value target →
        ClightSemantics.CastedValue (clightModel program runtime)
          destination.generatedLocal.binding.type target := by
    intro laterAllocation target related memory
    exact Scalar.cast_canonical (Memory.scalarContext program.composites)
      (valueTyped.canonicalFor destination.typeEmission destination.generatedLocal.typeTranslation
        related.representation)
  let resolution :=
    ((Laws.globalEnvironment program runtime setup.finalMemory).toProgramGlobalEnvironment
        definitionNamesNodup).resolveFunction targetLocals identifier fundef
      (ClightSemantics.FunctionEntry1LocalAllocation.elim
        located.entry.invariant.localEntry.functionAllocation (·.localAbsent identifierAbsent))
      member
  exact ⟨valueTyped, presentEntries drop parameters values, setup, fun _ =>
    ⟨⟨_, untypedRun, goodNow, keepsReads, resolution, fundefTyped, _, setup.argumentEvaluation,
      setup.argumentsRelated,
      destinationType, _, destinationLookup, byValue, resultCasted⟩⟩⟩

/-- `exists_presentLetCall` at a callee that drops no parameter (`FundefLetTarget.toPresent`):
the setup, the callee run and the `LetCall` are on every argument. -/
theorem exists_letCall
    (located :
      LocatedEntryRelation program runtime projectionIds directContext
        lowered.function lowered.stringTable functionContinuation loweringState targetLocals
        targetTemps allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail
        root)
    (target : FundefLetTarget program directContext lowered.function declaration)
    (calls :
      ∀ values state finalState result,
        EvalArgs (Runtime.model primitives) state target.arguments.toList values →
        typedCalls P primitives.call target.name values state finalState result →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            FundefCallRunWith pre post program runtime projectionIds target.fundef
              target.parameterTypes (ModuleResultTyped P target.name) values state finalState
              result)
    (goodAt :
      ∀ later memory, allocation.Extends later → later.sourceNext = allocation.sourceNext →
        targetMemory.PreservesExistingBlocks memory → pre later sourceState memory)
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
      ∃ (values : List CertiLean.Runtime.Value)
        (setup :
          CallArgumentsSetup program runtime projectionIds directContext loweringState
            targetLocals targetTemps allocation sourceState targetMemory target.arguments.toList
            target.parameterTypes values),
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context setup.finalState
            target.resultType,
          Nonempty
            (LetCall program runtime projectionIds pre post targetLocals setup.finalTemps
              setup.laterAllocation sourceState evaluatedState setup.finalMemory target.fundef
              target.parameterTypes target.resultType target.convention target.identifier
              setup.clightArguments (setup.rebaseDestination destination) fresh value) :=
  located.exists_presentLetCall target.toPresent calls goodAt parameterTypes argumentsSetup
    resultTyped sourceTyped valueStep destination

end ExistsPresentLetCall

end LocatedEntryRelation

/--
The statement `{ setup; t = g(arguments); } x = t;` of `let x := g arguments` runs as in
`moduleCallAssignment_after_of_avoids`, and the memory of its outcome preserves the root frame
`frame` (`RootFrame.Preserves`, `True` at `none`) when the memory `memory` after the setup does,
under the root premises of `frame` (`RootFrame.Premises`) and a world `allocation` that the root
allocation `rootAllocation` extends: the call keeps the reserved blocks, which `allocation`
avoids and which are valid in `memory`, and the store writes the destination local, whose block
is not reserved. The postcondition `post` of `call` holds at the outcome's world, `evaluated` and
the memory after the call.
-/
theorem GeneratedFunctionStateRelation.moduleCallAssignment_after_of_rootFrame
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {pre post : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {frame : Option RootFrame}
    {caller : Clight.Function}
    {fundef : Clight.Fundef}
    {parameterTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {setupTemps temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {source evaluated : CertiLean.Runtime.State}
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
    {result : CertiLean.Runtime.Value}
    (call :
      LetCall program runtime projectionIds pre post locals temps allocation source evaluated
        memory fundef parameterTypes resultType convention identifier clightArguments destination
        fresh result)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)) :
    ∃ outcome : LetCallOutcome program runtime projectionIds locals allocation source evaluated
        memory destination result,
      RootFrame.Preserves frame outcome.finalMemory ∧
      post outcome.laterAllocation evaluated outcome.callMemory ∧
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
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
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

/-- The calls of a `CallLetTarget` under `good` from the source states of `invariant`: every typed
call of its name on the values of its arguments keeps the local reads and, from a state of the
invariant, is a `ClightCallRunAt good` of its function (the `calls` of `callLetAt_of_lowering`). -/
def CallLetTarget.RefinesAt {program : CheckedProgram} {directContext : Direct.Context}
    {caller : Clight.Function} {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure}
    (target : CallLetTarget program directContext caller functions declaration)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (invariant : Option (Runtime.State → Prop))
    (primitives : Runtime.Primitives) : Prop :=
  ∀ values state finalState result,
    EvalArgs (Runtime.model primitives) state target.arguments.toList values →
      typedCalls P primitives.call target.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          (InvariantHolds invariant state →
            ClightCallRunAt good program runtime projectionIds target.function
              (ModuleResultTyped P target.name) values state finalState result)

namespace LocatedRecursiveWith

section IntroEntryPremise

variable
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

/-- `LocatedRecursiveWith` at the one entry premise `premise` holds when, from the root premises
of the frame (`RootFrame.Premises`), every located entry at which `premise` holds on the entry
world, source state and target memory, with a typed source state satisfying the invariant
(`InvariantHolds`), a world that the root allocation extends and a memory preserving the frame
(`RootFrame.Preserves`), has the recursive simulation of every source execution. -/
theorem intro_entryPremise
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (recursive :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : CertiLean.Runtime.State},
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
      sourceResult resultRelation code clightTail root [premise] :=
  introWith fun premises located held =>
    recursive premises located (held _ (List.mem_singleton_self _))

/-- `LocatedRecursiveWith` at the one entry premise `premise` gives, under the root premises of the
frame (`RootFrame.Premises`), the recursive simulation of every source execution from a located
entry at which `premise` holds, with a typed source state satisfying the invariant
(`InvariantHolds`), a world that the root allocation extends and a memory preserving the frame
(`RootFrame.Preserves`). -/
theorem elim_entryPremise
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code clightTail root [premise])
    (premises : RootFrame.Premises frame targetLocals rootAllocation)
    {loweringState : ToClight.State}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State}
    {sourceState : CertiLean.Runtime.State}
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
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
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

section PresentCall

variable
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {pre post : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (setupKeeps :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄ ⦃sourceState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄,
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
            sourceState memory →
          rootAllocation.Extends allocation → InvariantHolds invariant sourceState →
          allocation.Extends laterAllocation →
          laterAllocation.sourceNext = allocation.sourceNext →
          memory.PreservesExistingBlocks laterMemory →
          pre allocation sourceState memory → pre laterAllocation sourceState laterMemory)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {afterStore : BlockAllocation → Runtime.State → Memory.State → Prop}
    (storeKeeps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : CertiLean.Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        rootAllocation.Extends outcome.laterAllocation →
          InvariantHolds invariant (evaluatedState.write declaration.fvarId result) →
          post outcome.laterAllocation evaluatedState outcome.callMemory →
          post outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    (storeAcross :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : CertiLean.Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value evaluatedState result →
          rootAllocation.Extends outcome.laterAllocation →
          InvariantHolds invariant (evaluatedState.write declaration.fvarId result) →
          post outcome.laterAllocation evaluatedState outcome.callMemory →
          afterStore outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    {drop : Param .impure → Bool}
    (target : PresentLetTarget drop program directContext lowered.function declaration)
    (calls :
      ∀ values state finalState result,
        EvalArgs (Runtime.model primitives) state target.arguments.toList values →
        typedCalls P primitives.call target.name values state finalState result →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            FundefCallRunWith pre post program runtime projectionIds target.fundef
              target.parameterTypes (ModuleResultTyped P target.name)
              (presentEntries drop target.parameters values) state finalState result)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (parameterTypes :
      ∀ d ∈ P, d.name = target.name →
        CallParameterTypes directContext target.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        (presentEntries drop target.parameters target.arguments.toList)
        target.parameterTypes)
    (callLowering :
      ∀ {loweringState argumentState : ToClight.State}
        (destination :
          LetLocal directContext LP64ClightContext.context loweringState declaration)
        {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
        {clightArguments : List Clight.Expr},
        (presentEntries drop target.parameters target.arguments.toList).mapM
            (Direct.emitArg directContext) = .ok surfaceArguments →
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

include setupKeeps target calls notTail parameterTypes argumentsSetup callLowering resultTyped in
/--
**A call `let` of a function definition from one source fact to another.** At the premises of
`presentCallLetAcross_of_lowering`, with the fact `invariant` at the `let` and the fact
`nextInvariant` at its continuation `next`: when every evaluation of the `let`'s value from a
source state of `invariant`, followed by the write of the destination, ends in a source state of
`nextInvariant` (`letSteps`), and the store of the call's result gives `afterStore` from `post`
at the states of `nextInvariant` (`storeStep`), every recursive simulation of `next` at
`nextInvariant` and the entry premise `afterStore` extends to the `let` at `invariant` and the
entry premise `pre`. `presentCallLetAcross_of_lowering` is its instance
`nextInvariant := invariant`, with `letSteps` from `LetPreservesWith.holds`.
-/
theorem presentCallLetStep_of_lowering
    {nextInvariant : Option (Runtime.State → Prop)}
    (storeStep :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : CertiLean.Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
            evaluatedState result →
          rootAllocation.Extends outcome.laterAllocation →
          InvariantHolds nextInvariant (evaluatedState.write declaration.fvarId result) →
          post outcome.laterAllocation evaluatedState outcome.callMemory →
          afterStore outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    (letSteps :
      ∀ ⦃state evaluatedState : CertiLean.Runtime.State⦄ ⦃value : CertiLean.Runtime.Value⦄,
        InvariantHolds invariant state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            InvariantHolds nextInvariant
              ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (nextRecursive :
      LocatedRecursiveWith frame nextInvariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [afterStore]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root [pre] := by
  refine intro_entryPremise fun premises located entryGood sourceTyped holds rootExtension preserved
    sourceExecution => ?_
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨valueTyped, _, setup, letCalls⟩ :=
    LocatedEntryRelation.exists_presentLetCall located target calls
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
  have childHolds := letSteps holds valueStep
  obtain ⟨child⟩ :=
    nextRecursive.elim_entryPremise premises
      (located.afterSetupLetCall (targetTemps := setup.finalTemps) notTail prefixEmission
        statementLowering
        (by
          simp [Clight.StatementList.declaredLabels, Clight.Statement.declaredLabels,
            Clight.Statement.declaredLabels_makeSeq, setup.labelsEmpty])
        setup.variables_eq setup.allocationExtension setup.preservation outcome)
      (storeStep outcome valueStep childExtension childHolds callGood)
      childTyped childHolds childExtension childFrame nextExecution
  have childClight_eq : child.simulation.clightStatements = childClight := by
    have surface_eq : child.simulation.surfaceStatements = childStatements :=
      Except.ok.inj (child.simulation.emission.symm.trans childEmission)
    have childLowering := child.simulation.lowering
    rw [surface_eq] at childLowering
    simp only [childClight, childLowering]
  rw [← childClight_eq] at steps
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail prefixEmission child.simulation.emission)
      statementLowering steps (by simp)⟩

include setupKeeps storeAcross target calls notTail parameterTypes argumentsSetup callLowering
  resultTyped preserves in
/-- Simulate a call whose assignment establishes a different continuation fact, using the
source let evaluation and the callee's postcondition at the assignment:
`presentCallLetStep_of_lowering` at `nextInvariant := invariant`. -/
theorem presentCallLetAcross_of_lowering
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [afterStore]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root [pre] :=
  presentCallLetStep_of_lowering setupKeeps target calls notTail parameterTypes argumentsSetup
    callLowering resultTyped storeAcross (fun _ _ _ holds step => preserves.holds holds step)
    nextRecursive

include setupKeeps storeKeeps target calls notTail parameterTypes argumentsSetup callLowering
  resultTyped preserves in
/--
**A call `let` of a function definition, internal or external, called on the arguments at the
parameters that it does not drop, for every lowering of the call, at every root frame, invariant,
result relation and call precondition `pre` and postcondition `post` of the world, the source
state and the memory, from the entry premise `post` of the continuation to the entry premise
`pre`.**

For a `let` of the generated function `lowered.function` with the `PresentLetTarget` `target`,
followed by the Clight tail `clightTail`, every recursive simulation `LocatedRecursiveWith` of the
continuation `next` at `clightTail`, the root `root` and the entry premise `post` extends to the
`let` at the entry premise `pre`, when the `let` preserves the invariant (`preserves`,
`LetPreservesWith`, `True` at `none`), it is not a self tail call (`notTail`; the callee may be the
current function), every typed call of `target.name` of the primitives' call relation on values to
which the arguments evaluate keeps the local reads and has a `FundefCallRunWith pre post` of
`target.fundef` on the values at the parameters of `target.parameters` that `drop` does not
mark (`presentEntries`, `calls`), the argument setup keeps `pre`
(`setupKeeps`: from a related world, source state and memory of the invariant, in a
world that `rootAllocation` extends, to every world that extends it with the same source frontier
and every memory that keeps its existing blocks), the store of the call's result keeps `post`
(`storeKeeps`: from the world, the source state and the memory after the call of a `LetCallOutcome`
to its final memory and the source state with the result written, in a world that `rootAllocation`
extends, when that state satisfies the invariant), the arguments have the parameter types of every
declaration of `P` named `target.name` (`CallParameterTypes`) and a `CallArgumentsSetup` of the
present arguments in every state of the `let` (`argumentsSetup`), every result of a call of
`target.name` with the result type of a declaration of `P` named `target.name` (`ModuleResultTyped`)
is a value of the `let`'s type, and `callLowering` gives, for present argument expressions that
emit, one for each of `target.parameterTypes`, and lower to a setup and argument expressions, the
emission of the `let` as the assignment of a call that lowers to the setup followed by the call of
`target.identifier` through a fresh temporary of the lowering state after the arguments and the
store into the local. The setup preserves every existing block, so it keeps the frame and, by
`setupKeeps`, `pre`; the callee's `FundefCallRunWith pre post` is used, at the world, the source
state of the `let` and the memory after the setup, with the caller's locals and the reserved
blocks, which the world after the setup avoids, so the call keeps them and ends in
`post`; the result is then
stored in the destination local, whose block is not reserved
(`GeneratedFunctionStateRelation.moduleCallAssignment_after_of_rootFrame`), and `storeKeeps` gives
`post` at the entry of the continuation. The parameter types (`parameterTypes`) and the source call
are on every argument. `fundefCallLetAt_of_lowering` is its instance at a callee that drops no
parameter, at `pre = post = good`.
-/
theorem presentCallLetAt_of_lowering
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [post]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root [pre] :=
  presentCallLetAcross_of_lowering setupKeeps (fun {_ _ _ _ _ _ _} outcome _ => storeKeeps outcome)
    target calls notTail parameterTypes argumentsSetup callLowering resultTyped preserves nextRecursive

end PresentCall

/-- **A call `let` of a function definition, internal or external, that drops no parameter:**
`presentCallLetAt_of_lowering` at `FundefLetTarget.toPresent`; `fundefCallLet_of_lowering` is the
case `good := fun _ _ _ => True`. -/
theorem fundefCallLetAt_of_lowering
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (setupKeeps :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄ ⦃sourceState : CertiLean.Runtime.State⦄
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
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : CertiLean.Runtime.Value⦄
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
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root [good] :=
  presentCallLetAt_of_lowering setupKeeps storeKeeps target.toPresent
    (fun _ _ _ _ _ => calls _ _ _ _) notTail parameterTypes argumentsSetup callLowering resultTyped
    preserves nextRecursive

/--
**A call `let` from one source fact to another, for every lowering of the call, at every root
frame, result relation and call invariant `good`, at the entry premise `good`.** At the premises of
`callLetAt_of_lowering`, with the fact `invariant` at the `let` and the fact `nextInvariant` at its
continuation `next`: when every evaluation of the `let`'s value from a source state of `invariant`,
followed by the write of the destination, ends in a source state of `nextInvariant` (`letSteps`),
and the store of the call's result keeps `good` at the states of `nextInvariant` (`storeKeeps`),
every recursive simulation of `next` at `nextInvariant` and the entry premise `good` extends to the
`let` at `invariant` and the entry premise `good`. This is `presentCallLetStep_of_lowering` at
`target.toFundef.toPresent`, the call precondition `good` and the fact `invariant`, and the
postcondition `good`, through `intro_entryPremise` and `elim_entryPremise`;
`callLetAt_of_lowering` is its instance `nextInvariant := invariant`.
-/
theorem callLetStepAt_of_lowering
    {nextInvariant : Option (Runtime.State → Prop)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (setupKeeps :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄ ⦃sourceState : CertiLean.Runtime.State⦄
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
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : CertiLean.Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        rootAllocation.Extends outcome.laterAllocation →
          InvariantHolds nextInvariant (evaluatedState.write declaration.fvarId result) →
          good outcome.laterAllocation evaluatedState outcome.callMemory →
          good outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    (target : CallLetTarget program directContext lowered.function functions declaration)
    (calls : target.RefinesAt good runtime projectionIds P invariant primitives)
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
    (letSteps :
      ∀ ⦃state evaluatedState : CertiLean.Runtime.State⦄ ⦃value : CertiLean.Runtime.Value⦄,
        InvariantHolds invariant state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            InvariantHolds nextInvariant
              ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (nextRecursive :
      LocatedRecursiveWith frame nextInvariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [good]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root [good] :=
  intro_entryPremise fun premises located entry typed holds extension preserved execution =>
    (presentCallLetStep_of_lowering
        (pre := fun allocation sourceState memory =>
          good allocation sourceState memory ∧ InvariantHolds invariant sourceState)
        (post := good) (afterStore := good)
        (fun _ _ _ _ _ relation rootExtension holdsNow laterExtension frontier preservation
            both =>
          ⟨setupKeeps relation rootExtension holdsNow laterExtension frontier preservation both.1,
            both.2⟩)
        target.toFundef.toPresent
        (fun values state finalState result evaluated called =>
          let run := calls values state finalState result evaluated called
          ⟨run.1, fun reserved allocation memory argumentValues caller callerLocals callerTemps
              continuation temporary relation both =>
            run.2 both.2 reserved allocation memory argumentValues caller callerLocals callerTemps
              continuation temporary relation both.1⟩)
        notTail parameterTypes argumentsSetup
        (fun {_ _} destination {_ _ _} argumentsEmission argumentsLength argumentsLowering fresh =>
          callLowering destination argumentsEmission
            (by simpa [CallLetTarget.toFundef, FundefLetTarget.toPresent] using argumentsLength)
            argumentsLowering fresh)
        resultTyped (fun {_ _ _ _ _ _ _} outcome _ => storeKeeps outcome) letSteps
        nextRecursive).elim_entryPremise
      premises located ⟨entry, holds⟩ typed holds extension preserved execution

/--
**A call `let`, for every lowering of the call, at every root frame, invariant, result relation
and call invariant `good` of the world, the source state and the memory, at the entry premise
`good`.**

For a `let` of the generated function `lowered.function` with the `CallLetTarget` `target`,
followed by the Clight tail `clightTail`, every recursive simulation `LocatedRecursiveWith` of the
continuation `next` at `clightTail`, the root `root` and the entry premise `good` extends to the
`let` at the entry premise `good`, when the `let` preserves the invariant (`preserves`,
`LetPreservesWith`, `True` at `none`), it is not a self tail call (`notTail`; the callee may be the
current function), the typed calls of `target.name` refine under `good` from the source states of
the invariant (`calls`, `CallLetTarget.RefinesAt`; from `CallsRefineAt good` by
`CallsRefineAt.callLetRefinesAt`), the argument setup keeps `good`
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
gives `good` at the entry of the continuation. This is `callLetStepAt_of_lowering` at
`nextInvariant := invariant`, with `letSteps` from `LetPreservesWith.holds`.
-/
theorem callLetAt_of_lowering
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (setupKeeps :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄ ⦃sourceState : CertiLean.Runtime.State⦄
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
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : CertiLean.Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        rootAllocation.Extends outcome.laterAllocation →
          InvariantHolds invariant (evaluatedState.write declaration.fvarId result) →
          good outcome.laterAllocation evaluatedState outcome.callMemory →
          good outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    (target : CallLetTarget program directContext lowered.function functions declaration)
    (calls : target.RefinesAt good runtime projectionIds P invariant primitives)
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
  callLetStepAt_of_lowering setupKeeps storeKeeps target calls notTail parameterTypes argumentsSetup
    callLowering resultTyped (fun _ _ _ holds step => preserves.holds holds step) nextRecursive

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

end IntroEntryPremise

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the `congr_simp`
lemmas below. -/
attribute [local simp] CertiLean.CompCert.V318.Concrete.Runtime.CallLet.mk.congr_simp
  CertiLean.CompCert.V318.Concrete.Runtime.CallLetTarget.mk.congr_simp
