/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Call.Arguments
import LeanCodegen.Simulation.Let.Proj

/-!
# The generated statement of a call of a module function

The generated statement of `let x := g arguments` for a declaration `g` of the module is
`{ ; t = g(arguments); } x = t;`, with the global designator of `g`'s Clight function.
`GeneratedFunctionStateRelation.moduleCallAssignment_after_of_avoids` runs it on
`Concrete.clightModel`, after the setup statement:
from the caller's block-world relation and a `LetCall` (one `ClightCallRunAt good` of the callee
for the source call from a world, source state and memory that satisfy `good`, the resolution of
`g`'s identifier to its internal function, and the evaluation of the arguments to values related
to the source arguments), the statement steps to `skip` with the result in `t` and a
`LetCallOutcome`, at whose world, source state after the call and memory after the call `good`
holds.

`CallLetTarget` is the compiler side of one such `let` in a generated function that every call
mode shares: the callee's Clight function in the assembled program and the types of the arguments
and the result. `CallParameterTypes` types the arguments at the LCNF parameters of the callee, so
that the argument values are typed for the callee's body (`CallParameterTypes.parametersTyped`):
the call is a typed call of the module (`CallParameterTypes.typedCall`, the caller boundary).
The kernel checks it with `CallParameterTypes.checkModule` (`CallParameterTypes.of_checkModule`).
`CallResultType.checkModule` checks that the result type of every declaration of `P` named `g`
has the representation of the `let`'s type, so that the result of the call, which has that result
type (`ModuleResultTyped`), has the `let`'s type (`CallResultType.of_checkModule`);
`CallResultType.checkExtern` checks the same for an extern with a row of the header table
(`Source.rowOf?`, `UInt8.decEq` among them) or a comparison of the contract registry
(`CallResultType.contractNames`: `Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt`,
`Int.decLe`) or an extern with a `Nat` or `Int` object result
(`CallResultType.natObjectNames`: `USize.toNat`, `UInt64.toNat`, `UInt8.toNat`, `UInt16.toNat`
and `UInt32.toNat`, whose steps return a tagged `Nat`, and `Int.ofNat`, whose step returns its
argument or one fresh MPZ object, each a `lean_object*`), which no
declaration of `P` names, from its specification (`Source.Model.Prim`,
`CallResultType.of_checkExtern`); it rejects every other extern.
`CallLet` extends `CallLetTarget` for a function of the module (the emitter's function table
entry of `g` and its global designator), and `ExternCallLet` for a declaration that the emitter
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
`LetCall program runtime projectionIds good locals temps world source evaluated memory callee
identifier clightArguments destination fresh result` is the call of the generated statement
`{ ; t = g(arguments); } x = t;` of `let x := g arguments`, with the destination local
`destination` of `x` and the temporary `fresh` of `t`, from the source state `source` and the
memory `memory`: the source call from `source` to `evaluated` keeps the local reads and has a
`ClightCallRunAt good` of `callee` on `arguments` with result `result`, and `allocation`, `source`
and `memory` satisfy `good`; `g`'s identifier `identifier`
resolves to the internal function `callee`; the argument expressions `clightArguments` evaluate
(with the casts to `callee`'s parameter types) to values related in `allocation` to `arguments`; and the
destination local is a by-value local of `callee`'s return type to which every target value
related to `result` is cast.
-/
structure LetCall (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation) (source evaluated : LeanCodegen.Runtime.State) (memory : Memory.State)
    (callee : Clight.Function) (identifier : Clight.Ident) (clightArguments : List Clight.Expr)
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
        callee.returnType)
    (result : LeanCodegen.Runtime.Value) : Type where
  arguments : List LeanCodegen.Runtime.Value
  run :
    ClightCallRunAt good program runtime projectionIds callee (fun _ => True) arguments source
      evaluated result
  goodNow : good allocation source memory
  reads : ∀ fvarId, evaluated.read fvarId = source.read fvarId
  resolution :
    InternalFunctionExecution.Resolution (clightModel program runtime) locals memory identifier
      (ClightSemantics.functionType callee) callee
  argumentValues : List Value
  argumentEvaluation :
    ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory
      clightArguments (callee.parameters.map Prod.snd) argumentValues
  argumentsRelated : allocation.ArgumentsRelation arguments argumentValues
  destinationType : destination.generatedLocal.binding.type = callee.returnType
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
    {caller callee : Clight.Function}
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
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
        callee.returnType}
    {result : LeanCodegen.Runtime.Value}
    (call :
      LetCall program runtime projectionIds good locals temps allocation source evaluated memory
        callee identifier clightArguments destination fresh result)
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
                  (.variable identifier (ClightSemantics.functionType callee)) clightArguments))
              (.assign (ToClight.localExpr destination.generatedLocal.binding)
                (.tempVariable fresh.identifier callee.returnType)))
            continuation locals setupTemps setupMemory)
          traces
          (.executing caller .skip continuation locals
            (temps.set fresh.identifier outcome.resultValue) outcome.finalMemory) := by
  obtain ⟨arguments, run, goodNow, reads, resolution, argumentValues, argumentEvaluation,
    argumentsRelated, destinationType, block, destinationLookup, byValue, resultCasted⟩ := call
  obtain ⟨outcome, frame, finalGood, traces, calleeSteps⟩ :=
    LetCallOutcome.nonempty_of_callRun_of_avoids relation run goodNow argumentsRelated
      (evalExprList_casted argumentEvaluation) reads
      destinationLookup byValue resultCasted caller temps
      (.sequence
        (.assign (ToClight.localExpr destination.generatedLocal.binding)
          (.tempVariable fresh.identifier callee.returnType))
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
      (clightModel program runtime).cast outcome.resultValue callee.returnType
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
          (.variable identifier (ClightSemantics.functionType callee)) clightArguments)
        (.sequence
          (.assign (ToClight.localExpr destination.generatedLocal.binding)
            (.tempVariable fresh.identifier callee.returnType))
          continuation))
  exact ⟨outcome, frame, finalGood, _,
    ClightSemantics.Steps.sequence_then caller _ _ continuation locals locals setupTemps
      (temps.set fresh.identifier outcome.resultValue) setupMemory outcome.callMemory _ _ _
      (ClightSemantics.Steps.sequence_then caller _ _ _ locals locals setupTemps temps
        setupMemory memory _ _ _ setupSteps
        (.cons (.call rfl (resolution.evaluation temps) argumentEvaluation
          resolution.findFunction rfl) calleeSteps))
      (.single (.assign lvalue (.temp (by simp [ClightSemantics.TempEnvironment.set])) cast
        assignment))⟩

end GeneratedFunctionStateRelation

/-! ## The compiler side of a call of a module function -/

/--
`CallParameterTypes directContext arguments parameters`: the arguments of a call have the types of
the LCNF parameters `parameters` of the callee, position by position: a variable argument's type
in `directContext` emits to the same Surface C type as its parameter's type, and an erased
argument (`lean_box(0)`) is passed to a parameter whose type is emitted as `lean_object*`.
-/
inductive CallParameterTypes (directContext : Direct.Context) :
    List (Arg .impure) → List (Param .impure) → Prop where
  | nil : CallParameterTypes directContext [] []
  | fvar {fvarId : FVarId} {sourceType : Lean.Expr} {parameter : Param .impure}
      {arguments : List (Arg .impure)} {parameters : List (Param .impure)}
      (typeLookup : directContext.localType fvarId = some sourceType)
      (sameEmission : Direct.ofImpureType parameter.type = Direct.ofImpureType sourceType)
      (tail : CallParameterTypes directContext arguments parameters) :
      CallParameterTypes directContext (.fvar fvarId :: arguments) (parameter :: parameters)
  | erased {parameter : Param .impure} {arguments : List (Arg .impure)}
      {parameters : List (Param .impure)}
      (emission : Direct.ofImpureType parameter.type = .ok .leanObjectPointer)
      (tail : CallParameterTypes directContext arguments parameters) :
      CallParameterTypes directContext (.erased :: arguments) (parameter :: parameters)

/-- The values of the arguments of a call from a typed source state have the parameter types of
the callee (`ParametersTyped`) when the arguments have them in the caller's context. -/
theorem CallParameterTypes.parametersTyped
    {directContext : Direct.Context} {primitives : Runtime.Primitives}
    {sourceState : Runtime.State}
    (sourceTyped : SourceStateTyped directContext sourceState) :
    ∀ {arguments : List (Arg .impure)} {parameters : List (Param .impure)}
      {values : List Runtime.Value},
      CallParameterTypes directContext arguments parameters →
      EvalArgs (Runtime.model primitives) sourceState arguments values →
      ParametersTyped parameters values
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .fvar typeLookup sameEmission tail, .cons (.fvar read) evaluations =>
      .cons ((sourceTyped.generatedAt read typeLookup).ofSameEmission sameEmission)
        (parametersTyped sourceTyped tail evaluations)
  | _, parameter :: _, _, .erased emission tail, .cons .erased evaluations =>
      .cons (.tagged 0 parameter.type emission) (parametersTyped sourceTyped tail evaluations)

/--
**The caller boundary.** A call of `name` whose arguments `arguments` have, in the caller's
context, the parameter types of every declaration of the module `P` named `name`
(`CallParameterTypes`), made from a typed source state on the values `values` of the arguments,
is a typed call for `P` (`typedCalls P calls`): the values have the parameter types of those
declarations (`CallParameterTypes.parametersTyped`).
-/
theorem CallParameterTypes.typedCall
    {directContext : Direct.Context} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)} {name : Name} {arguments : List (Arg .impure)}
    {sourceState finalState : Runtime.State} {values : List Runtime.Value}
    {result : Runtime.Value}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (parameterTypes :
      ∀ d ∈ P, d.name = name → CallParameterTypes directContext arguments d.params.toList)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (evaluation : EvalArgs (Runtime.model primitives) sourceState arguments values)
    (call : calls name values sourceState finalState result) :
    typedCalls P calls name values sourceState finalState result :=
  ⟨fun d member named => (parameterTypes d member named).parametersTyped sourceTyped evaluation,
    call⟩

/-- The Boolean check of `CallParameterTypes directContext arguments parameters`, position by
position: a variable argument has a type in `directContext` that emits to a Surface C type, the
same as its parameter's type, and an erased argument meets a parameter whose type emits to
`lean_object*`. -/
def CallParameterTypes.check (directContext : Direct.Context) :
    List (Arg .impure) → List (Param .impure) → Bool
  | [], [] => true
  | .fvar fvarId :: arguments, parameter :: parameters =>
      match directContext.localType fvarId with
      | some sourceType =>
          decide (Direct.ofImpureType? parameter.type = Direct.ofImpureType? sourceType) &&
            ((Direct.ofImpureType? sourceType).isSome &&
              CallParameterTypes.check directContext arguments parameters)
      | none => false
  | .erased :: arguments, parameter :: parameters =>
      decide (Direct.ofImpureType? parameter.type = some .leanObjectPointer) &&
        CallParameterTypes.check directContext arguments parameters
  | _, _ => false

/-- `CallParameterTypes.check` is sound. -/
theorem CallParameterTypes.of_check {directContext : Direct.Context} :
    ∀ (arguments : List (Arg .impure)) (parameters : List (Param .impure)),
      CallParameterTypes.check directContext arguments parameters = true →
      CallParameterTypes directContext arguments parameters
  | [], [], _ => .nil
  | [], _ :: _, checked => by simp [CallParameterTypes.check] at checked
  | .erased :: _, [], checked => by simp [CallParameterTypes.check] at checked
  | .fvar _ :: _, [], checked => by simp [CallParameterTypes.check] at checked
  | .type _ h :: _, _, _ => nomatch h
  | .fvar fvarId :: arguments, parameter :: parameters, checked => by
      unfold CallParameterTypes.check at checked
      split at checked
      · rename_i sourceType lookup
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists]
          at checked
        obtain ⟨same, ⟨surfaceType, emitted⟩, rest⟩ := checked
        exact .fvar lookup (by unfold Direct.ofImpureType; rw [same, emitted])
          (CallParameterTypes.of_check arguments parameters rest)
      · cases checked
  | .erased :: arguments, parameter :: parameters, checked => by
      unfold CallParameterTypes.check at checked
      rw [Bool.and_eq_true, decide_eq_true_eq] at checked
      exact .erased (by unfold Direct.ofImpureType; rw [checked.1])
        (CallParameterTypes.of_check arguments parameters checked.2)

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The Boolean check that the arguments `arguments` of a call of `name` have the parameter types
of every declaration of the module `P` named `name` (`CallParameterTypes.check`). The names are
compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`). -/
def CallParameterTypes.checkModule (directContext : Direct.Context) (P : List (Decl .impure))
    (name : Name) (arguments : List (Arg .impure)) : Bool :=
  P.all fun d =>
    !(d.name == name) || CallParameterTypes.check directContext arguments d.params.toList

end ByteComparisons

/-- `CallParameterTypes.checkModule` is sound. -/
theorem CallParameterTypes.of_checkModule {directContext : Direct.Context}
    {P : List (Decl .impure)} {name : Name} {arguments : List (Arg .impure)}
    (checked : CallParameterTypes.checkModule directContext P name arguments = true) :
    ∀ d ∈ P, d.name = name → CallParameterTypes directContext arguments d.params.toList := by
  rw [CallParameterTypes.checkModule, EmitC.Utf8.Name.bytesBEq_eq] at checked
  intro d member named
  have entry := List.all_eq_true.mp checked d member
  rw [named, beq_self_eq_true, Bool.not_true, Bool.false_or] at entry
  exact CallParameterTypes.of_check _ _ entry

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The Boolean check that `type` emits to a Surface C type, that the module `P` has a
declaration named `name` and that every declaration of `P` named `name` has a result type with
the Surface C representation of `type`. The names are compared by the UTF-8 bytes of their
components (`EmitC.Utf8.Name.bytesBEq`). -/
def CallResultType.checkModule (P : List (Decl .impure)) (name : Name) (type : Expr) : Bool :=
  (Direct.ofImpureType? type).isSome && P.any (fun d => d.name == name) &&
    P.all fun d =>
      !(d.name == name) || decide (Direct.ofImpureType? d.type = Direct.ofImpureType? type)

end ByteComparisons

/-- `CallResultType.checkModule` is sound: a value with the result type of a declaration of `P`
named `name` (`ModuleResultTyped`) has the generated type `type`. -/
theorem CallResultType.of_checkModule {P : List (Decl .impure)} {name : Name} {type : Expr}
    (checked : CallResultType.checkModule P name type = true) (result : Runtime.Value)
    (typed : ModuleResultTyped P name result) : GeneratedValueType result type := by
  rw [CallResultType.checkModule, EmitC.Utf8.Name.bytesBEq_eq, Bool.and_eq_true, Bool.and_eq_true,
    List.any_eq_true, Option.isSome_iff_exists] at checked
  obtain ⟨⟨⟨surfaceType, emitted⟩, d, member, named⟩, all⟩ := checked
  obtain ⟨declaration, declarationMember, declarationNamed, declarationTyped⟩ :=
    typed ⟨d, member, beq_iff_eq.mp named⟩
  have entry := List.all_eq_true.mp all declaration declarationMember
  rw [declarationNamed, beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq]
    at entry
  exact declarationTyped.ofSameEmission (by unfold Direct.ofImpureType; rw [entry, emitted])

/-- The Surface C type of the scalars of kind `kind`: `uint8_t`, `uint16_t`, `uint32_t`, `uint64_t`
or `size_t`. -/
def CallResultType.kindType : Source.ScalarKind → Surface.CType
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64
  | .usize => .size

/-- The comparisons of the contract registry (`Runtime.Contract.NatComparison.source`):
`Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt` and `Int.decLe`, whose source
steps (`Source.Model.Prim.natDecEq`, `natDecLt`, `natDecLe`, `intDecEq`, `intDecLt`,
`intDecLe`) return a `Bool` (`Source.Model.boolVal`). They have no header row. A call of another
constant with one of their C functions (`Source.canonical`, `Source.Model.Prim.cAlias`) is typed
as the call of the comparison. -/
def CallResultType.contractNames : List Name :=
  [``Nat.decEq, ``Nat.decLt, ``Nat.decLe, ``Int.decEq, ``Int.decLt, ``Int.decLe]

/-- The externs with a `Nat` or `Int` object result: `USize.toNat` (`lean_usize_to_nat`) and
`UInt64.toNat` (`lean_uint64_to_nat`), whose source steps (`Source.Model.Prim.usizeToNat`,
`Source.Model.Prim.uint64ToNat`) return the tagged `Nat` of a word below `2 ^ 63`, and
`UInt8.toNat`, `UInt16.toNat` and `UInt32.toNat` (`lean_uint8_to_nat`, `lean_uint16_to_nat`,
`lean_uint32_to_nat`), whose source step (`Source.Model.Prim.uintToNat`) returns the tagged `Nat`
of its word, and `Int.ofNat` (`lean_nat_to_int`), whose source step
(`Source.Model.Prim.intOfNat`, `Source.Model.IntOfNatResult`) returns its tagged or MPZ argument
or one fresh MPZ object; each result is a `lean_object*`. A call of another constant with one of
their C functions (`USize.toBitVec`, `UInt64.toBitVec`, `UInt8.toBitVec`, …, `Source.canonical`)
is typed as the call of the `toNat` extern. -/
def CallResultType.natObjectNames : List Name :=
  [``USize.toNat, ``UInt64.toNat, ``UInt8.toNat, ``UInt16.toNat, ``UInt32.toNat, ``Int.ofNat]

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The kind one of whose `ofNat` externs (`Source.ScalarKind.ofNatName`, unsigned or signed),
whose `ofInt` extern (`Source.ScalarKind.ofIntName`) or whose `ofBitVec` extern
(`Source.ScalarKind.ofBitVecName`) is `name`, if any: `UInt8.ofNat`, `UInt16.ofNat`,
`UInt32.ofNat`, `UInt64.ofNat`, `USize.ofNat`, `Int8.ofNat`, `Int16.ofNat`, `Int32.ofNat`,
`Int64.ofNat` and `ISize.ofNat` (`Source.Model.Prim.uintOfNat`), `Int8.ofInt`, `Int16.ofInt`,
`Int32.ofInt`, `Int64.ofInt` and `ISize.ofInt` (`Source.Model.Prim.intOfInt`), and
`UInt8.ofBitVec`, `UInt16.ofBitVec`, `UInt32.ofBitVec`, `UInt64.ofBitVec` and `USize.ofBitVec`
(`Source.Model.Prim.uintOfBitVec`), whose results are unboxed words of that kind. The names are
compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`). -/
def CallResultType.ofNatKind? (name : Name) : Option Source.ScalarKind :=
  [Source.ScalarKind.uint8, .uint16, .uint32, .uint64, .usize].find? fun kind =>
    kind.ofNatName == name || kind.ofNatName true == name || kind.ofIntName == name ||
      kind.ofBitVecName == name

/-- The Surface C type of the result of the extern `name`: the type of the result kind
(`kindType`) of its header row (`Source.rowOf?`, the rows of `Tactic.Header.Table`) when it has
one, `uint8_t` for the names whose canonical name (`Source.canonical`) is a comparison of the
contract registry (`contractNames`), `lean_object*` for those whose canonical name has a `Nat`
or `Int` object result (`natObjectNames`), the type of the kind for those whose canonical name is the
`ofNat`, `ofInt` or `ofBitVec` extern of a kind (`ofNatKind?`), and `none` for every other name,
in particular for the other `Nat` externs. The names are compared by the UTF-8 bytes of their
components (`EmitC.Utf8.Name.bytesBEq`). -/
def CallResultType.externType? (name : Name) : Option Surface.CType :=
  match Source.rowOf? name with
  | some row => some (CallResultType.kindType row.result)
  | none =>
    if Source.canonical name ∈ CallResultType.contractNames then some .uint8
    else if Source.canonical name ∈ CallResultType.natObjectNames then some .leanObjectPointer
    else (CallResultType.ofNatKind? (Source.canonical name)).map CallResultType.kindType

end ByteComparisons

/-- The extern type of a name with a header row is the type of the result kind of its row. -/
theorem CallResultType.externType?_of_rowOf? {name : Name} {row : Source.Row}
    (h : Source.rowOf? name = some row) :
    CallResultType.externType? name = some (CallResultType.kindType row.result) := by
  simp [CallResultType.externType?, h]

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The Boolean check that no declaration of the module `P` is named `name` and that `type` has
the Surface C representation of the result of the extern `name`, which must have a result type
(`CallResultType.externType?`). The names are compared by the UTF-8 bytes of their components
(`EmitC.Utf8.Name.bytesBEq`). -/
def CallResultType.checkExtern (P : List (Decl .impure)) (name : Name) (type : Expr) : Bool :=
  P.all (fun d => !(d.name == name)) &&
    match CallResultType.externType? name with
    | some surfaceType => decide (Direct.ofImpureType? type = some surfaceType)
    | none => false

end ByteComparisons

/-- The extern type of a name without a header row whose canonical name is a comparison of the
contract registry is `uint8_t`. -/
theorem CallResultType.externType?_of_contractNames {name : Name}
    (row : Source.rowOf? name = none)
    (contract : Source.canonical name ∈ CallResultType.contractNames) :
    CallResultType.externType? name = some .uint8 := by
  simp [CallResultType.externType?, row, contract]

/-- The extern type of a name without a header row whose canonical name has a `Nat` or `Int`
object result (`natObjectNames`) is `lean_object*`. -/
theorem CallResultType.externType?_of_natObjectNames {name : Name}
    (row : Source.rowOf? name = none)
    (contract : Source.canonical name ∉ CallResultType.contractNames)
    (natObject : Source.canonical name ∈ CallResultType.natObjectNames) :
    CallResultType.externType? name = some .leanObjectPointer := by
  simp [CallResultType.externType?, row, contract, natObject]

attribute [local instance high] EmitC.Utf8.Name.bytesBEq in
/-- The extern type of a name without a header row whose canonical name is an `ofNat` extern of
the kind `kind` (`Source.ScalarKind.ofNatName`, of either signedness) is the type of the kind. -/
theorem CallResultType.externType?_of_ofNatName {kind : Source.ScalarKind} {signed : Bool}
    {name : Name} (row : Source.rowOf? name = none)
    (named : Source.canonical name = kind.ofNatName signed) :
    CallResultType.externType? name = some (CallResultType.kindType kind) := by
  simp only [CallResultType.externType?, row, named]
  cases kind <;> cases signed <;> rfl

attribute [local instance high] EmitC.Utf8.Name.bytesBEq in
/-- The extern type of a name without a header row whose canonical name is the `ofInt` extern of
the kind `kind` (`Source.ScalarKind.ofIntName`) is the type of the kind. -/
theorem CallResultType.externType?_of_ofIntName {kind : Source.ScalarKind} {name : Name}
    (row : Source.rowOf? name = none) (named : Source.canonical name = kind.ofIntName) :
    CallResultType.externType? name = some (CallResultType.kindType kind) := by
  simp only [CallResultType.externType?, row, named]
  cases kind <;> rfl

attribute [local instance high] EmitC.Utf8.Name.bytesBEq in
/-- The extern type of a name without a header row whose canonical name is the `ofBitVec` extern
of the kind `kind` (`Source.ScalarKind.ofBitVecName`) is the type of the kind. -/
theorem CallResultType.externType?_of_ofBitVecName {kind : Source.ScalarKind} {name : Name}
    (row : Source.rowOf? name = none) (named : Source.canonical name = kind.ofBitVecName) :
    CallResultType.externType? name = some (CallResultType.kindType kind) := by
  simp only [CallResultType.externType?, row, named]
  cases kind <;> rfl

/-- `CallResultType.checkExtern` rejects every name without a header row (`Source.rowOf?`) whose
canonical name is neither a comparison of the contract registry (`contractNames`) nor an extern
with a `Nat` or `Int` object result (`natObjectNames`) nor an `ofNat` extern (`Source.Model.ofNatNames`)
nor an `ofInt` extern (`Source.Model.ofIntNames`) nor an `ofBitVec` extern
(`Source.Model.ofBitVecNames`), for every module `P` and type `type`. -/
theorem CallResultType.checkExtern_eq_false_of_rowOf? {P : List (Decl .impure)} {name : Name}
    (type : Expr) (row : Source.rowOf? name = none)
    (contract : Source.canonical name ∉
      CallResultType.contractNames ++ CallResultType.natObjectNames ++ Source.Model.ofNatNames ++
        Source.Model.ofIntNames ++ Source.Model.ofBitVecNames) :
    CallResultType.checkExtern P name type = false := by
  rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, not_or, not_or, not_or,
    not_or] at contract
  have ofNat : CallResultType.ofNatKind? (Source.canonical name) = none := by
    rw [CallResultType.ofNatKind?, EmitC.Utf8.Name.bytesBEq_eq, List.find?_eq_none]
    intro kind _ same
    rcases Bool.or_eq_true_iff.mp same with same | same
    · rcases Bool.or_eq_true_iff.mp same with same | same
      · rcases Bool.or_eq_true_iff.mp same with same | same <;>
          exact contract.1.1.2 (Source.ScalarKind.ofNatName_mem (beq_iff_eq.mp same))
      · exact contract.1.2 (Source.ScalarKind.ofIntName_mem (beq_iff_eq.mp same))
    · exact contract.2 (Source.ScalarKind.ofBitVecName_mem (beq_iff_eq.mp same))
  have none_eq : CallResultType.externType? name = none := by
    simp [CallResultType.externType?, row, contract.1.1.1.1, contract.1.1.1.2, ofNat]
  simp [CallResultType.checkExtern, none_eq]

attribute [local instance high] EmitC.Utf8.Name.bytesBEq in
/-- The result of a modeled extern step (`Source.Model.Prim`) of `name` has the generated type
`type` when `CallResultType.checkExtern P name type` holds. -/
theorem CallResultType.of_prim {P : List (Decl .impure)} {name : Name} {type : Expr}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (checked : CallResultType.checkExtern P name type = true)
    (step : Source.Model.Prim name arguments state finalState result) :
    GeneratedValueType result type := by
  rw [CallResultType.checkExtern, Bool.and_eq_true] at checked
  obtain ⟨-, typeChecked⟩ := checked
  split at typeChecked
  · rename_i surfaceType known
    have emitted : Direct.ofImpureType type = .ok surfaceType := by
      unfold Direct.ofImpureType
      rw [of_decide_eq_true typeChecked]
    clear typeChecked
    induction step with
    | cAlias named ne _ ih =>
        apply ih
        subst named
        obtain ⟨member, idem⟩ := Source.canonical_of_ne ne
        have rowName : Source.rowOf? _ = none := Source.rowOf?_eq_none_of_mem_externNames
          ((Source.eq_or_mem_of_canonical rfl).resolve_left ne)
        rw [CallResultType.externType?, rowName] at known
        rw [CallResultType.externType?, Source.rowOf?_eq_none_of_mem_externNames member, idem]
        exact known
    | row call =>
        obtain ⟨row, _, w, named, -, -, rfl⟩ := Source.Model.rowCall?_eq_some call
        rw [CallResultType.externType?_of_rowOf? named] at known
        cases known
        have native : ∀ (kind : Source.ScalarKind) (w : kind.Word),
            Direct.ofImpureType (kind.scalar w).impureType =
              .ok (CallResultType.kindType kind) := by
          intro kind w
          cases kind <;> rfl
        exact (GeneratedValueType.scalar _).ofSameEmission
          (emitted.trans (native row.result w).symm)
    | natDecEq _ _ | natDecLt _ _ | natDecLe _ _ | intDecEq _ _ | intDecLt _ _ | intDecLe _ _ =>
        -- the step's name is an extern of the table (by its index), so it has no header row, and it
        -- is its own canonical name (`Source.canonical_of_mem_heads`): no evaluation of
        -- `Source.rowOf?` or `Source.canonical` (`Name` equality against every row or table
        -- name)
        rw [CallResultType.externType?_of_contractNames
          (Source.rowOf?_eq_none_of_mem_externNames (by mem_by_index))
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; mem_by_index)] at known
        cases known
        exact (GeneratedValueType.scalar _).ofSameEmission emitted
    | usizeToNat _ | uint64ToNat _ =>
        rw [CallResultType.externType?_of_natObjectNames
          (Source.rowOf?_eq_none_of_mem_externNames (by mem_by_index))
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; decide +kernel)
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; mem_by_index)] at known
        cases known
        exact .tagged _ _ emitted
    | uintToNat named _ =>
        rcases Source.ScalarKind.narrowToNat?_eq_some named with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · rw [CallResultType.externType?_of_natObjectNames
            (Source.rowOf?_eq_none_of_mem_externNames (by mem_by_index))
            (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; decide +kernel)
            (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; mem_by_index)] at known
          cases known
          exact .tagged _ _ emitted
    | intOfNat argument result =>
        rw [CallResultType.externType?_of_natObjectNames
          (Source.rowOf?_eq_none_of_mem_externNames (by mem_by_index))
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; decide +kernel)
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; mem_by_index)] at known
        cases known
        rcases result with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩
        · rcases argument with ⟨-, rfl⟩ | ⟨-, _, _, rfl, -⟩
          · exact .tagged _ _ emitted
          · exact .heap _ _ emitted
        · exact .heap _ _ emitted
    | @uintOfNat _ kind _ n signed named _ =>
        subst named
        have facts := Source.Model.ofNatNames_facts _ (Source.ScalarKind.ofNatName_mem
          (kind := kind) (signed := signed) rfl)
        rw [CallResultType.externType?_of_ofNatName
          (Source.rowOf?_eq_none_of_mem_externNames facts.1) facts.2.1] at known
        cases known
        have native : Direct.ofImpureType (kind.scalar (kind.ofNatWord n)).impureType =
            .ok (CallResultType.kindType kind) := by
          cases kind <;> rfl
        exact (GeneratedValueType.scalar _).ofSameEmission (emitted.trans native.symm)
    | @intOfInt _ kind _ i named _ =>
        subst named
        have facts := Source.Model.ofIntNames_facts _ (Source.ScalarKind.ofIntName_mem
          (kind := kind) rfl)
        rw [CallResultType.externType?_of_ofIntName
          (Source.rowOf?_eq_none_of_mem_externNames facts.1) facts.2.1] at known
        cases known
        have native : Direct.ofImpureType (kind.scalar (kind.ofIntWord i)).impureType =
            .ok (CallResultType.kindType kind) := by
          cases kind <;> rfl
        exact (GeneratedValueType.scalar _).ofSameEmission (emitted.trans native.symm)
    | @uintOfBitVec _ kind _ n named _ =>
        subst named
        have facts := Source.Model.ofBitVecNames_facts _ (Source.ScalarKind.ofBitVecName_mem
          (kind := kind) rfl)
        rw [CallResultType.externType?_of_ofBitVecName
          (Source.rowOf?_eq_none_of_mem_externNames facts.1) facts.2.1] at known
        cases known
        have native : Direct.ofImpureType (kind.scalar (kind.ofNatWord n)).impureType =
            .ok (CallResultType.kindType kind) := by
          cases kind <;> rfl
        exact (GeneratedValueType.scalar _).ofSameEmission (emitted.trans native.symm)
    | _ =>
        have present := congrArg Option.isSome known
        rw [Option.isSome_some] at present
        exact absurd present (by decide +kernel)
  · cases typeChecked

/-- `CallResultType.checkExtern` is sound: when the calls of `name` in `primitives` are modeled
extern steps (`Source.Model.Prim`), every closed call of `name` in the module `P` over
`primitives` returns a value of the generated type `type`. -/
theorem CallResultType.of_checkExtern {P : List (Decl .impure)} {primitives : Runtime.Primitives}
    {name : Name} {type : Expr} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    (checked : CallResultType.checkExtern P name type = true)
    (externCalls :
      ∀ arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result) :
    GeneratedValueType result type := by
  rcases Source.closedCall_cases call with primitive | ⟨d, member, named, -⟩
  · exact CallResultType.of_prim checked (externCalls _ _ _ _ primitive)
  · rw [CallResultType.checkExtern, Bool.and_eq_true] at checked
    have undeclared := List.all_eq_true.mp checked.1 d member
    simp [named] at undeclared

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

namespace CallLet

/--
The emission of the `let` of a `CallLet` is the single assignment of the call of `g`'s global
designator to the `let`'s local, and that assignment lowers to the setup `setup` of the
arguments, the call of `g`'s Clight function into a fresh temporary of the lowering state after
the arguments, and the store into the local, for argument expressions that emit, one for each
parameter, and lower with the setup `setup`.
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
      call.functionSurfaceType call.identifier (ClightSemantics.functionType call.function)
      call.identifierResolution call.functionTypeTranslation
  have decay :
      ToClight.decayArray
          (.variable call.identifier (ClightSemantics.functionType call.function)) =
        .variable call.identifier (ClightSemantics.functionType call.function) := by
    simp [ToClight.decayArray, Clight.Expr.typeOf, ClightSemantics.functionType]
  rw [decay] at functionLowering
  have resultLowering :
      ToClight.ofType LP64ClightContext.context destination.destinationSurfaceType =
        .ok call.function.returnType := by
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
`lowered.function` with the `CallLetTarget` `target`, whose value steps from the typed source state
`sourceState` to `evaluatedState` with result `value`, if every typed call of the primitives' call
relation refines under the call invariant `good` (`CallsRefineAt good P functions
primitives.call`), every world that extends the entry world with the same source frontier and
every memory that keeps the existing blocks of the entry memory satisfy `good` with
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
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {value : LeanCodegen.Runtime.Value}
    (located :
      LocatedEntryRelation program runtime projectionIds directContext
        lowered.function lowered.stringTable functionContinuation loweringState targetLocals
        targetTemps allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail
        root)
    (calls : CallsRefineAt good program runtime projectionIds P functions primitives.call)
    (goodAt :
      ∀ later memory, allocation.Extends later → later.sourceNext = allocation.sourceNext →
        targetMemory.PreservesExistingBlocks memory → good later sourceState memory)
    (target : CallLetTarget program directContext lowered.function functions declaration)
    (parameterTypes :
      ∀ d ∈ P, d.name = target.name →
        CallParameterTypes directContext target.arguments.toList d.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        target.arguments.toList (target.function.parameters.map Prod.snd))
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
            (target.function.parameters.map Prod.snd) values),
        ∀ fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context setup.finalState
            target.function.returnType,
          Nonempty
            (LetCall program runtime projectionIds good targetLocals setup.finalTemps
              setup.laterAllocation sourceState evaluatedState setup.finalMemory target.function
              target.identifier setup.clightArguments (setup.rebaseDestination destination) fresh
              value) := by
  rcases target with ⟨name, arguments, value_eq, identifier, function, functionLookup,
    member, definitionNamesNodup, identifierAbsent, argumentTypes,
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
    calls name values sourceState evaluatedState value
      (CallParameterTypes.typedCall parameterTypes sourceTyped sourceArguments sourceCall)
      function functionLookup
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
  have destinationType : destination.generatedLocal.binding.type = function.returnType := by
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
  have valueTyped : GeneratedValueType value declaration.type :=
    resultTyped values sourceState evaluatedState value sourceCall
      (ClightCallRunAt.resultTyped_of_relation run setup.finalRelation goodNow
        setup.argumentsRelated (evalExprList_casted setup.argumentEvaluation) lowered.function
        setup.finalTemps identifier)
  have untypedRun :
      ClightCallRunAt good program runtime projectionIds function (fun _ => True) values
        sourceState evaluatedState value := by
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
    InternalFunctionProgram.resolveInternal
      ((Laws.globalEnvironment program runtime setup.finalMemory).toProgramGlobalEnvironment
        definitionNamesNodup)
      rfl member targetLocals
      (ClightSemantics.FunctionEntry1LocalAllocation.localAbsent
        located.entry.invariant.localEntry.functionAllocation identifierAbsent)
  exact ⟨valueTyped, values, setup, fun _ =>
    ⟨⟨_, untypedRun, goodNow, keepsReads, resolution, _, setup.argumentEvaluation,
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
    {caller callee : Clight.Function}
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
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
        callee.returnType}
    {result : LeanCodegen.Runtime.Value}
    (call :
      LetCall program runtime projectionIds good locals temps allocation source evaluated memory
        callee identifier clightArguments destination fresh result)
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
                  (.variable identifier (ClightSemantics.functionType callee)) clightArguments))
              (.assign (ToClight.localExpr destination.generatedLocal.binding)
                (.tempVariable fresh.identifier callee.returnType)))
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
gives `good` at the entry of the continuation. `callLet_of_lowering` is its instance at
`good := fun _ _ _ => True`.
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
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root [good] := by
  refine intro_entryPremise fun premises located entryGood sourceTyped holds rootExtension preserved
    sourceExecution => ?_
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨valueTyped, _, setup, letCalls⟩ :=
    located.exists_letCall calls
      (fun _ _ extension frontier preservation =>
        setupKeeps located.entry.invariant.state rootExtension holds extension frontier preservation
          entryGood)
      target
      parameterTypes argumentsSetup
      resultTyped sourceTyped valueStep destination
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate setup.finalState
      target.function.returnType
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
`callLetAt_of_lowering` at `good := fun _ _ _ => True`, with its entry premise added to
`nextRecursive` (`append_entryPremises`) and dropped (`drop_entryPremise`); `callLet` (module
functions) and `externCallLet` (standard externs) are its instances.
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
  drop_entryPremise (fun _ _ _ _ _ => trivial)
    (callLetAt_of_lowering (good := fun _ _ _ => True)
      (calls.when (good := fun _ _ => True) (by intros; trivial))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
      target notTail parameterTypes argumentsSetup callLowering resultTyped preserves
      (nextRecursive.append_entryPremises [fun _ _ _ => True]))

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
