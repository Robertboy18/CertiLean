/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.BodyReady
import CertiLean.Simulation.Concrete.Closure.BodyReadyTo
import CertiLean.Simulation.Concrete.Closure.OwnedSteps
import CertiLean.Simulation.Concrete.Heap.CountedCascade
import CertiLean.Simulation.Concrete.Heap.CoveredRun
import CertiLean.Simulation.Concrete.Closure.KeepBig

/-!
# Owned locals in front of closure applications

`ClosureBodyReady` (`Closure/BodyReady.lean`) certifies projections and increments in front of
closure applications at the fact `True`, so it has no step for a decrement, whose release needs the
counts of the objects it may free. This module carries the source fact of owned locals
(`Runtime.OwnedLocalsReady owned borrowed`) and a room for the increments still to come
(`CountsFit room`) through such a prefix:

* `ClosureOwnedBodyReady … owned borrowed room code`: `code` is a run of nonpersistent increments
  `inc x n c false` of an owned or borrowed `x` (`increment`, which uses `n` of the room), field
  projections `let y := x.i` of an owned or borrowed `x` at the projection identifiers of the
  generated-main inline header, where `y` is not an owned local (`projection`, `y` becomes
  borrowed), and nonpersistent single decrements `dec x 1 c false none` of an owned `x`, lowered
  to the external `lean_dec` or `lean_dec_ref` of the runtime header (`decrement`, which drops `x`
  and forgets the borrowed locals), followed by a body certified by `ClosureBodyReady` (`closure`),
  or by a `cases` block on a `UInt8` discriminant that the emitter lowers to a C `if`, whose arms
  emit no join point and are such runs from the same owned and borrowed locals and room
  (`scalarIf`); a run at a room is one at every larger room (`widen`); a decrement with a known
  object count `dec x 1 c false (some n)` of an owned `x`, `n < 2 ^ 32`, lowered to the external
  `lean_dec_ref_known` (`decrementKnown`), has the effect of `decrement` on the locals; an ordinary
  call `let x := g y₁ … yₙ` that is not a tail call, followed by a body certified by
  `CalleeBodyReadyAt … []`, whose closed calls from the states of the fact are counted call runs of
  the lowered function at the closure heap relation (`ownedCall`: the call of a callee that takes
  owned arguments, such as the compiler's `f._redArg` callees that release an instance argument
  before they apply a closure); a `cases` block as in `scalarIf` that the emitter lowers to a C
  `switch` is `scalarSwitch`; a Nat arithmetic call `let n := f y₁ … yₙ` whose closed calls keep
  the state with a result that names no heap address or allocate one big number, followed by a
  closure application `let z := g x₁ … xₘ` that consumes `n` among its arguments, at any place,
  held apart from the owned locals until the application consumes it (`natArithApply`), whose
  call runs hold at every list of further premises under which the calls of the last index `nats`
  refine;
* `ClosureOwnedBodyReady.closureCountedRecursive`: its `ClosureCountedRecursive` simulation at
  headroom 0 and the fact `OwnedLocalsReady owned borrowed · true ∧ CountsFit room`, at which an
  owned local may reach closures, which a release frees with their fixed arguments (the closure
  heap relation relates them to their blocks); every fact at `closures := false` is one at `true`
  (`OwnedLocalsReady.closures_true`); the increments take
  their room from `CountsFit` (`OwnedLocalsReady.increment`, `CountsFit.increment`), so they never
  reach a stuck count, and the decrements are `countedDecCallRecursiveWith` at the closure heap
  relation, with `DecrementReady.of_ownedLocalsReady`, or `countedDecKnownCallRecursiveWith`, with
  `LocalsReady.releaseReady` and the release `ReferenceDecrement.exists_release_of_known`, and an
  owned call is `countedCallLetRecursiveWith_of_lowering` at the runs of its premise; the scalar
  steps write a local with no heap address (`OwnedLocalsReady.write`, `CountsFit.write`, at
  `Runtime.unboxLet_unnamed`, `scalarLiteralLet_unnamed` and `taggedBoxLet_unnamed`), and a
  closure application is `countedClosureApplicationLetRecursive`, whose result state is
  `OwnedLocalsReady.applyClosure_erased` of the consumed locals and erased values
  (`EvalArgs.perm_erased`), with the room of `ApplicationsKeepRoom`; a Nat arithmetic call before
  an application is `countedCallLetRecursiveWith_of_lowering` at the closure heap relation (its
  runs at no further premise, where `nats` maps no name, so its calls refine vacuously), whose
  result keeps the fact and is `State.BigAt` (`OwnedLocalsReady.natLetFact`), and then the
  application at `OwnedLocalsReady.applyClosure_big`;
* `CountedClightCallRunAboveTo.mono_good_after`: a call run from a stronger invariant to a weaker
  final fact;
* `ClosureOwnedBodyReady.closureCountedRecursiveOn`: that simulation to every result relation of
  its tails, where the owned calls (`ownedCall`, `ownedPapCall`) return to the states of the last
  index `after` of `ClosureOwnedBodyReady` at the code map (by default `True`, which every state
  has); `closureCountedRecursive` is its instance at `True` and the counted result relation, and
  `ClosureOwnedBodyReady.closureCountedRecursiveAt` its instance at the closure heap relation, to
  the result relation that gives the closure blocks back
  (`ClosureBodyReady.closureCountedRecursiveTo` at the leaves,
  `CalleeBodyReadyWith.closureReturnAt` after an owned call);
* `OwnedLocalsReady.of_bindParamsKept`: the parameters that a predicate `keep` selects are owned
  locals after binding when their arguments (`keptArguments keep`) are `Runtime.ArgumentsReady`;
* `OwnedLocalsReady.argumentsReady`: values that occur among the reads of the owned locals at
  most as often as there are owned locals reading them are `Runtime.ArgumentsReady`, so the owned
  locals of a caller can be passed to the owned parameters of a callee;
* `keptArguments_of_bindParams` and `keptArguments_false`: what binding reads at the selected
  parameters, and that arguments of the parameter types keep nothing at `keep = fun _ => false`.
  The call of a generated function whose body is such a run is
  `ClosureOwnedBodyReady.closureCountedCallRun` (`Closure/ObjTag.lean`).

The results hold for every program, runtime, primitives, continuation and code map.
`lean_dec_ref_cold` is the external contract `RefCountRuntimeLayer.ColdRelease`, not a verified
C++ implementation.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A `CountedClightCallRunAboveTo` from the states of `good` to the states of `after` is one from
the states of every `stronger` invariant that implies `good` at the source state (`strengthen`)
to the states of every `weaker` fact that `after` implies at the final source state (`weaken`). -/
theorem CountedClightCallRunAboveTo.mono_good_after {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : Runtime.Value → Prop}
    {headroom finalHeadroom : Nat} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    {good stronger after weaker : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (strengthen :
      ∀ allocation memory, stronger allocation state memory → good allocation state memory)
    (weaken :
      ∀ allocation memory, after allocation finalState memory → weaker allocation finalState memory)
    (run :
      CountedClightCallRunAboveTo above good after program runtime projectionIds function
        resultTyped headroom finalHeadroom arguments state finalState result) :
    CountedClightCallRunAboveTo above stronger weaker program runtime projectionIds function
      resultTyped headroom finalHeadroom arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary holds relation counts goodAt valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
      finalCounts, finalAfter, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary holds relation counts (strengthen _ _ goodAt) valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
    finalCounts, weaken _ _ finalAfter, valueRelated, typed⟩

/-- `ApplicationsKeepRoom room applyClosure`: an application of `applyClosure` from a state whose
counts have room for `room` increments to a state whose counts fit ends in a state whose counts
have room for `room` increments. -/
def ApplicationsKeepRoom (room : Nat)
    (applyClosure : Runtime.Value → List Runtime.Value → Runtime.State → Runtime.State →
      Runtime.Value → Prop) : Prop :=
  ∀ ⦃closure values state finalState result⦄,
    applyClosure closure values state finalState result →
      CountsFit room state → CountsFit 0 finalState → CountsFit room finalState

/-- Every relation keeps the room `0`. -/
theorem ApplicationsKeepRoom.zero
    (applyClosure : Runtime.Value → List Runtime.Value → Runtime.State → Runtime.State →
      Runtime.Value → Prop) : ApplicationsKeepRoom 0 applyClosure :=
  fun _ _ _ _ _ _ _ fits => fits

/--
`ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee paps
owned borrowed room code after`: from a state where `owned` are the owned locals and `borrowed`
the borrowed ones, `code` is a run of nonpersistent increments `inc x n c false` by
`n ≤ LEAN_RC_INC_MAX` of an owned or borrowed `x`, for a runtime with the reference-count layer
and the increment declarations of the header (`increment`; `x` gains `n` owned copies and the room
drops by `n`), of field projections `let y := x.i` (`oproj`) with an object-represented
destination of an owned or borrowed `x`, where `y` is not an owned local, at the projection
identifiers of the generated-main inline header (`projection`; `y` becomes borrowed), and of
nonpersistent single decrements `dec x 1 c false none` of an owned `x`, for primitives whose
decrement is the concrete one, a runtime with the reference-count layer and the external
decrement declarations of the header (`decrement`; `x` leaves the owned locals and no local stays
borrowed), followed by a body certified by `ClosureBodyReady` with the partially applied functions
`paps` and no callee whose body applies closures (`closure`, at the map that maps no name), or by a
`cases` block on a `UInt8` discriminant that the emitter lowers to a C `if`, whose arms emit no join
point and are such runs from the same owned and borrowed locals and room (`scalarIf`). A run at the
room `room` is one at every room `wider ≥ room` (`widen`). A nonpersistent single decrement with a
known object count `dec x 1 c false (some n)` of an owned `x`, `n < 2 ^ 32`, emitted as
`lean_dec_ref_known(x, n)` under the same premises as `decrement`, has the same effect on the locals
(`decrementKnown`). An ordinary call `let x := g y₁ … yₙ` of a function of the module
(`CallLet`), not a tail call, with no erased argument, followed by a body certified by
`CalleeBodyReadyAt … counted []`, is such a run when every closed call of `P` at its name, from a
state where `owned` and `borrowed` are `OwnedLocalsReady` and the counts have room for `room`, on
the arguments it evaluates, keeps the caller's reads and is a `CountedClightCallRunAboveTo` of its
function from headroom 0 to headroom 0 at the closure heap relation of every code map whose closure
applications refine `lean_apply_n` and return objects (`ownedCall`; the locals are forgotten after
the call). A `cases` block on a `UInt8` discriminant that the emitter lowers to a C `switch`,
with arms as in `scalarIf`, is `scalarSwitch`.
A scalar `let` whose new local is never an object keeps the owned and borrowed locals
and the room when its name is not that of an owned local: an unboxing `let y := unbox x` of a
scalar type (`unbox`), a scalar literal (`scalarLiteral`), and a boxing `let y := box x` of a
`UInt8`, `UInt16` or `UInt32` value, which the emitter boxes as a tagged word, so `y` becomes an
owned local with no heap address (`box`). A closure application `let y := f y₁ … yₙ` of an object
type, not a tail call, whose closure `f` and variable arguments `consumed` are owned locals (`owned`
is a permutation of `f :: consumed ++ rest`) and whose other arguments are erased, which the emitter
passes as the `lean_box(0)` of the header, for primitives whose closure applications keep the
readiness of their values (`Runtime.ApplicationsKeepReady`) and the room of the counts
(`ApplicationsKeepRoom`, which every relation meets at room `0`), consumes them: `y` and `rest` are
the owned locals after it, with no borrowed local and the same room (`apply`). An ordinary call as
in `ownedCall` whose runs also take the pointers of the emitted C functions of the partially
applied functions `paps` at the code map, so that the callee's body may build partial applications
of them, is `ownedPapCall`. A `let y := n` of a natural literal `n < UInt32.size` with an
object-represented destination, which the emitter lowers to `lean_unsigned_to_nat(n)` of the
literal header and the runtime evaluates to the tagged word `n`, makes `y` an owned local with no
heap address, as `box` does, when its name is not that of an owned local (`natural`). The last
index `after` (by default `True`) is the final premise of those call runs at the code map: at the
closure heap relation, every owned call gives the closure blocks back to the caller. A Nat
arithmetic call `let n := f y₁ … yₙ` of a function of `targets` (`CallLetTarget`) whose emission
lowers to the call of that function, as an ordinary or a standard extern call does, not a tail call,
with no erased argument, whose closed calls keep the state with a result that names no heap address
or allocate one big number, in front of a closure application `let z := g x₁ … xₘ` as in `apply`
that consumes `n` among its arguments, in any order of them (`order_perm`), is `natArithApply`:
its call runs hold at the closure heap relation bundled with every list `extra` of further premises
(`ClosureHeapAnd code extra`) under which the calls that the last index `nats` maps to C functions
(by default none) refine at that relation.
-/
inductive ClosureOwnedBodyReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime) (paps : List Name) :
    List FVarId → List FVarId → Nat → Code .impure →
    optParam ((Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop)
      (fun _ _ _ _ => True) →
    optParam (Name → Option Clight.Function) (fun _ => none) → Prop where
  | closure
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat} {code : Code .impure}
      (ready :
        ClosureBodyReady certified program runtime projectionIds P primitives functions callee
          paps (fun _ => none) code) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room code after nats
  | increment
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {objectId : FVarId}
      {count : Nat}
      {check : Bool}
      {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (nextReady :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps (List.replicate count objectId ++ owned) borrowed room next after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed (room + count) (.inc objectId count check false next) after nats
  | projection
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {index : Nat}
      {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps owned (declaration.fvarId :: borrowed) room next after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.let declaration next) after nats
  | decrement
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {objectId : FVarId}
      {check : Bool}
      {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (member : objectId ∈ owned)
      (nextReady :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps (owned.erase objectId) [] room next after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.dec objectId 1 check false none next) after nats
  | scalarIf
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType :
        callee.directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsJoins :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
            callee paps owned borrowed room alternative.getCode after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        after nats
  | widen
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room wider : Nat} {code : Code .impure}
      (fit : room ≤ wider)
      (ready :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps owned borrowed room code after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed wider code after nats
  | decrementKnown
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {objectId : FVarId}
      {check : Bool}
      {objects : Nat}
      {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (fit : objects < 2 ^ 32)
      (member : objectId ∈ owned)
      (nextReady :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps (owned.erase objectId) [] room next after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.dec objectId 1 check false (some objects) next) after nats
  | ownedCall
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {counted : Bool}
      {targets : Name → Option Clight.Function}
      (call : CallLet program callee.directContext callee.lowered.function targets declaration)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (runs :
        ∀ {code : Name → Value},
          CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
          (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
            {state finalState : Runtime.State} {result : Runtime.Value},
            primitives.applyClosure closureValue values state finalState result →
              result.IsObject) →
          ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
            {result : Runtime.Value},
            CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState true →
            CountsFit room sourceState →
            SourceStateTyped callee.directContext sourceState →
            EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
            Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave call.name values sourceState evaluatedState
              result →
            (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
              CountedClightCallRunAboveTo (fun _ _ _ => True)
                (fun allocation sourceState memory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
                (after code) program runtime projectionIds call.function
                (fun value => GeneratedValueType value declaration.type) 0 0 values sourceState
                evaluatedState result)
      (nextReady :
        CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
          counted [] next)
      (leaf : ClosureLeafReady primitives next) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.let declaration next) after nats
  | scalarSwitch
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType :
        callee.directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = true)
      (armsJoins :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
            callee paps owned borrowed room alternative.getCode after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        after nats

  | unbox
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {valueId : FVarId}
      {type : Expr}
      {surface : Surface.CType}
      {destinationClightType : Clight.CType}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxingRefinement : Runtime.BoxingRefinement primitives)
      (scalar : ScalarUnbox type surface destinationClightType)
      (valueShape : declaration.value = .unbox valueId)
      (declarationType : declaration.type = type)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps owned borrowed room next after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.let declaration next) after nats
  | scalarLiteral
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : LitValue}
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps owned borrowed room next after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.let declaration next) after nats
  | box
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {sourceType : Expr}
      {valueId : FVarId}
      (includes : ScalarBoxingRuntimeLayer.Includes runtime)
      (scalarBoxHeader :
        ∀ type : Correspondence.ScalarBoxingType,
          Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
            LP64ClightContext.context runtimeHeader type)
      (boxingRefinement : Runtime.BoxingRefinement primitives)
      (littleEndian : primitives.byteOrder = .little)
      (valueShape : declaration.value = .box sourceType valueId)
      (tagged : taggedBoxType? sourceType = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps (declaration.fvarId :: owned) borrowed room next after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.let declaration next) after nats
  | apply
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {closure : FVarId}
      {arguments : Array (Arg .impure)}
      {arity : ClosureApplicationHeaderClight.FixedArity}
      {consumed rest : List FVarId}
      (header :
        ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader arity)
      (value_eq : declaration.value = .fvar closure arguments)
      (size_eq : arguments.size = arity.value)
      (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
      (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
      (argumentTypes :
        CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
          (List.replicate (arity.value + 1)
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
      (erasedBox :
        Arg.erased ∈ arguments.toList →
          Nonempty
            (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
      (arguments_eq : arguments.toList.filter (· != .erased) = consumed.map .fvar)
      (perm : owned.Perm (closure :: consumed ++ rest))
      (fresh : ∀ other ∈ rest, other.name ≠ declaration.fvarId.name)
      (keeps : CertiLean.Runtime.ApplicationsKeepReady primitives.applyClosure)
      (rooms : ApplicationsKeepRoom room primitives.applyClosure)
      (nextReady :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps (declaration.fvarId :: rest) [] room next after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.let declaration next) after nats
  | ownedPapCall
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {counted : Bool}
      {targets : Name → Option Clight.Function}
      (call : CallLet program callee.directContext callee.lowered.function targets declaration)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (runs :
        ∀ {code : Name → Value},
          CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
          (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
            {state finalState : Runtime.State} {result : Runtime.Value},
            primitives.applyClosure closureValue values state finalState result →
              result.IsObject) →
          (∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
            (source :
              PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f
                info)
            block, (clightModel program runtime).findSymbol source.identifier = some block →
              code f = .pointer block Offset.zero) →
          ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
            {result : Runtime.Value},
            CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState true →
            CountsFit room sourceState →
            SourceStateTyped callee.directContext sourceState →
            EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
            Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave call.name values sourceState evaluatedState
              result →
            (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
              CountedClightCallRunAboveTo (fun _ _ _ => True)
                (fun allocation sourceState memory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
                (after code) program runtime projectionIds call.function
                (fun value => GeneratedValueType value declaration.type) 0 0 values sourceState
                evaluatedState result)
      (nextReady :
        CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
          counted [] next)
      (leaf : ClosureLeafReady primitives next) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.let declaration next) after nats
  | natural
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : Nat}
      (literalHeader :
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps (declaration.fvarId :: owned) borrowed room next after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.let declaration next) after nats
  | natArithApply
      {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {nats : Name → Option Clight.Function}
      {owned borrowed : List FVarId} {room : Nat}
      {declaration application : LetDecl .impure}
      {next : Code .impure}
      {targets : Name → Option Clight.Function}
      {closure : FVarId}
      {arguments : Array (Arg .impure)}
      {arity : ClosureApplicationHeaderClight.FixedArity}
      {consumed rest : List FVarId}
      {order : List FVarId}
      (call :
        CallLetTarget program callee.directContext callee.lowered.function targets declaration)
      (lowering :
        ∀ {loweringState argumentState : ToClight.State}
          (destination :
            LetLocal callee.directContext LP64ClightContext.context loweringState declaration)
          {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
          {clightArguments : List Clight.Expr},
          call.arguments.toList.mapM (Direct.emitArg callee.directContext) = .ok surfaceArguments →
          surfaceArguments.length = call.function.parameters.length →
          (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
            .ok ((setup, clightArguments), argumentState) →
          ∀ fresh :
            ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
              call.function.returnType,
            ∃ surfaceFunction surfaceResult,
              Direct.emitLet callee.directContext declaration =
                  .ok [projectionSurfaceStatement destination surfaceFunction
                    surfaceArguments surfaceResult] ∧
                (ToClight.lowerStatement LP64ClightContext.context
                    (projectionSurfaceStatement destination surfaceFunction
                      surfaceArguments surfaceResult)).run loweringState =
                  .ok
                    (.sequence
                      (.sequence (Clight.Statement.makeSeq setup)
                        (.call (some fresh.identifier)
                          (.variable call.identifier
                            (ClightSemantics.functionType call.function))
                          clightArguments))
                      (.assign (ToClight.localExpr destination.generatedLocal.binding)
                        (.tempVariable fresh.identifier call.function.returnType)),
                      fresh.finalState))
      (notTail :
        Direct.isTailCall callee.directContext (.let declaration (.let application next)) = false)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (grows :
        ∀ {values : List Runtime.Value} {sourceState evaluatedState : Runtime.State}
          {result : Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
              Source.Model.leave call.name values sourceState evaluatedState result →
            (evaluatedState = sourceState ∧ ∀ address, result ≠ .heap address) ∨
              ∃ n, (evaluatedState, result) =
                sourceState.allocate (CertiLean.Runtime.HeapObject.initialMPZ n))
      (runs :
        ∀ {code : Name → Value}
          {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)},
          CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds
            P nats primitives.call →
          ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
            {result : Runtime.Value},
            CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState true →
            CountsFit room sourceState →
            SourceStateTyped callee.directContext sourceState →
            EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
            Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave call.name values sourceState evaluatedState
              result →
            (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
              CountedClightCallRunAboveTo (fun _ _ _ => True) (ClosureHeapAnd code extra)
                (ClosureHeapAnd code extra) program runtime projectionIds call.function
                (fun value => GeneratedValueType value declaration.type) 0 0 values sourceState
                evaluatedState result)
      (freshOwned : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name)
      (roomFits : 1 + room < 2 ^ 31)
      (header :
        ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader arity)
      (value_eq : application.value = .fvar closure arguments)
      (size_eq : arguments.size = arity.value)
      (objectType : Direct.ofImpureType application.type = .ok Surface.CType.leanObjectPointer)
      (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
      (argumentTypes :
        CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
          (List.replicate (arity.value + 1)
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
      (erasedBox :
        Arg.erased ∈ arguments.toList →
          Nonempty
            (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
      (order_perm : order.Perm (consumed ++ [declaration.fvarId]))
      (arguments_eq : arguments.toList.filter (· != .erased) = order.map .fvar)
      (perm : owned.Perm (closure :: consumed ++ rest))
      (fresh : ∀ other ∈ rest, other.name ≠ application.fvarId.name)
      (keeps : CertiLean.Runtime.ApplicationsKeepReadyBig primitives.applyClosure)
      (rooms : ApplicationsKeepRoom room primitives.applyClosure)
      (nextReady :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps (application.fvarId :: rest) [] room next after nats) :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room (.let declaration (.let application next)) after nats

/-- The arguments of the parameters that `keep` selects, in order: the values that
`bindParams params arguments` binds to the parameters `params.filter keep`, and the arguments
beyond the last parameter. At `keep = fun _ => true` it is `arguments` (`keptArguments_true`). It
keeps argument values and argument expressions alike: evaluation commutes with it
(`keptArguments_evalArgs`). -/
def keptArguments {α : Type} (keep : Param .impure → Bool) : List (Param .impure) → List α → List α
  | param :: params, value :: values =>
    if keep param then value :: keptArguments keep params values
    else keptArguments keep params values
  | [], values => values
  | _ :: _, [] => []

/-- Keeping every parameter keeps every argument. -/
theorem keptArguments_true (params : List (Param .impure))
    (arguments : List CertiLean.Runtime.Value) :
    keptArguments (fun _ => true) params arguments = arguments := by
  induction params generalizing arguments with
  | nil => rfl
  | cons param params rest =>
    cases arguments with
    | nil => rfl
    | cons value values => simp only [keptArguments, ↓reduceIte, rest]

/-- Arguments of the parameter types (`ParametersTyped`) keep nothing at `keep = fun _ => false`:
there is no argument beyond the last parameter. -/
theorem keptArguments_false {params : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} (typed : ParametersTyped params arguments) :
    keptArguments (fun _ => false) params arguments = [] := by
  induction typed with
  | nil => rfl
  | cons _ _ rest => simpa only [keptArguments, Bool.false_eq_true, ↓reduceIte] using rest

/-- Binding parameters with distinct names `params` to `arguments` from `state` reads, at the
parameters that `keep` selects, the arguments `keptArguments keep params arguments`; the bound
state has the heap and the allocation frontier of `state` and reads every local whose name is no
parameter's as `state` does. -/
theorem keptArguments_of_bindParams
    {primitives : CertiLean.Runtime.Primitives} (keep : Param .impure → Bool) :
    ∀ {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
      {state bound : CertiLean.Runtime.State},
      (params.map fun param => param.fvarId.name).Nodup →
        bindParams (CertiLean.Runtime.model primitives) params arguments state = some bound →
          ((params.filter keep).map Param.fvarId).filterMap bound.read =
              keptArguments keep params arguments ∧
            bound.heap = state.heap ∧ bound.next = state.next ∧
            ∀ fvarId : FVarId, (∀ param ∈ params, param.fvarId.name ≠ fvarId.name) →
              bound.read fvarId = state.read fvarId := by
  intro params
  induction params with
  | nil =>
      intro arguments state bound _ binding
      cases arguments with
      | nil =>
          cases Option.some.inj binding
          exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
      | cons => simp [bindParams] at binding
  | cons param rest restReads =>
      intro arguments state bound nodup binding
      cases arguments with
      | nil => simp [bindParams] at binding
      | cons value values =>
          simp only [bindParams] at binding
          rw [List.map_cons, List.nodup_cons] at nodup
          obtain ⟨restRead, heap, next, others⟩ := restReads nodup.2 binding
          refine ⟨?_, heap, next, fun fvarId distinct => ?_⟩
          · by_cases kept : keep param = true
            · have head : bound.read param.fvarId = some value := by
                rw [others param.fvarId
                  (fun other member same => nodup.1 (List.mem_map.mpr ⟨other, member, same⟩))]
                simp [CertiLean.Runtime.model, CertiLean.Runtime.State.read_write]
              rw [List.filter_cons_of_pos kept, List.map_cons, List.filterMap_cons_some head,
                restRead]
              simp only [keptArguments, kept, ↓reduceIte]
            · rw [List.filter_cons_of_neg kept, restRead]
              simp only [keptArguments, kept, Bool.false_eq_true, ↓reduceIte]
          · rw [others fvarId
              (fun other member => distinct other (List.mem_cons_of_mem _ member))]
            exact CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _
              (Ne.symm (distinct param List.mem_cons_self))

/--
**The owned parameters that a predicate selects, after binding.** Binding parameters with
distinct names `params` to values `arguments` whose selected ones (`keptArguments keep`) are
`Runtime.ArgumentsReady` on `state` gives `OwnedLocalsReady` of the parameters `params.filter
keep`, with no borrowed local. The other arguments may be any values, closures among them: they
are neither owned nor borrowed locals of the fact.
-/
theorem _root_.CertiLean.Runtime.OwnedLocalsReady.of_bindParamsKept {closures : Bool}
    {primitives : CertiLean.Runtime.Primitives} (keep : Param .impure → Bool)
    {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
    {state bound : CertiLean.Runtime.State}
    (nodup : (params.map fun param => param.fvarId.name).Nodup)
    (binding :
      bindParams (CertiLean.Runtime.model primitives) params arguments state = some bound)
    (entry :
      CertiLean.Runtime.ArgumentsReady (keptArguments keep params arguments) state closures) :
    CertiLean.Runtime.OwnedLocalsReady ((params.filter keep).map Param.fvarId) [] bound
      closures := by
  obtain ⟨read, heap, next, _⟩ := keptArguments_of_bindParams keep nodup binding
  apply CertiLean.Runtime.OwnedLocalsReady.of_arguments
  rw [read]
  exact entry.of_heap_eq heap next

/-- **Owned locals as arguments.** When the owned locals `owned` and the borrowed locals `borrowed`
are `OwnedLocalsReady` on `state`, every list of values `passed` in which each value occurs at most
as often as among the reads of `owned` is `Runtime.ArgumentsReady` on `state`: the release of
`passed` is a part of the release of the owned locals (`ReleaseReady.sub`). -/
theorem _root_.CertiLean.Runtime.OwnedLocalsReady.argumentsReady {closures : Bool}
    {owned borrowed : List FVarId} {state : CertiLean.Runtime.State}
    {passed : List CertiLean.Runtime.Value}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state closures)
    (fewer : ∀ value, passed.count value ≤ (owned.filterMap state.read).count value) :
    CertiLean.Runtime.ArgumentsReady passed state closures :=
  ⟨CertiLean.Runtime.ReleaseReady.sub ready.1 fewer, ready.2.1, ready.2.2.1, ready.2.2.2.1⟩

namespace ClosureOwnedBodyReady

/-- A body certified at the Nat call map that maps no name is certified at every Nat call map
`nats`: only the call runs of `natArithApply` read the map, and they take the refinement of its
calls, which holds at the map that maps no name (`CallsRefineAt` there asks nothing). -/
theorem anyNats (nats : Name → Option Clight.Function)
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {paps : List Name}
    {owned borrowed : List FVarId} {room : Nat} {body : Code .impure}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    (ready :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room body after) :
    ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
      paps owned borrowed room body after nats := by
  generalize none_eq : (fun _ => none : Name → Option Clight.Function) = source at ready
  induction ready
  case natArithApply _ _ owned borrowed room declaration application next targets closure arguments
      arity consumed rest order call lowering notTail variables grows runs freshOwned freshBorrowed
      roomFits header value_eq size_eq objectType bounded argumentTypes erasedBox order_perm
      arguments_eq perm fresh keeps rooms _ nextRecursive =>
    subst none_eq
    exact .natArithApply call lowering notTail variables grows
      (fun _ => runs fun _ _ _ _ _ _ _ mapped => nomatch mapped) freshOwned freshBorrowed
      roomFits header value_eq size_eq objectType bounded argumentTypes erasedBox order_perm
      arguments_eq perm fresh keeps rooms (nextRecursive rfl)
  all_goals solve
    | (apply ClosureOwnedBodyReady.closure <;> assumption)
    | (apply ClosureOwnedBodyReady.increment <;>
        first | assumption | (apply_assumption <;> assumption))
    | (apply ClosureOwnedBodyReady.projection <;>
        first | assumption | (apply_assumption <;> assumption))
    | (apply ClosureOwnedBodyReady.decrement <;>
        first | assumption | (apply_assumption <;> assumption))
    | (apply ClosureOwnedBodyReady.scalarIf <;>
        first | assumption | (intros; apply_assumption <;> first | assumption | simp_all))
    | (apply ClosureOwnedBodyReady.widen <;>
        first | assumption | (apply_assumption <;> assumption))
    | (apply ClosureOwnedBodyReady.decrementKnown <;>
        first | assumption | (apply_assumption <;> assumption))
    | (apply ClosureOwnedBodyReady.ownedCall <;> assumption)
    | (apply ClosureOwnedBodyReady.scalarSwitch <;>
        first | assumption | (intros; apply_assumption <;> first | assumption | simp_all))
    | (apply ClosureOwnedBodyReady.unbox <;>
        first | assumption | (apply_assumption <;> assumption))
    | (apply ClosureOwnedBodyReady.scalarLiteral <;>
        first | assumption | (apply_assumption <;> assumption))
    | (apply ClosureOwnedBodyReady.box <;>
        first | assumption | (apply_assumption <;> assumption))
    | (apply ClosureOwnedBodyReady.apply <;>
        first | assumption | (apply_assumption <;> assumption))
    | (apply ClosureOwnedBodyReady.ownedPapCall <;> assumption)
    | (apply ClosureOwnedBodyReady.natural <;>
        first | assumption | (apply_assumption <;> assumption))

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {code : Name → Value}
  (checkedProgramInput : program.input = certified.program)
  {R : Source.CallRel (Runtime.model primitives)}
  (closed :
    ∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result)
  (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
  (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
  (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
  (resultsObjects :
    ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
      {state finalState : Runtime.State} {result : Runtime.Value},
      primitives.applyClosure closureValue values state finalState result → result.IsObject)

include checkedProgramInput closed refined entries applications resultsObjects

omit refined entries in
/--
**The simulation of a body that releases owned locals before it applies closures, at further
entry premises, to every result relation of its tails.**

`closureCountedRecursiveOn` at every list `extra` of further entry premises: under the same
premises, with the source applications refined at `extra` (`applicationsWith`), every member of
`extra` kept by the step classes of the body (`preserves`, `decrements`, `releases`, `erases`,
`frees`, `increments`, `letAssigns`) and the calls of the Nat operations `nats` refined at the
counts and `ClosureHeapAnd code extra` (`natCalls`), every body certified by
`ClosureOwnedBodyReady … paps owned borrowed room body after nats` whose returns have the
representation of `returnType` has a `ClosureCountedRecursiveWith` simulation at `extra`, with the
leaves (`leaf`) and the bodies after an owned call (`callTail`) as in
`closureCountedRecursiveOn`. The steps are the closure steps at further entry premises
(`ClosureCountedRecursiveWith.incZero`, `.decCall`, `.decKnownCall`, `.projectionLet`,
`.closureApplicationLet`, `LocatedEntryRelation.closureNaturalLetRecursiveWith`,
`.closureScalarLiteralLetRecursiveWith`, `.closureTaggedBoxLetRecursiveWith`,
`.closureUnboxLetRecursiveWith`); the leaves and the owned calls hold at `[]` and are weakened
(`LocatedRecursiveWith.append_entryPremises`); a Nat operation in front of an application runs
as `natCalls` gives, and the members of `extra` cross the store of its result (`letAssigns`). It
holds for every program, primitives with calls `R`, closure code and list `extra` with these laws.
-/
theorem closureCountedRecursiveOnWith
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}
    {room : Nat}
    {body : Code .impure}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    (afterKeeps : TieKeeps projectionIds (after code))
    {returnType : Expr}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {relation :
      ClightSemantics.Continuation (clightModel program runtime) →
        ExecResult (Runtime.model { primitives with call := R }) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    {nats : Name → Option Clight.Function}
    (natCalls :
      CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds P
        nats primitives.call)
    (leaf :
      ∀ {body : Code .impure}
        {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        ClosureBodyReady certified program runtime projectionIds P primitives functions callee
            paps (fun _ => none) body →
          ReturnTypeReadiness.CodeReady callee.directContext returnType body →
          ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
            callee.directContext callee.lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory sourceJoins
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            code 0 (fun _ => True) body)
    (callTail :
      ∀ {counted : Bool} {next : Code .impure}
        {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        ClosureLeafReady primitives next →
        CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
            counted [] next →
          ReturnTypeReadiness.CodeReady callee.directContext returnType next →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            { primitives with call := R } projectionIds callee.directContext callee.lowered
            functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            next (entryPremises := [CountsReady 0, fun _ _ _ => True, after code]))
    (ready :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room body after nats)
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)} :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (fun source =>
        CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
      extra body := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  induction ready generalizing executionContinuation with
  | closure ready =>
      refine LocatedRecursiveWith.append_entryPremises (entryPremises := [_, _, _]) extra ?_
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts _ closures
      exact
        leaf ready returnsReady reservedValid rootAvoids rootBelow localsUnreserved located counts
          trivial closures
  | @increment _ _ owned borrowed room objectId count check next includes header small source _
      nextRecursive =>
      exact
        ClosureCountedRecursiveWith.incZero (certified := certified)
          (primitives := { primitives with call := R }) includes checkedProgramInput header
          directTarget callee.functionNames
          (fact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
              CountsFit (room + count) source)
          (nextFact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady (List.replicate count objectId ++ owned) borrowed
              source true ∧ CountsFit room source)
          small
          (fun holds read step =>
            ⟨holds.1.increment source read
                (fun address object _ _ lookup counted => by
                  have fits := holds.2.mono (Nat.le_add_left count room) address object lookup
                  rw [counted] at fits
                  exact fits)
                step,
              holds.2.increment step⟩)
          increments
          (nextRecursive afterKeeps natCalls callTail returnsReady.increment_next)
  | @projection _ _ owned borrowed room declaration next index objectId projectionIds_eq certificate
      composites_eq valueShape objectType source fresh _ nextRecursive =>
      subst projectionIds_eq
      exact
        ClosureCountedRecursiveWith.projectionLet certificate composites_eq
          callee.functionNames compatibility valueShape objectType
          (fun holds read projection =>
            ⟨holds.1.projection source read projection fresh, holds.2.write _ _⟩)
          letAssigns
          (nextRecursive afterKeeps natCalls callTail returnsReady.letDecl_next)
  | @decrement _ _ owned borrowed room objectId check next decrementRefinement header includes
      member _ nextRecursive =>
      exact
        ClosureCountedRecursiveWith.decCall (certified := certified)
          (primitives := { primitives with call := R }) includes
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput header
          callee.functionNames
          (fact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
              CountsFit room source)
          (nextFact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady (owned.erase objectId) [] source true ∧
              CountsFit room source)
          (fun holds => DecrementReady.of_ownedLocalsReady holds.1 member)
          (fun holds read decrement => by
            have heading := holds.1.perm (List.perm_cons_erase member)
            refine ⟨?_, holds.2.decrement decrement⟩
            cases decrement with
            | taggedChecked payload =>
                exact heading.release read (.tail (.tagged payload [] _) (.refl [] _))
            | genericHeap _ release => exact heading.release read release)
          decrements releases preserves
          (nextRecursive afterKeeps natCalls callTail returnsReady.decrement_next)
  | scalarIf discriminantType route armsJoins _ armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      refine withEntryPremises_iff.mpr fun held sourceTyped rootExtension rootFrame execution => ?_
      obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
      exact
        LocatedEntryRelation.scalarIfSimulation shape compatibility discriminantType armsJoins
          located sourceTyped execution fun alternative member _ armLocated armExecution =>
            withEntryPremises_iff.mp
              (armsRecursive alternative member afterKeeps natCalls callTail
                (returnsReady.alternative member) reservedValid rootAvoids rootBelow
                localsUnreserved armLocated)
              held sourceTyped rootExtension rootFrame armExecution
  | widen fit _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds
      exact
        nextRecursive afterKeeps natCalls callTail returnsReady reservedValid rootAvoids rootBelow
          localsUnreserved located
          counts ⟨holds.1, holds.2.mono fit⟩
  | @decrementKnown _ _ owned borrowed room objectId check objects next decrementRefinement header
      includes fit member _ nextRecursive =>
      exact
        ClosureCountedRecursiveWith.decKnownCall (certified := certified)
          (primitives := { primitives with call := R }) includes
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput header
          directTarget callee.functionNames
          (fact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
              CountsFit room source)
          (nextFact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady (owned.erase objectId) [] source true ∧
              CountsFit room source)
          fit (fun holds read => holds.1.1.releaseReady member read)
          (fun holds read decrement => by
            obtain ⟨rest, release⟩ :=
              decrement.exists_release_of_known
                (fun _ equal => holds.1.1.releaseReady member (by rw [← equal]; exact read))
                holds.1.2.1
            exact
              ⟨(holds.1.perm (List.perm_cons_erase member)).release read release,
                holds.2.release release⟩)
          decrements releases erases frees preserves
          (nextRecursive afterKeeps natCalls callTail returnsReady.decrement_next)
  | @ownedCall after _ owned borrowed room declaration next counted targets call notTail variables
      runs nextReady leaf =>
      refine LocatedRecursiveWith.append_entryPremises (entryPremises := [_, _, _]) extra ?_
      exact
        LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering
          (primitives := { primitives with call := R })
          (fact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
          (nextFact := fun _ => True)
          (extra := fun allocation sourceState targetMemory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory)
          (nextExtra := after code) (above := fun _ _ _ => True)
          (EmbeddedClosureHeapRelation.keepsPreserveTarget code)
          (by
            intro _ _ _ _ _ _ _ outcome kept
            exact afterKeeps.write kept outcome.finalRelation outcome.destinationLookup
              outcome.assignment) (fun _ _ => trivial) call.toCallLetTarget notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun holds sourceTyped evaluation called =>
            (runs applications resultsObjects holds.1 holds.2 sourceTyped
              (Source.evalArgs_withCall (rt := Runtime.model { primitives with call := R })
                (c := primitives.call) evaluation)
              (closed _ _ _ _ _ called)))
          (fun _ _ _ => trivial)
          (callTail leaf nextReady returnsReady.letDecl_next)
  | scalarSwitch discriminantType route armsJoins _ armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      refine withEntryPremises_iff.mpr fun held sourceTyped rootExtension rootFrame execution => ?_
      exact
        LocatedEntryRelation.scalarSwitchSimulation located route discriminantType rfl sourceTyped
          execution fun {_ armContinuation armTail _ _} selection armJoins armLocated armExecution
            armReturn => by
          obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
          obtain ⟨surfaceJoins, initialState, _, emission, lowering⟩ := armJoins
          cases Except.ok.inj (emission.symm.trans (armsJoins alternative member))
          rw [ToClight.lowerStatements] at lowering
          cases congrArg Prod.fst
            (Except.ok.inj (show Except.ok ([], initialState) = _ from lowering))
          rw [← armReturn]
          exact
            withEntryPremises_iff.mp
              (armsRecursive alternative member afterKeeps natCalls callTail
                (returnsReady.alternative member) reservedValid rootAvoids rootBelow
                localsUnreserved armLocated)
              held sourceTyped rootExtension rootFrame armExecution
  | @unbox _ _ owned borrowed room declaration next valueId type surface destinationClightType
      projectionIds_eq certificate boxingRefinement scalar valueShape declarationType fresh _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.closureUnboxLetRecursiveWith
          (primitives := { primitives with call := R })
          certificate callee.functionNames ⟨boxingRefinement.box, boxingRefinement.unbox⟩ scalar
          valueShape declarationType
          (fact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
          (nextFact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
          (fun holds step => by
            rw [valueShape] at step
            exact ⟨holds.1.write fresh
                (CertiLean.Runtime.unboxLet_unnamed
                  (primitives := { primitives with call := R })
                  ⟨boxingRefinement.box, boxingRefinement.unbox⟩ step).2,
              holds.2.write _ _⟩)
          letAssigns (nextRecursive afterKeeps natCalls callTail returnsReady.letDecl_next)
  | @scalarLiteral _ _ owned borrowed room declaration next literal literalRefinement valueShape
      scalarLiteral fresh _ nextRecursive =>
      exact
        LocatedEntryRelation.closureScalarLiteralLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
          valueShape scalarLiteral
          (fact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
          (nextFact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
          (fun holds step => by
            rw [valueShape] at step
            obtain ⟨same, unnamed⟩ :=
              CertiLean.Runtime.scalarLiteralLet_unnamed
                (primitives := { primitives with call := R }) literalRefinement scalarLiteral step
            subst same
            exact ⟨holds.1.write fresh unnamed, holds.2.write _ _⟩)
          letAssigns (nextRecursive afterKeeps natCalls callTail returnsReady.letDecl_next)
  | @box _ _ owned borrowed room declaration next sourceType valueId includes scalarBoxHeader
      boxingRefinement littleEndian valueShape tagged fresh _ nextRecursive =>
      exact
        LocatedEntryRelation.closureTaggedBoxLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) includes scalarBoxHeader
          checkedProgramInput callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ littleEndian valueShape tagged
          (by decide)
          (fact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
          (nextFact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady (declaration.fvarId :: owned) borrowed source
              true ∧ CountsFit room source)
          (fun holds step => by
            rw [valueShape] at step
            obtain ⟨same, unnamed⟩ :=
              CertiLean.Runtime.taggedBoxLet_unnamed
                (primitives := { primitives with call := R })
                ⟨boxingRefinement.box, boxingRefinement.unbox⟩ tagged step
            subst same
            exact ⟨(holds.1.write fresh unnamed).cons_unnamed
                (CertiLean.Runtime.State.read_write_self _ _ _) unnamed,
              holds.2.write _ _⟩)
          letAssigns (nextRecursive afterKeeps natCalls callTail returnsReady.letDecl_next)
  | @apply _ _ owned borrowed room declaration next closure arguments arity consumed rest header
      value_eq size_eq objectType bounded argumentTypes erasedBox arguments_eq perm fresh keeps
      rooms _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      have functionAllocation := located.entry.invariant.localEntry.functionAllocation
      have argumentsSetup :
          CallArgumentsSetups { primitives with call := R } program runtime projectionIds
            callee.directContext targetLocals (.fvar closure :: arguments.toList)
            (List.replicate (arity.value + 1)
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) := by
        by_cases erased : Arg.erased ∈ arguments.toList
        · obtain ⟨boxHeader⟩ := erasedBox erased
          exact AllocationRemainingFVarReads.callArgumentsSetups boxHeader compatibility
            (fun temps memory =>
              Clight1.BoxCallExecution.resolvedTarget (temps := temps)
                certified boxHeader
                (checkedProgramInput ▸ Laws.globalEnvironment program runtime memory)
                (Laws.functionClassification program runtime)
                (functionAllocation.elim (·.localAbsent
                  (callee.functionNames.runtimeIdentifierAbsent Clight1.BoxHeader.boxName
                    boxHeader.boxIdentifier BoxFunctionNames.boxGeneratedNameSeparation
                    boxHeader.runtime.initialization.boxIdentifier_eq))))
            argumentTypes
        · refine AllocationRemainingFVarReads.callArgumentsSetups_of_variables argumentTypes ?_
          intro argument member same
          subst same
          rcases List.mem_cons.mp member with head | tail
          · cases head
          · exact erased tail
      exact
        ClosureCountedRecursiveWith.closureApplicationLet header value_eq size_eq
          objectType (by cases next <;> simp [Direct.isTailCall, value_eq])
          (fun temps memory =>
            Closure.applicationTarget_of_function_entry certified program checkedProgramInput
              runtime arity header (temps := temps) (memory := memory) functionAllocation
              (callee.functionNames.runtimeIdentifierAbsent _ header.identifier
                (ClosureApplicationFunctionNames.fixedGeneratedNameSeparation _ arity)
                header.identifier_eq))
          argumentsSetup bounded argumentTypes applicationsWith resultsObjects
          (fact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
          (nextFact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady (declaration.fvarId :: rest) [] source true ∧
              (CountsFit 0 source → CountsFit room source))
          (fun holds _ step => by
            rw [value_eq] at step
            obtain ⟨closureValue, values, read, evaluation, applied⟩ := step.closureApply_inv
            obtain ⟨_, reads, erased⟩ := evaluation.perm_erased arguments_eq
            exact ⟨CertiLean.Runtime.OwnedLocalsReady.applyClosure_erased keeps holds.1 perm read
              reads erased applied (applicationsWith _ _ _ _ _ applied).1 fresh,
              fun fits => (rooms applied holds.2 (fits.of_heap_eq rfl)).write _ _⟩)
          preserves letAssigns
          (by
            intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
              allocation targetMemory sourceState located counts holds
            exact
              nextRecursive afterKeeps natCalls callTail returnsReady.letDecl_next reservedValid
                rootAvoids rootBelow
                localsUnreserved located counts
                ⟨holds.1, holds.2 (CountsFit.of_countsReady counts)⟩)
          reservedValid rootAvoids rootBelow localsUnreserved located
  | @ownedPapCall after _ owned borrowed room declaration next counted targets call notTail
      variables runs nextReady leaf =>
      refine LocatedRecursiveWith.append_entryPremises (entryPremises := [_, _, _]) extra ?_
      exact
        LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering
          (primitives := { primitives with call := R })
          (fact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
          (nextFact := fun _ => True)
          (extra := fun allocation sourceState targetMemory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory)
          (nextExtra := after code) (above := fun _ _ _ => True)
          (EmbeddedClosureHeapRelation.keepsPreserveTarget code)
          (by
            intro _ _ _ _ _ _ _ outcome kept
            exact afterKeeps.write kept outcome.finalRelation outcome.destinationLookup
              outcome.assignment) (fun _ _ => trivial) call.toCallLetTarget notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun holds sourceTyped evaluation called =>
            (runs applications resultsObjects codePointers holds.1 holds.2 sourceTyped
              (Source.evalArgs_withCall (rt := Runtime.model { primitives with call := R })
                (c := primitives.call) evaluation)
              (closed _ _ _ _ _ called)))
          (fun _ _ _ => trivial)
          (callTail leaf nextReady returnsReady.letDecl_next)
  | @natural _ _ owned borrowed room declaration next literal literalHeader literalRefinement
      valueShape range objectType fresh _ nextRecursive =>
      exact
        LocatedEntryRelation.closureNaturalLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
          literalRefinement valueShape range objectType
          (fact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
          (nextFact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady (declaration.fvarId :: owned) borrowed source
              true ∧ CountsFit room source)
          (fun holds step => by
            rw [valueShape] at step
            obtain ⟨same, unnamed⟩ :=
              CertiLean.Runtime.naturalLiteralLet_unnamed
                (primitives := { primitives with call := R }) literalRefinement range step
            subst same
            exact ⟨(holds.1.write fresh unnamed).cons_unnamed
                (CertiLean.Runtime.State.read_write_self _ _ _) unnamed,
              holds.2.write _ _⟩)
          letAssigns (nextRecursive afterKeeps natCalls callTail returnsReady.letDecl_next)
  | @natArithApply _ _ owned borrowed room declaration application next targets closure arguments
      arity consumed rest order call lowering notTail variables grows runs freshOwned freshBorrowed
      roomFits header value_eq size_eq objectType bounded argumentTypes erasedBox order_perm
      arguments_eq perm fresh keeps rooms _ nextRecursive =>
      refine ClosureCountedRecursiveWith.iff_bundled.mpr
        (LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering
          (primitives := { primitives with call := R }) (headroom := 0) (nextHeadroom := 0)
          (fact := fun source =>
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
          (nextFact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                CountsFit room source) ∧
              ∀ address, source.read declaration.fvarId = some (.heap address) →
                source.BigAt address)
          (extra := ClosureHeapAnd code extra)
          (nextExtra := fun allocation sourceState targetMemory =>
            AllocationStateRelation projectionIds (LocalBlock targetLocals) allocation sourceState
                targetMemory ∧
              ClosureHeapAnd code extra allocation sourceState targetMemory)
          (above := fun blocks _ _ => ∀ block, LocalBlock targetLocals block → blocks block)
          (ClosureHeapAnd.keepsPreserveTarget code preserves) ?store
          (fun _ _ _ inFrame => .inl inFrame) call notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          lowering ?calls ?transport
          (LocatedRecursiveWith.of_entryPremises_imp ?drop
            ((ClosureCountedRecursiveWith.iff_bundled (headroom := 0) (code := code)
                (extra := extra)
                (fact := fun source =>
                  (CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                      CountsFit room source) ∧
                    ∀ address, source.read declaration.fvarId = some (.heap address) →
                      source.BigAt address)).mp
              ?application)))
      case store =>
        intro _ _ _ _ _ _ _ outcome kept
        refine ⟨outcome.finalRelation.runtime, ?_, fun premise member =>
          letAssigns premise member kept.1 outcome.finalRelation.runtime
            (CertiLean.Runtime.State.write_heap _ _ _) (BlockAllocation.Extends.refl _)
            (Memory.State.PreservesExistingBlocks.refl _) outcome.destinationLookup
            outcome.assignment (kept.2.2 premise member)⟩
        show EmbeddedClosureHeapRelation _ code _ _
        rw [CertiLean.Runtime.State.write_heap]
        exact kept.2.1.transportAssign (fun _ _ lookup => kept.1.heapAddressBelow lookup)
          (BlockAllocation.Extends.refl _) (Memory.State.PreservesExistingBlocks.refl _)
          outcome.assignment outcome.destinationLookup outcome.finalRelation
      case calls =>
        intro _ _ _ _ holds sourceTyped evaluation called
        obtain ⟨reads, run⟩ :=
          runs natCalls holds.1 holds.2 sourceTyped
            (Source.evalArgs_withCall (rt := Runtime.model { primitives with call := R })
              (c := primitives.call) evaluation)
            (closed _ _ _ _ _ called)
        refine ⟨reads, ?_⟩
        intro blocks allocation memory argumentValues caller callerLocals callerTemps
          continuation temporary aboveHolds related counts extraHolds valid argumentsRelated casted
        obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
            finalRelated, finalCounts, finalExtra, valueRelated, typed⟩ :=
          run blocks allocation memory argumentValues caller callerLocals callerTemps
            continuation temporary trivial related counts extraHolds valid argumentsRelated casted
        exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
          finalRelated, finalCounts,
          ⟨{ finalRelated with
              avoidsReserved := fun address below inFrame =>
                finalRelated.avoidsReserved address below (aboveHolds _ inFrame) },
            finalExtra⟩,
          valueRelated, typed⟩
      case transport =>
        intro sourceState evaluatedState value holds _ evaluation
        rw [call.value_eq] at evaluation
        obtain ⟨_, _, called⟩ := CertiLean.Source.evalLet_fap_inv evaluation
        obtain ⟨facts, bigAt⟩ :=
          CertiLean.CompCert.V318.Concrete.Runtime.OwnedLocalsReady.natLetFact holds roomFits
            (grows (closed _ _ _ _ _ called)) freshOwned freshBorrowed
        exact ⟨facts, fun address read => bigAt address (Option.some.inj
          ((CertiLean.Runtime.State.read_write_self _ _ _).symm.trans read))⟩
      case drop =>
        intro _ _ _ held premise member
        rcases List.mem_cons.mp member with rfl | member
        · exact held _ (List.mem_cons.mpr (.inl rfl))
        rcases List.mem_cons.mp member with rfl | member
        · exact held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
        rcases List.mem_singleton.mp member with rfl
        exact (held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
          (List.mem_singleton.mpr rfl)))))).2
      case application =>
        intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
          allocation targetMemory sourceState located
        have functionAllocation := located.entry.invariant.localEntry.functionAllocation
        have argumentsSetup :
            CallArgumentsSetups { primitives with call := R } program runtime projectionIds
              callee.directContext targetLocals (.fvar closure :: arguments.toList)
              (List.replicate (arity.value + 1)
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) := by
          by_cases erased : Arg.erased ∈ arguments.toList
          · obtain ⟨boxHeader⟩ := erasedBox erased
            exact AllocationRemainingFVarReads.callArgumentsSetups boxHeader compatibility
              (fun temps memory =>
                Clight1.BoxCallExecution.resolvedTarget (temps := temps)
                  certified boxHeader
                  (checkedProgramInput ▸ Laws.globalEnvironment program runtime memory)
                  (Laws.functionClassification program runtime)
                  (functionAllocation.elim (·.localAbsent
                    (callee.functionNames.runtimeIdentifierAbsent Clight1.BoxHeader.boxName
                      boxHeader.boxIdentifier BoxFunctionNames.boxGeneratedNameSeparation
                      boxHeader.runtime.initialization.boxIdentifier_eq))))
              argumentTypes
          · refine AllocationRemainingFVarReads.callArgumentsSetups_of_variables argumentTypes ?_
            intro argument member same
            subst same
            rcases List.mem_cons.mp member with head | tail
            · cases head
            · exact erased tail
        exact
          ClosureCountedRecursiveWith.closureApplicationLet header value_eq size_eq
            objectType (by cases next <;> simp [Direct.isTailCall, value_eq])
            (fun temps memory =>
              Closure.applicationTarget_of_function_entry certified program checkedProgramInput
                runtime arity header (temps := temps) (memory := memory) functionAllocation
                (callee.functionNames.runtimeIdentifierAbsent _ header.identifier
                  (ClosureApplicationFunctionNames.fixedGeneratedNameSeparation _ arity)
                  header.identifier_eq))
            argumentsSetup bounded argumentTypes applicationsWith resultsObjects
            (fact := fun source =>
              (CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                  CountsFit room source) ∧
                ∀ address, source.read declaration.fvarId = some (.heap address) →
                  source.BigAt address)
            (nextFact := fun source =>
              CertiLean.Runtime.OwnedLocalsReady (application.fvarId :: rest) [] source true ∧
                (CountsFit 0 source → CountsFit room source))
            (fun {sourceState _ _} holds _ step => by
              rw [value_eq] at step
              obtain ⟨closureValue, values, read, evaluation, applied⟩ := step.closureApply_inv
              obtain ⟨others, reads, erased⟩ := evaluation.perm_erased arguments_eq
              replace reads := reads.trans ((order_perm.filterMap _).append_right others)
              have reads' : values.Perm (consumed.filterMap sourceState.read ++ others ++
                  [declaration.fvarId].filterMap sourceState.read) := by
                rw [List.filterMap_append, List.append_assoc] at reads
                rw [List.append_assoc]
                exact reads.trans (List.Perm.append_left _ List.perm_append_comm)
              refine ⟨CertiLean.Runtime.OwnedLocalsReady.applyClosure_big keeps holds.1.1 perm
                  read reads' erased ?_
                  applied (applicationsWith _ _ _ _ _ applied).1 fresh,
                fun fits => (rooms applied holds.1.2 (fits.of_heap_eq rfl)).write _ _⟩
              · intro value member address named
                obtain ⟨x, xMember, xRead⟩ := List.mem_filterMap.mp member
                rw [List.mem_singleton.mp xMember] at xRead
                exact holds.2 address (xRead.trans (congrArg some named)))
            preserves letAssigns
            (by
              intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
                allocation targetMemory sourceState located counts holds
              exact
                nextRecursive afterKeeps natCalls callTail returnsReady.letDecl_next.letDecl_next
                  reservedValid rootAvoids rootBelow localsUnreserved located counts
                  ⟨holds.1, holds.2 (CountsFit.of_countsReady counts)⟩)
            reservedValid rootAvoids rootBelow localsUnreserved located

omit refined entries in
/--
**The simulation of a body that releases owned locals before it applies closures, to every result
relation of its tails.**

Under the premises of `closureCountedRecursive` on the program, the callee, the source applications
and `code`, every body certified by `ClosureOwnedBodyReady … paps owned borrowed room body after`
whose returns have the representation of `returnType` has a `ClosureCountedRecursive` simulation in
`callee.lowered` over the primitives with calls `R`, at `code`, headroom 0 and the fact that `owned`
and `borrowed` are `OwnedLocalsReady` at `closures := true` and the counts have room for `room`, to
every result relation `relation` at the call continuation that its tails reach: every body certified
by `ClosureBodyReady … paps (fun _ => none)` has such a simulation at the fact `True` (`leaf`), and
every body certified by `CalleeBodyReadyAt … counted []` has one under the entry premises
`CountsReady 0`, `True` and `after code` (`callTail`, the body after an owned call), whose laws are
those of `TieKeeps` (`afterKeeps`): the owned calls of the body return to the states of
`after code`.
At `after := True` and the counted result relation it is `closureCountedRecursive`. It is
`closureCountedRecursiveOnWith` at `extra := []` and the Nat operations `fun _ => none`.
-/
theorem closureCountedRecursiveOn
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}
    {room : Nat}
    {body : Code .impure}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    (afterKeeps : TieKeeps projectionIds (after code))
    {returnType : Expr}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {relation :
      ClightSemantics.Continuation (clightModel program runtime) →
        ExecResult (Runtime.model { primitives with call := R }) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    (leaf :
      ∀ {body : Code .impure}
        {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        ClosureBodyReady certified program runtime projectionIds P primitives functions callee
            paps (fun _ => none) body →
          ReturnTypeReadiness.CodeReady callee.directContext returnType body →
          ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
            callee.directContext callee.lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory sourceJoins
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            code 0 (fun _ => True) body)
    (callTail :
      ∀ {counted : Bool} {next : Code .impure}
        {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        ClosureLeafReady primitives next →
        CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
            counted [] next →
          ReturnTypeReadiness.CodeReady callee.directContext returnType next →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            { primitives with call := R } projectionIds callee.directContext callee.lowered
            functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            next (entryPremises := [CountsReady 0, fun _ _ _ => True, after code]))
    (ready :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room body after)
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)} :
    ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (fun source =>
        CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
      body :=
  closureCountedRecursiveOnWith checkedProgramInput closed applications resultsObjects
    baseContext_eq codePointers afterKeeps (extra := []) applications
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member)
    (fun _ _ _ _ _ _ _ mapped => by exact nomatch mapped) leaf callTail
    ready returnsReady

/--
**The simulation of a body that releases owned locals before it applies closures, at further
entry premises.** `closureCountedRecursive` at every list `extra` of further entry premises with
the laws of `closureCountedRecursiveOnWith` and every Nat call map `nats` whose calls refine at the
counts and `ClosureHeapAnd code extra` (`natCalls`): it is `closureCountedRecursiveOnWith` with
the leaves and the bodies after an owned call of `closureCountedRecursive`. It holds for every
program, primitives with calls `R`, closure code and list `extra` with these laws.
-/
theorem closureCountedRecursiveWith
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}
    {room : Nat}
    {body : Code .impure}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    {nats : Name → Option Clight.Function}
    (natCalls :
      CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds P
        nats primitives.call)
    (ready :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room body (fun _ _ _ _ => True) nats)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation 0))
      code 0
      (fun source =>
        CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
      extra body :=
  closureCountedRecursiveOnWith checkedProgramInput closed applications resultsObjects
    baseContext_eq codePointers (by constructor <;> intros <;> trivial)
    (relation := fun continuation =>
      CountedResultRelation program runtime { primitives with call := R } projectionIds
        continuation targetLocals rootAllocation 0)
    applicationsWith preserves decrements releases erases frees increments letAssigns natCalls
    (fun ready returnsReady =>
      ready.closureCountedRecursive checkedProgramInput baseContext_eq closed refined entries
        ClosureCallsRefine.of_none applications resultsObjects codePointers returnsReady)
    (fun leaf nextReady nextReturns =>
      (CalleeBodyReadyWith.countedReturnRecursive checkedProgramInput baseContext_eq closed
          refined (fun _ _ => entries) (by decide) (Nat.le_refl 0) (fun _ => rfl) nextReady
          (calls := false) (fun _ => leaf.2.withCalls R primitives.applyClosure) (fun _ => leaf.1)
          nextReturns (statics := ⟨[], fun _ => .tagged 0⟩)
          (value := fun _ => .tagged 0) (fun _ member => nomatch member)
          (fun member => nomatch member) (fun _ member => nomatch member)
          (fun _ member => nomatch member)
          (fun _ member => nomatch member)).append_entryPremises [fun _ _ _ => True])
    ready returnsReady

/--
**The simulation of a body that releases owned locals before it applies closures.**

Under the premises of `ClosureBodyReady.closureCountedRecursive`, with the code map `code` at the
emitted C functions of the partially applied functions `paps` (`codePointers`), every body certified
by `ClosureOwnedBodyReady … paps owned borrowed room` whose returns have the representation of
`returnType` has a `ClosureCountedRecursive` simulation in `callee.lowered` over the primitives with
calls `R`, at `code`, headroom 0 and the fact that `owned` and `borrowed` are `OwnedLocalsReady` at
`closures := true` (an owned local may reach closures) and the counts have room for `room`
(`CountsFit room`), to the counted result relation at headroom 0
framed by the `reserved` blocks of the root memory and `returnType`, for every returned source
result, at every function and execution continuation, entry locals, root world, `reserved` blocks,
root memory and join environment. An increment takes its room from `CountsFit`
(`OwnedLocalsReady.increment`, `CountsFit.increment`), a projection writes a local only, and a
decrement releases an owned local (`OwnedLocalsReady.release`, `CountsFit.decrement`) along
`countedDecCallRecursiveWith`, whose `live` premise is `DecrementReady.of_ownedLocalsReady`, and a
known decrement along `countedDecKnownCallRecursiveWith`, whose `live` premise is
`LocalsReady.releaseReady` and whose release run is `ReferenceDecrement.exists_release_of_known`,
both at `closures := true`, whose closure premise is the entry premise itself; a `cases` block
enters the selected arm at the same state and memory (`LocatedEntryRelation.scalarIfSimulation`
on the C `if` route, `LocatedEntryRelation.scalarSwitchSimulation` on the C `switch` route, at an
execution continuation with the same call continuation);
the closure blocks carry over every step (`EmbeddedClosureHeapRelation.keepsIncrementZero`,
`.keepsDecrement`, `.keepsRelease`, `.keepsErase`, `.keepsFree`, `.keepsPreserveTarget`), and the
body after the prefix is `ClosureBodyReady.closureCountedRecursive`, whose fact `True` every state
has. An owned call is `countedCallLetRecursiveWith_of_lowering`: a call of `R` is a closed call
(`closed`), whose run is the premise's at `code` (with the pointers `codePointers` for
`ownedPapCall`), and the body after it is `CalleeBodyReadyWith.countedReturnRecursive` at the fact
`True`.
It is `closureCountedRecursiveWith` at `extra := []` and the Nat call map that maps no name.
-/
theorem closureCountedRecursive
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}
    {room : Nat}
    {body : Code .impure}
    (ready :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation 0))
      code 0
      (fun source =>
        CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
      body :=
  closureCountedRecursiveWith checkedProgramInput closed refined entries applications resultsObjects
    baseContext_eq codePointers (extra := []) applications
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ _ _ _ _ _ _ mapped => by exact nomatch mapped) ready
    returnsReady

omit refined entries in
/--
**The simulation of a body that releases owned locals before it applies closures, to the closure
blocks.**

Under the premises of `ClosureBodyReady.closureCountedRecursiveTo` (`refined` and `entries` at the
counts and the closure heap relation at `code`, `codePointers` at every function), every body
certified by `ClosureOwnedBodyReady … paps owned borrowed room body` at the closure heap relation
(its owned calls return to callers whose memory holds the closure blocks of the source heap at
`code`) whose returns have the representation of `returnType` has a `ClosureCountedRecursive`
simulation in `callee.lowered` over the primitives with calls `R`, at `code`, headroom 0 and the
fact of `closureCountedRecursive`, to the result relation at headroom 0 and the closure heap
relation at `code`, framed by the `reserved` blocks of the root memory and `returnType`. It is
`closureCountedRecursiveOn` at the closure heap relation, whose laws are
`EmbeddedClosureHeapRelation.tieKeeps`, with the leaves `ClosureBodyReady.closureCountedRecursiveTo`
and the bodies after an owned call `CalleeBodyReadyWith.closureReturnAt`.
-/
theorem closureCountedRecursiveAt
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (refined :
      CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CallsRefineWith
          (fun name =>
            EntriesRun
              (ClightCallRunAt
                (WithCounts 0 fun allocation sourceState memory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
                program runtime projectionIds)
              P name)
          P functions R)
    (codePointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {paps : List Name}
    {owned borrowed : List FVarId}
    {room : Nat}
    {body : Code .impure}
    (ready :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room body
        (fun code allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory))
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (ResultRelationAt
          (WithCounts 0 fun allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
          program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation))
      code 0
      (fun source =>
        CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧ CountsFit room source)
      body :=
  closureCountedRecursiveOn checkedProgramInput closed applications resultsObjects baseContext_eq
    (fun _ => codePointers) (EmbeddedClosureHeapRelation.tieKeeps projectionIds code)
    (relation := fun continuation =>
      ResultRelationAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime { primitives with call := R } projectionIds continuation targetLocals
        rootAllocation)
    (fun ready returnsReady =>
      ready.closureCountedRecursiveTo (closures := fun _ => none) checkedProgramInput
        baseContext_eq closed refined entries (fun _ _ _ _ _ _ _ mapped => nomatch mapped)
        applications resultsObjects codePointers returnsReady)
    (fun leaf nextReady nextReturns =>
      CalleeBodyReadyWith.closureReturnAt checkedProgramInput baseContext_eq closed refined entries
        codePointers nextReady (calls := false)
        (fun _ => leaf.2.withCalls R primitives.applyClosure) (fun _ => leaf.1) nextReturns)
    ready returnsReady

end

end ClosureOwnedBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime
