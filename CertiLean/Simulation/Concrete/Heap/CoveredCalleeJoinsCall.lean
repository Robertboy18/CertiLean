/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredCalleeJoins
import CertiLean.Simulation.Concrete.Heap.CoveredCalleeJoinsCheck
import CertiLean.Simulation.Concrete.Heap.CoveredImage
import CertiLean.Simulation.Concrete.Heap.JoinedRun
import CertiLean.Simulation.Concrete.Heap.ModuleCallRec

/-!
# Calls of callees whose bodies are counted trees with join points at the covered fact

* `CoveredCalleeJoinsReady.countedClightCallReturn`: the top-level counted call
  (`CountedClightCallReturn`) of every callee whose body is `CoveredCalleeJoinsReady` under the
  empty join environment at the room `headroom`, to `finalHeadroom`, from a bound state at the
  covered fact of the owned locals `owned`, under the structural environment of the jumps at the
  root anchored at the callee, when the calls of the names of `signatures` are `CoveredCallRuns`.
  It is `CountedClightCallReturn.of_joinedRecursive` at
  `CoveredCalleeJoinsReady.countedReturnRecursive` under the empty join bodies
  (`CountedJoinBodies.empty`), with the calls of every caller world (`CoveredCallRuns.above` at
  the world fact `True`).
* `CoveredModule.calleeJoinsCallReturn`: every closed call of a covered module `P`
  (`CoveredModule`) of the name of a callee `top`, whose body is `CoveredCalleeJoinsReady` over
  the closed calls of `P` at the owned parameters of `top`, at the room `headroom + cost`, to
  `headroom`, is a `CountedClightCallReturn` of the generated function of `top` from a state at
  the ownership `Entry` of the arguments in the heap scope: the covered fact at the entry is
  `CoveredFact.bindParams`, and the calls of the body are those of
  `CoveredModule.coveredCallRuns`.
* `CoveredModule.calleeJoinsCallReturn_of_check`: the same call return when
  `CoveredCalleeJoinsReady.check` accepts the body of `top` at the room `cost` and final headroom 0,
  at every `headroom` with `1 + (headroom + cost) < 2 ^ 31`: `CoveredCalleeJoinsReady.of_check` at
  the offset `headroom`.

They hold for every program, runtime, callee, module, frame, map of owned locals, map of rooms and
headroom.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
  {P : List (Decl .impure)}
  {signatures : Name → Option (CountedSignature certified program runtime)}

/--
**The top-level counted call of a callee whose body is `CoveredCalleeJoinsReady` (claim level
(1)), for all programs.** Let `callee` be a callee whose body may declare join points
(`JoinedCallee`), emitted in the context of the function section `resolved` (`baseContext_eq`),
whose jumps have the structural environment `structural` at the root anchored at its parameters
and body, and whose body `callee.code` is `CoveredCalleeJoinsReady` under the empty join
environment at the room `headroom`, to `finalHeadroom`, at the owned locals `owned` (`ready`),
with the header premises of `CoveredCalleeJoinsReady.countedReturnRecursive` and calls of the
names of `signatures` that are `CoveredCallRuns` (`runs`). When `bindParams` binds the parameters
of `callee.declaration` to `arguments` in the frame `Source.Model.enter state`, giving a source
state typed by the body's context at the covered fact of `owned` (`entryFact`), and the body runs
from it to `result` in `bodyState`, the Clight function `callee.lowered.function` has a
`CountedClightCallReturn` from `headroom` to `finalHeadroom` from `arguments`, from `state` to
`Source.Model.leave state bodyState` with `result`, of the generated type
`callee.declaration.type`: `of_joinedRecursive` at `countedReturnRecursive` under the empty join
bodies, at every Clight tail that is empty when the body emits no join point
(`emitJoinPoints_eq`).
-/
theorem CoveredCalleeJoinsReady.countedClightCallReturn (callee : JoinedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime callee.declaration
        callee.directContext callee.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds callee.directContext
        callee.lowered .stop (some ⟨callee.declaration.params.toList, callee.code⟩))
    {frame : List CertiLean.Runtime.Value} {ownedAt : FVarId → List FVarId}
    {roomAt : FVarId → Nat} {finalHeadroom headroom : Nat} {free : Bool}
    {owned : List FVarId}
    (ready :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures
        callee.directContext callee.lowered.function frame ownedAt roomAt finalHeadroom free
        JoinEnv.empty headroom owned callee.code)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : CoveredFact frame owned entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  CountedClightCallReturn.of_joinedRecursive callee
    (fun _ _ _ _ _ _ tailed =>
      CoveredCalleeJoinsReady.countedReturnRecursive (above := fun _ _ _ => True) baseContext_eq
        argumentsEnvironment header includes decrementRefinement literalRefinement
        decrementHeader runs.above (fun _ _ => trivial) structural ready
        callee.returnTypesReady CountedJoinBodies.empty (JoinEnv.Extends.empty _)
        fun isFree => tailed (ready.emitJoinPoints_eq isFree))
    bound typed entryFact execution

/--
**A closed call of a body with join points at the covered fact, over a covered module, for all
programs.** Let `P` be a covered module over `primitives` with signatures `signatures`
(`CoveredModule`) and `top` a callee whose body may declare join points (`JoinedCallee`), whose
declaration is every declaration of `P` with its name (`unique`), which no primitive call answers
(`notPrimitive`), whose jumps have the structural environment `structural` at the root anchored at
its parameters and body, and whose body is `CoveredCalleeJoinsReady` over the closed calls of `P` at
the owned parameters of `top`, at the room `headroom + cost`, to `headroom`, at every frame
(`ready`), with the header premises of `CoveredCalleeJoinsReady.countedReturnRecursive`. Then every
closed call of `P` of the name of `top` on arguments of the parameter types (`typed`), from a state
at `Entry` for the owned arguments and a frame, in the heap scope, is a `CountedClightCallReturn` of
the generated function of `top` from `headroom + cost` to `headroom`: the call runs the body of
`top` (`Source.closedCall_cases`) from the covered fact at its entry (`CoveredFact.bindParams`),
with the calls of `CoveredModule.coveredCallRuns`, by
`CoveredCalleeJoinsReady.countedClightCallReturn`.
-/
theorem CoveredModule.calleeJoinsCallReturn
    (module : CoveredModule projectionIds primitives P signatures)
    (top : JoinedCallee program runtime)
    (baseContext_eq : top.baseContext = resolved.context runtimeBoundary)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime top.declaration top.directContext
        top.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds top.directContext top.lowered .stop
        (some ⟨top.declaration.params.toList, top.code⟩))
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat} {free : Bool} {cost headroom : Nat}
    (ready :
      ∀ frame : List CertiLean.Runtime.Value,
        CoveredCalleeJoinsReady certified program projectionIds
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave }
          P signatures top.directContext top.lowered.function frame ownedAt roomAt headroom free
          JoinEnv.empty (headroom + cost)
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId)))
          top.code)
    {arguments frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave top.declaration.name arguments state finalState result)
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap) :
    CountedClightCallReturn program runtime projectionIds top.lowered.function
      (GeneratedValueType · top.declaration.type) (headroom + cost) headroom arguments state
      finalState result := by
  rcases Source.closedCall_cases call with primitive | ⟨d, inP, name_eq, body, value, entryState,
    bodyState, binding, execution, rfl⟩
  · exact absurd primitive (notPrimitive _ _ _ _)
  obtain rfl := unique d inP name_eq
  have code_eq : DeclValue.code body = .code top.code := value.symm.trans top.value
  injection code_eq with body_eq
  subst body_eq
  have bindingWithCall :
      bindParams
          (Runtime.model
            { primitives with
              call :=
                Source.closedCall (rt := Runtime.model primitives) P primitives.call
                  Source.Model.enter Source.Model.leave })
          top.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState :=
    (Source.bindParams_withCall (rt := Runtime.model primitives)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) _ _ _).trans binding
  exact CoveredCalleeJoinsReady.countedClightCallReturn top baseContext_eq argumentsEnvironment
    header includes
    (decrementRefinement_withCall decrementRefinement
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave))
    literalRefinement decrementHeader module.coveredCallRuns structural (ready frame)
    bindingWithCall
    (SourceStateTyped.of_bindParams top.parameterTypes typed
      (SourceStateTyped.enter top.directContext state) bindingWithCall)
    (CoveredFact.bindParams top.parametersNodup bindingWithCall entry scope) execution

/--
**A closed call of a body that `CoveredCalleeJoinsReady.check` accepts, over a covered module, for
all programs.** Let `P` be a covered module (`CoveredModule`) and `top` a callee whose body may
declare join points (`JoinedCallee`) with the premises of `CoveredModule.calleeJoinsCallReturn`.
When `CoveredCalleeJoinsReady.check` accepts the body of `top` in its context, at the rooms
`roomAt` of its join points, the final headroom 0 and the room `cost`, from the owned parameters of
`top` (`checked`), with the premises of `CoveredCalleeJoinsReady.of_check` at the closed calls of
`P` (`ownershipHeader`, `callsChecked`, `calls` at every frame and `contractLet`), then every closed
call of `P` of the name of `top` is a `CountedClightCallReturn` of the generated function of `top`
from `headroom + cost` to `headroom`, at every `headroom` with `1 + (headroom + cost) < 2 ^ 31`
(`fits`): `of_check` at the offset `headroom`.
-/
theorem CoveredModule.calleeJoinsCallReturn_of_check
    (module : CoveredModule projectionIds primitives P signatures)
    (top : JoinedCallee program runtime)
    (baseContext_eq : top.baseContext = resolved.context runtimeBoundary)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime top.declaration top.directContext
        top.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds top.directContext top.lowered .stop
        (some ⟨top.declaration.params.toList, top.code⟩))
    (ownershipHeader :
      Nonempty
        (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    {callCheck : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {contract : LetDecl .impure → Code .impure → Bool} {functions : Name → Option Clight.Function}
    (callsChecked :
      CoveredCallsChecked top.directContext top.lowered.function signatures callCheck)
    (calls : ∀ (frame : List CertiLean.Runtime.Value) room owned,
      CallsRefineAt (WithCounts room fun _ state _ => CoveredFact frame owned state) program
        runtime projectionIds P functions
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave))
    (contractLet : ∀ declaration next, contract declaration next = true →
      Nonempty
        (ContractLet program top.directContext top.lowered.function functions P
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave }
          declaration next))
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat} {cost headroom : Nat}
    (checked :
      CoveredCalleeJoinsReady.check top.directContext callCheck contract ownedAt roomAt 0 cost
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId)))
        top.code = true)
    (fits : 1 + (headroom + cost) < 2 ^ 31)
    {arguments frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave top.declaration.name arguments state finalState result)
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap) :
    CountedClightCallReturn program runtime projectionIds top.lowered.function
      (GeneratedValueType · top.declaration.type) (headroom + cost) headroom arguments state
      finalState result :=
  module.calleeJoinsCallReturn top baseContext_eq unique notPrimitive argumentsEnvironment header
    includes decrementRefinement literalRefinement decrementHeader structural
    (fun frame =>
      CoveredCalleeJoinsReady.of_check headroom ownershipHeader callsChecked (calls frame)
        contractLet checked fits)
    call typed entry scope

open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
open CertiLean.Source.Ownership.Invariant (ImageUnshared) in
/--
**A body that `CoveredCalleeJoinsReady.check` accepts returns at the top level on placed arguments
(claim level 1, all programs).** For a covered module `P` and a callee `top` at the premises of
`CoveredModule.calleeJoinsCallReturn_of_check` (`checked` at the room `cost`), arguments placed by
a heap image of the parameter types (`typed`) whose owned arguments share no object with each
other or with the object fields of the image (`unshared`), cast to the parameter types of the
generated function (`casted`), and every headroom with `1 + (headroom + cost) < 2 ^ 31`: some world
carries the `HeapBoundary` of the source state of the image in the placed memory, and every closed
call of `P` of the name of `top` on the source arguments is matched, at every call continuation,
by the call of the generated function, which returns a related value in a world extending the
first: `CountedClightCallReturn.returning_of_imageArguments` at `calleeJoinsCallReturn_of_check`
from `Entry` for the owned arguments (`ImageArguments.entry`) in the heap scope.
-/
theorem CoveredModule.calleeJoinsReturning_of_check
    (module : CoveredModule projectionIds primitives P signatures)
    (top : JoinedCallee program runtime)
    (inputs : ImageArguments) (initialMemory : Memory.State)
    (baseContext_eq : top.baseContext = resolved.context runtimeBoundary)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime top.declaration top.directContext
        top.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds top.directContext top.lowered .stop
        (some ⟨top.declaration.params.toList, top.code⟩))
    (ownershipHeader :
      Nonempty
        (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    {callCheck : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {contract : LetDecl .impure → Code .impure → Bool} {functions : Name → Option Clight.Function}
    (callsChecked :
      CoveredCallsChecked top.directContext top.lowered.function signatures callCheck)
    (calls : ∀ (frame : List CertiLean.Runtime.Value) room owned,
      CallsRefineAt (WithCounts room fun _ state _ => CoveredFact frame owned state) program
        runtime projectionIds P functions
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave))
    (contractLet : ∀ declaration next, contract declaration next = true →
      Nonempty
        (ContractLet program top.directContext top.lowered.function functions P
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave }
          declaration next))
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat} {cost : Nat}
    (checked :
      CoveredCalleeJoinsReady.check top.directContext callCheck contract ownedAt roomAt 0 cost
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId)))
        top.code = true)
    {headroom : Nat} (room : 1 + (headroom + cost) < 2 ^ 31)
    (typed : ParametersTyped top.declaration.params.toList inputs.sources)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (top.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (top.lowered.function.parameters.map Prod.snd) (inputs.targets initialMemory)) :
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave top.declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal top.lowered.function)
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  CountedClightCallReturn.returning_of_imageArguments inputs initialMemory room
    (fun call =>
      module.calleeJoinsCallReturn_of_check (frame := []) top baseContext_eq unique notPrimitive
        argumentsEnvironment header includes decrementRefinement literalRefinement
        decrementHeader structural ownershipHeader callsChecked calls contractLet checked room
        call typed (by rw [List.append_nil]; exact inputs.entry unshared)
        ⟨HeapImage.source_childrenPresent inputs.wellFormed, HeapImage.source_cascadeHeap _⟩)
    casted

end CertiLean.CompCert.V318.Concrete.Runtime
