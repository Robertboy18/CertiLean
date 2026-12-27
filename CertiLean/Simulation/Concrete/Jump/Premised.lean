/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedCall
public import CertiLean.Simulation.Concrete.Call.Callee
public import CertiLean.Simulation.Concrete.Data.ScalarProjLet
public import CertiLean.Simulation.Concrete.Jump.Framed
public import CertiLean.Simulation.Concrete.Jump.Returning

/-!
# The `jmp` step under entry premises

A jump `jmp j ys` assigns the parameters of the selected join point `j` and enters its body. The
binding keeps the source heap (`Runtime.State.heap_next_of_bindParams`), the world after the
assignments extends the entry world, and the assignments keep every valid block disjoint from the
local blocks, among them the block of every heap object (the relation to the source state avoids
the local blocks). So every entry premise that only reads the heap objects and their blocks holds
again at the entry of the join body.

* `KeepsJump premise`: the entry premise `premise` survives such a step: a later source state with
  the same heap, a world that extends the earlier one, and a later memory that agrees with the
  earlier one at the block of every heap object.
* `ScalarHeapReady.keepsJump` and `CountsReady.keepsJump`: the related scalar areas of the
  constructor objects and the reference counts of the heap objects are such premises.
* `JumpStructuralEnvironment.premisedJumpRecursive`: the `jmp` step at the root frame of
  `reserved`, `rootMemory` and `returnType`, the invariant `invariant` (kept by every binding of
  the join parameters, `JumpPreserves`), every result relation and every list of entry premises
  that survive the step (`KeepsJump`). At the empty list and the framed result relation it is the
  framed `jmp` step `framedJumpRecursiveOnAt`.
* `JoinedCallee.scalarHeapCallRun`: the internal call of a callee whose body declares join points,
  from a simulation of its body under the entry premise `ScalarHeapReady`, is a `ReadyCallRun` at
  that premise: the caller's premise reaches the callee's entry (`ScalarHeapReady.of_bindParams`).

They hold for every program, callee, join declaration, jump, continuation and list of such
premises. The literal `let`s under the same premises are `LocatedRecursiveWith.premisedLet` and its
scalar literal instance `premisedScalarLet` (`Data/PremisedLet.lean`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
`KeepsJump premise`: the entry premise `premise` (on a world, a source state and a target memory)
survives a step, from a state with the allocation state relation, to a later source state with the
same heap, in a world that extends the earlier one, with a later memory that agrees with the
earlier one at the block of every heap object of the earlier state.
-/
def KeepsJump
    (premise : BlockAllocation → Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {source later : Runtime.State}
    {memory laterMemory : Memory.State},
    AllocationStateRelation ids reserved allocation source memory →
    later.heap = source.heap →
    allocation.Extends laterAllocation →
    (∀ address object, source.heap address = some object →
      memory.AgreesAt laterMemory (allocation.embedding address)) →
    premise allocation source memory → premise laterAllocation later laterMemory

/-- `ScalarHeapReady` survives a step that keeps the heap and the blocks of its objects: every
heap object lies below the earlier source frontier, so its block is unchanged in the later world
(`BlockAllocation.Extends.toBlock_eq`), and its scalar area stays related
(`ConstructorScalarRelation.ofAgreesAt`). -/
theorem ScalarHeapReady.keepsJump : KeepsJump ScalarHeapReady := by
  intro _ _ _ _ _ _ _ _ relation heap_eq extension agrees scalarHeap address object objectFields
    usizeFields scalarBytes lookup payload
  rw [heap_eq] at lookup
  rw [extension.toBlock_eq (relation.heapAddressBelow lookup)]
  exact
    (scalarHeap address object objectFields usizeFields scalarBytes lookup payload).ofAgreesAt
      (agrees address object lookup)

/-- `CountsReady headroom` survives a step that keeps the heap and the blocks of its objects
(`CountsReady.of_agreesAt`). -/
theorem CountsReady.keepsJump (headroom : Nat) : KeepsJump (CountsReady headroom) := by
  intro _ _ _ _ _ _ _ _ relation heap_eq extension agrees counts address object lookup
  rw [heap_eq] at lookup
  exact counts.of_agreesAt relation extension agrees address object lookup

namespace JumpStructuralEnvironment

/--
**The `jmp` step under entry premises**, at the root frame of `reserved`, `rootMemory` and
`returnType`, the invariant `invariant`, every result relation `resultRelation` and lexical
entries anchored at `root`. The exact complete-program jump arguments and the structural setup of
the selected join `declaration` move a located entry at `.jmp fvarId arguments` to a located entry
at `declaration.value` after the parameter assignments (`jumpStep`). There every member of
`premises` holds (`keeps`, `KeepsJump`): the binding keeps the source heap
(`Runtime.State.heap_next_of_bindParams`), the world extends the entry world, and the assignments
keep every valid block disjoint from the local blocks, in particular the block of every heap
object. The binding keeps `invariant` (`preserves`), and the memory keeps the `reserved` blocks of
`rootMemory`. A simulation of every selected join body under the same premises, under every
continuation with the call continuation of `executionContinuation`, followed by the lowered join
points of every emitted lowering of the body, then gives one of the jump.
-/
theorem premisedJumpRecursive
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {invariant : Runtime.State → Prop}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (keeps : ∀ premise ∈ premises, KeepsJump premise)
    (preserves :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          JumpPreserves invariant primitives declaration)
    (bodyRecursive :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          ∀ {bodyContinuation :
              ClightSemantics.Continuation (clightModel program runtime)},
            bodyContinuation.callContinuation =
                executionContinuation.callContinuation →
              ∀ {surfaceBody : Surface.Statement}
                {bodyInitialState bodyFinalState : ToClight.State}
                {clightBodies : List Clight.Statement}
                (bodyLowering :
                  SingletonEmittedCodeLowering directContext
                    LP64ClightContext.context declaration.value surfaceBody
                    bodyInitialState bodyFinalState clightBodies),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                  program runtime primitives projectionIds directContext lowered
                  functionContinuation bodyContinuation targetLocals rootAllocation sourceJoins
                  sourceResult resultRelation declaration.value
                  bodyLowering.lowering.clightJoins root (entryPremises := premises)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.jmp fvarId arguments) clightTail root (entryPremises := premises) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located
  refine withEntryPremises_iff.mpr
    fun held sourceTyped holds rootExtension rootFrame sourceExecution => ?_
  refine structural.jumpStep argumentsEnvironment header located sourceTyped sourceExecution
    fun {_} {_} {_} sourceJoin _ binding {_} callContinuation_eq {_} {_} {_} {_}
      bodyLowering {_} {_} {_} bodyLocated bodyTyped allocationExtension reservedPreservation
      bodyExecution => ?_
  have relation := located.entry.invariant.state.runtime
  have preserved :=
    reservedPreservation
      (reserved := fun block =>
        ∃ address object, sourceState.heap address = some object ∧
          allocation.embedding address = block)
      (earlier := targetMemory)
      (fun _ ⟨_, _, lookup, equal⟩ => equal ▸ relation.heapBlockValid lookup)
      (fun {identifier _ type} lookupLocal ⟨_, _, lookup, equal⟩ => by
        subst equal
        exact relation.heapBlock_not_reserved lookup ⟨identifier, type, lookupLocal⟩)
      (Memory.State.PreservesReservedBlocks.refl _ targetMemory)
  have heapEq := (Runtime.State.heap_next_of_bindParams binding).1
  exact
    withEntryPremises_iff.mp
      (bodyRecursive sourceJoin callContinuation_eq bodyLowering reservedValid rootAvoids
        rootBelow localsUnreserved bodyLocated)
      (fun premise member =>
        keeps premise member relation heapEq allocationExtension
          (fun address object lookup => preserved.agrees _ ⟨address, object, lookup, rfl⟩)
          (held premise member))
      bodyTyped (preserves sourceJoin _ _ _ holds binding)
      (BlockAllocation.Extends.trans rootExtension allocationExtension)
      (reservedPreservation reservedValid localsUnreserved rootFrame) bodyExecution

end JumpStructuralEnvironment

/--
**The internal call of a callee whose body declares join points and reads the scalar areas of the
heap.**

Let `callee` be a callee whose body `callee.code` has, for every entry locals, root world, `reserved`
blocks, root memory and Clight tail, a framed located recursive simulation called with `stop` on the
source states that satisfy `invariant`, with lexical entries anchored at the parameters and body of
the callee, from every located entry with the entry premise `ScalarHeapReady`, of the source run to
`.returned result bodyState`. When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `invariant`, and the body runs from it to `result` in `bodyState`, the Clight
function `callee.lowered.function` has a `ReadyCallRun` at `ScalarHeapReady` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type
`callee.declaration.type`: `JoinedCallee.returning_keptAt` at `kept := reserved` and the entry
premises `[ScalarHeapReady]`, whose premise the caller's reaches (`ScalarHeapReady.of_bindParams`),
returned to the caller's frame (`Steps.callReturn`). Argument values cast to the C parameters leave
no parameter void (`BlockAllocation.ArgumentsRelation.nonvoid`), so the body's lexical parameters are
its non-void ones.
-/
theorem JoinedCallee.scalarHeapCallRun
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {invariant : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        (clightTail : List Clight.Statement),
        LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
          (some invariant) program runtime primitives projectionIds callee.directContext
          callee.lowered .stop .stop entryLocals rootAllocation JoinEnv.empty
          (.returned result bodyState)
          (RootFrame.resultRelation (some ⟨reserved, rootMemory, callee.declaration.type⟩)
            (ResultRelation program runtime primitives projectionIds
              (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
          callee.code clightTail (some ⟨callee.declaration.params.toList, callee.code⟩)
          (entryPremises := [ScalarHeapReady]))
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryInvariant : invariant entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ReadyCallRun program runtime projectionIds ScalarHeapReady callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation scalarHeap reservedValid related casted
  have length : callee.declaration.params.toList.length = arguments.length :=
    bindParams_length_eq_of_some bound
  have all :
      (callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        callee.declaration.params.toList.length := by
    rw [callee.parameters_length, length, related.length_eq, ← casted.length_eq, List.length_map]
  have keep : (callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid) =
      callee.declaration.params.toList :=
    filter_nonvoid_of_nonvoid fun parameter member => by
      simpa using List.length_filter_eq_length_iff.1 all parameter member
  obtain ⟨resultValue, finalMemory, finalAllocation, _, steps, extension, frame,
      finalRelation, valueRelated, resultTyped⟩ :=
    callee.returning_keptAt (invariant := some invariant) (kept := reserved)
      (fun entryLocals _ rootAllocation _ clightTail => keep.symm ▸
        recursive entryLocals rootAllocation reserved memory clightTail)
      bound typed entryInvariant execution relation reservedValid
      (related.nonvoid length callee.parameters_length casted) casted
      fun _ _ entryExtension preservation _ member => by
        rcases List.mem_singleton.mp member with rfl
        exact scalarHeap.of_bindParams relation bound entryExtension preservation
  exact
    ⟨resultValue, finalMemory, finalAllocation, _,
      steps.callReturn (some temporary) caller callerLocals callerTemps continuation, extension,
      frame, finalRelation, valueRelated, resultTyped⟩

end CertiLean.CompCert.V318.Concrete.Runtime
