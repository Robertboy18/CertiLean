/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.Shape
import LeanCodegen.Simulation.Concrete.Jump.Recursive

/-!
# Join declarations and jumps in the framed recursion

`FramedLocatedRecursiveOn … code clightTail root` (`Call/Framed.lean`) is the framed recursion
of callee bodies from located entries of `code` followed by the Clight statements `clightTail`,
with lexical entries anchored at `root`; the callee bodies use it at the empty tail with
unanchored lexical entries (the defaults). A jump needs lexical entries anchored at the root of
the enclosing generated function (`JumpStructuralEnvironment`), and the code after a join
declaration at the top of a function body runs before the labeled join bodies, its Clight tail.
The scalar literal `let` and the `return` at every tail and root are
`LocatedRecursiveWith.scalarLet` and `LocatedRecursiveWith.returnLocal`
(`StraightLine.lean`), the call `let` is `LocatedRecursiveWith.callLet_of_lowering`
(`Call/Let.lean`), and the optimized `if` on a `UInt8` discriminant is
`LocatedRecursiveWith.scalarIf` (`Cases/If.lean`), from arms at the empty tail under the
continuation of the `if` followed by the tail. This file has:

* `FramedLocatedRecursiveOn.anchor`: one from unanchored entries is one from entries anchored
  at every root, at the same tail;
* `FramedLocatedRecursiveOn.joinPoint`: the `jp` step, from the located relation of
  `LocatedEntryRelation.joinPointRecursive`: a framed simulation of `next` under
  the join environment extended by `declaration` is one of `.jp declaration next`;
* `JumpPreserves invariant primitives declaration`: binding the parameters of the join
  `declaration` keeps `invariant`; every binding keeps the trivial invariant
  (`jumpPreserves_true`);
* `JumpStructuralEnvironment.framedJumpRecursiveOnAt`: the `jmp` step, the
  framed form of `JumpStructuralEnvironment.jumpRecursive`: the jump assignments
  write only blocks of the function's locals (`AllocationJumpArgumentsResult.reservedPreservation`),
  so a framed simulation of every selected join body gives one of the jump;
* `LocatedRoot.body_of_framedLocatedRecursiveOnAt`: the exact body
  certificate of a function body whose join points are emitted after its block, from a framed
  simulation at the tail of the lowered join points (`body_of_locatedJoins`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Clight1.ScalarBoxing
open LeanCodegen.EmitC.Clight1.ScalarBoxingExecution
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap
  (HeapInvariant ShapeContext ParametersShaped bindParams_shaped)

namespace FramedLocatedRecursiveOn

variable {invariant : Runtime.State → Prop} {program : CheckedProgram}
  {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation executionContinuation :
    ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {sourceJoins : JoinEnv}
  {sourceResult : ExecResult (Runtime.model primitives)}

/-- A framed simulation of `code` from unanchored located entries is one from located entries
anchored at any root `root`, under the same continuations, result and Clight tail. -/
theorem anchor {code : Code .impure} {clightTail : List Clight.Statement}
    (recursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult code clightTail none)
    (root : Option LexicalRoot) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult code clightTail root := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located
  exact recursive reservedValid rootAvoids rootBelow localsUnreserved located.unanchored

/--
**The framed `jp` step.** A join declaration extends a framed simulation of its continuation
code `next`, under the join environment that contains `declaration`, to the declaration, under
the same continuations, Clight tail and lexical root. The source state, target state and
memory are those of `next` (`LocatedEntryRelation.joinPoint`,
`Exec.joinPoint_iff`), and the simulation runs exactly the steps of `next`.
-/
theorem joinPoint {declaration : FunDecl .impure} {next : Code .impure}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType (sourceJoins.insert declaration) sourceResult next
        clightTail root) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult (.jp declaration next) clightTail root := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located sourceTyped holds rootExtension rootFrame sourceExecution
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located.joinPoint
      sourceTyped holds rootExtension rootFrame
      ((Exec.joinPoint_iff _ _ _ _ _ _).mp sourceExecution)
  exact ⟨RecursiveBasicBlockSimulation.joinPoint child⟩

end FramedLocatedRecursiveOn

/--
`JumpPreserves invariant primitives declaration`: every binding of the parameters of the join
`declaration` to values over `primitives`, from a source state with `invariant`, ends in a
source state with `invariant`.
-/
def JumpPreserves (invariant : Runtime.State → Prop) (primitives : Runtime.Primitives)
    (declaration : FunDecl .impure) : Prop :=
  ∀ (state boundState : Runtime.State) (values : List Runtime.Value), invariant state →
    bindParams (Runtime.model primitives) declaration.params.toList values state =
      some boundState →
    invariant boundState

/-- Every binding of join parameters keeps the trivial invariant. -/
theorem jumpPreserves_true {primitives : Runtime.Primitives} {declaration : FunDecl .impure} :
    JumpPreserves (fun _ => True) primitives declaration :=
  fun _ _ _ _ _ => trivial

namespace JumpStructuralEnvironment

/--
**The framed `jmp` step**, the framed form of `jumpRecursive` under lexical entries anchored at
`root`. The exact complete-program jump arguments and the structural setup of the selected join
`declaration` move a located entry at `.jmp fvarId arguments` to a located entry at
`declaration.value` after the parameter assignments, under the continuation of the join label,
followed by the lowered join points of the emitted lowering of the body. The assignments write
only blocks of `targetLocals`, so the memory after them preserves the `reserved` blocks of
`rootMemory` (`AllocationJumpArgumentsResult.reservedPreservation`); the binding keeps
`invariant` (`preserves`). A framed simulation of the join body under every continuation with
the call continuation of `executionContinuation`, followed by the lowered join points of every
emitted lowering of the body, then composes with the jump edge into one of the jump.
-/
theorem framedJumpRecursiveOnAt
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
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
                FramedLocatedRecursiveOn invariant program runtime primitives
                  projectionIds directContext lowered functionContinuation
                  bodyContinuation targetLocals rootAllocation reserved rootMemory returnType
                  sourceJoins sourceResult declaration.value
                  bodyLowering.lowering.clightJoins root) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult (.jmp fvarId arguments) clightTail root := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located sourceTyped holds rootExtension rootFrame sourceExecution
  refine structural.jumpStep argumentsEnvironment header located sourceTyped sourceExecution
    fun {_} {_} {_} sourceJoin binding {_} callContinuation_eq {_} {_} {_} {_} bodyLowering
      {_} {_} {_} bodyLocated bodyTyped allocationExtension reservedPreservation
      bodyExecution => ?_
  rcases
      bodyRecursive sourceJoin callContinuation_eq bodyLowering
        reservedValid rootAvoids rootBelow localsUnreserved bodyLocated bodyTyped
        (preserves sourceJoin _ _ _ holds binding)
        (BlockAllocation.Extends.trans rootExtension allocationExtension)
        (reservedPreservation reservedValid localsUnreserved rootFrame)
        bodyExecution with
    ⟨body⟩
  rw [callContinuation_eq] at body
  exact ⟨body⟩

end JumpStructuralEnvironment

namespace LocatedRoot

/--
For an emitted function whose body `code` is entered at its exact located root with lexical
entries anchored at `lexicalRoot`, a typed source state that satisfies `invariant` and an entry
memory that preserves the `reserved` blocks of `rootMemory`, where those blocks are valid in
`rootMemory`, avoided by `rootAllocation`, whose target frontier is at least that of `rootMemory`,
and are not blocks of the function's locals, a framed simulation of `code` under the function's
own continuation followed by the lowered join points of the root lowering gives every source
execution of `code` with result `sourceResult` an exact generated-body certificate for that same
`sourceResult`, with the framed result relation rooted at any world that the entry world extends.
Unlike `body_of_located`, `code` may emit join points.
-/
theorem body_of_framedLocatedRecursiveOnAt
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory outerMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    {lexicalRoot : Option LexicalRoot}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted lexicalRoot)
    (recursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
        directContext lowered continuation continuation entryLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult code root.singleton.lowering.clightJoins
        lexicalRoot)
    (reservedValid : ∀ block, reserved block → rootMemory.validBlock block)
    (rootAvoids : rootAllocation.embedding.Avoids reserved)
    (rootBelow : rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat)
    (localsUnreserved :
      ∀ {identifier block type}, entryLocals identifier = some (block, type) →
        ¬ reserved block)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (sourceInvariant : invariant sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (rootFrame : rootMemory.PreservesReservedBlocks reserved outerMemory)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (FramedResultRelation reserved rootMemory returnType
          (ResultRelation program runtime primitives projectionIds
            continuation.callContinuation entryLocals rootAllocation))
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_locatedJoins fun located =>
    recursive reservedValid rootAvoids rootBelow localsUnreserved located sourceTyped
      sourceInvariant rootExtension rootFrame sourceExecution

end LocatedRoot

end LeanCodegen.CompCert.V318.Concrete.Runtime
