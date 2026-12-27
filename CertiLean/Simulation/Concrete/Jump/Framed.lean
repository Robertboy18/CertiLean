/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Shape
public import CertiLean.Simulation.Concrete.Jump.Recursive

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
* `LocatedRecursiveWith.joinPoint`: the `jp` step at every frame, invariant, result relation
  and list of entry premises, from the located relation of `LocatedEntryRelation.joinPoint`: a
  simulation of `next` under the join environment extended by `declaration` is one of
  `.jp declaration next`;
  `LocatedRecursiveWith.joinPoints` takes the steps of a list of join declarations;
* `JumpPreserves invariant primitives declaration`: binding the parameters of the join
  `declaration` keeps `invariant`; every binding keeps the trivial invariant
  (`jumpPreserves_true`);
* `JumpStructuralEnvironment.framedJumpRecursiveOnAt`: the `jmp` step, the
  framed form of `JumpStructuralEnvironment.jumpRecursive`: the jump assignments
  write only blocks of the function's locals (`AllocationJumpArgumentsResult.reservedPreservation`),
  so a framed simulation of every selected join body gives one of the jump;
* `LocatedRoot.body_of_framedLocatedRecursiveOnAt`: the exact body
  certificate of a function body whose join points are emitted after its block, from a framed
  simulation at the tail of the lowered join points (`body_of_locatedJoins`), under entry premises
  that hold at the function entry (none by default).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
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

end FramedLocatedRecursiveOn

/--
**The `jp` step at every frame, invariant, result relation and list of entry premises.** A join
declaration extends a simulation `LocatedRecursiveWith` of its continuation code `next`, under the
join environment that contains `declaration`, to the declaration, under the same root frame,
invariant, continuations, result relation, Clight tail, lexical root and entry premises
`entryPremises`. The world, source state, target state and memory are those of `next`
(`LocatedEntryRelation.joinPoint`, `Exec.joinPoint_iff`), so the entry premises carry over
unchanged, and the simulation runs exactly the steps of `next`. At the root frame of `reserved` and
the result relation of that frame it is the framed `jp` step of `FramedLocatedRecursiveOn`.
-/
theorem LocatedRecursiveWith.joinPoint {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)} {program : CheckedProgram}
    {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {declaration : FunDecl .impure} {next : Code .impure}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation (sourceJoins.insert declaration) sourceResult resultRelation next
        clightTail root entryPremises) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.jp declaration next) clightTail root entryPremises := by
  have imp : ∀ {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
      {allocation : BlockAllocation} {sourceState : Runtime.State} {targetMemory : Memory.State}
      {body later : Prop},
      withEntryPremises premises allocation sourceState targetMemory body → (body → later) →
        withEntryPremises premises allocation sourceState targetMemory later := by
    intro premises
    induction premises with
    | nil => exact fun holds map => map holds
    | cons _ _ rest => exact fun holds map premise => rest (holds premise) map
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
    rcases invariant with _ | invariant
  · intro _ _ _ _ _ located
    exact imp (nextRecursive located.joinPoint) fun next typed extension execution =>
      let ⟨child⟩ := next typed extension ((Exec.joinPoint_iff _ _ _ _ _ _).mp execution)
      ⟨RecursiveBasicBlockSimulation.joinPoint child⟩
  · intro _ _ _ _ _ located
    exact imp (nextRecursive located.joinPoint) fun next typed holds extension execution =>
      let ⟨child⟩ := next typed holds extension ((Exec.joinPoint_iff _ _ _ _ _ _).mp execution)
      ⟨RecursiveBasicBlockSimulation.joinPoint child⟩
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact imp (nextRecursive valid avoids below unreserved located.joinPoint)
      fun next typed extension preserved execution =>
        let ⟨child⟩ := next typed extension preserved
          ((Exec.joinPoint_iff _ _ _ _ _ _).mp execution)
        ⟨RecursiveBasicBlockSimulation.joinPoint child⟩
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact imp (nextRecursive valid avoids below unreserved located.joinPoint)
      fun next typed holds extension preserved execution =>
        let ⟨child⟩ := next typed holds extension preserved
          ((Exec.joinPoint_iff _ _ _ _ _ _).mp execution)
        ⟨RecursiveBasicBlockSimulation.joinPoint child⟩

/--
**The `jp` steps of a list of join declarations.** A simulation `LocatedRecursiveWith` of `code`
under the join environment `joins.foldl JoinEnv.insert sourceJoins`, which adds the declarations
`joins` in order, is one of `joins.foldr .jp code`, the body that declares them in order before
`code`, under `sourceJoins`, at the same frame, invariant, result relation, Clight tail, lexical
root and entry premises: `LocatedRecursiveWith.joinPoint` once per declaration. At `joins := []` it
is the identity.
-/
theorem LocatedRecursiveWith.joinPoints {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)} {program : CheckedProgram}
    {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop)} :
    ∀ {joins : List (FunDecl .impure)} {sourceJoins : JoinEnv},
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds
          directContext lowered functionContinuation executionContinuation targetLocals
          rootAllocation (joins.foldl JoinEnv.insert sourceJoins) sourceResult resultRelation
          code clightTail root entryPremises →
        LocatedRecursiveWith frame invariant program runtime primitives projectionIds
          directContext lowered functionContinuation executionContinuation targetLocals
          rootAllocation sourceJoins sourceResult resultRelation (joins.foldr .jp code)
          clightTail root entryPremises
  | [], _, recursive => recursive
  | _ :: _, _, recursive =>
    LocatedRecursiveWith.joinPoint (LocatedRecursiveWith.joinPoints recursive)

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
    fun {_} {_} {_} sourceJoin _ binding {_} callContinuation_eq {_} {_} {_} {_} bodyLowering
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
entries anchored at `lexicalRoot`, a typed source state that satisfies `invariant`, an entry world,
source state and memory at which every member of the entry premises `premises` holds (`held`,
nothing to show at the empty list) and an entry memory that preserves the `reserved` blocks of
`rootMemory`, where those blocks are valid in `rootMemory`, avoided by `rootAllocation`, whose
target frontier is at least that of `rootMemory`, and are not blocks of the function's locals, a
framed simulation of `code` under `premises` and the function's own continuation followed by the
lowered join points of the root lowering gives every source execution of `code` with result
`sourceResult` an exact generated-body certificate for that same `sourceResult`, with the framed
result relation rooted at any world that the entry world extends. Unlike `body_of_located`, `code`
may emit join points.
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
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted lexicalRoot)
    (recursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
        runtime primitives projectionIds directContext lowered continuation continuation
        entryLocals rootAllocation sourceJoins sourceResult
        (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
          (ResultRelation program runtime primitives projectionIds continuation.callContinuation
            entryLocals rootAllocation))
        code root.singleton.lowering.clightJoins lexicalRoot (entryPremises := premises))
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
        sourceResult)
    (held : ∀ premise ∈ premises, premise allocation sourceState outerMemory := by
      intro _ member; cases member) :
    Nonempty
      (BodyCertificate
        (FramedResultRelation reserved rootMemory returnType
          (ResultRelation program runtime primitives projectionIds
            continuation.callContinuation entryLocals rootAllocation))
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) := by
  have eliminate :
      ∀ {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)} {body : Prop},
        withEntryPremises premises allocation sourceState outerMemory body →
          (∀ premise ∈ premises, premise allocation sourceState outerMemory) → body := by
    intro premises
    induction premises with
    | nil => exact fun holds _ => holds
    | cons first rest restEliminate =>
        exact fun holds held =>
          restEliminate (holds (held first (List.mem_cons.mpr (.inl rfl)))) fun premise member =>
            held premise (List.mem_cons.mpr (.inr member))
  exact root.body_of_locatedJoins fun located =>
    eliminate (recursive reservedValid rootAvoids rootBelow localsUnreserved located) held
      sourceTyped sourceInvariant rootExtension rootFrame sourceExecution

end LocatedRoot

end CertiLean.CompCert.V318.Concrete.Runtime
