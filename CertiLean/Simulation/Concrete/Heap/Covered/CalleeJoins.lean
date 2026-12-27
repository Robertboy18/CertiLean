/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.CalleeJoins
public import CertiLean.Simulation.Concrete.Heap.Covered.JoinEntry
public import CertiLean.Simulation.Concrete.Heap.Covered.Keeping
public import CertiLean.Simulation.Contract.CoveredContract

import all Lean.Compiler.LCNF.Basic

/-!
# Counted bodies with join points at the covered fact

`CoveredCalleeJoinsReady certified … frame ownedAt roomAt finalHeadroom free env room owned code`:
`code` is a tree of join declarations, jumps, returns, `unreach`, nonpersistent decrements
`dec x 1 c false none` of owned locals, `cases` on a `UInt8` local lowered to an `if` chain, scalar
literal lets (the new local joins the owned locals, as in `CoveredRunReady`), nonpersistent
increments `inc x n c false` (`x` gains `n` owned copies), calls `let y := f ids` of the counted
declarations `signatures` on owned locals (`y` joins the owned locals the call keeps, as in
`CoveredRunReady.call`) and contract calls `let y := f ids` that keep the state and return no heap
reference (`ContractLet`; `y` joins the owned locals), read at the covered fact
(`CoveredFact frame owned`) of the owned locals `owned` and the headroom `room`, the room for
increments of every count. The body of each join point `j` is ready at the owned locals `ownedAt j`
and the room `roomAt j`; a jump into `j` passes the owned parameters of `j`, keeps the owned locals
of `ownedAt j` after them and needs `roomAt j ≤ room` (`CountedJoinBodies.coveredJump`). An
increment by `n` takes `n` of the room, a call the cost of its callee, and a contract call keeps the
room. A decrement and an increment are ready before any code, join declarations included, because
their counted steps hold before every Clight tail.

* `CoveredCalleeJoinsReady.emitJoinPoints_eq`: a ready code at `free = true` emits no join point.
* `CoveredCalleeJoinsReady.countedReturnRecursive`: under join bodies simulated at headroom 0 and
  the covered fact of their owned locals with the room of their counts (`CountedJoinBodies` at the
  body fact `fun declaration => CoveredFact frame (ownedAt declaration.fvarId) ∧
  CountsFit (roomAt declaration.fvarId)`), a ready code has the counted simulation to a return
  from `room` to `finalHeadroom` at the covered fact of `owned`: `countedReturnRecursive` at a
  return, `countedUnreachableRecursive` at an `unreach`, `CountedJoinBodies.coveredJump` at a jump,
  `CountedJoinBodies.joinPoint` at a join declaration (at headroom 0,
  `CountedLocatedRecursiveWith.iff_fits`), `coveredDecCallRecursive` at a decrement,
  `countedScalarIfTailRecursive` at a `cases` (every arm at the same owned locals),
  `countedScalarLiteralLetRecursive` at a scalar literal let, `coveredIncRecursive` at an
  increment, `coveredCallLetRecursiveAboveWith` (at the kept fact `True`) at a call, when the
  calls of the names of `signatures` are `CoveredCallRunsAbove above` and `above` holds at the
  worlds and memories reached from the root (`aboveAt`), and `countedCallLetRecursive_of_lowering`
  at a contract call, whose typed calls refine at the counts and the covered fact of its owned
  locals (`CallsRefineAt`).

It holds for every program, frame, map of owned locals, map of rooms, headroom and lexical root.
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
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}

/-- Covered trees with join points: join declarations whose bodies are ready at the owned locals
`ownedAt` and the room `roomAt` of the join point, jumps into them at a room of at least that of
the join point, returns at a room of at least `finalHeadroom`, `unreach`, decrements of owned
locals, `cases` on a `UInt8` local, scalar literal lets, increments by `n ≤ LEAN_RC_INC_MAX`
that take `n` of the room, calls of the counted declarations `signatures` that take their cost
from the room and contract calls that keep the state and return no heap reference, at the owned
locals `owned` and the room `room`. The index `free` is
`true` when the code emits no join point. -/
inductive CoveredCalleeJoinsReady
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) {runtime : Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (P : List (Decl .impure))
    (signatures : Name → Option (CountedSignature certified program runtime))
    (directContext : Direct.Context) (function : Clight.Function)
    (frame : List CertiLean.Runtime.Value)
    (ownedAt : FVarId → List FVarId) (roomAt : FVarId → Nat) (finalHeadroom : Nat) :
    Bool → JoinEnv → Nat → List FVarId → Code .impure → Prop where
  | «return» {env : JoinEnv} {room : Nat} {owned : List FVarId} (fvarId : FVarId)
      (le : finalHeadroom ≤ room) :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures directContext
        function frame ownedAt roomAt finalHeadroom true env room owned (.return fvarId)
  | unreachable {env : JoinEnv} {room : Nat} {owned : List FVarId} (type : Expr) :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures directContext
        function frame ownedAt roomAt finalHeadroom true env room owned (.unreach type)
  | jmp {free : Bool} {env : JoinEnv} {room : Nat} {owned outer dropped ids : List FVarId}
      {fvarId : FVarId} {declaration : FunDecl .impure} (arguments : Array (Arg .impure))
      (declared : env fvarId = some declaration)
      (shape : arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
      (joinOwned :
        ownedAt declaration.fvarId =
          CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
              (declaration.params.toList.map (·.fvarId)) ++ outer)
      (reorder :
        owned.Perm
          (CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow)) ids ++
            outer ++ dropped))
      (distinct : (declaration.params.toList.map (·.fvarId.name)).Nodup)
      (fresh :
        ∀ other ∈ outer, ∀ param ∈ declaration.params.toList, param.fvarId.name ≠ other.name)
      (roomFits : roomAt declaration.fvarId ≤ room) :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures directContext
        function frame ownedAt roomAt finalHeadroom free env room owned (.jmp fvarId arguments)
  | jp {env : JoinEnv} {room : Nat} {owned : List FVarId} {declaration : FunDecl .impure}
      {next : Code .impure} {bodyFree : Bool}
      (fresh : env declaration.fvarId = none)
      (body :
        CoveredCalleeJoinsReady certified program projectionIds primitives P signatures
          directContext function frame ownedAt roomAt finalHeadroom bodyFree env
          (roomAt declaration.fvarId) (ownedAt declaration.fvarId) declaration.value)
      (nextReady :
        CoveredCalleeJoinsReady certified program projectionIds primitives P signatures
          directContext function frame ownedAt roomAt finalHeadroom false (env.insert declaration)
          room owned next) :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures directContext
        function frame ownedAt roomAt finalHeadroom false env room owned (.jp declaration next)
  | dec {free : Bool} {env : JoinEnv} {room : Nat} {owned kept : List FVarId}
      {objectId : FVarId} {check : Bool} {next : Code .impure}
      (reorder : owned.Perm (objectId :: kept))
      (nextReady :
        CoveredCalleeJoinsReady certified program projectionIds primitives P signatures
          directContext function frame ownedAt roomAt finalHeadroom free env room kept next) :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures directContext
        function frame ownedAt roomAt finalHeadroom free env room owned
        (.dec objectId 1 check false none next)
  | scalarIf {free : Bool} {env : JoinEnv} {room : Nat} {owned : List FVarId} {typeName : Name}
      {resultType : Expr} {discriminant : FVarId} {alternatives : List (Alt .impure)}
      (discriminantType :
        directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsReady :
        ∀ alternative ∈ alternatives,
          CoveredCalleeJoinsReady certified program projectionIds primitives P signatures
            directContext function frame ownedAt roomAt finalHeadroom true env room owned
            alternative.getCode) :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures directContext
        function frame ownedAt roomAt finalHeadroom free env room owned
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | scalarLiteral {free : Bool} {env : JoinEnv} {room : Nat} {owned : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure} {literal : LitValue}
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredCalleeJoinsReady certified program projectionIds primitives P signatures
          directContext function frame ownedAt roomAt finalHeadroom free env room
          (declaration.fvarId :: owned) next) :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures directContext
        function frame ownedAt roomAt finalHeadroom free env room owned (.let declaration next)
  /-- `inc x n c false; next` with `n ≤ LEAN_RC_INC_MAX` and the ownership declarations of the
  runtime header (`header`): `x` gains `n` owned copies, and `n` of the room is taken. -/
  | inc {free : Bool} {env : JoinEnv} {room : Nat} {owned : List FVarId} {objectId : FVarId}
      {count : Nat} {check : Bool} {next : Code .impure}
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (nextReady :
        CoveredCalleeJoinsReady certified program projectionIds primitives P signatures
          directContext function frame ownedAt roomAt finalHeadroom free env room
          (List.replicate count objectId ++ owned) next) :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures directContext
        function frame ownedAt roomAt finalHeadroom free env (room + count) owned
        (.inc objectId count check false next)
  /-- A call `let y := f ids` of a counted declaration `f` of `signatures` on owned locals `ids`
  whose owned positions are the locals `consumed`, with the premises of `CoveredRunReady.call`:
  after the call the owned locals are `y` and the others, `kept`, and the cost of `f` is taken
  from the room, below the largest count (`bounded`). -/
  | call {free : Bool} {env : JoinEnv} {room : Nat} {owned consumed kept : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure}
      {signature : CountedSignature certified program runtime} {ids : List FVarId}
      (callLet :
        CallLet program directContext function (CountedSignature.functions signatures)
          declaration)
      (notTail : Direct.isTailCall directContext (.let declaration next) = false)
      (signature_eq : signatures callLet.name = some signature)
      (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
      (parameterTypes :
        CallParameterTypes directContext callLet.arguments.toList
          signature.callee.declaration.params.toList)
      (resultTyped :
        ∀ result, GeneratedValueType result signature.callee.declaration.type →
          GeneratedValueType result declaration.type)
      (consumed_eq :
        CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) ids = consumed)
      (ownedIds : ∀ id ∈ ids, id ∈ owned)
      (reorder : owned.Perm (consumed ++ kept))
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (bounded : 1 + (room + signature.cost) < 2 ^ 31)
      (nextReady :
        CoveredCalleeJoinsReady certified program projectionIds primitives P signatures
          directContext function frame ownedAt roomAt finalHeadroom free env room
          (declaration.fvarId :: kept) next) :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures directContext
        function frame ownedAt roomAt finalHeadroom free env (room + signature.cost) owned
        (.let declaration next)
  /-- A contract call `let y := f ids` (`ContractLet`, at a map `functions` of Clight functions)
  whose calls keep the state and return no heap reference, and whose typed calls refine at the
  counts with room `room` and the covered fact of `owned` (`calls`), as in
  `CoveredContractReady.contractLet`: `y` joins the owned locals, and the room is kept. -/
  | contractLet {free : Bool} {env : JoinEnv} {room : Nat} {owned : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure}
      {functions : Name → Option Clight.Function}
      (calls :
        CallsRefineAt (WithCounts room fun _ state _ => CoveredFact frame owned state) program
          runtime projectionIds P functions primitives.call)
      (call : ContractLet program directContext function functions P primitives declaration next)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredCalleeJoinsReady certified program projectionIds primitives P signatures
          directContext function frame ownedAt roomAt finalHeadroom free env room
          (declaration.fvarId :: owned) next) :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures directContext
        function frame ownedAt roomAt finalHeadroom free env room owned (.let declaration next)

namespace CoveredCalleeJoinsReady

variable {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives}
  {signatures : Name → Option (CountedSignature certified program runtime)}

/-- A ready code at `free = true` emits no join point: a `return`, an `unreach` and a jump emit
none, a decrement, an increment, a scalar literal let, a call and a contract call emit those of
their continuation, a `cases` emits none outside its arms, and a join declaration is ready only at
`free = false`. -/
theorem emitJoinPoints_eq {directContext : Direct.Context} {function : Clight.Function}
    {frame : List CertiLean.Runtime.Value} {ownedAt : FVarId → List FVarId}
    {roomAt : FVarId → Nat} {finalHeadroom room : Nat}
    {free : Bool} {env : JoinEnv} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures directContext
        function frame ownedAt roomAt finalHeadroom free env room owned code)
    (isFree : free = true) :
    Direct.emitJoinPoints directContext code = .ok [] := by
  induction ready with
  | «return» => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | unreachable => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | jmp => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | jp => exact absurd isFree Bool.false_ne_true
  | dec _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins isFree
  | scalarIf => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | scalarLiteral _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins isFree
  | inc _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins isFree
  | call _ _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins isFree
  | contractLet _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins isFree

/-- **Soundness of `CoveredCalleeJoinsReady`, for all programs.** Under join bodies of `env`
simulated at headroom 0 and the covered fact of the owned locals `ownedAt j` of each join point `j`
with room for increments by `roomAt j`, a ready code `code` at the room `room` has the counted
simulation to a return (`CountedReturnRecursive`) from `room` to `finalHeadroom` at the covered
fact of the owned locals `owned`, before every Clight tail that is empty when `code` emits no join
point, for every frame, map of owned locals, map of rooms, headroom and lexical root, when the
calls of the names of `signatures` are `CoveredCallRunsAbove above` (`runs`) and `above` holds at
every world and memory reached from the root with the locals added to the reserved blocks
(`aboveAt`). The increments take the ownership declarations of the runtime header from their
nodes, and the contract calls their refinement at the covered fact from their constructor. -/
theorem countedReturnRecursive {callee : JoinedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {returnType : Expr}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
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
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (runs : CoveredCallRunsAbove above program runtime projectionIds primitives signatures)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds callee.directContext
        callee.lowered functionContinuation root)
    {frame : List CertiLean.Runtime.Value} {ownedAt : FVarId → List FVarId}
    {roomAt : FVarId → Nat} {finalHeadroom : Nat}
    {result : Runtime.Value} {bodyState : Runtime.State}
    {free : Bool} {env : JoinEnv} {room : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredCalleeJoinsReady certified program projectionIds primitives P signatures
        callee.directContext callee.lowered.function frame ownedAt roomAt finalHeadroom free env
        room owned code)
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    (bodies :
      CountedJoinBodies program runtime primitives projectionIds
        callee.directContext callee.lowered functionContinuation executionContinuation
        targetLocals rootAllocation reserved rootMemory returnType 0 finalHeadroom
        (fun d state =>
          CoveredFact frame (ownedAt d.fvarId) state ∧ CountsFit (roomAt d.fvarId) state)
        (.returned result bodyState) env root)
    {sourceJoins : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env)
    {clightTail : List Clight.Statement} (tailed : free = true → clightTail = []) :
    CountedReturnRecursive program runtime primitives projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins (.returned result bodyState)
      room finalHeadroom (CoveredFact frame owned) code root clightTail := by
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
    rw [directContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  induction ready generalizing executionContinuation sourceJoins clightTail with
  | «return» fvarId le =>
      obtain rfl := tailed rfl
      exact LocatedEntryRelation.countedReturnRecursive fvarId returnsReady.returned le
  | unreachable type =>
      obtain rfl := tailed rfl
      exact
        CountedLocatedRecursiveWith.anchor (LocatedEntryRelation.countedUnreachableRecursive type)
          root
  | jmp arguments declared shape joinOwned reorder distinct fresh roomFits =>
      exact CountedJoinBodies.coveredJump argumentsEnvironment header structural declared bodies
        sourceExtends shape joinOwned reorder distinct fresh roomFits
  | jp fresh body _ bodyRecursive nextRecursive =>
      exact
        CountedLocatedRecursiveWith.iff_fits.mpr <|
          CountedJoinBodies.joinPoint fresh bodies
            (fun bodyContinuation sameCall _ _ _ _ bodyLowering bodySourceJoins bodyExtends =>
              CountedLocatedRecursiveWith.iff_fits.mp <|
                bodyRecursive returnsReady.joinPoint_body
                  (bodies.of_callContinuation_eq sameCall) bodyExtends
                  (fun isFree =>
                    bodyLowering.lowering.clightJoins_eq_nil (body.emitJoinPoints_eq isFree)))
            (fun nextBodies _ nextExtends =>
              CountedLocatedRecursiveWith.iff_fits.mp <|
                nextRecursive returnsReady.joinPoint_next nextBodies nextExtends
                  (fun isFree => absurd isFree Bool.false_ne_true))
            sourceExtends
  | dec reorder _ nextRecursive =>
      exact LocatedEntryRelation.coveredDecCallRecursive (certified := certified) includes
        decrementRefinement argumentsEnvironment.checkedProgramInput decrementHeader
        argumentsEnvironment.functionNames reorder
        (nextRecursive returnsReady.decrement_next bodies sourceExtends tailed)
  | scalarIf discriminantType route armsReady armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarIfTailRecursive compatibility discriminantType route
          (fun alternative member => (armsReady alternative member).emitJoinPoints_eq rfl)
          (fun alternative member => by
            have arm :=
              armsRecursive alternative member (returnsReady.alternative member)
                (bodies.of_callContinuation_eq
                  (ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
                    executionContinuation))
                sourceExtends (fun _ => rfl)
            unfold CountedReturnRecursive CountedLocatedRecursiveWith at arm
            rw [ClightSemantics.Continuation.callContinuation_afterSourceSeq] at arm
            exact arm)
          fun _ _ _ _ holds _ _ => holds
  | scalarLiteral valueShape scalarLiteral fresh _ nextRecursive =>
      exact
        LocatedEntryRelation.countedScalarLiteralLetRecursive (certified := certified)
          (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
          valueShape scalarLiteral
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              scalarLiteralLet_unheaped literalRefinement valueShape scalarLiteral evaluation
            exact ⟨holds.1.writeOwned fresh unheaped, holds.2.1.write _ _, holds.2.2.write _ _⟩)
          (nextRecursive returnsReady.letDecl_next bodies sourceExtends tailed)
  | inc incrementHeader small _ nextRecursive =>
      exact LocatedEntryRelation.coveredIncRecursive (certified := certified) includes
        argumentsEnvironment.checkedProgramInput incrementHeader directTarget
        argumentsEnvironment.functionNames small
        (nextRecursive returnsReady.increment_next bodies sourceExtends tailed)
  | call callLet notTail signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds
      reorder fresh bounded _ nextRecursive =>
      have recursive :=
        nextRecursive returnsReady.letDecl_next bodies sourceExtends tailed
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      exact LocatedEntryRelation.coveredCallLetRecursiveAboveWith (keeps := fun _ => True)
        ⟨fun _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial,
          fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
        ⟨fun signature_eq typed entry scope _ allocated called =>
          runs.run signature_eq typed entry scope allocated called, runs.contract⟩
        aboveAt callLet notTail signature_eq arguments_eq parameterTypes resultTyped consumed_eq
        ownedIds reorder fresh bounded
        (fun valid avoids below unreserved _ _ _ _ _ located counts holds =>
          recursive valid avoids below unreserved located counts holds.1)
        valid avoids below unreserved located counts ⟨holds, trivial⟩
  | contractLet calls call fresh _ nextRecursive =>
      exact LocatedEntryRelation.countedCallLetRecursive_of_lowering
        (above := fun _ _ _ => True) (fun _ _ => trivial) call.target call.notTail
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.target.argumentTypes
          (by
            intro argument member erased
            rw [call.arguments_eq] at member
            obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
            cases erased))
        call.callLowering
        (fun {sourceState evaluatedState values result} holds sourceTyped evaluation called => by
          obtain ⟨reads, run⟩ :=
            calls call.target.name values sourceState evaluatedState result
              (CallParameterTypes.typedCall (calls := primitives.call) call.parameterTypes
                sourceTyped evaluation called)
              call.target.function call.target.functionLookup
          refine ⟨reads, ?_⟩
          intro reserved allocation memory argumentValues caller callerLocals callerTemps
            continuation temporary _ related counts _ valid argumentsRelated casted
          obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
              finalRelated, ⟨finalCounts, _⟩, valueRelated, typed⟩ :=
            run reserved allocation memory argumentValues caller callerLocals callerTemps
              continuation temporary related ⟨counts, holds⟩ valid argumentsRelated casted
          exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
            finalRelated, finalCounts, trivial, valueRelated,
            call.resultTyped _ _ _ _ called typed⟩)
        (fun {sourceState evaluatedState value} holds _ evaluation => by
          rw [call.target.value_eq] at evaluation
          obtain ⟨_, _, called⟩ := CertiLean.Source.evalLet_fap_inv evaluation
          obtain ⟨rfl, unheaped⟩ := call.pure _ _ _ _ called
          exact ⟨holds.1.writeOwned fresh unheaped, holds.2.1.write _ _, holds.2.2.write _ _⟩)
        (nextRecursive returnsReady.letDecl_next bodies sourceExtends tailed)

end CoveredCalleeJoinsReady

end CertiLean.CompCert.V318.Concrete.Runtime
