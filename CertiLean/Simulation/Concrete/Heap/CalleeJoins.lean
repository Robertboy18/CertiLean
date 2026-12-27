/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Counted.JoinBodies
public import CertiLean.Simulation.Concrete.Heap.JoinedRun

import all Lean.Compiler.LCNF.Basic

/-!
# Certified callee bodies with join points and jumps

A function body with join points is lowered to its statements followed by the lowered join
points (a Clight tail that is not empty), so its counted steps are needed before every Clight tail;
a `cases` arm or a join body is lowered before its own join points, which are empty when it
declares none.

`CalleeJoinsReady … directContext function free env code`: `code` is a tree, under the join
environment `env`, of the body of a function emitted in the context `directContext` and lowered to
the Clight function `function`, whose body may declare join points, made of
* `return` and `unreachable`, only at `free = true`;
* `jmp`: a jump to a join of `env`;
* `jp`: a join declaration whose variable `env` does not bind, with a ready body and a
  continuation ready under `env.insert declaration`, only at `free = false`;
* `call`: a call `let` with the premises of `BodyReadyWith.call`, before a ready code;
* `scalarIf`: a `cases` on a byte emitted as an `if`, whose arms are ready at `free = true`;
* `scalarLiteral`: a `let` of a scalar literal before a ready code;
* `inc`: a nonpersistent increment by at most `LEAN_RC_INC_MAX` before a ready code, only at
  `counted = true`;
* `externCall`: a call `let` of a modeled extern before a ready code.

The index `free = true` says that the code is lowered before the empty Clight tail: `return` and
`unreachable` end the code, and their counted steps are proved there. The parameter
`counted = true` says that the counted run starts at headroom 0, where an increment asks no room.

* `CalleeJoinsReady.emitJoinPoints_eq`: a ready code at `free = true` emits no join point.
* `CalleeJoinsReady.countedReturnRecursive`: under the join bodies of `env` (`CountedJoinBodies`),
  a ready code has the counted simulation to a return (`CountedReturnRecursive`) at the fact
  `True` before every Clight tail that is empty at `free = true`, under every source join
  environment that extends `env`, with lexical entries anchored at the root of the structural
  environment of the function.
* `CalleeJoinsReady.countedClightCallReturn`: a callee whose body is ready under the empty join
  environment, with the structural environment of its jumps at the root anchored at its
  parameters and body, has the top-level counted call (`CountedClightCallReturn`) from every
  typed arguments whose binding runs the body to a result
  (`CountedClightCallReturn.of_joinedRecursive`).

They hold for every program, callee, body, join environment, continuation and Clight tail.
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

/--
`CalleeJoinsReady program primitives P functions directContext function counted free env code`:
the code `code` of the body of a generated function of the checked program `program`, emitted in
the context `directContext` and lowered to the Clight function `function`, whose body may declare
join points and whose calls are calls of the functions `functions` maps with the types of the
module `P` or calls of modeled externs whose steps under `primitives` are steps of the source
model, is ready under the join environment `env` for the counted simulation to a return
before a Clight tail that is empty when `free = true`:
* `return`, `unreachable`: at `free = true`, `return fvarId` and `unreach type`;
* `jmp`: a jump `jmp fvarId arguments` to a join `declaration` of `env`;
* `jp`: at `free = false`, a join declaration `jp declaration next` whose variable `env` does not
  bind (`fresh`), whose body `declaration.value` is ready under `env` at some `bodyFree`, and
  whose continuation `next` is ready under `env.insert declaration` at `free = false`;
* `call`: a `let` of a full application whose callee `functions` maps (`CallLet`), with the
  premises of `BodyReadyWith.call`, before a ready `next` at the same `free`;
* `scalarIf`: a `cases` on a discriminant of type `UInt8` emitted as an `if`
  (`caseAlternativesUseSwitch alternatives = false`) whose arms are ready under `env` at
  `free = true`;
* `scalarLiteral`: a `let` of a scalar literal (`LiteralLowering.IsScalarLiteral`) before a ready
  `next` at the same `free`;
* `inc`: at `counted = true`, a nonpersistent increment `inc x n c false` by at most
  `LEAN_RC_INC_MAX` (`n ≤ 0x10000`) before a ready `next` at the same `free`;
* `externCall`: a `let` of a call of a modeled extern (`ExternCallLet`), with the premises of
  `BodyReadyWith.externCall`, before a ready `next` at the same `free`.
-/
inductive CalleeJoinsReady (program : CheckedProgram) (primitives : Runtime.Primitives)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function) (directContext : Direct.Context)
    (function : Clight.Function) (counted : Bool) : Bool → JoinEnv → Code .impure → Prop where
  | return {env : JoinEnv} (fvarId : FVarId) :
      CalleeJoinsReady program primitives P functions directContext function counted true env
        (.return fvarId)
  | unreachable {env : JoinEnv} (type : Expr) :
      CalleeJoinsReady program primitives P functions directContext function counted true env
        (.unreach type)
  | jmp {free : Bool} {env : JoinEnv} {fvarId : FVarId} {declaration : FunDecl .impure}
      (arguments : Array (Arg .impure))
      (declared : env fvarId = some declaration) :
      CalleeJoinsReady program primitives P functions directContext function counted free env
        (.jmp fvarId arguments)
  | jp {env : JoinEnv} {declaration : FunDecl .impure} {next : Code .impure} {bodyFree : Bool}
      (fresh : env declaration.fvarId = none)
      (body :
        CalleeJoinsReady program primitives P functions directContext function counted bodyFree env
          declaration.value)
      (nextReady :
        CalleeJoinsReady program primitives P functions directContext function counted false
          (env.insert declaration) next) :
      CalleeJoinsReady program primitives P functions directContext function counted false env
        (.jp declaration next)
  | call {free : Bool} {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure}
      (call : CallLet program directContext function functions declaration)
      (notTail : Direct.isTailCall directContext (.let declaration next) = false)
      (parameterTypes :
        CallParameterTypes.checkModule directContext P call.name call.arguments.toList =
          true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (resultType : CallResultType.checkModule P call.name declaration.type = true)
      (nextReady :
        CalleeJoinsReady program primitives P functions directContext function counted free env
          next) :
      CalleeJoinsReady program primitives P functions directContext function counted free env
        (.let declaration next)
  | scalarIf {free : Bool} {env : JoinEnv} {typeName : Name} {resultType : Expr}
      {discriminant : FVarId} {alternatives : List (Alt .impure)}
      (discriminantType :
        directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsReady :
        ∀ alternative ∈ alternatives,
          CalleeJoinsReady program primitives P functions directContext function counted true env
            alternative.getCode) :
      CalleeJoinsReady program primitives P functions directContext function counted free env
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | scalarLiteral {free : Bool} {env : JoinEnv} {declaration : LetDecl .impure}
      {next : Code .impure} {literal : LitValue}
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (nextReady :
        CalleeJoinsReady program primitives P functions directContext function counted free env
          next) :
      CalleeJoinsReady program primitives P functions directContext function counted free env
        (.let declaration next)
  | inc {free : Bool} {env : JoinEnv} {objectId : FVarId} {count : Nat} {check : Bool}
      {next : Code .impure}
      (counted_eq : counted = true)
      (small : count ≤ 0x10000)
      (nextReady :
        CalleeJoinsReady program primitives P functions directContext function counted free env
          next) :
      CalleeJoinsReady program primitives P functions directContext function counted free env
        (.inc objectId count check false next)
  | externCall {free : Bool} {env : JoinEnv} {declaration : LetDecl .impure}
      {next : Code .impure}
      (call : ExternCallLet program directContext function functions declaration)
      (notTail : Direct.isTailCall directContext (.let declaration next) = false)
      (parameterTypes :
        CallParameterTypes.checkModule directContext P call.name call.arguments.toList =
          true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (externCalls :
        ∀ arguments state finalState result,
          primitives.call call.name arguments state finalState result →
            Source.Model.Prim call.name arguments state finalState result)
      (resultType : CallResultType.checkExtern P call.name declaration.type = true)
      (nextReady :
        CalleeJoinsReady program primitives P functions directContext function counted free env
          next) :
      CalleeJoinsReady program primitives P functions directContext function counted free env
        (.let declaration next)

namespace CalleeJoinsReady

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}

/-- A ready code at `free = true` emits no join point outside its `cases` arms: a `return`, an
`unreach`, a jump and a `cases` emit none, a `let` emits those of its continuation, and a join
declaration is ready only at `free = false`. -/
theorem emitJoinPoints_eq {directContext : Direct.Context} {function : Clight.Function}
    {free : Bool} {env : JoinEnv} {code : Code .impure}
    (ready :
      CalleeJoinsReady program primitives P functions directContext function counted free env code)
    (isFree : free = true) :
    Direct.emitJoinPoints directContext code = .ok [] := by
  induction ready with
  | «return» => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | unreachable => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | jmp => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | jp => exact absurd isFree Bool.false_ne_true
  | call _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins isFree
  | scalarIf => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | scalarLiteral _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins isFree
  | inc _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins isFree
  | externCall _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins isFree

/--
**Soundness of `CalleeJoinsReady`, for all programs.** Let `callee` be emitted in the context of the
function section `resolved` (`baseContext_eq`), `R` a call relation of closed calls of `P` over the
calls of `primitives` (`closed`) whose typed calls of the names that `functions` maps are counted
runs from the caller worlds of `above` at `headroom` (`refined`), where every world after the root
world `rootAllocation`, `rootMemory` that keeps the reserved blocks is such a caller world
(`aboveAt`), with the program environment of the callee's arguments (`argumentsEnvironment`), the
box header certificate (`header`), the structural environment of the callee at the lexical root
`root` (`structural`), the literal refinement of the primitives (`literalRefinement`) and, at
`counted = true`, headroom 0 (`atZero`), the reference-count layer of the runtime and the ownership
header certificate (`counts`). Then every code ready by `CalleeJoinsReady … callee.directContext
callee.lowered.function counted free env code` whose returns have the representation of `returnType`
has the counted simulation to a return (`CountedReturnRecursive`) from `headroom` to every
`finalHeadroom ≤ headroom` at the fact `True` and every returned source result, over the primitives
with calls `R`, under every execution continuation at which the join bodies of `env` hold for that
result (`bodies`), before every Clight tail that is empty at `free = true` (`tailed`), under every
source join environment that extends `env`, with lexical entries anchored at `root`: by induction on
the readiness,
* a `return` is `LocatedEntryRelation.countedReturnRecursive` and an `unreach` has no run to a
  result (`LocatedEntryRelation.countedUnreachableRecursive`, anchored at `root`), both at the
  empty tail;
* a jump is `CountedJoinBodies.jump`;
* a join declaration is `CountedJoinBodies.joinPoint`, its body before its own join points (empty
  at `bodyFree = true`, `emitJoinPoints_eq`) under every continuation with the same call
  continuation (`CountedJoinBodies.of_callContinuation_eq`);
* a call `let` is `countedCallLetRecursive` before the tail, and an extern call `let`
  `countedCallLetRecursive_of_lowering`, whose result has the extern's type since the calls of
  `R` are closed;
* a `cases` on a byte is `countedScalarIfTailRecursive`, each arm at the empty tail under the
  continuation that runs the tail after it;
* a scalar literal `let` is `countedScalarLiteralLetRecursive` before the tail;
* an increment is `countedIncRecursive_zero` at headroom 0 before the tail.
-/
theorem countedReturnRecursive {callee : JoinedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {headroom finalHeadroom : Nat}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (refined : CountedCallsRefineAbove above program runtime projectionIds P functions headroom R)
    (le : finalHeadroom ≤ headroom)
    {counted : Bool}
    (atZero : counted = true → headroom = 0)
    {returnType : Expr}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime callee.declaration
        callee.directContext callee.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (counts :
      counted = true →
        RefCountRuntimeLayer.Includes runtime ∧
          Nonempty
            (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader))
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds callee.directContext
        callee.lowered functionContinuation root)
    {result : Runtime.Value} {bodyState : Runtime.State}
    {free : Bool} {env : JoinEnv} {code : Code .impure}
    (ready :
      CalleeJoinsReady program primitives P functions callee.directContext callee.lowered.function
        counted free env code)
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    (bodies :
      CountedJoinBodies program runtime { primitives with call := R } projectionIds
        callee.directContext callee.lowered functionContinuation executionContinuation
        targetLocals rootAllocation reserved rootMemory returnType headroom finalHeadroom
        (fun _ _ => True) (.returned result bodyState) env root)
    {sourceJoins : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env)
    {clightTail : List Clight.Statement} (tailed : free = true → clightTail = []) :
    CountedReturnRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins (.returned result bodyState)
      headroom finalHeadroom (fun _ => True) code root clightTail := by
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
  induction ready generalizing executionContinuation sourceJoins clightTail with
  | «return» fvarId =>
      obtain rfl := tailed rfl
      exact LocatedEntryRelation.countedReturnRecursive fvarId returnsReady.returned le
  | unreachable type =>
      obtain rfl := tailed rfl
      exact
        CountedLocatedRecursiveWith.anchor (LocatedEntryRelation.countedUnreachableRecursive type)
          root
  | jmp arguments declared =>
      exact CountedJoinBodies.jump argumentsEnvironment header structural declared bodies
        sourceExtends fun _ _ _ => trivial
  | jp fresh body _ bodyRecursive nextRecursive =>
      exact
        CountedJoinBodies.joinPoint fresh bodies
          (fun bodyContinuation sameCall _ _ _ _ bodyLowering bodySourceJoins bodyExtends =>
            bodyRecursive returnsReady.joinPoint_body (bodies.of_callContinuation_eq sameCall)
              bodyExtends
              (fun isFree =>
                bodyLowering.lowering.clightJoins_eq_nil (body.emitJoinPoints_eq isFree)))
          (fun nextBodies _ nextExtends =>
            nextRecursive returnsReady.joinPoint_next nextBodies nextExtends
              (fun isFree => absurd isFree Bool.false_ne_true))
          sourceExtends
  | call call notTail parameterTypes variables resultType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedCallLetRecursive aboveAt call notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              refined _ _ _ _ _
                (CallParameterTypes.typedCall (CallParameterTypes.of_checkModule parameterTypes)
                  sourceTyped evaluation called)
                _ call.functionLookup
            exact
              ⟨reads,
                run.mono (CallResultType.of_checkModule resultType _) (Nat.le_refl _)
                  (Nat.le_refl _)⟩)
          (fun _ _ _ => trivial)
          (nextRecursive returnsReady.letDecl_next bodies sourceExtends tailed)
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
  | scalarLiteral valueShape scalarLiteral _ nextRecursive =>
      exact
        LocatedEntryRelation.countedScalarLiteralLetRecursive (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
          valueShape scalarLiteral (fun _ _ => trivial)
          (nextRecursive returnsReady.letDecl_next bodies sourceExtends tailed)
  | inc counted_eq small _ nextRecursive =>
      obtain rfl := atZero counted_eq
      obtain ⟨includes, ⟨ownershipHeader⟩⟩ := counts counted_eq
      have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
        rw [callee.context_eq, baseContext_eq]
        exact certified.clight.source.envelope.functionSection.directTarget_eq
      exact
        LocatedEntryRelation.countedIncRecursive_zero (certified := certified) includes
          argumentsEnvironment.checkedProgramInput ownershipHeader directTarget
          argumentsEnvironment.functionNames small (fun _ _ _ => trivial)
          (nextRecursive returnsReady.increment_next bodies sourceExtends tailed)
  | externCall call notTail parameterTypes variables externCalls resultType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedCallLetRecursive_of_lowering aboveAt call.toCallLetTarget
          notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength
              argumentsLowering fresh
            obtain rfl : surfaceArguments = call.surfaceArguments :=
              Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
            exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              refined _ _ _ _ _
                (CallParameterTypes.typedCall (CallParameterTypes.of_checkModule parameterTypes)
                  sourceTyped evaluation called)
                _ call.functionLookup
            exact
              ⟨reads,
                run.mono
                  (fun _ =>
                    CallResultType.of_checkExtern resultType externCalls
                      (closed _ _ _ _ _ called))
                  (Nat.le_refl _) (Nat.le_refl _)⟩)
          (fun _ _ _ => trivial)
          (nextRecursive returnsReady.letDecl_next bodies sourceExtends tailed)

/--
**The top-level counted call of a callee whose body is `CalleeJoinsReady` (compiler IR → C refinement), for
all programs.** Let `callee` be a callee whose body may declare join points (`JoinedCallee`),
emitted in the context of the function section `resolved` (`baseContext_eq`), whose body
`callee.code` is ready under the empty join environment (`ready`) and whose jumps have the
structural environment `structural` at the root anchored at its parameters and body, and let `R`
be a call relation whose typed calls of the names that `functions` maps are counted runs at
`headroom` (`refined`), with the premises `closed`, `atZero`, `literalRefinement` and `counts` of
`countedReturnRecursive`. When `bindParams` binds the parameters of `callee.declaration` to
arguments of the parameter types (`typed`) in the frame `Source.Model.enter state`, and the body
runs from the bound state to `result` in `bodyState` with the calls `R`, the Clight function
`callee.lowered.function` has a `CountedClightCallReturn` from `headroom` to every
`finalHeadroom ≤ headroom` from `arguments`, from `state` to `Source.Model.leave state bodyState`
with `result`, of the generated type `callee.declaration.type`: `of_joinedRecursive` at
`countedReturnRecursive` under the empty join bodies (`CountedJoinBodies.empty`), at every Clight
tail that is empty when the body emits no join point (`emitJoinPoints_eq`).
-/
theorem countedClightCallReturn (callee : JoinedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {headroom finalHeadroom : Nat}
    (refined : CountedCallsRefine program runtime projectionIds P functions headroom R)
    (le : finalHeadroom ≤ headroom)
    {counted : Bool}
    (atZero : counted = true → headroom = 0)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime callee.declaration
        callee.directContext callee.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (counts :
      counted = true →
        RefCountRuntimeLayer.Includes runtime ∧
          Nonempty
            (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader))
    (structural :
      JumpStructuralEnvironment program runtime projectionIds callee.directContext
        callee.lowered .stop (some ⟨callee.declaration.params.toList, callee.code⟩))
    {free : Bool}
    (ready :
      CalleeJoinsReady program primitives P functions callee.directContext callee.lowered.function
        counted free JoinEnv.empty callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  CountedClightCallReturn.of_joinedRecursive callee (primitives := { primitives with call := R })
    (fact := fun _ => True)
    (fun _ _ _ _ _ _ tailed =>
      countedReturnRecursive (above := fun _ _ _ => True) baseContext_eq closed refined.above le
        atZero (fun _ _ => trivial) argumentsEnvironment header literalRefinement counts
        structural ready callee.returnTypesReady
        CountedJoinBodies.empty (JoinEnv.Extends.empty _)
        fun isFree => tailed (ready.emitJoinPoints_eq isFree))
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    trivial execution

end CalleeJoinsReady

end CertiLean.CompCert.V318.Concrete.Runtime
