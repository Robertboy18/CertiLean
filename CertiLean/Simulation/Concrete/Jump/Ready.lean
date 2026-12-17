/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Data.Decrement
import CertiLean.Simulation.Concrete.Let.LiteralStep
import CertiLean.Simulation.Concrete.Jump.Bodies
import CertiLean.Simulation.Concrete.Jump.ObjTag

/-!
# Bodies with join points and jumps

`JoinBodyReady invariant primitives directContext returnType leaf letStep env code` certifies a body
`code` built from join points, jumps, returns, scalar and small natural literal `let`s, `if`s
on a byte and object `cases`, under
the syntactic join environment `env`, whose join-free parts are bodies with the property `leaf`:

* `leaf`: a body with `leaf code`;
* `return x`, whose local has the representation of `returnType`;
* `jmp j ys`, to a join `j` of `env`;
* `jp j ps := b; k`, for a join variable `env` does not bind, whose parameter binding keeps
  `invariant` (`JumpPreserves`), with `b` certified at `env` and `k` at `env.insert`;
* `let x := lit; k` of an unboxed scalar literal whose evaluation keeps `invariant`
  (`LetPreserves`), with `k` certified;
* `cases` on a local of type `UInt8` that the emitter lowers to a C `if`, whose arms emit no join
  point and are certified;
* `let x := n; k` of a natural literal `n` below `UInt32.size` with an object-represented
  destination whose evaluation keeps `invariant`, with `k` certified;
* `let x := v; k` with `letStep` (a step the caller simulates, `stepRecursive`), whose
  evaluation keeps `invariant`, with `k` certified. The checked route takes no such step
  (`letStep := fun _ => False`); `JoinLetStep` (`Jump/Steps.lean`) gives the box and
  constructor steps;
* `inc[persistent] x; k`, whose source step keeps the state and emits no statement, with `k`
  certified;
* `cases` on a local with an object type in the emitter context that holds a constructor value
  (`ObjectTagDiscriminant`) in every state with `invariant`, whose arms emit no join point and
  are certified. No local does at the trivial invariant (`ObjectTagDiscriminant.not_forall`).

`JoinBodyReady.framedUnder` is the simulation of every such body, by one induction: under the
join bodies of `env` at the execution continuation (`FramedJoinBodies`), every certified body has
the framed simulation `FramedLocatedRecursiveUnder` under every source join environment that
extends `env`, at every execution continuation and every Clight tail, given the simulation of
the `leaf` bodies at every continuation, tail, source join environment and result, and the
facts of the function that the steps take (the jump environment `JumpStructuralEnvironment`,
the complete-program environments, the `lean_box` and `lean_unsigned_to_nat` headers, the
literal refinement and the object `cases` step `ObjectCasesSimulated`, an instance argument that
holds at the trivial invariant, `Jump/ObjTag.lean`). The join
bodies of each join are built at its declaration (`FramedJoinBodies.insert`), from the
simulation of its body at the environment before it, so no statement assumes the simulation it
proves. At the empty join environment (`FramedJoinBodies.empty`), its conclusion gives the form
that `LocatedRoot.body_of_framedLocatedRecursiveOnAt` takes, under every source join environment
and result (`FramedLocatedRecursiveUnder.recursiveOnAt_of_empty`). For a body that declares a list
of joins before the rest, with no leaf, `JoinBodyReady.framedUnder_joinPoints` is the simulation
of the rest under the environment of those joins.

Claim level (1), for every program and every body: each statement is a framed generated-body
simulation of LCNF by Clight. Nothing here states that executions return or terminate.
-/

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

/--
`JoinBodyReady invariant primitives directContext returnType leaf letStep env code` certifies
that the framed steps of join points (`FramedLocatedRecursiveUnder.joinPoint_of_body`), jumps
(`FramedLocatedRecursiveUnder.jump`), returns (`LocatedRecursiveWith.returnLocal`), scalar
literal `let`s (`FramedLocatedRecursiveUnder.scalarLiteralLet`), `if`s on a byte
(`FramedLocatedRecursiveUnder.scalarIf`), small natural literal `let`s
(`FramedLocatedRecursiveUnder.naturalLet`) and object `cases` (`ObjectCasesSimulated`) cover
`code` under the syntactic join environment `env`, down to bodies with `leaf`, and the `let`s
with `letStep` whose step the caller simulates.
-/
inductive JoinBodyReady (invariant : Runtime.State → Prop) (primitives : Runtime.Primitives)
    (directContext : Direct.Context) (returnType : Expr) (leaf : Code .impure → Prop)
    (letStep : LetDecl .impure → Prop) : JoinEnv → Code .impure → Prop where
  | leaf {env : JoinEnv} {code : Code .impure} (ready : leaf code) :
      JoinBodyReady invariant primitives directContext returnType leaf letStep env code
  | return {env : JoinEnv} (fvarId : FVarId)
      (returned : ReturnTypeReadiness.ReturnReady directContext returnType fvarId) :
      JoinBodyReady invariant primitives directContext returnType leaf letStep env (.return fvarId)
  | jmp {env : JoinEnv} {fvarId : FVarId} {declaration : FunDecl .impure}
      (arguments : Array (Arg .impure)) (declared : env fvarId = some declaration) :
      JoinBodyReady invariant primitives directContext returnType leaf letStep env
        (.jmp fvarId arguments)
  | jp {env : JoinEnv} {declaration : FunDecl .impure} {next : Code .impure}
      (fresh : env declaration.fvarId = none)
      (preserves : JumpPreserves invariant primitives declaration)
      (body : JoinBodyReady invariant primitives directContext returnType leaf letStep env
        declaration.value)
      (nextReady : JoinBodyReady invariant primitives directContext returnType leaf letStep
        (env.insert declaration) next) :
      JoinBodyReady invariant primitives directContext returnType leaf letStep env
        (.jp declaration next)
  | scalarLiteralLet {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure}
      {literal : LitValue} (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (preserves : LetPreserves invariant primitives declaration)
      (nextReady :
        JoinBodyReady invariant primitives directContext returnType leaf letStep env next) :
      JoinBodyReady invariant primitives directContext returnType leaf letStep env
        (.let declaration next)
  | scalarIf {env : JoinEnv} {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsJoins : ∀ alt ∈ alternatives, Direct.emitJoinPoints directContext alt.getCode = .ok [])
      (armsReady : ∀ alt ∈ alternatives,
        JoinBodyReady invariant primitives directContext returnType leaf letStep env alt.getCode) :
      JoinBodyReady invariant primitives directContext returnType leaf letStep env
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | naturalLet {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure}
      {literal : Nat} (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (preserves : LetPreserves invariant primitives declaration)
      (nextReady :
        JoinBodyReady invariant primitives directContext returnType leaf letStep env next) :
      JoinBodyReady invariant primitives directContext returnType leaf letStep env
        (.let declaration next)
  | stepLet {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure}
      (step : letStep declaration)
      (preserves : LetPreserves invariant primitives declaration)
      (nextReady : JoinBodyReady invariant primitives directContext returnType leaf letStep env
        next) :
      JoinBodyReady invariant primitives directContext returnType leaf letStep env
        (.let declaration next)
  | persistentInc {env : JoinEnv} {objectId : FVarId} {count : Nat} {check : Bool}
      {next : Code .impure}
      (nextReady : JoinBodyReady invariant primitives directContext returnType leaf letStep env
        next) :
      JoinBodyReady invariant primitives directContext returnType leaf letStep env
        (.inc objectId count check true next)
  | objectCases {env : JoinEnv} {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)} {discriminantType : Expr}
      (discriminantLookup : directContext.localType discriminant = some discriminantType)
      (objectType : Direct.isObjectType discriminantType = true)
      (discriminantShape :
        ∀ (sourceState : Runtime.State) (value : Runtime.Value), invariant sourceState →
          sourceState.read discriminant = some value → ObjectTagDiscriminant sourceState value)
      (armsJoins : ∀ alt ∈ alternatives, Direct.emitJoinPoints directContext alt.getCode = .ok [])
      (armsReady : ∀ alt ∈ alternatives,
        JoinBodyReady invariant primitives directContext returnType leaf letStep env alt.getCode) :
      JoinBodyReady invariant primitives directContext returnType leaf letStep env
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))

/-- Persistent increments keep the source state and emit no statement, at every lexical root
and every list of entry premises. -/
theorem LocatedRecursiveWith.persistentIncAt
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
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail root entryPremises) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.inc objectId count check true next) clightTail root entryPremises :=
  LocatedRecursiveWith.introWith fun premises located held typed holds extension preserved execution => by
    obtain ⟨value, laterState, valueRead, step, nextExecution⟩ :=
      (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
    obtain rfl := CertiLean.Runtime.model_persistent_increment_state_eq primitives step
    obtain ⟨child⟩ := nextRecursive.elimWith premises
      (located.afterPersistent (.inl ⟨objectId, count, check, rfl⟩)) held typed holds extension
      preserved nextExecution
    exact ⟨child.persistentIncrement valueRead step⟩


namespace JoinBodyReady

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {functionDeclaration : Decl .impure}
  {invariant : Runtime.State → Prop} {program : CheckedProgram}
  {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {root : Option LexicalRoot} {leaf : Code .impure → Prop}
  {letStep : LetDecl .impure → Prop}

/--
**The framed simulation of every body with join points and jumps.** Under the join bodies of
`env` at `executionContinuation` (`bodies`), a body certified by `JoinBodyReady … leaf env` has
the framed simulation under every source join environment that extends `env`, followed by every
Clight tail `clightTail`, when every `leaf` body has the framed simulation at every execution
continuation, tail, source join environment and result (`leafRecursive`). By induction on the
certificate: a join declaration extends the join bodies by its body, simulated at `env`
(`FramedLocatedRecursiveUnder.joinPoint_of_body`), a jump selects a join of `env`
(`FramedLocatedRecursiveUnder.jump`), the arms of an `if` run under a continuation with the
same call continuation (`FramedJoinBodies.of_callContinuation_eq`), and a small natural literal
`let` calls the `lean_unsigned_to_nat` of `literalHeader`. A `let` with `letStep` is simulated
by `stepRecursive`, from the simulation of its continuation under the same join environment, and
an object `cases` by the instance `ObjectCasesSimulated`, from the simulations of its arms under
the continuations with the same call continuation. Claim level (1), for every program and body.
-/
theorem framedUnder
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    [casesSimulated :
      ObjectCasesSimulated invariant program runtime primitives projectionIds directContext
        lowered functionContinuation targetLocals rootAllocation reserved rootMemory returnType
        root]
    (leafRecursive :
      ∀ ⦃code : Code .impure⦄, leaf code →
        ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄ (sourceJoins : JoinEnv)
          (sourceResult : ExecResult (Runtime.model primitives)),
          FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
            directContext lowered functionContinuation executionContinuation targetLocals
            rootAllocation reserved rootMemory returnType sourceJoins sourceResult code
            clightTail root)
    (stepRecursive :
      ∀ ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves invariant primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
            directContext lowered functionContinuation executionContinuation targetLocals
            rootAllocation reserved rootMemory returnType env next clightTail root →
          FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
            directContext lowered functionContinuation executionContinuation targetLocals
            rootAllocation reserved rootMemory returnType env (.let declaration next) clightTail
            root)
    {env : JoinEnv} {code : Code .impure}
    (ready : JoinBodyReady invariant primitives directContext returnType leaf letStep env code)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    (bodies :
      FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType env root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType env code clightTail root := by
  induction ready generalizing executionContinuation clightTail with
  | leaf ready =>
      exact FramedLocatedRecursiveUnder.of_forall fun sourceJoins sourceResult =>
        leafRecursive ready sourceJoins sourceResult
  | «return» fvarId returned =>
      exact FramedLocatedRecursiveUnder.of_forall fun _ _ =>
        LocatedRecursiveWith.returnLocal
          (frame := some ⟨reserved, rootMemory, returnType⟩) returned
  | jmp arguments declared =>
      exact FramedLocatedRecursiveUnder.jump argumentsEnvironment header structural declared
        bodies
  | jp fresh preserves _ _ bodyRecursive nextRecursive =>
      exact FramedLocatedRecursiveUnder.joinPoint_of_body fresh bodies preserves
        (fun _ same _ _ _ _ _ => bodyRecursive (bodies.of_callContinuation_eq same))
        nextRecursive
  | scalarLiteralLet valueShape scalarLiteral preserves _ nextRecursive =>
      exact FramedLocatedRecursiveUnder.scalarLiteralLet literalEnvironment literalRefinement
        valueShape scalarLiteral preserves (nextRecursive bodies)
  | scalarIf discriminantType route armsJoins _ armsRecursive =>
      exact FramedLocatedRecursiveUnder.scalarIf compatibility discriminantType route armsJoins
        fun alt member => armsRecursive alt member
          (bodies.of_callContinuation_eq
            (ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
              executionContinuation))
  | naturalLet valueShape range objectType preserves _ nextRecursive =>
      exact FramedLocatedRecursiveUnder.naturalLet argumentsEnvironment literalHeader
        literalRefinement valueShape range objectType preserves (nextRecursive bodies)
  | stepLet step preserves _ nextRecursive =>
      exact stepRecursive step preserves (nextRecursive bodies)
  | persistentInc _ nextRecursive =>
      exact fun _ sourceExtends sourceResult => LocatedRecursiveWith.persistentIncAt
        (nextRecursive bodies sourceExtends sourceResult)
  | objectCases discriminantLookup objectType discriminantShape armsJoins _ armsRecursive =>
      exact casesSimulated.simulate discriminantLookup objectType discriminantShape armsJoins
        fun alt member _ armCall => armsRecursive alt member (bodies.of_callContinuation_eq armCall)

/--
**The framed simulation of the body after a list of join declarations.** Under the join bodies
of `env` at `executionContinuation` (`bodies`), if `JoinBodyReady … (fun _ => False) letStep env`
certifies the body `joins.foldr .jp code` that declares the joins `joins` in order before `code`,
then `code` has the framed simulation under every source join environment that extends
`joins.foldl JoinEnv.insert env`, followed by every Clight tail `clightTail`. By induction on
`joins`: each declaration is certified by `JoinBodyReady.jp`, and the join bodies grow by its body
(`FramedJoinBodies.insert`), simulated at the environment before it by
`JoinBodyReady.framedUnder`. With `LocatedRecursiveWith.joinPoints`, a step of the caller that
runs between the declarations and `code` (as once reads do) is simulated in that environment.
Claim level (1), for every program and body.
-/
theorem framedUnder_joinPoints
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    [casesSimulated :
      ObjectCasesSimulated invariant program runtime primitives projectionIds directContext
        lowered functionContinuation targetLocals rootAllocation reserved rootMemory returnType
        root]
    (stepRecursive :
      ∀ ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves invariant primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
            directContext lowered functionContinuation executionContinuation targetLocals
            rootAllocation reserved rootMemory returnType env next clightTail root →
          FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
            directContext lowered functionContinuation executionContinuation targetLocals
            rootAllocation reserved rootMemory returnType env (.let declaration next) clightTail
            root)
    {code : Code .impure}
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement} :
    ∀ {joins : List (FunDecl .impure)} {env : JoinEnv},
      JoinBodyReady invariant primitives directContext returnType (fun _ => False) letStep env
          (joins.foldr .jp code) →
        FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
            functionContinuation executionContinuation targetLocals rootAllocation reserved
            rootMemory returnType env root →
          FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
            directContext lowered functionContinuation executionContinuation targetLocals
            rootAllocation reserved rootMemory returnType (joins.foldl JoinEnv.insert env) code
            clightTail root
  | [], _, ready, bodies =>
      ready.framedUnder argumentsEnvironment header literalHeader structural compatibility
        literalEnvironment literalRefinement (fun _ impossible => impossible.elim) stepRecursive
        bodies
  | _ :: _, _, .leaf impossible, _ => impossible.elim
  | declaration :: joins, env, .jp fresh preserves body nextReady, bodies =>
      framedUnder_joinPoints argumentsEnvironment header literalHeader structural compatibility
        literalEnvironment literalRefinement stepRecursive (joins := joins)
        (env := env.insert declaration) nextReady
        (FramedJoinBodies.insert fresh bodies preserves fun _ same _ _ _ _ _ =>
          body.framedUnder argumentsEnvironment header literalHeader structural compatibility
            literalEnvironment literalRefinement (fun _ impossible => impossible.elim)
            stepRecursive (bodies.of_callContinuation_eq same))

end JoinBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime
