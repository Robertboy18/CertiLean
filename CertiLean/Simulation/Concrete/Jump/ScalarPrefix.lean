/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedValidate
public import CertiLean.Simulation.Concrete.Data.ScalarProjLet
public import CertiLean.Simulation.Concrete.Jump.Check
public import CertiLean.Simulation.Concrete.Jump.Premised

/-!
# Spine prefixes of join declarations and scalar field reads

A body that tests several scalar fields of a constructor object often declares its join points and
reads the fields on the spine, before its first branch: `jp` declarations and `let`s of the form
`let y := sproj[n, k] x` and `let y := uproj[i] x`, then the rest of the body.

* `ScalarPrefix invariant primitives joinReady sourceJoins code restJoins rest`: `code`, entered
  under the join environment `sourceJoins`, is `rest` after such a prefix; `restJoins` is
  `sourceJoins` with the join declarations of the prefix, every join declaration has `joinReady` at
  the environment before it, and every field read of the prefix is typed, aligned and in range and
  keeps `invariant`.
* `ScalarPrefix.recursive`: such a prefix extends a simulation `LocatedRecursiveWith` of `rest`
  under `restJoins` to `code` under `sourceJoins`, at every root frame, result relation, Clight
  tail, lexical root and list of entry premises that contains `ScalarHeapReady` and survives the
  `let` assignments (`KeepsLetAssign`): `LocatedRecursiveWith.joinPoint` at the join declarations
  and `LocatedRecursiveWith.letCall` with `LocatedEntryRelation.scalarProjectionLetSimulation` or
  `LocatedEntryRelation.usizeProjectionLetSimulation` at the field reads.
* `ScalarPrefix.framedJoinBodies`: along such a prefix the join bodies `FramedJoinBodies` grow from
  those of `sourceJoins` to those of `restJoins` (`FramedJoinBodies.insert` at each join
  declaration), when `joinReady` gives each join body's framed simulation.
* `ScalarPrefix.restFramedUnder`: when `joinReady` is the readiness of `JoinBodyReady.jp` (a fresh
  join, kept invariant and a body certified by `JoinBodyReady` at the environment before it) and
  `rest` is certified by `JoinBodyReady` at `restJoins`, `rest` has the framed simulation under
  every source join environment that extends `restJoins` (`JoinBodyReady.framedUnder`), with no
  entry premise, for `ScalarPrefix.recursive` after `LocatedRecursiveWith.append_entryPremises`.
* `ScalarPrefix.readyRecursive`: the two together, so such a prefix before such a rest has the
  framed simulation under every list of entry premises with `ScalarHeapReady` that survives the
  `let` assignments.
* `ScalarPrefix.check`: a Boolean function that the kernel evaluates, which accepts a body that
  `JoinBodyReady.check` accepts, or a join declaration whose variable is fresh and whose body
  `JoinBodyReady.check` accepts, or a field read with the side conditions of the prefix
  (`ScalarPrefix.readCheck`), before a body it accepts. `ScalarPrefix.check_sound` gives the
  prefix at the trivial invariant, with the readiness of `JoinBodyReady.jp`, and the
  `JoinBodyReady` certificate of the rest, the hypotheses `spine` and `restReady` of
  `ScalarPrefix.readyRecursive`.
* `ScalarPrefix.recursive_of_check`: a body that `ScalarPrefix.check` accepts under no join
  declaration has the simulation `LocatedRecursiveWith` at the empty join environment under every
  such list of entry premises, as `JoinBodyReady.framedOn_of_check` for `JoinBodyReady.check`.
* `JoinedCallee.scalarPrefixCallRun`: the internal call of a callee whose body
  `ScalarPrefix.check` accepts is a `ReadyCallRun` at `ScalarHeapReady`
  (`JoinedCallee.scalarHeapCallRun`).

They hold for every program, body and prefix.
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
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
`ScalarPrefix invariant primitives joinReady sourceJoins code restJoins rest`: the body `code`,
entered under the join environment `sourceJoins`, is `rest` after a prefix of join declarations,
each with `joinReady` at the join environment before it, and field reads:
`let y := sproj[n, k] x` at a scalar field type whose width divides `k`, with `8 * n + k < 2 ^ 32`,
and `let y := uproj[i] x` at the type `usize`, with `i < 2 ^ 31`, each keeping `invariant`
(`LetPreserves`). `restJoins` is `sourceJoins` with the join declarations of the prefix.
-/
inductive ScalarPrefix (invariant : Runtime.State → Prop) (primitives : Runtime.Primitives)
    (joinReady : JoinEnv → FunDecl .impure → Prop) :
    JoinEnv → Code .impure → JoinEnv → Code .impure → Prop where
  /-- The empty prefix. -/
  | done {sourceJoins : JoinEnv} {code : Code .impure} :
      ScalarPrefix invariant primitives joinReady sourceJoins code sourceJoins code
  /-- A join declaration with `joinReady` before a prefix entered under the environment that
  contains it. -/
  | joinPoint {sourceJoins restJoins : JoinEnv} {declaration : FunDecl .impure}
      {next rest : Code .impure} :
      joinReady sourceJoins declaration →
      ScalarPrefix invariant primitives joinReady (sourceJoins.insert declaration) next restJoins
        rest →
      ScalarPrefix invariant primitives joinReady sourceJoins (.jp declaration next) restJoins rest
  /-- A scalar field read before a prefix. -/
  | scalarProjection {sourceJoins restJoins : JoinEnv} {declaration : LetDecl .impure}
      {next rest : Code .impure} {wordIndex offset : Nat} {objectId : FVarId}
      (fieldType : ScalarFieldType) :
      declaration.value = .sproj wordIndex offset objectId →
      fieldType.supported.expr = declaration.type →
      offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0 →
      8 * wordIndex + offset < UInt32.size →
      LetPreserves invariant primitives declaration →
      ScalarPrefix invariant primitives joinReady sourceJoins next restJoins rest →
      ScalarPrefix invariant primitives joinReady sourceJoins (.let declaration next) restJoins rest
  /-- A `size_t` field read before a prefix. -/
  | usizeProjection {sourceJoins restJoins : JoinEnv} {declaration : LetDecl .impure}
      {next rest : Code .impure} {index : Nat} {objectId : FVarId} :
      declaration.value = .uproj index objectId →
      SupportedType.usize.expr = declaration.type →
      index < 2 ^ 31 →
      LetPreserves invariant primitives declaration →
      ScalarPrefix invariant primitives joinReady sourceJoins next restJoins rest →
      ScalarPrefix invariant primitives joinReady sourceJoins (.let declaration next) restJoins rest

/--
**A spine prefix of join declarations and field reads.** A prefix `ScalarPrefix` from `code` under
`sourceJoins` to `rest` under `restJoins` extends a simulation `LocatedRecursiveWith` of `rest`
under `restJoins` to `code` under `sourceJoins`, at the root frame of `reserved`, `rootMemory` and
`returnType`, the invariant `invariant`, every result relation, execution continuation, Clight tail
`clightTail`, lexical root `root` and list of entry premises `premises`, at little-endian
primitives (`littleEndian`) and the projection identifiers of the generated-main inline header,
when `ScalarHeapReady` is one of the premises (`scalarReady`) and every premise survives the `let`
assignments (`keeps`). The join declarations are `LocatedRecursiveWith.joinPoint`; the field reads
are `LocatedRecursiveWith.letCall` with `LocatedEntryRelation.scalarProjectionLetSimulation` and
`LocatedEntryRelation.usizeProjectionLetSimulation`. `certificate` gives the generated-main
definitions of the program, `getters` its scalar getters and `composites_eq` its composite
environment; `functionNames` the function's emitted names, and `compatibility` the LP64 literal
target of the direct context.
-/
theorem ScalarPrefix.recursive
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {invariant : Runtime.State → Prop} {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins restJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {joinReady : JoinEnv → FunDecl .impure → Prop} {code rest : Code .impure}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (littleEndian : primitives.byteOrder = .little)
    (scalarReady : ScalarHeapReady ∈ premises)
    (keeps : ∀ premise ∈ premises, KeepsLetAssign premise)
    (spine : ScalarPrefix invariant primitives joinReady sourceJoins code restJoins rest)
    (restRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
        runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation restJoins
        sourceResult resultRelation rest clightTail root (entryPremises := premises)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root (entryPremises := premises) := by
  induction spine with
  | done => exact restRecursive
  | joinPoint _ _ nextRecursive =>
      exact LocatedRecursiveWith.joinPoint (nextRecursive restRecursive)
  | scalarProjection _ valueShape typed aligned fit preserves _ nextRecursive =>
      exact LocatedRecursiveWith.letCall scalarReady keeps preserves
        (fun located => LocatedEntryRelation.scalarProjectionLetSimulation certificate
          composites_eq getters functionNames compatibility valueShape typed aligned fit
          littleEndian located)
        (nextRecursive restRecursive)
  | usizeProjection valueShape typed bound preserves _ nextRecursive =>
      exact LocatedRecursiveWith.letCall scalarReady keeps preserves
        (fun located => LocatedEntryRelation.usizeProjectionLetSimulation certificate
          composites_eq getters functionNames compatibility valueShape typed bound located)
        (nextRecursive restRecursive)

/--
**The join bodies along a spine prefix.** Along a prefix `ScalarPrefix … joinReady` from `code`
under `sourceJoins` to `rest` under `restJoins`, the join bodies `FramedJoinBodies` at
`continuation` of `sourceJoins` (`bodies`) grow to those of `restJoins`, when every join
declaration with `joinReady` at an environment `env` whose join bodies hold is fresh in `env`, keeps
`invariant` when its parameters are bound, and has its body's framed simulation under `env`
(`bodyRecursive`): `FramedJoinBodies.insert` at each join declaration. The field reads leave the
join environment unchanged. Compiler IR → C refinement, for every program, body and prefix.
-/
theorem ScalarPrefix.framedJoinBodies
    {invariant : Runtime.State → Prop} {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives} {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {root : Option LexicalRoot}
    {joinReady : JoinEnv → FunDecl .impure → Prop}
    {sourceJoins restJoins : JoinEnv} {code rest : Code .impure}
    (bodyRecursive :
      ∀ ⦃env : JoinEnv⦄ ⦃declaration : FunDecl .impure⦄, joinReady env declaration →
        FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
            functionContinuation continuation targetLocals rootAllocation reserved rootMemory
            returnType env root →
          env declaration.fvarId = none ∧ JumpPreserves invariant primitives declaration ∧
            ∀ ⦃bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
              bodyContinuation.callContinuation = continuation.callContinuation →
                ∀ {surfaceBody : Surface.Statement}
                  {bodyInitialState bodyFinalState : ToClight.State}
                  {clightBodies : List Clight.Statement}
                  (bodyLowering :
                    SingletonEmittedCodeLowering directContext
                      LP64ClightContext.context declaration.value surfaceBody
                      bodyInitialState bodyFinalState clightBodies),
                  FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
                    directContext lowered functionContinuation bodyContinuation targetLocals
                    rootAllocation reserved rootMemory returnType env declaration.value
                    bodyLowering.lowering.clightJoins root)
    (spine : ScalarPrefix invariant primitives joinReady sourceJoins code restJoins rest)
    (bodies :
      FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
        functionContinuation continuation targetLocals rootAllocation reserved rootMemory
        returnType sourceJoins root) :
    FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
      functionContinuation continuation targetLocals rootAllocation reserved rootMemory
      returnType restJoins root := by
  induction spine with
  | done => exact bodies
  | joinPoint ready _ nextBodies =>
      obtain ⟨fresh, preserves, body⟩ := bodyRecursive ready bodies
      exact nextBodies (FramedJoinBodies.insert fresh bodies preserves body)
  | scalarProjection _ _ _ _ _ _ _ nextBodies => exact nextBodies bodies
  | usizeProjection _ _ _ _ _ nextBodies => exact nextBodies bodies

/--
**The rest of a spine prefix of certified joins.** Let every join declaration of a prefix
`ScalarPrefix` from `code` under `sourceJoins` to `rest` under `restJoins` be fresh, keep
`invariant` when its parameters are bound and have a body certified by
`JoinBodyReady … leaf letStep` at the environment before it (the readiness of `JoinBodyReady.jp`),
and let `rest` be certified at `restJoins` (`restReady`). Under the join bodies of `sourceJoins` at
`executionContinuation` (`bodies`), `rest` has the framed simulation under every source join
environment that extends `restJoins`, followed by every Clight tail `clightTail`: the join bodies
grow along the prefix (`ScalarPrefix.framedJoinBodies`, each body simulated by
`JoinBodyReady.framedUnder` under the join bodies before it), and `JoinBodyReady.framedUnder` gives
`rest`. The arguments from `argumentsEnvironment` to `stepRecursive` are those of
`JoinBodyReady.framedUnder`. Compiler IR → C refinement, for every program, body and prefix.
-/
theorem ScalarPrefix.restFramedUnder
    {moduleName : Name} {declarationNames : Array Name} {output : String}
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
    {sourceJoins restJoins : JoinEnv} {code rest : Code .impure}
    (spine :
      ScalarPrefix invariant primitives
        (fun env declaration => env declaration.fvarId = none ∧
          JumpPreserves invariant primitives declaration ∧
          JoinBodyReady invariant primitives directContext returnType leaf letStep env
            declaration.value)
        sourceJoins code restJoins rest)
    (restReady :
      JoinBodyReady invariant primitives directContext returnType leaf letStep restJoins rest)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    (bodies :
      FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType restJoins rest clightTail root :=
  restReady.framedUnder argumentsEnvironment header literalHeader structural compatibility
    literalEnvironment literalRefinement leafRecursive stepRecursive
    (spine.framedJoinBodies
      (fun _ _ ready earlier =>
        ⟨ready.1, ready.2.1, fun _ same _ _ _ _ _ =>
          ready.2.2.framedUnder argumentsEnvironment header literalHeader structural
            compatibility literalEnvironment literalRefinement leafRecursive stepRecursive
            (earlier.of_callContinuation_eq same)⟩)
      bodies)

/--
**A spine prefix of certified joins and field reads before a certified rest.** Let `code` under
`sourceJoins` be `rest` under `restJoins` after a prefix `ScalarPrefix` whose join declarations
have the readiness of `JoinBodyReady.jp` (`spine`), and let `rest` be certified by
`JoinBodyReady … leaf letStep` at `restJoins` (`restReady`). Under the join bodies of
`sourceJoins` at `executionContinuation` (`bodies`), `code` has the simulation
`LocatedRecursiveWith` at the root frame of `reserved`, `rootMemory` and `returnType`, the
invariant, the framed result relation, every source result `sourceResult` and Clight tail
`clightTail`, under every list of entry premises `premises` that contains `ScalarHeapReady`
(`scalarReady`) and survives the `let` assignments (`keeps`): `ScalarPrefix.restFramedUnder`
simulates `rest` at `restJoins` with no entry premise, `LocatedRecursiveWith.append_entryPremises`
adds `premises`, and `ScalarPrefix.recursive` steps the prefix. The arguments are those of
`ScalarPrefix.recursive` and `JoinBodyReady.framedUnder`, at the projection identifiers of the
generated-main inline header. Compiler IR → C refinement, for every program, body and prefix.
-/
theorem ScalarPrefix.readyRecursive
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    {invariant : Runtime.State → Prop} {program : CheckedProgram}
    {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {root : Option LexicalRoot} {leaf : Code .impure → Prop}
    {letStep : LetDecl .impure → Prop}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    (scalarReady : ScalarHeapReady ∈ premises)
    (keeps : ∀ premise ∈ premises, KeepsLetAssign premise)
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
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation root)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    [casesSimulated :
      ObjectCasesSimulated invariant program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation targetLocals rootAllocation reserved rootMemory returnType root]
    (leafRecursive :
      ∀ ⦃code : Code .impure⦄, leaf code →
        ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄ (sourceJoins : JoinEnv)
          (sourceResult : ExecResult (Runtime.model primitives)),
          FramedLocatedRecursiveOn invariant program runtime primitives
            Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
            functionContinuation executionContinuation targetLocals rootAllocation reserved
            rootMemory returnType sourceJoins sourceResult code clightTail root)
    (stepRecursive :
      ∀ ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves invariant primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder invariant program runtime primitives
            Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
            functionContinuation executionContinuation targetLocals rootAllocation reserved
            rootMemory returnType env next clightTail root →
          FramedLocatedRecursiveUnder invariant program runtime primitives
            Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
            functionContinuation executionContinuation targetLocals rootAllocation reserved
            rootMemory returnType env (.let declaration next) clightTail root)
    {sourceJoins restJoins : JoinEnv} {code rest : Code .impure}
    (spine :
      ScalarPrefix invariant primitives
        (fun env declaration => env declaration.fvarId = none ∧
          JumpPreserves invariant primitives declaration ∧
          JoinBodyReady invariant primitives directContext returnType leaf letStep env
            declaration.value)
        sourceJoins code restJoins rest)
    (restReady :
      JoinBodyReady invariant primitives directContext returnType leaf letStep restJoins rest)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    (bodies :
      FramedJoinBodies invariant program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins root)
    (sourceResult : ExecResult (Runtime.model primitives)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelation program runtime primitives
          Program.GeneratedMainInlineHeader.identifiers.projection
          executionContinuation.callContinuation targetLocals rootAllocation))
      code clightTail root (entryPremises := premises) :=
  ScalarPrefix.recursive certificate composites_eq getters functionNames compatibility
    littleEndian scalarReady keeps spine
    ((ScalarPrefix.restFramedUnder argumentsEnvironment header literalHeader structural
        compatibility literalEnvironment literalRefinement leafRecursive stepRecursive spine
        restReady bodies (fun _ _ found => found) sourceResult).append_entryPremises premises)

/-- `ScalarPrefix.readCheck declaration`: the value of `declaration` is a `sproj[n, k] x` at a
scalar field type whose width divides `k`, with `8 * n + k < 2 ^ 32`, or a `uproj[i] x` at the
type `usize`, with `i < 2 ^ 31`: the side conditions of the field reads of `ScalarPrefix`. -/
def ScalarPrefix.readCheck (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .sproj wordIndex offset _ =>
      match scalarFieldTypeOf? declaration.type with
      | some fieldType =>
          decide (offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0) &&
            decide (8 * wordIndex + offset < UInt32.size)
      | none => false
  | .uproj index _ => isUSizeType declaration.type && decide (index < 2 ^ 31)
  | _ => false

/-- `ScalarPrefix.readCheck` is sound: a field read that passes it and keeps `invariant`, before a
prefix, is a prefix. -/
theorem ScalarPrefix.readCheck_sound {invariant : Runtime.State → Prop}
    {primitives : Runtime.Primitives} {joinReady : JoinEnv → FunDecl .impure → Prop}
    {sourceJoins restJoins : JoinEnv} {declaration : LetDecl .impure} {next rest : Code .impure}
    (checked : ScalarPrefix.readCheck declaration = true)
    (preserves : LetPreserves invariant primitives declaration)
    (nextPrefix : ScalarPrefix invariant primitives joinReady sourceJoins next restJoins rest) :
    ScalarPrefix invariant primitives joinReady sourceJoins (.let declaration next) restJoins
      rest := by
  unfold ScalarPrefix.readCheck at checked
  split at checked
  · rename_i wordIndex offset objectId valueShape
    split at checked
    · rename_i fieldType found
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
      exact .scalarProjection fieldType valueShape (scalarFieldTypeOf?_sound found) checked.1
        checked.2 preserves nextPrefix
    · cases checked
  · rename_i index objectId valueShape
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    exact .usizeProjection valueShape (isUSizeType_sound checked.1) checked.2 preserves nextPrefix
  · cases checked

/-- The Boolean check of a spine prefix under the join declarations `joins` (innermost first,
`JoinEnv.ofList`): a body that `JoinBodyReady.check` accepts (the empty prefix), a `jp` whose
variable no join of `joins` binds, whose body `JoinBodyReady.check` accepts under `joins`, before a
body checked under the extended joins, or a `let` that `ScalarPrefix.readCheck` accepts before a
checked body. -/
def ScalarPrefix.check (directContext : Direct.Context) (returnType : Expr)
    (leafCheck : Code .impure → Bool) (letCheck : LetDecl .impure → Bool)
    (joins : List (FunDecl .impure)) :
    Code .impure → Bool
  | .jp declaration next =>
      JoinBodyReady.check directContext returnType leafCheck letCheck joins
          (.jp declaration next) ||
        ((JoinEnv.ofList joins declaration.fvarId).isNone &&
          JoinBodyReady.check directContext returnType leafCheck letCheck joins
            declaration.value &&
          ScalarPrefix.check directContext returnType leafCheck letCheck (declaration :: joins)
            next)
  | .let declaration next =>
      JoinBodyReady.check directContext returnType leafCheck letCheck joins
          (.let declaration next) ||
        (ScalarPrefix.readCheck declaration &&
          ScalarPrefix.check directContext returnType leafCheck letCheck joins next)
  | code => JoinBodyReady.check directContext returnType leafCheck letCheck joins code

/-- **Soundness of `ScalarPrefix.check`.** A body that the check accepts under the join
declarations `joins` is, at the trivial invariant and every primitive set, a prefix `ScalarPrefix`
from the join environment of `joins` whose join declarations have the readiness of
`JoinBodyReady.jp`, before a rest certified by `JoinBodyReady … leaf letStep` at the extended
join environment, when every body that `leafCheck` accepts has `leaf` (`leafSound`) and every
`let` that `letCheck` accepts has `letStep` (`letSound`), as in `JoinBodyReady.check_sound`. -/
theorem ScalarPrefix.check_sound {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {leafCheck : Code .impure → Bool}
    {letCheck : LetDecl .impure → Bool} {leaf : Code .impure → Prop}
    {letStep : LetDecl .impure → Prop}
    (leafSound : ∀ code, leafCheck code = true → leaf code)
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration) :
    ∀ (joins : List (FunDecl .impure)) (code : Code .impure),
      ScalarPrefix.check directContext returnType leafCheck letCheck joins code = true →
        ∃ (restJoins : JoinEnv) (rest : Code .impure),
          ScalarPrefix (fun _ => True) primitives
              (fun env declaration => env declaration.fvarId = none ∧
                JumpPreserves (fun _ => True) primitives declaration ∧
                JoinBodyReady (fun _ => True) primitives directContext returnType leaf letStep
                  env declaration.value)
              (JoinEnv.ofList joins) code restJoins rest ∧
            JoinBodyReady (fun _ => True) primitives directContext returnType leaf letStep
              restJoins rest
  | joins, .jp declaration next, checked => by
      simp only [ScalarPrefix.check, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with whole | ⟨⟨fresh, body⟩, rest⟩
      · exact ⟨_, _, .done, JoinBodyReady.check_sound leafSound letSound joins _ whole⟩
      · obtain ⟨restJoins, restCode, spine, restReady⟩ :=
          ScalarPrefix.check_sound leafSound letSound (declaration :: joins) next rest
        exact ⟨restJoins, restCode,
          .joinPoint ⟨Option.isNone_iff_eq_none.mp fresh, jumpPreserves_true,
            JoinBodyReady.check_sound leafSound letSound joins _ body⟩ spine, restReady⟩
  | joins, .let declaration next, checked => by
      simp only [ScalarPrefix.check, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with whole | ⟨read, rest⟩
      · exact ⟨_, _, .done, JoinBodyReady.check_sound leafSound letSound joins _ whole⟩
      · obtain ⟨restJoins, restCode, spine, restReady⟩ :=
          ScalarPrefix.check_sound leafSound letSound joins next rest
        exact ⟨restJoins, restCode, ScalarPrefix.readCheck_sound read letPreserves_true spine,
          restReady⟩
  | joins, .return fvarId, checked =>
      ⟨_, _, .done, JoinBodyReady.check_sound leafSound letSound joins (.return fvarId) checked⟩
  | joins, .jmp fvarId arguments, checked =>
      ⟨_, _, .done,
        JoinBodyReady.check_sound leafSound letSound joins (.jmp fvarId arguments) checked⟩
  | joins, .cases cases, checked =>
      ⟨_, _, .done, JoinBodyReady.check_sound leafSound letSound joins (.cases cases) checked⟩
  | joins, .fun a1 a2 a3, checked =>
      ⟨_, _, .done,
        JoinBodyReady.check_sound leafSound letSound joins (.fun a1 a2 a3) checked⟩
  | joins, .unreach a1, checked =>
      ⟨_, _, .done,
        JoinBodyReady.check_sound leafSound letSound joins (.unreach a1) checked⟩
  | joins, .oset a1 a2 a3 a4 a5, checked =>
      ⟨_, _, .done,
        JoinBodyReady.check_sound leafSound letSound joins (.oset a1 a2 a3 a4 a5) checked⟩
  | joins, .uset a1 a2 a3 a4 a5, checked =>
      ⟨_, _, .done,
        JoinBodyReady.check_sound leafSound letSound joins (.uset a1 a2 a3 a4 a5) checked⟩
  | joins, .sset a1 a2 a3 a4 a5 a6 a7, checked =>
      ⟨_, _, .done,
        JoinBodyReady.check_sound leafSound letSound joins (.sset a1 a2 a3 a4 a5 a6 a7) checked⟩
  | joins, .setTag a1 a2 a3 a4, checked =>
      ⟨_, _, .done,
        JoinBodyReady.check_sound leafSound letSound joins (.setTag a1 a2 a3 a4) checked⟩
  | joins, .inc a1 a2 a3 a4 a5 a6, checked =>
      ⟨_, _, .done,
        JoinBodyReady.check_sound leafSound letSound joins (.inc a1 a2 a3 a4 a5 a6) checked⟩
  | joins, .dec a1 a2 a3 a4 a5 a6 a7, checked =>
      ⟨_, _, .done,
        JoinBodyReady.check_sound leafSound letSound joins (.dec a1 a2 a3 a4 a5 a6 a7) checked⟩
  | joins, .del a1 a2 a3, checked =>
      ⟨_, _, .done,
        JoinBodyReady.check_sound leafSound letSound joins (.del a1 a2 a3) checked⟩

section Checked

variable
  {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {functionDeclaration : Decl .impure}

/--
**The simulation of a body that `ScalarPrefix.check` accepts.** A body that `ScalarPrefix.check`
accepts under no join declaration, whose leaves (the bodies that `leafCheck` accepts, which have
`leaf`) have the framed simulation and whose `let` steps (the `let`s that `letCheck` accepts, which
have `letStep`) are simulated by `stepRecursive`, has the simulation `LocatedRecursiveWith` at the
empty join environment, the root frame of `reserved`, `rootMemory` and `returnType`, the trivial
invariant and the framed result relation, at every execution continuation, Clight tail, source
result and list of entry premises `premises` that contains `ScalarHeapReady` (`scalarReady`) and
survives the `let` assignments (`keeps`): `ScalarPrefix.readyRecursive` at
`ScalarPrefix.check_sound`, from the empty join bodies (`FramedJoinBodies.empty`). Claim level
(1), for every program and body.
-/
theorem ScalarPrefix.recursive_of_check
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    (scalarReady : ScalarHeapReady ∈ premises)
    (keeps : ∀ premise ∈ premises, KeepsLetAssign premise)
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
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation root)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {leafCheck : Code .impure → Bool} {leaf : Code .impure → Prop}
    (leafSound : ∀ code, leafCheck code = true → leaf code)
    {letCheck : LetDecl .impure → Bool} {letStep : LetDecl .impure → Prop}
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration)
    (leafRecursive :
      ∀ ⦃code : Code .impure⦄, leaf code →
        ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄ (sourceJoins : JoinEnv)
          (sourceResult : ExecResult (Runtime.model primitives)),
          FramedLocatedRecursiveOn (fun _ => True) program runtime primitives
            Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
            functionContinuation executionContinuation targetLocals rootAllocation reserved
            rootMemory returnType sourceJoins sourceResult code clightTail root)
    (stepRecursive :
      ∀ ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves (fun _ => True) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives
            Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
            functionContinuation executionContinuation targetLocals rootAllocation reserved
            rootMemory returnType env next clightTail root →
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives
            Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
            functionContinuation executionContinuation targetLocals rootAllocation reserved
            rootMemory returnType env (.let declaration next) clightTail root)
    {code : Code .impure}
    (checked : ScalarPrefix.check directContext returnType leafCheck letCheck [] code = true)
    (executionContinuation : ClightSemantics.Continuation (clightModel program runtime))
    (clightTail : List Clight.Statement) (sourceResult : ExecResult (Runtime.model primitives)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some fun _ => True) program
      runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      JoinEnv.empty sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelation program runtime primitives
          Program.GeneratedMainInlineHeader.identifiers.projection
          executionContinuation.callContinuation targetLocals rootAllocation))
      code clightTail root (entryPremises := premises) := by
  obtain ⟨restJoins, rest, spine, restReady⟩ :=
    ScalarPrefix.check_sound (primitives := primitives) leafSound letSound [] code checked
  exact ScalarPrefix.readyRecursive certificate composites_eq getters functionNames littleEndian
    scalarReady keeps argumentsEnvironment header literalHeader structural compatibility
    literalEnvironment literalRefinement leafRecursive stepRecursive spine restReady
    (executionContinuation := executionContinuation) (clightTail := clightTail)
    FramedJoinBodies.empty sourceResult

/--
**The internal call of a callee whose body `ScalarPrefix.check` accepts.** Let `callee` be a
callee whose body `callee.code` is accepted by `ScalarPrefix.check` under no join declaration at
its emitter context and result type (`checked`), with the program and header facts of
`ScalarPrefix.recursive_of_check` at its lowered function, the root `stop`, and the lexical root of
its parameters and body, and whose leaves and `let` steps have the framed simulation at every
entry locals, root world, `reserved` blocks and root memory (`leafRecursive`, `stepRecursive`).
When `bindParams` binds the parameters of `callee.declaration` to `arguments` in the frame
`Source.Model.enter state`, giving a source state typed by the body's context, and the body runs
from it to `result` in `bodyState`, the Clight function `callee.lowered.function` has a
`ReadyCallRun` at `ScalarHeapReady` from `state` to `Source.Model.leave state bodyState` with
`result`: `JoinedCallee.scalarHeapCallRun` at `ScalarPrefix.recursive_of_check` with the entry
premises `[ScalarHeapReady]`. Compiler IR → C refinement, for every callee and body.
-/
theorem JoinedCallee.scalarPrefixCallRun
    {program : CheckedProgram} {runtime : Runtime.Interface}
    (callee : JoinedCallee program runtime) {primitives : Runtime.Primitives}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration callee.directContext callee.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
        callee.lowered .stop (some ⟨callee.declaration.params.toList, callee.code⟩))
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {leafCheck : Code .impure → Bool} {leaf : Code .impure → Prop}
    (leafSound : ∀ code, leafCheck code = true → leaf code)
    {letCheck : LetDecl .impure → Bool} {letStep : LetDecl .impure → Prop}
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration)
    (leafRecursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        ⦃code : Code .impure⦄, leaf code →
        ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄ (sourceJoins : JoinEnv)
          (sourceResult : ExecResult (Runtime.model primitives)),
          FramedLocatedRecursiveOn (fun _ => True) program runtime primitives
            Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
            callee.lowered .stop executionContinuation entryLocals rootAllocation reserved
            rootMemory callee.declaration.type sourceJoins sourceResult code clightTail
            (some ⟨callee.declaration.params.toList, callee.code⟩))
    (stepRecursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves (fun _ => True) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives
            Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
            callee.lowered .stop executionContinuation entryLocals rootAllocation reserved
            rootMemory callee.declaration.type env next clightTail
            (some ⟨callee.declaration.params.toList, callee.code⟩) →
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives
            Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
            callee.lowered .stop executionContinuation entryLocals rootAllocation reserved
            rootMemory callee.declaration.type env (.let declaration next) clightTail
            (some ⟨callee.declaration.params.toList, callee.code⟩))
    (checked :
      ScalarPrefix.check callee.directContext callee.declaration.type leafCheck letCheck []
        callee.code = true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ReadyCallRun program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      ScalarHeapReady callee.lowered.function (GeneratedValueType · callee.declaration.type)
      arguments state (Source.Model.leave state bodyState) result :=
  callee.scalarHeapCallRun (invariant := fun _ => True)
    (fun entryLocals rootAllocation reserved rootMemory clightTail =>
      ScalarPrefix.recursive_of_check certificate composites_eq getters functionNames
        littleEndian (List.mem_singleton.mpr rfl)
        (fun _ member => by
          rcases List.mem_singleton.mp member with rfl
          exact ScalarHeapReady.keepsLetAssign)
        argumentsEnvironment header literalHeader structural compatibility literalEnvironment
        literalRefinement leafSound letSound
        (leafRecursive entryLocals rootAllocation reserved rootMemory)
        (stepRecursive entryLocals rootAllocation reserved rootMemory) checked .stop clightTail
        _)
    bound typed trivial execution

end Checked

end CertiLean.CompCert.V318.Concrete.Runtime
