/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Jump.Framed

/-!
# Join bodies under every join environment that extends a syntactic one

The framed `jmp` step `JumpStructuralEnvironment.framedJumpRecursiveOnAt` (`Jump/Framed.lean`)
takes, for a jump under the source join environment `sourceJoins`, a framed simulation of the
selected join body under the same `sourceJoins` (its hypothesis `bodyRecursive`). A join body
that jumps takes the same of the bodies it jumps to, so `bodyRecursive` cannot be discharged by
the jump step itself. This module replaces it by an invariant built join by join along the join
declarations, at a syntactic join environment `env`:

* `JoinEnv.Extends sourceJoins env`: `sourceJoins` maps every join of `env` to its declaration
  in `env`. `JoinEnv.Extends.insert` extends both environments by one declaration, and
  `JoinEnv.Extends.insert_of_fresh` says that inserting a declaration whose variable `env` does
  not bind extends `env`;
* `FramedLocatedRecursiveUnder … env code clightTail root`: the framed recursion
  `FramedLocatedRecursiveOn` of `code` under every source join environment that extends `env`,
  for every source result. At `JoinEnv.empty` it is the framed recursion under every source join
  environment (`FramedLocatedRecursiveUnder.recursiveOnAt_of_empty`);
* `FramedJoinBodies … continuation env root`: every join of `env` keeps `invariant` when its
  parameters are bound, and its body has `FramedLocatedRecursiveUnder` at `env` under every
  continuation with the call continuation of `continuation`, followed by the lowered join points
  of every emitted lowering of the body. It holds at `JoinEnv.empty` (`FramedJoinBodies.empty`),
  and `FramedJoinBodies.insert` adds one declaration whose variable `env` does not bind, from the
  simulation of its body at `env` alone. No statement assumes the simulation it proves;
* `FramedLocatedRecursiveUnder.jump`: the `jmp` step to a join of `env`, from `FramedJoinBodies`
  at `env` (`framedJumpRecursiveOnAt`);
* `FramedLocatedRecursiveUnder.joinPoint` and `FramedLocatedRecursiveUnder.joinPoint_of_body`:
  the `jp` step; in the second, the code after a declaration whose variable `env` does not bind
  may use `FramedJoinBodies` at the extended environment;
* `FramedLocatedRecursiveUnder.scalarIf` and `scalarLiteralLet`: the steps of `Jump/Framed.lean`
  under every source join environment that extends `env`, `naturalLet` the same of the
  small-natural step `LocatedRecursiveWith.naturalLet`, `boxLet` of the `box` step
  `LocatedEntryRelation.boxLetFramedRecursive` and `constructorLet` of the constructor step
  `LocatedEntryRelation.referenceConstructorLetFramedRecursive`.
* the exact body certificate of a function body from `FramedLocatedRecursiveUnder` is
  `LocatedRoot.body_of_framedLocatedRecursiveOnAt` at `JoinEnv.Extends.empty`.

Compiler IR → C refinement: every statement here is a framed generated-body simulation of LCNF by Clight
(`FramedLocatedRecursiveOn`), the operational refinement of `Jump/Framed.lean`. Nothing here
states that executions return or terminate.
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

/-- `JoinEnv.Extends sourceJoins env`: the join environment `sourceJoins` maps every join of
`env` to its declaration in `env`. -/
def JoinEnv.Extends (sourceJoins env : JoinEnv) : Prop :=
  ∀ ⦃fvarId : FVarId⦄ ⦃declaration : FunDecl .impure⦄,
    env fvarId = some declaration → sourceJoins fvarId = some declaration

namespace JoinEnv.Extends

/-- Every join environment extends the empty one. -/
theorem empty (sourceJoins : JoinEnv) : JoinEnv.Extends sourceJoins JoinEnv.empty := by
  intro fvarId declaration found
  simp [JoinEnv.empty] at found

/-- Extension of join environments is transitive. -/
theorem trans {first second third : JoinEnv} (firstSecond : JoinEnv.Extends first second)
    (secondThird : JoinEnv.Extends second third) : JoinEnv.Extends first third :=
  fun _ _ found => firstSecond (secondThird found)

/-- Inserting the same declaration into both join environments keeps the extension. -/
theorem insert {sourceJoins env : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env)
    (declaration : FunDecl .impure) :
    JoinEnv.Extends (sourceJoins.insert declaration) (env.insert declaration) := by
  intro fvarId selected found
  unfold JoinEnv.insert at found ⊢
  by_cases same : (fvarId == declaration.fvarId) = true
  · rw [ite_eq_left same] at found ⊢
    exact found
  · rw [ite_eq_right same] at found ⊢
    exact sourceExtends found

/-- Inserting a declaration whose variable `env` does not bind (`fresh`) extends `env`. -/
theorem insert_of_fresh {env : JoinEnv} {declaration : FunDecl .impure}
    (fresh : env declaration.fvarId = none) :
    JoinEnv.Extends (env.insert declaration) env := by
  intro fvarId selected found
  unfold JoinEnv.insert
  by_cases same : (fvarId == declaration.fvarId) = true
  · rw [eq_of_beq same, fresh] at found
    exact nomatch found
  · rw [ite_eq_right same]
    exact found

/-- A join environment that extends `env` selects the declaration of `env`. -/
theorem lookup {sourceJoins env : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env)
    {fvarId : FVarId} {declaration selected : FunDecl .impure}
    (declared : env fvarId = some declaration) (found : sourceJoins fvarId = some selected) :
    selected = declaration :=
  Option.some.inj (found.symm.trans (sourceExtends declared))

end JoinEnv.Extends

/--
`FramedLocatedRecursiveUnder invariant … env code clightTail root` holds when, for every source
join environment `sourceJoins` that extends `env` (`JoinEnv.Extends`) and every source result
`sourceResult`, `code` has the framed recursion `FramedLocatedRecursiveOn` at `sourceJoins`
and `sourceResult`, followed by the Clight statements `clightTail`, with lexical entries
anchored at `root`. Compiler IR → C refinement.
-/
def FramedLocatedRecursiveUnder
    (invariant : Runtime.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (returnType : Expr)
    (env : JoinEnv)
    (code : Code .impure)
    (clightTail : List Clight.Statement)
    (root : Option LexicalRoot) : Prop :=
  ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
    ∀ sourceResult : ExecResult (Runtime.model primitives),
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType sourceJoins sourceResult code clightTail
        root

/--
`FramedJoinBodies invariant … continuation env root` holds when every join `declaration` of
`env` keeps `invariant` when its parameters are bound (`JumpPreserves`), and its body
`declaration.value` has `FramedLocatedRecursiveUnder` at `env`, under every continuation with
the call continuation of `continuation`, followed by the lowered join points of every emitted
lowering of the body, with lexical entries anchored at `root`. This is the hypothesis
`bodyRecursive` of `framedJumpRecursiveOnAt` at every source join environment that extends
`env`. Compiler IR → C refinement.
-/
def FramedJoinBodies
    (invariant : Runtime.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (returnType : Expr)
    (env : JoinEnv)
    (root : Option LexicalRoot) : Prop :=
  ∀ ⦃fvarId : FVarId⦄ ⦃declaration : FunDecl .impure⦄, env fvarId = some declaration →
    JumpPreserves invariant primitives declaration ∧
      ∀ ⦃bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)⦄,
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
              bodyLowering.lowering.clightJoins root

variable {invariant : Runtime.State → Prop} {program : CheckedProgram}
  {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation executionContinuation :
    ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {env : JoinEnv}

namespace FramedLocatedRecursiveUnder

/-- A framed simulation under every source join environment that extends `smaller` is one under
every source join environment that extends `env`, when `env` extends `smaller`. -/
theorem mono {smaller : JoinEnv} (grows : JoinEnv.Extends env smaller)
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (recursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType smaller code clightTail root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType env code clightTail root :=
  fun _ sourceExtends sourceResult => recursive (sourceExtends.trans grows) sourceResult

/-- A framed simulation under every source join environment and result is one under every
source join environment that extends `env`. -/
theorem of_forall {code : Code .impure} {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (recursive :
      ∀ (sourceJoins : JoinEnv) (sourceResult : ExecResult (Runtime.model primitives)),
        FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
          directContext lowered functionContinuation executionContinuation targetLocals
          rootAllocation reserved rootMemory returnType sourceJoins sourceResult code clightTail
          root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType env code clightTail root :=
  fun sourceJoins _ sourceResult => recursive sourceJoins sourceResult

/-- At the empty join environment, the framed simulation holds under every source join
environment and every source result. -/
theorem recursiveOnAt_of_empty {code : Code .impure} {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (recursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType JoinEnv.empty code clightTail root)
    (sourceJoins : JoinEnv) (sourceResult : ExecResult (Runtime.model primitives)) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult code clightTail root :=
  recursive (JoinEnv.Extends.empty sourceJoins) sourceResult

end FramedLocatedRecursiveUnder

namespace FramedJoinBodies

/-- The empty join environment has no join, so its join bodies hold vacuously. -/
theorem empty {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {root : Option LexicalRoot} :
    FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
      functionContinuation continuation targetLocals rootAllocation reserved rootMemory
      returnType JoinEnv.empty root := by
  intro fvarId declaration found
  simp [JoinEnv.empty] at found

/-- The join bodies at `continuation` are the join bodies at every continuation with the same
call continuation. -/
theorem of_callContinuation_eq
    {continuation other : ClightSemantics.Continuation (clightModel program runtime)}
    {root : Option LexicalRoot}
    (sameCall : other.callContinuation = continuation.callContinuation)
    (bodies :
      FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
        functionContinuation continuation targetLocals rootAllocation reserved rootMemory
        returnType env root) :
    FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
      functionContinuation other targetLocals rootAllocation reserved rootMemory returnType env
      root := by
  intro fvarId declaration found
  refine ⟨(bodies found).1, ?_⟩
  intro bodyContinuation bodySame surfaceBody bodyInitialState bodyFinalState clightBodies
    bodyLowering
  exact (bodies found).2 (bodySame.trans sameCall) bodyLowering

/--
**Join bodies grow by one declaration.** If the join bodies of `env` hold, `env` does not bind
the variable of `declaration` (`fresh`), binding the parameters of `declaration` keeps
`invariant` (`preserves`), and its body has the framed simulation under every source join
environment that extends `env` (`bodyRecursive`), then the join bodies of
`env.insert declaration` hold. The body of `declaration` is simulated at `env`, which does not
contain `declaration`, so the invariant is built without assuming it. Compiler IR → C refinement.
-/
theorem insert {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {root : Option LexicalRoot} {declaration : FunDecl .impure}
    (fresh : env declaration.fvarId = none)
    (bodies :
      FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
        functionContinuation continuation targetLocals rootAllocation reserved rootMemory
        returnType env root)
    (preserves : JumpPreserves invariant primitives declaration)
    (bodyRecursive :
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
              bodyLowering.lowering.clightJoins root) :
    FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
      functionContinuation continuation targetLocals rootAllocation reserved rootMemory
      returnType (env.insert declaration) root := by
  have grows : JoinEnv.Extends (env.insert declaration) env :=
    JoinEnv.Extends.insert_of_fresh fresh
  intro fvarId selected found
  by_cases same : (fvarId == declaration.fvarId) = true
  · have selected_eq : selected = declaration := by
      unfold JoinEnv.insert at found
      rw [ite_eq_left same] at found
      exact (Option.some.inj found).symm
    subst selected_eq
    refine ⟨preserves, ?_⟩
    intro bodyContinuation bodySame surfaceBody bodyInitialState bodyFinalState clightBodies
      bodyLowering
    exact (bodyRecursive bodySame bodyLowering).mono grows
  · have earlier : env fvarId = some selected := by
      unfold JoinEnv.insert at found
      rw [ite_eq_right same] at found
      exact found
    refine ⟨(bodies earlier).1, ?_⟩
    intro bodyContinuation bodySame surfaceBody bodyInitialState bodyFinalState clightBodies
      bodyLowering
    exact ((bodies earlier).2 bodySame bodyLowering).mono grows

end FramedJoinBodies

namespace FramedLocatedRecursiveUnder

/--
**The `jp` step under extending join environments.** A framed simulation of `next` under every
source join environment that extends `env.insert declaration` is one of `.jp declaration next`
under every source join environment that extends `env`, by `LocatedRecursiveWith.joinPoint`
and `JoinEnv.Extends.insert`. Compiler IR → C refinement.
-/
theorem joinPoint {declaration : FunDecl .impure} {next : Code .impure}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (nextRecursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType (env.insert declaration) next clightTail
        root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType env (.jp declaration next) clightTail root := by
  intro sourceJoins sourceExtends sourceResult
  exact LocatedRecursiveWith.joinPoint
    (nextRecursive (sourceExtends.insert declaration) sourceResult)

/--
**The `jp` step that extends the join bodies.** For a declaration whose variable `env` does not
bind (`fresh`), with the join bodies of `env` (`bodies`), a binding that keeps `invariant`
(`preserves`) and a framed simulation of its body at `env` (`bodyRecursive`), a framed
simulation of `next` at `env.insert declaration` from the join bodies of `env.insert declaration`
(`FramedJoinBodies.insert`) is one of `.jp declaration next` at `env`. Compiler IR → C refinement.
-/
theorem joinPoint_of_body {declaration : FunDecl .impure} {next : Code .impure}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (fresh : env declaration.fvarId = none)
    (bodies :
      FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType env root)
    (preserves : JumpPreserves invariant primitives declaration)
    (bodyRecursive :
      ∀ ⦃bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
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
    (nextRecursive :
      FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
          functionContinuation executionContinuation targetLocals rootAllocation reserved
          rootMemory returnType (env.insert declaration) root →
        FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
          directContext lowered functionContinuation executionContinuation targetLocals
          rootAllocation reserved rootMemory returnType (env.insert declaration) next clightTail
          root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType env (.jp declaration next) clightTail root :=
  joinPoint (nextRecursive (FramedJoinBodies.insert fresh bodies preserves bodyRecursive))

/--
**The `jmp` step from the join bodies.** A jump to a join `declaration` of `env` (`declared`),
followed by any Clight statements `clightTail`, has the framed simulation under every source join
environment that extends `env`, from the join bodies of `env` at the execution continuation
(`bodies`): an extending environment selects `declaration` (`JoinEnv.Extends.lookup`), so the
hypotheses `preserves` and `bodyRecursive` of `framedJumpRecursiveOnAt` are the two parts of
`bodies` at `declaration`. Compiler IR → C refinement.
-/
theorem jump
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
    {functionDeclaration : Decl .impure}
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
    {fvarId : FVarId} {arguments : Array (Arg .impure)} {clightTail : List Clight.Statement}
    {declaration : FunDecl .impure}
    (declared : env fvarId = some declaration)
    (bodies :
      FramedJoinBodies invariant program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType env root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType env (.jmp fvarId arguments) clightTail root := by
  intro sourceJoins sourceExtends sourceResult
  refine structural.framedJumpRecursiveOnAt argumentsEnvironment header ?_ ?_
  · intro selected found
    obtain rfl := sourceExtends.lookup declared found
    exact (bodies declared).1
  · intro selected found bodyContinuation bodySame surfaceBody bodyInitialState bodyFinalState
      clightBodies bodyLowering
    obtain rfl := sourceExtends.lookup declared found
    exact (bodies declared).2 bodySame bodyLowering sourceExtends sourceResult

/--
**Optimized `if` on a byte under extending join environments**:
`LocatedRecursiveWith.scalarIf` under every source join environment that extends `env`,
from arms with the same property at the empty tail under
`afterSourceSeq clightTail executionContinuation`. Compiler IR → C refinement.
-/
theorem scalarIf {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)} {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
          directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation reserved rootMemory returnType env alt.getCode [] root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType env (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
      clightTail root :=
  fun _ sourceExtends sourceResult =>
    LocatedRecursiveWith.scalarIf compatibility discriminantType route armsJoins
      fun alt member => by
        rw [← ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
          executionContinuation]
        exact armsRecursive alt member sourceExtends sourceResult

/--
**A scalar literal `let` under extending join environments**:
`LocatedRecursiveWith.scalarLet` under every source join environment that extends
`env`. Compiler IR → C refinement.
-/
theorem scalarLiteralLet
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
    {functionDeclaration : Decl .impure}
    (environment :
      ScalarLiteralProgramEnvironment certified
        functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType env next clightTail root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType env (.let declaration next) clightTail root :=
  fun _ sourceExtends sourceResult =>
    LocatedRecursiveWith.scalarLet environment literalRefinement valueShape
      scalarLiteral preserves (nextRecursive sourceExtends sourceResult)


/--
**A small natural literal `let` under extending join environments**:
`LocatedRecursiveWith.naturalLet` under every source join environment that extends `env`, for a
natural literal below `UInt32.size` with an object-represented destination, the call of the
source-stage `lean_unsigned_to_nat` exposed by `literalHeader`. Compiler IR → C refinement.
-/
theorem naturalLet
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
    {functionDeclaration : Decl .impure}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : Nat}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType env next clightTail root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType env (.let declaration next) clightTail root :=
  fun _ sourceExtends sourceResult =>
    LocatedRecursiveWith.naturalLet environment literalHeader literalRefinement valueShape
      range objectType preserves (nextRecursive sourceExtends sourceResult)

/--
**A `box` let under extending join environments**: `LocatedEntryRelation.boxLetFramedRecursive`
under every source join environment that extends `env`, for each of the seven scalar types the
emitter boxes, at a runtime that includes the specialized-boxing layer. Compiler IR → C refinement.
-/
theorem boxLet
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
    (includes : ScalarBoxingRuntimeLayer.Includes runtime)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxingRefinement : Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceType : Expr}
    {valueId : FVarId}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (valueShape : declaration.value = .box sourceType valueId)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType env next clightTail root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType env (.let declaration next) clightTail root :=
  fun _ sourceExtends sourceResult =>
    LocatedEntryRelation.boxLetFramedRecursive (certified := certified) includes scalarBoxHeader
      checkedProgramInput functionNames boxingRefinement littleEndian valueShape preserves
      (nextRecursive sourceExtends sourceResult)

/--
**A constructor `let` under extending join environments**:
`LocatedEntryRelation.referenceConstructorLetFramedRecursive` under every source join environment
that extends `env`, for a constructor with at least one field, at a runtime that includes the
constructor layer. Compiler IR → C refinement.
-/
theorem constructorLet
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
    {functionDeclaration : Decl .impure}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType env next clightTail root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType env (.let declaration next) clightTail root :=
  fun _ sourceExtends sourceResult =>
    LocatedEntryRelation.referenceConstructorLetFramedRecursive (certified := certified)
      includes checkedProgramInput directContext_eq functionNames setterHeader valueShape
      reference preserves (nextRecursive sourceExtends sourceResult)

/--
**A boxed scalar `let` under extending join environments**: `LocatedRecursiveWith.boxedScalarLet`
under every source join environment that extends `env`, for a value that lowers to
`lean_box(index)` with an index below `2 ^ 31` (`Clight1.BoxedScalarValue`: `◾`, or a constructor
with no runtime field) and an object-represented destination, the call of the source-stage
`lean_box` exposed by `boxHeader`. Compiler IR → C refinement.
-/
theorem boxedScalarLet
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
    {functionDeclaration : Decl .impure}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (valueShape : Clight1.BoxedScalarValue index declaration.value)
    (fit : index < 2 ^ 31)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType env next clightTail root) :
    FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType env (.let declaration next) clightTail root :=
  fun _ sourceExtends sourceResult =>
    LocatedRecursiveWith.boxedScalarLet (invariant := some invariant) environment boxHeader
      literalRefinement valueShape fit objectType preserves
      (nextRecursive sourceExtends sourceResult)

end FramedLocatedRecursiveUnder

end CertiLean.CompCert.V318.Concrete.Runtime
