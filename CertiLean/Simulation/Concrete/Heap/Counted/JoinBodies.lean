/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Counted.Join
import CertiLean.Simulation.Concrete.Heap.Counted.Steps
import CertiLean.Simulation.Concrete.Heap.Run
import CertiLean.Simulation.Concrete.Jump.Bodies

/-!
# Join bodies of the counted simulations to a return

The counted form of `FramedJoinBodies` (`Jump/Bodies.lean`): the simulations of the join bodies
that a jump selects, each at a body fact of its declaration, for bodies whose counted simulation
keeps a headroom. At the body fact `True` they hold from every source state, as the counted
simulations of certified callee bodies do (`CalleeBodyReadyWith.countedReturnRecursiveAbove`).

* `CountedJoinBodies … continuation … returnType headroom finalHeadroom bodyFact sourceResult env
  root`: every join `declaration` of `env` has a body with the counted simulation to a return
  (`CountedReturnRecursive`) from `headroom` to `finalHeadroom` at the fact `bodyFact declaration`
  and the source result `sourceResult`, under every continuation with the call continuation of
  `continuation`, followed by the lowered join points of every emitted lowering of the body, under
  every source join environment that extends `env`, with lexical entries anchored at `root`. A jump
  runs the selected body to the result of the jump, so the bodies are needed at that one result (the
  simulations of certified callee bodies hold at every returned result, not at `unreachable`).
* `CountedJoinBodies.empty`: the empty join environment has no join.
* `CountedJoinBodies.of_callContinuation_eq`: the join bodies at `continuation` are the join bodies
  at every continuation with the same call continuation.
* `CountedJoinBodies.insert`: the join bodies grow by a declaration whose variable `env` does not
  bind, from the simulation of its body under the source join environments that extend `env`.
* `CountedJoinBodies.jump`: a jump to a join of `env` has the counted simulation to a return under
  every source join environment that extends `env`, at every fact from which binding the arguments
  gives the body fact of the join: `JumpStructuralEnvironment.countedJumpRecursive` at that body
  fact, with the selected join body from the join bodies.
* `CountedJoinBodies.joinPoint`: a join declaration whose variable `env` does not bind has the
  counted simulation to a return when its body does under the source join environments that extend
  `env` and its continuation does under the join bodies of `env.insert declaration`:
  `CountedLocatedRecursiveWith.joinPoint` at the inserted source join environment.

* `CalleeBodyReadyWith.countedJoinBodyRecursive`: a join body certified by `CalleeBodyReadyWith`
  has the simulation that `CountedJoinBodies.insert` takes at every lexical root, from its counted
  simulation to a return (which `CalleeBodyReadyWith.countedReturnRecursiveAbove` gives at every
  returned source result): a certified body emits no join point, so its lowered join points are
  empty.

They hold for every program, join environment, jump, continuation, headroom, source result and
lexical root.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
`JoinBodies … callContinuation … premises result sourceResult env root`: every join `declaration` of
`env` has a body `declaration.value` that simulates to `result` from the entry premises
`premises sourceJoins declaration`, for the source result `sourceResult`, under every continuation
with the call continuation `callContinuation`, followed by the lowered join points of every emitted
lowering of the body, under every source join environment `sourceJoins` that extends `env`, with
lexical entries anchored at `root`. The premises may read the source join environment, as the facts
of the setters do (`GuardedAt`). `CountedJoinBodiesWith` is its instance at the counts, a body fact,
one further premise and the counted result relation.
-/
def JoinBodies
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation callContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (premises :
      JoinEnv → FunDecl .impure →
        List (BlockAllocation → Runtime.State → Memory.State → Prop))
    (result :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop)
    (sourceResult : ExecResult (Runtime.model primitives))
    (env : JoinEnv)
    (root : Option LexicalRoot) : Prop :=
  ∀ ⦃fvarId : FVarId⦄ ⦃declaration : FunDecl .impure⦄, env fvarId = some declaration →
    ∀ ⦃bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
      bodyContinuation.callContinuation = callContinuation →
        ∀ {surfaceBody : Surface.Statement}
          {bodyInitialState bodyFinalState : ToClight.State}
          {clightBodies : List Clight.Statement}
          (bodyLowering :
            SingletonEmittedCodeLowering directContext
              LP64ClightContext.context declaration.value surfaceBody
              bodyInitialState bodyFinalState clightBodies)
          ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives projectionIds directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation sourceJoins sourceResult result
              declaration.value bodyLowering.lowering.clightJoins root
              (entryPremises := premises sourceJoins declaration)

/--
`CountedJoinBodies … continuation … returnType headroom finalHeadroom bodyFact sourceResult env
root` holds when every join `declaration` of `env` has a body `declaration.value` with the counted
simulation to a return (`CountedReturnRecursive`) from `headroom` to `finalHeadroom` at the fact
`bodyFact declaration` and the source result `sourceResult`, under every continuation with the call
continuation of `continuation`, followed by the lowered join points of every emitted lowering of the
body, under every source join environment that extends `env`, with lexical entries anchored at
`root`. It is the hypothesis `bodyRecursive` of `JumpStructuralEnvironment.countedJumpRecursive` at
every source join environment that extends `env`. Compiler IR → C refinement.
-/
def CountedJoinBodies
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
    (headroom finalHeadroom : Nat)
    (bodyFact : FunDecl .impure → Runtime.State → Prop)
    (sourceResult : ExecResult (Runtime.model primitives))
    (env : JoinEnv)
    (root : Option LexicalRoot) : Prop :=
  ∀ ⦃fvarId : FVarId⦄ ⦃declaration : FunDecl .impure⦄, env fvarId = some declaration →
    ∀ ⦃bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
      bodyContinuation.callContinuation = continuation.callContinuation →
        ∀ {surfaceBody : Surface.Statement}
          {bodyInitialState bodyFinalState : ToClight.State}
          {clightBodies : List Clight.Statement}
          (bodyLowering :
            SingletonEmittedCodeLowering directContext
              LP64ClightContext.context declaration.value surfaceBody
              bodyInitialState bodyFinalState clightBodies)
          ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            CountedReturnRecursive program runtime primitives projectionIds directContext
              lowered functionContinuation bodyContinuation targetLocals rootAllocation
              reserved rootMemory returnType sourceJoins sourceResult headroom finalHeadroom
              (bodyFact declaration) declaration.value root
              bodyLowering.lowering.clightJoins

/--
`CountedJoinBodiesWith … continuation … returnType headroom finalHeadroom bodyFact extra
sourceResult env root` is `CountedJoinBodies` under the further entry premise `extra` of every join
body, as an instance of `JoinBodies`: every join `declaration` of `env` has a body
`declaration.value` with the counted simulation to a return from `headroom` to `finalHeadroom` at
the entry premises `CountsReady headroom`,
`bodyFact declaration` and `extra` and the source result `sourceResult`, under every continuation
with the call continuation of `continuation`, followed by the lowered join points of every emitted
lowering of the body, under every source join environment that extends `env`, with lexical entries
anchored at `root`. It is the hypothesis `bodyRecursive` of
`JumpStructuralEnvironment.countedJumpRecursiveWith` at every source join environment that extends
`env`, and at `extra := fun _ _ _ => True` it is `CountedJoinBodies`
(`CountedJoinBodies.withTrue_iff`). Compiler IR → C refinement.
-/
def CountedJoinBodiesWith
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
    (headroom finalHeadroom : Nat)
    (bodyFact : FunDecl .impure → Runtime.State → Prop)
    (extra : BlockAllocation → Runtime.State → Memory.State → Prop)
    (sourceResult : ExecResult (Runtime.model primitives))
    (env : JoinEnv)
    (root : Option LexicalRoot) : Prop :=
  JoinBodies program runtime primitives projectionIds directContext lowered functionContinuation
    continuation.callContinuation targetLocals rootAllocation reserved rootMemory
    (fun _ declaration =>
      [CountsReady headroom, fun _ sourceState _ => bodyFact declaration sourceState, extra])
    (FramedResultRelation reserved rootMemory returnType
      (CountedResultRelation program runtime primitives projectionIds
        continuation.callContinuation targetLocals rootAllocation finalHeadroom))
    sourceResult env root

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {primitives : Runtime.Primitives} {projectionIds : ProjectionHeaderClight.Identifiers}
  {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
  {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {headroom finalHeadroom : Nat}
  {bodyFact : FunDecl .impure → Runtime.State → Prop}
  {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
  {sourceResult : ExecResult (Runtime.model primitives)} {env : JoinEnv}

namespace JoinBodies

variable {callContinuation : ClightSemantics.Continuation (clightModel program runtime)}
  {premises :
    JoinEnv → FunDecl .impure → List (BlockAllocation → Runtime.State → Memory.State → Prop)}
  {result :
    ExecResult (Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop}
  {root : Option LexicalRoot}

/-- The empty join environment has no join, so its join bodies hold vacuously. -/
theorem empty :
    JoinBodies program runtime primitives projectionIds directContext lowered
      functionContinuation callContinuation targetLocals rootAllocation reserved rootMemory
      premises result sourceResult JoinEnv.empty root := by
  intro fvarId declaration found
  simp [JoinEnv.empty] at found

/--
**Join bodies grow by one declaration.** If the join bodies of `env` hold, `env` does not bind the
variable of `declaration` (`fresh`), and its body simulates from its premises under every
continuation with the call continuation `callContinuation` and every source join environment that
extends `env` (`bodyRecursive`), then the join bodies of `env.insert declaration` hold. The body of
`declaration` is simulated at `env`, which does not contain `declaration`, so no statement assumes
the simulation it proves.
-/
theorem insert {declaration : FunDecl .impure}
    (fresh : env declaration.fvarId = none)
    (bodies :
      JoinBodies program runtime primitives projectionIds directContext lowered
        functionContinuation callContinuation targetLocals rootAllocation reserved rootMemory
        premises result sourceResult env root)
    (bodyRecursive :
      ∀ ⦃bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        bodyContinuation.callContinuation = callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context declaration.value surfaceBody
                bodyInitialState bodyFinalState clightBodies)
            ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
                primitives projectionIds directContext lowered functionContinuation
                bodyContinuation targetLocals rootAllocation sourceJoins sourceResult result
                declaration.value bodyLowering.lowering.clightJoins root
                (entryPremises := premises sourceJoins declaration)) :
    JoinBodies program runtime primitives projectionIds directContext lowered
      functionContinuation callContinuation targetLocals rootAllocation reserved rootMemory
      premises result sourceResult (env.insert declaration) root := by
  have grows : JoinEnv.Extends (env.insert declaration) env :=
    JoinEnv.Extends.insert_of_fresh fresh
  intro fvarId selected found bodyContinuation bodySame surfaceBody bodyInitialState
    bodyFinalState clightBodies bodyLowering sourceJoins sourceExtends
  by_cases same : (fvarId == declaration.fvarId) = true
  · have selected_eq : selected = declaration := by
      unfold JoinEnv.insert at found
      rw [ite_eq_left same] at found
      exact (Option.some.inj found).symm
    subst selected_eq
    exact bodyRecursive bodySame bodyLowering (sourceExtends.trans grows)
  · have earlier : env fvarId = some selected := by
      unfold JoinEnv.insert at found
      rw [ite_eq_right same] at found
      exact found
    exact bodies earlier bodySame bodyLowering (sourceExtends.trans grows)

end JoinBodies

namespace CountedJoinBodiesWith

/-- The empty join environment has no join, so its join bodies hold vacuously. -/
theorem empty {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {root : Option LexicalRoot} :
    CountedJoinBodiesWith program runtime primitives projectionIds directContext lowered
      functionContinuation continuation targetLocals rootAllocation reserved rootMemory
      returnType headroom finalHeadroom bodyFact extra sourceResult JoinEnv.empty root :=
  JoinBodies.empty

/-- The join bodies at `continuation` are the join bodies at every continuation with the same
call continuation. -/
theorem of_callContinuation_eq
    {continuation other : ClightSemantics.Continuation (clightModel program runtime)}
    {root : Option LexicalRoot}
    (sameCall : other.callContinuation = continuation.callContinuation)
    (bodies :
      CountedJoinBodiesWith program runtime primitives projectionIds directContext lowered
        functionContinuation continuation targetLocals rootAllocation reserved rootMemory
        returnType headroom finalHeadroom bodyFact extra sourceResult env root) :
    CountedJoinBodiesWith program runtime primitives projectionIds directContext lowered
      functionContinuation other targetLocals rootAllocation reserved rootMemory returnType
      headroom finalHeadroom bodyFact extra sourceResult env root := by
  unfold CountedJoinBodiesWith at bodies ⊢
  rw [sameCall]
  exact bodies

/--
**Join bodies grow by one declaration.** If the join bodies of `env` hold under the further entry
premise `extra`, `env` does not bind the variable of `declaration` (`fresh`), and its body has the
counted simulation to a return at the entry premises `CountsReady headroom`, its body fact and
`extra`, under every continuation with the call continuation of `continuation`, under every source
join environment that extends `env` (`bodyRecursive`), then the join bodies of
`env.insert declaration` hold. The body of `declaration` is simulated at `env`, which does not
contain `declaration`, so no statement assumes the simulation it proves. Compiler IR → C refinement.
-/
theorem insert {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {root : Option LexicalRoot} {declaration : FunDecl .impure}
    (fresh : env declaration.fvarId = none)
    (bodies :
      CountedJoinBodiesWith program runtime primitives projectionIds directContext lowered
        functionContinuation continuation targetLocals rootAllocation reserved rootMemory
        returnType headroom finalHeadroom bodyFact extra sourceResult env root)
    (bodyRecursive :
      ∀ ⦃bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        bodyContinuation.callContinuation = continuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context declaration.value surfaceBody
                bodyInitialState bodyFinalState clightBodies)
            ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
                primitives projectionIds directContext lowered functionContinuation
                bodyContinuation targetLocals rootAllocation sourceJoins sourceResult
                (FramedResultRelation reserved rootMemory returnType
                  (CountedResultRelation program runtime primitives projectionIds
                    bodyContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
                declaration.value bodyLowering.lowering.clightJoins root
                (entryPremises :=
                  [CountsReady headroom, fun _ sourceState _ => bodyFact declaration sourceState,
                    extra])) :
    CountedJoinBodiesWith program runtime primitives projectionIds directContext lowered
      functionContinuation continuation targetLocals rootAllocation reserved rootMemory
      returnType headroom finalHeadroom bodyFact extra sourceResult (env.insert declaration)
      root :=
  JoinBodies.insert fresh bodies fun _ bodySame _ _ _ _ bodyLowering _ bodyExtends => by
    have body := bodyRecursive bodySame bodyLowering bodyExtends
    rw [bodySame] at body
    exact body

/--
**The counted jump to a return under join bodies with a further entry premise.** Under the join
bodies of `env` at the execution continuation and the further entry premise `extra` (`bodies`), a
jump `jmp fvarId arguments` to a join of `env` (`declared`) has the counted simulation to a return
from `headroom` to `finalHeadroom` at the entry premises `CountsReady headroom`, `fact` and `extra`,
at every fact `fact` from which binding the values of the arguments to the parameters of the join
gives its body fact `bodyFact declaration` (`entry`), when `extra` survives the binding
(`KeepsJumpUp extra`, `extraJump`), and the source result of the join
bodies, followed by every Clight tail, under every source join environment that extends `env`:
`JumpStructuralEnvironment.countedJumpRecursiveWith` at the body fact `bodyFact declaration`, whose
selected join is the declaration of `env` (`JoinEnv.Extends.lookup`) with the simulation of its
body from `bodies` at the body continuation, whose call continuation is that of the jump. Claim
compiler IR → C refinement, for every program, jump, fact, further entry premise and continuation.
-/
theorem jump
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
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
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {fvarId : FVarId} {declaration : FunDecl .impure} {arguments : Array (Arg .impure)}
    (declared : env fvarId = some declaration)
    (bodies :
      CountedJoinBodiesWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType headroom finalHeadroom bodyFact extra sourceResult env root)
    {sourceJoins : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env)
    {fact : Runtime.State → Prop}
    (entry :
      ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
        fact state →
        EvalArgs (Runtime.model primitives) state arguments.toList values →
        bindParams (Runtime.model primitives) declaration.params.toList values state =
          some boundState →
        bodyFact declaration boundState)
    (extraJump : KeepsJumpUp extra)
    {clightTail : List Clight.Statement} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      (.jmp fvarId arguments) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  refine JumpStructuralEnvironment.countedJumpRecursiveWith argumentsEnvironment header structural
    (bodyFact := bodyFact declaration)
    (fun found => fun holds evaluated binding => by
      obtain rfl := sourceExtends.lookup declared found
      exact entry holds evaluated binding) extraJump ?_
  intro selected found bodyContinuation bodySame surfaceBody bodyInitialState bodyFinalState
    clightBodies bodyLowering
  obtain rfl := sourceExtends.lookup declared found
  exact bodies declared bodySame bodyLowering sourceExtends

/--
**The counted join declaration to a return with a further entry premise.** A join declaration
`jp declaration next` whose variable `env` does not bind (`fresh`), under the join bodies of `env`
at the execution continuation and the further entry premise `extra` (`bodies`), has the counted
simulation to a return at the entry premises `CountsReady headroom`, `fact` and `extra`, followed
by the Clight tail `clightTail`, under every source join environment that extends `env`, when its
body has that simulation at its body fact `bodyFact declaration` and `extra` under the source join
environments that extend `env` at every continuation with the call continuation of the declaration
(`bodyRecursive`), and its continuation `next` has it under the join bodies of
`env.insert declaration` and the source join environments that extend `env.insert declaration`
(`nextRecursive`): `CountedJoinBodiesWith.insert`, then `LocatedRecursiveWith.joinPoint` at the
inserted source join environment (`JoinEnv.Extends.insert`). Compiler IR → C refinement, for every program,
declaration, fact, further entry premise and continuation.
-/
theorem joinPoint
    {root : Option LexicalRoot} {fact : Runtime.State → Prop}
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {declaration : FunDecl .impure} {next : Code .impure} {clightTail : List Clight.Statement}
    (fresh : env declaration.fvarId = none)
    (bodies :
      CountedJoinBodiesWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType headroom finalHeadroom bodyFact extra sourceResult env root)
    (bodyRecursive :
      ∀ ⦃bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context declaration.value surfaceBody
                bodyInitialState bodyFinalState clightBodies)
            ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
                primitives projectionIds directContext lowered functionContinuation
                bodyContinuation targetLocals rootAllocation sourceJoins sourceResult
                (FramedResultRelation reserved rootMemory returnType
                  (CountedResultRelation program runtime primitives projectionIds
                    bodyContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
                declaration.value bodyLowering.lowering.clightJoins root
                (entryPremises :=
                  [CountsReady headroom, fun _ sourceState _ => bodyFact declaration sourceState,
                    extra]))
    (nextRecursive :
      CountedJoinBodiesWith program runtime primitives projectionIds directContext lowered
          functionContinuation executionContinuation targetLocals rootAllocation reserved
          rootMemory returnType headroom finalHeadroom bodyFact extra sourceResult
          (env.insert declaration) root →
        ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins (env.insert declaration) →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives projectionIds directContext lowered functionContinuation
            executionContinuation targetLocals rootAllocation sourceJoins sourceResult
            (FramedResultRelation reserved rootMemory returnType
              (CountedResultRelation program runtime primitives projectionIds
                executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
            next clightTail root
            (entryPremises :=
              [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]))
    {sourceJoins : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      (.jp declaration next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  LocatedRecursiveWith.joinPoint
    (nextRecursive (bodies.insert fresh bodyRecursive) (sourceExtends.insert declaration))

end CountedJoinBodiesWith

namespace CountedJoinBodies

/-- `CountedJoinBodies` is `CountedJoinBodiesWith` at the trivial further entry premise:
`LocatedRecursiveWith.withTrue_iff` on every join body. -/
theorem withTrue_iff {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {root : Option LexicalRoot} :
    CountedJoinBodies program runtime primitives projectionIds directContext lowered
        functionContinuation continuation targetLocals rootAllocation reserved rootMemory
        returnType headroom finalHeadroom bodyFact sourceResult env root ↔
      CountedJoinBodiesWith program runtime primitives projectionIds directContext lowered
        functionContinuation continuation targetLocals rootAllocation reserved rootMemory
        returnType headroom finalHeadroom bodyFact (fun _ _ _ => True) sourceResult env root := by
  constructor
  · intro bodies fvarId declaration found bodyContinuation bodySame surfaceBody bodyInitialState
      bodyFinalState clightBodies bodyLowering sourceJoins sourceExtends
    rw [← bodySame]
    exact LocatedRecursiveWith.withTrue_iff.mpr (bodies found bodySame bodyLowering sourceExtends)
  · intro bodies fvarId declaration found bodyContinuation bodySame surfaceBody bodyInitialState
      bodyFinalState clightBodies bodyLowering sourceJoins sourceExtends
    refine LocatedRecursiveWith.withTrue_iff.mp ?_
    rw [bodySame]
    exact bodies found bodySame bodyLowering sourceExtends

/-- The empty join environment has no join, so its join bodies hold vacuously. -/
theorem empty {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {root : Option LexicalRoot} :
    CountedJoinBodies program runtime primitives projectionIds directContext lowered
      functionContinuation continuation targetLocals rootAllocation reserved rootMemory
      returnType headroom finalHeadroom bodyFact sourceResult JoinEnv.empty root :=
  withTrue_iff.mpr CountedJoinBodiesWith.empty

/-- The join bodies at `continuation` are the join bodies at every continuation with the same
call continuation. -/
theorem of_callContinuation_eq
    {continuation other : ClightSemantics.Continuation (clightModel program runtime)}
    {root : Option LexicalRoot}
    (sameCall : other.callContinuation = continuation.callContinuation)
    (bodies :
      CountedJoinBodies program runtime primitives projectionIds directContext lowered
        functionContinuation continuation targetLocals rootAllocation reserved rootMemory
        returnType headroom finalHeadroom bodyFact sourceResult env root) :
    CountedJoinBodies program runtime primitives projectionIds directContext lowered
      functionContinuation other targetLocals rootAllocation reserved rootMemory returnType
      headroom finalHeadroom bodyFact sourceResult env root :=
  withTrue_iff.mpr ((withTrue_iff.mp bodies).of_callContinuation_eq sameCall)

/--
**Join bodies grow by one declaration.** If the join bodies of `env` hold, `env` does not bind the
variable of `declaration` (`fresh`), and its body has the counted simulation to a return under every
continuation with the call continuation of `continuation`, at its body fact, under every source join
environment that extends `env` (`bodyRecursive`), then the join bodies of `env.insert declaration`
hold. The body of `declaration` is simulated at `env`, which does not contain `declaration`, so no
statement assumes the simulation it proves. Compiler IR → C refinement.
-/
theorem insert {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {root : Option LexicalRoot} {declaration : FunDecl .impure}
    (fresh : env declaration.fvarId = none)
    (bodies :
      CountedJoinBodies program runtime primitives projectionIds directContext lowered
        functionContinuation continuation targetLocals rootAllocation reserved rootMemory
        returnType headroom finalHeadroom bodyFact sourceResult env root)
    (bodyRecursive :
      ∀ ⦃bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        bodyContinuation.callContinuation = continuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context declaration.value surfaceBody
                bodyInitialState bodyFinalState clightBodies)
            ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              CountedReturnRecursive program runtime primitives projectionIds directContext
                lowered functionContinuation bodyContinuation targetLocals rootAllocation
                reserved rootMemory returnType sourceJoins sourceResult headroom finalHeadroom
                (bodyFact declaration) declaration.value root
                bodyLowering.lowering.clightJoins) :
    CountedJoinBodies program runtime primitives projectionIds directContext lowered
      functionContinuation continuation targetLocals rootAllocation reserved rootMemory
      returnType headroom finalHeadroom bodyFact sourceResult (env.insert declaration) root := by
  refine withTrue_iff.mpr ((withTrue_iff.mp bodies).insert fresh ?_)
  intro bodyContinuation bodySame surfaceBody bodyInitialState bodyFinalState clightBodies
    bodyLowering sourceJoins sourceExtends
  exact LocatedRecursiveWith.withTrue_iff.mpr (bodyRecursive bodySame bodyLowering sourceExtends)

/--
**The counted jump to a return under join bodies.** Under the join bodies of `env` at the
execution continuation (`bodies`), a jump `jmp fvarId arguments` to a join of `env` (`declared`)
has the counted simulation to a return (`CountedReturnRecursive`) from `headroom` to
`finalHeadroom` at every fact `fact` from which binding the values of the arguments to the
parameters of the join gives its body fact `bodyFact declaration` (`entry`), and the source result
of the join bodies, followed by every Clight tail, under every source join environment that extends
`env`: `JumpStructuralEnvironment.countedJumpRecursive` at the body fact `bodyFact declaration`,
whose selected join is the declaration of `env` (`JoinEnv.Extends.lookup`) with the simulation of
its body from `bodies` at the body continuation, whose call continuation is that of the jump.
Compiler IR → C refinement, for every program, jump, fact and continuation.
-/
theorem jump
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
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
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {fvarId : FVarId} {declaration : FunDecl .impure} {arguments : Array (Arg .impure)}
    (declared : env fvarId = some declaration)
    (bodies :
      CountedJoinBodies program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType headroom finalHeadroom bodyFact sourceResult env root)
    {sourceJoins : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env)
    {fact : Runtime.State → Prop}
    (entry :
      ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
        fact state →
        EvalArgs (Runtime.model primitives) state arguments.toList values →
        bindParams (Runtime.model primitives) declaration.params.toList values state =
          some boundState →
        bodyFact declaration boundState)
    {clightTail : List Clight.Statement} :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom fact
      (.jmp fvarId arguments) root clightTail := by
  unfold CountedReturnRecursive CountedLocatedRecursiveWith
  exact LocatedRecursiveWith.withTrue_iff.mp
    ((withTrue_iff.mp bodies).jump argumentsEnvironment header structural declared sourceExtends
      entry fun _ _ _ _ _ held => held)

/--
**The counted join declaration to a return.** A join declaration `jp declaration next` whose
variable `env` does not bind (`fresh`), under the join bodies of `env` at the execution continuation
(`bodies`), has the counted simulation to a return (`CountedReturnRecursive`) from `headroom` to
`finalHeadroom` at every fact `fact` and the source result of the join bodies, followed by the
Clight tail `clightTail`, under every source join environment that extends `env`, when its body has
that simulation at its body fact `bodyFact declaration` under the source join environments that
extend `env` at every continuation with the call continuation of the declaration (`bodyRecursive`),
and its continuation `next` has it under the join bodies of `env.insert declaration` and the source
join environments that extend `env.insert declaration` (`nextRecursive`): the join bodies grow by
the declaration (`CountedJoinBodies.insert`), and `CountedLocatedRecursiveWith.joinPoint` moves the
simulation of `next` at the inserted source join environment (`JoinEnv.Extends.insert`) to the
declaration. Compiler IR → C refinement, for every program, declaration, fact and continuation.
-/
theorem joinPoint
    {root : Option LexicalRoot} {fact : Runtime.State → Prop}
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {declaration : FunDecl .impure} {next : Code .impure} {clightTail : List Clight.Statement}
    (fresh : env declaration.fvarId = none)
    (bodies :
      CountedJoinBodies program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType headroom finalHeadroom bodyFact sourceResult env root)
    (bodyRecursive :
      ∀ ⦃bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context declaration.value surfaceBody
                bodyInitialState bodyFinalState clightBodies)
            ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              CountedReturnRecursive program runtime primitives projectionIds directContext
                lowered functionContinuation bodyContinuation targetLocals rootAllocation
                reserved rootMemory returnType sourceJoins sourceResult headroom finalHeadroom
                (bodyFact declaration) declaration.value root
                bodyLowering.lowering.clightJoins)
    (nextRecursive :
      CountedJoinBodies program runtime primitives projectionIds directContext lowered
          functionContinuation executionContinuation targetLocals rootAllocation reserved
          rootMemory returnType headroom finalHeadroom bodyFact sourceResult
          (env.insert declaration) root →
        ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins (env.insert declaration) →
          CountedReturnRecursive program runtime primitives projectionIds directContext
            lowered functionContinuation executionContinuation targetLocals rootAllocation
            reserved rootMemory returnType sourceJoins sourceResult headroom finalHeadroom
            fact next root clightTail)
    {sourceJoins : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom fact
      (.jp declaration next) root clightTail :=
  CountedLocatedRecursiveWith.joinPoint
    (nextRecursive (bodies.insert fresh bodyRecursive) (sourceExtends.insert declaration))

end CountedJoinBodies

namespace CalleeBodyReadyWith

/--
**A certified body as a counted join body.** The body `declaration.value` of a join declaration
certified by `CalleeBodyReadyWith … tails false` (`ready`) that has the counted simulation to a
return (`CountedReturnRecursive`) from `headroom` to `finalHeadroom` at the fact `True` and the
source result `sourceResult` under every execution continuation and source join environment
(`simulation`, which `countedReturnRecursiveAbove` gives at every returned source result) has the
simulation of a body that `CountedJoinBodies.insert` and `CountedJoinBodies.joinPoint` take
(`bodyRecursive`), followed by the lowered join points of every emitted lowering of the body, with
lexical entries anchored at every root `root`: a certified body emits no join point
(`emitJoinPoints_eq`), so the lowered join points are empty
(`EmittedCodeLowering.clightJoins_eq_nil`), and `CountedLocatedRecursiveWith.anchor` anchors
`simulation` at `root`. Compiler IR → C refinement, for every program and body.
-/
theorem countedJoinBodyRecursive
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {P : List (Decl .impure)} {readyPrimitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function} {callee : GeneratedCallee program runtime}
    {counted : Bool} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {tails : Bool}
    {declaration : FunDecl .impure}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P readyPrimitives functions
        callee counted pointers cells tails false declaration.value)
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    (simulation :
      ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
        ⦃sourceJoins : JoinEnv⦄,
        CountedReturnRecursive program runtime primitives projectionIds callee.directContext
          callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
          reserved rootMemory returnType sourceJoins sourceResult headroom finalHeadroom
          (fun _ => True) declaration.value)
    (root : Option LexicalRoot) :
    ∀ ⦃bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
      bodyContinuation.callContinuation = continuation.callContinuation →
        ∀ {surfaceBody : Surface.Statement}
          {bodyInitialState bodyFinalState : ToClight.State}
          {clightBodies : List Clight.Statement}
          (bodyLowering :
            SingletonEmittedCodeLowering callee.directContext
              LP64ClightContext.context declaration.value surfaceBody
              bodyInitialState bodyFinalState clightBodies)
          ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            CountedReturnRecursive program runtime primitives projectionIds
              callee.directContext callee.lowered functionContinuation bodyContinuation
              targetLocals rootAllocation reserved rootMemory returnType sourceJoins
              sourceResult headroom finalHeadroom (fun _ => True)
              declaration.value root bodyLowering.lowering.clightJoins := by
  intro bodyContinuation _ surfaceBody bodyInitialState bodyFinalState clightBodies bodyLowering
    sourceJoins _
  rw [bodyLowering.lowering.clightJoins_eq_nil ready.emitJoinPoints_eq]
  exact CountedLocatedRecursiveWith.anchor (@simulation bodyContinuation sourceJoins) root

end CalleeBodyReadyWith

end CertiLean.CompCert.V318.Concrete.Runtime
