/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Jump.Bodies
import CertiLean.Simulation.Concrete.Body.ObjTag

/-!
# Object `cases` with join environments and entry premises

A `cases` on a local of object type, emitted as `if (lean_obj_tag(x) == cidx) ... else ...` or as
`switch (lean_obj_tag(x)) { ... }` (`Body/ObjTag.lean`), whose arms emit no join point, as a step
of the bodies with join points (`Jump/Ready.lean`, `Jump/PremisedReady.lean`):

* `ObjectCasesPremised … resultRelation premises root`: the simulation `LocatedRecursiveWith` of
  the object `cases` at every result relation and list of entry premises, under every execution
  continuation with a fixed call continuation, from that of its arms;
* `ObjectCasesPremised.of_objectTag`: it holds at every invariant, at runtime
  `IsScalarRuntimeLayer.extend base` with the Clight1 `lean_obj_tag` header slice, for every list
  of entry premises that survive the setup call of `lean_obj_tag` (`KeepsPreserveTarget`);
* `ObjectCasesPremised.true`: it holds at the trivial invariant at every runtime, since no local
  holds a constructor value in every state (`ObjectTagDiscriminant.not_forall`);
* `ObjectCasesSimulated … root`: the framed simulation under every source join environment that
  extends a syntactic one (`FramedLocatedRecursiveUnder`, `Jump/Bodies.lean`), which
  `JoinBodyReady.framedUnder` takes as an instance argument; `ObjectCasesSimulated.of_premised`
  gives it from `ObjectCasesPremised` at the framed result relations and no entry premise.

Claim level (1), for every program and body.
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
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain

/-- No local holds a constructor value in every state: the state that binds `discriminant` to
the tagged payload `UInt32.size` does not (`ObjectTagDiscriminant.tagged` needs a payload below
`UInt32.size`). -/
theorem ObjectTagDiscriminant.not_forall (discriminant : FVarId) :
    ¬∀ (state : Runtime.State) (value : Runtime.Value),
      state.read discriminant = some value → ObjectTagDiscriminant state value := by
  intro constructorValue
  have tagged := constructorValue
    (CertiLean.Runtime.State.write CertiLean.Runtime.State.empty discriminant
      (.tagged UInt32.size))
    (.tagged UInt32.size) (by rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl])
  cases tagged with
  | tagged _ fits => exact Nat.lt_irrefl _ fits

/--
`ObjectCasesPremised invariant program runtime … returnContinuation … resultRelation premises
root`: every object `cases` has the simulation `LocatedRecursiveWith` at the root frame of
`reserved`, `rootMemory` and `returnType`, the invariant `invariant`, the result relation
`resultRelation` and the entry premises `premises`, under every execution continuation with the
call continuation `returnContinuation`, every Clight tail, source join environment and result,
from that of its arms at the empty tail under every such continuation. The `cases` is on a local
of object type in the emitter context that holds a constructor value (`ObjectTagDiscriminant`) in
every source state with `invariant`, and its arms emit no join point.
`JoinBodyReady.premisedRecursive` takes it for the object `cases` of a body. It holds at runtime
`IsScalarRuntimeLayer.extend base` with the Clight1 `lean_obj_tag` header slice
(`ObjectCasesPremised.of_objectTag`) and at the trivial invariant (`ObjectCasesPremised.true`).
-/
class ObjectCasesPremised (invariant : Runtime.State → Prop) (program : CheckedProgram)
    (runtime : Runtime.Interface) (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers) (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation returnContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
    (returnType : Expr)
    (resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop)
    (premises : List (BlockAllocation → Runtime.State → Memory.State → Prop))
    (root : Option LexicalRoot) : Prop where
  /-- The simulation of an object `cases` from the simulations of its arms. -/
  simulate :
    ∀ ⦃typeName : Name⦄ ⦃resultType : Expr⦄ ⦃discriminant : FVarId⦄
      ⦃alternatives : List (Alt .impure)⦄ ⦃discriminantType : Expr⦄,
      directContext.localType discriminant = some discriminantType →
      Direct.isObjectType discriminantType = true →
      (∀ (sourceState : Runtime.State) (value : Runtime.Value), invariant sourceState →
        sourceState.read discriminant = some value → ObjectTagDiscriminant sourceState value) →
      (∀ alt ∈ alternatives, Direct.emitJoinPoints directContext alt.getCode = .ok []) →
      ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        executionContinuation.callContinuation = returnContinuation →
        ∀ (clightTail : List Clight.Statement) (sourceJoins : JoinEnv)
          (sourceResult : ExecResult (Runtime.model primitives)),
          (∀ alt ∈ alternatives,
            ∀ armContinuation : ClightSemantics.Continuation (clightModel program runtime),
              armContinuation.callContinuation = returnContinuation →
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime primitives projectionIds directContext lowered
                functionContinuation armContinuation targetLocals rootAllocation sourceJoins
                sourceResult resultRelation alt.getCode [] root (entryPremises := premises)) →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
            program runtime primitives projectionIds directContext lowered functionContinuation
            executionContinuation targetLocals rootAllocation sourceJoins sourceResult
            resultRelation (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
            clightTail root (entryPremises := premises)

/-- At the trivial invariant every object `cases` is simulated: no local holds a constructor
value in every state (`ObjectTagDiscriminant.not_forall`), so the premise `discriminantShape`
fails. -/
instance ObjectCasesPremised.true {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives} {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation returnContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {root : Option LexicalRoot} :
    ObjectCasesPremised (fun _ => True) program runtime primitives projectionIds directContext
      lowered functionContinuation returnContinuation targetLocals rootAllocation reserved
      rootMemory returnType resultRelation premises root where
  simulate := by
    intro _ _ discriminant _ _ _ _ discriminantShape
    exact (ObjectTagDiscriminant.not_forall discriminant fun state value =>
      discriminantShape state value trivial).elim

/--
**Object `cases` with entry premises.** Let the program contain the Clight1 `lean_obj_tag`
header slice, at runtime `IsScalarRuntimeLayer.extend base`, with `lean_obj_tag` not shadowed by
a local (`objectTagAbsent`). Then `ObjectCasesPremised` holds at every invariant, result relation
and call continuation `returnContinuation`, and at every list of entry premises that `keeps`
survive the setup call of `lean_obj_tag` (`KeepsPreserveTarget`; the empty list by default): a
`cases` on a local of object type that holds a constructor value in every source state of the
invariant, whose arms emit no join point, has `LocatedRecursiveWith` followed by every Clight
tail at every lexical root, when every arm has it at the empty tail and the same root under every
continuation with the call continuation `returnContinuation`. The emitter lowers it to an `if`
(`LocatedEntryRelation.framedObjectTagIfRecursive`, the arms under
`afterSourceSeq clightTail executionContinuation`) or a `switch`
(`LocatedEntryRelation.framedObjectTagSwitchJoinsRecursive` at empty join points), as
`caseAlternativesUseSwitch` selects.
Claim level (1).
-/
theorem ObjectCasesPremised.of_objectTag
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation returnContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {root : Option LexicalRoot}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        LeanObjectTagClight.objectType (IsScalarRuntimeLayer.tagIds ids))
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (keeps : ∀ premise ∈ premises, KeepsPreserveTarget premise := by
      intro _ member; cases member) :
    ObjectCasesPremised invariant program (IsScalarRuntimeLayer.extend base) primitives
      projectionIds directContext lowered functionContinuation returnContinuation targetLocals
      rootAllocation reserved rootMemory returnType resultRelation premises root where
  simulate := by
    intro _ _ _ alternatives _ discriminantLookup objectType discriminantShape armsJoins
      executionContinuation sameCall clightTail _ _ armsRecursive
    cases route : caseAlternativesUseSwitch alternatives with
    | false =>
        exact LocatedEntryRelation.framedObjectTagIfRecursive slice identifier leanObjectType
          compatibility objectTagAbsent discriminantLookup objectType
          (.of_shape slice discriminantShape) route
          armsJoins
          (fun alt member => armsRecursive alt member _
            ((ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
              executionContinuation).trans sameCall))
          keeps
    | true =>
        exact LocatedEntryRelation.framedObjectTagSwitchJoinsRecursive slice identifier
          leanObjectType objectTagAbsent discriminantLookup objectType
          (.of_shape slice discriminantShape) route
          (by
            intro alt member _ _ _ _ lowering armContinuation armCall
            rw [lowering.clightJoins_eq_nil (armsJoins alt member)]
            exact
              (armsRecursive alt member armContinuation (armCall.trans sameCall)).mono_invariant
                fun _ held => held.1)
          keeps

/--
`ObjectCasesSimulated invariant program runtime … returnType root`: every object `cases` has the
framed simulation under extending join environments (`FramedLocatedRecursiveUnder`) from that of
its arms. A `cases` on a local `discriminant` of object type in the emitter context, which holds a
constructor value (`ObjectTagDiscriminant`) in every source state with `invariant` and whose arms
emit no join point, has it at every join environment `env`, execution continuation and Clight
tail, when every arm has it at `env` and the empty tail under every continuation with the same
call continuation. `JoinBodyReady.framedUnder` takes it for the object `cases` of a body; it
holds whenever `ObjectCasesPremised` holds at every call continuation, the framed result relation
and no entry premise (`ObjectCasesSimulated.of_premised`, an instance).
-/
class ObjectCasesSimulated (invariant : Runtime.State → Prop) (program : CheckedProgram)
    (runtime : Runtime.Interface) (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers) (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation : ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
    (returnType : Expr) (root : Option LexicalRoot) : Prop where
  /-- The simulation of an object `cases` from the simulations of its arms. -/
  simulate :
    ∀ ⦃env : JoinEnv⦄ ⦃typeName : Name⦄ ⦃resultType : Expr⦄ ⦃discriminant : FVarId⦄
      ⦃alternatives : List (Alt .impure)⦄ ⦃discriminantType : Expr⦄,
      directContext.localType discriminant = some discriminantType →
      Direct.isObjectType discriminantType = true →
      (∀ (sourceState : Runtime.State) (value : Runtime.Value), invariant sourceState →
        sourceState.read discriminant = some value → ObjectTagDiscriminant sourceState value) →
      (∀ alt ∈ alternatives, Direct.emitJoinPoints directContext alt.getCode = .ok []) →
      ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
        ⦃clightTail : List Clight.Statement⦄,
        (∀ alt ∈ alternatives,
          ∀ armContinuation : ClightSemantics.Continuation (clightModel program runtime),
            armContinuation.callContinuation = executionContinuation.callContinuation →
            FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
              directContext lowered functionContinuation armContinuation targetLocals
              rootAllocation reserved rootMemory returnType env alt.getCode [] root) →
        FramedLocatedRecursiveUnder invariant program runtime primitives projectionIds
          directContext lowered functionContinuation executionContinuation targetLocals
          rootAllocation reserved rootMemory returnType env
          (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) clightTail root

/-- `ObjectCasesSimulated` from `ObjectCasesPremised` at every call continuation, at the framed
result relation of that call continuation (`FramedLocatedRecursiveOn`) and no entry premise: the
arms run under continuations with the call continuation of the execution continuation, so they
have the same result relation. At the trivial invariant its premise is the instance
`ObjectCasesPremised.true`; at runtime `IsScalarRuntimeLayer.extend base` it is
`ObjectCasesPremised.of_objectTag`. -/
instance ObjectCasesSimulated.of_premised {invariant : Runtime.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {root : Option LexicalRoot}
    [casesPremised :
      ∀ returnContinuation : ClightSemantics.Continuation (clightModel program runtime),
        ObjectCasesPremised invariant program runtime primitives projectionIds directContext
          lowered functionContinuation returnContinuation targetLocals rootAllocation reserved
          rootMemory returnType
          (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
            (ResultRelation program runtime primitives projectionIds returnContinuation
              targetLocals rootAllocation))
          [] root] :
    ObjectCasesSimulated invariant program runtime primitives projectionIds directContext
      lowered functionContinuation targetLocals rootAllocation reserved rootMemory returnType
      root where
  simulate := by
    intro _ _ _ _ _ _ discriminantLookup objectType discriminantShape armsJoins
      executionContinuation clightTail armsRecursive sourceJoins sourceExtends sourceResult
    exact (casesPremised executionContinuation.callContinuation).simulate discriminantLookup
      objectType discriminantShape armsJoins rfl clightTail sourceJoins sourceResult
      fun alt member armContinuation armCall => by
        rw [← armCall]
        exact armsRecursive alt member armContinuation armCall sourceExtends sourceResult

end CertiLean.CompCert.V318.Concrete.Runtime
