/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Cases.ObjTag
public import CertiLean.Simulation.Concrete.Data.Root

import all CertiLean.Simulation.Concrete.Cases.ObjTag
import all Lean.Compiler.LCNF.Basic

/-!
# Object-discriminant `cases` with recursively simulated arms

`LocatedEntryRelation.objectTagIfLocatedRecursive` gives the
recursive basic-block simulation of a two-constructor `cases` on an object
discriminant, lowered to `if (lean_obj_tag(x) == c) ... else ...`, from a
recursive simulation (`LocatedRecursive`) of each constructor body whose
join-point emission is empty. It instantiates the arm premise of
`objectTagIfSimulation`: the selected arm is one of the two bodies, so its
lowered tail is `[]`, and the root world extends the arm world through the
world reached after the tag comparison. Arms composed from step lemmas such
as `LocatedRecursiveWith.projectionLet` and `LocatedRecursiveWith.unboxLet` can therefore sit
under an object `cases`; `objectTagIfStraightLineRecursive` covers the
special case of `StraightLineReady` arms.

The discriminant shape (`ObjectTagDiscriminant`) is a premise about the
source state at the `cases`, so the step is not itself a `LocatedRecursive`.
`LocatedRoot.body_of_objectTagRecursive` lifts it to the
exact generated-body certificate of an emitted function whose body is such a
`cases`, entered at its located root.
-/

@[expose] public section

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
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC.GeneratedMain

namespace LocatedEntryRelation

/-- Recursive basic-block simulation, pinned to the source result and related
by `ResultRelation` at `rootAllocation`, of a located two-constructor
`cases` on an object discriminant with empty lowered tail, under the runtime
`IsScalarRuntimeLayer.extend base`, when each constructor body emits no join
point and has a recursive simulation (`LocatedRecursive`) at the same function
and execution continuations, target locals, root world, join environment and
source result. The other hypotheses are those of `objectTagIfSimulation`
(slice, `lean_obj_tag` identifier, object type, literal compatibility, absent
`lean_obj_tag` local, discriminant type and shape), the typed source state and
`rootAllocation.Extends world`. -/
theorem objectTagIfLocatedRecursive
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody : Code .impure}
    {discriminantType : Expr}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (firstJoins : Direct.emitJoinPoints directContext firstBody = .ok [])
    (secondJoins : Direct.emitJoinPoints directContext secondBody = .ok [])
    (firstRecursive :
      LocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives
        projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult
        firstBody)
    (secondRecursive :
      LocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives
        projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult
        secondBody)
    (located :
      LocatedEntryRelation program
        (IsScalarRuntimeLayer.extend base) projectionIds directContext
        lowered.function lowered.stringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        [])
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (discriminantShape :
      ∀ value, sourceState.read discriminant = some value →
        ObjectTagDiscriminant sourceState value)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        sourceResult) :
    Nonempty
      (RecursiveSimulation.RecursiveBasicBlockSimulation
        (PinnedResultRelation
          (ResultRelation program
            (IsScalarRuntimeLayer.extend base) primitives projectionIds
            executionContinuation.callContinuation targetLocals rootAllocation)
          sourceResult)
        directContext LP64ClightContext.context loweringState
        (Laws.Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
        lowered.function executionContinuation targetLocals targetTemps
        targetMemory sourceJoins sourceState
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        sourceResult []) := by
  refine
    objectTagIfSimulation slice identifier leanObjectType compatibility located
      objectTagAbsent discriminantLookup objectType discriminantShape
      sourceExecution ?_
  intro armLoweringState armTemps armAllocation armMemory armTail tag armCode
    selection joins extension armLocated armExecution
  obtain ⟨surfaceJoins, joinsInitialState, joinsFinalState, joinsEmission,
    joinsLowering⟩ := joins
  have tail :
      Direct.emitJoinPoints directContext armCode = .ok [] → armTail = [] := by
    intro armJoins
    rw [armJoins] at joinsEmission
    cases joinsEmission
    simp [ToClight.lowerStatements, pure, StateT.pure, Except.pure,
      StateT.run] at joinsLowering
    exact joinsLowering.1
  have shape := selectAlt?_twoConstructors selection
  split at shape
  · subst shape
    cases tail firstJoins
    exact
      firstRecursive armLocated sourceTyped (rootExtension.trans extension)
        armExecution
  · subst shape
    cases tail secondJoins
    exact
      secondRecursive armLocated sourceTyped (rootExtension.trans extension)
        armExecution

end LocatedEntryRelation

namespace LocatedRoot

/-- Generated-body certificate, for the result relation
`ResultRelation` rooted at `rootAllocation`, of an emitted function
entered at its located root whose body is a two-constructor `cases` on an
object discriminant, under the runtime `IsScalarRuntimeLayer.extend base`,
when each constructor body emits no join point and has a recursive simulation
(`LocatedRecursive`) under the function's own continuation. A `cases` emits no
nested join point, so this is `body_of_located` with the recursive
simulation `LocatedEntryRelation.objectTagIfLocatedRecursive`
at the root's located entry, and the hypotheses are the ones it takes. -/
theorem body_of_objectTagRecursive
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {entryLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {entryTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation allocation : BlockAllocation}
    {outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody : Code .impure}
    {discriminantType : Expr}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program (IsScalarRuntimeLayer.extend base)
        projectionIds directContext lowered continuation entryLocals
        entryTemps allocation outerMemory sourceJoins sourceState
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        emitted)
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (firstJoins : Direct.emitJoinPoints directContext firstBody = .ok [])
    (secondJoins : Direct.emitJoinPoints directContext secondBody = .ok [])
    (firstRecursive :
      LocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives
        projectionIds directContext lowered continuation continuation
        entryLocals rootAllocation sourceJoins sourceResult firstBody)
    (secondRecursive :
      LocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives
        projectionIds directContext lowered continuation continuation
        entryLocals rootAllocation sourceJoins sourceResult secondBody)
    (objectTagAbsent : entryLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (discriminantShape :
      ∀ value, sourceState.read discriminant = some value →
        ObjectTagDiscriminant sourceState value)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        sourceResult) :
    Nonempty
      (BodyCertificate
        (ResultRelation program
          (IsScalarRuntimeLayer.extend base) primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation)
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
        lowered continuation entryLocals entryTemps outerMemory sourceJoins
        sourceState
        (.cases
          (.mk typeName resultType discriminant
            ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
        sourceResult emitted) :=
  root.body_of_located (by simp [Direct.emitJoinPoints, Pure.pure, Except.pure])
    fun located =>
      LocatedEntryRelation.objectTagIfLocatedRecursive slice
        identifier leanObjectType compatibility firstJoins secondJoins
        firstRecursive secondRecursive located objectTagAbsent
        discriminantLookup objectType discriminantShape sourceTyped
        rootExtension sourceExecution

end LocatedRoot

end CertiLean.CompCert.V318.Concrete.Runtime
