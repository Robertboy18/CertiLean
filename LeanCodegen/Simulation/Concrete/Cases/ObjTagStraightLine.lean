/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Cases.ObjTag
import LeanCodegen.Simulation.Concrete.Data.Root

/-!
# Object-discriminant `cases` with straight-line arms

`LocatedEntryRelation.objectTagIfStraightLineRecursive` gives
the recursive basic-block simulation of a two-constructor `cases` on an
object discriminant, lowered to `if (lean_obj_tag(x) == c) ... else ...`, when
both arms satisfy `StraightLineReady`. It instantiates the arm premise of
`objectTagIfSimulation` with `straightLineRecursive`: the selected arm is one
of the two bodies, its join-point emission is empty, so its lowered tail is
`[]`, and the root world extends the arm world through the world reached
after the tag comparison.

`LocatedRoot.body_of_objectTagStraightLine` lifts it to the
exact generated-body certificate of an emitted function whose body is such a
`cases`, entered at its located root.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC.GeneratedMain

namespace LocatedEntryRelation

/-- Recursive basic-block simulation, pinned to the source result and related
by `ResultRelation` at `rootAllocation`, of a located two-constructor
`cases` on an object discriminant with empty lowered tail, when both
constructor bodies are `StraightLineReady` and the runtime is
`IsScalarRuntimeLayer.extend base`. The hypotheses are those of
`objectTagIfSimulation` (slice, `lean_obj_tag` identifier, object type,
literal compatibility, absent `lean_obj_tag` local, discriminant type and
shape) together with those of `straightLineRecursive` (checked program,
direct context, emitted function names, box and literal header boundaries,
literal refinement, typed source state, and `rootAllocation.Extends world`). -/
theorem objectTagIfStraightLineRecursive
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
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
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
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        LeanObjectTagClight.objectType (IsScalarRuntimeLayer.tagIds ids))
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (firstReady : StraightLineReady firstBody)
    (secondReady : StraightLineReady secondBody)
    (located :
      LocatedEntryRelation program
        (IsScalarRuntimeLayer.extend base) projectionIds directContext
        lowered.function lowered.stringTable continuation loweringState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState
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
            continuation.callContinuation targetLocals rootAllocation)
          sourceResult)
        directContext LP64ClightContext.context loweringState
        (Laws.Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
        lowered.function continuation targetLocals targetTemps targetMemory
        sourceJoins sourceState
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
  have ready : StraightLineReady armCode := by
    have shape := selectAlt?_twoConstructors selection
    split at shape
    · subst shape
      exact firstReady
    · subst shape
      exact secondReady
  obtain ⟨surfaceJoins, joinsInitialState, joinsFinalState, joinsEmission,
    joinsLowering⟩ := joins
  rw [ready.emitJoinPoints_eq] at joinsEmission
  cases joinsEmission
  have tail : armTail = [] := by
    simp [ToClight.lowerStatements, pure, StateT.pure, Except.pure,
      StateT.run] at joinsLowering
    exact joinsLowering.1
  subst tail
  exact
    straightLineRecursive checkedProgramInput directContext_eq functionNames
      boxHeader literalHeader literalRefinement ready armLocated sourceTyped
      (rootExtension.trans extension) armExecution

end LocatedEntryRelation

namespace LocatedRoot

/-- Generated-body certificate, for the result relation
`ResultRelation` rooted at `rootAllocation`, of an emitted function
entered at its located root whose body is a two-constructor `cases` on an
object discriminant with `StraightLineReady` constructor bodies, under the
runtime `IsScalarRuntimeLayer.extend base`. A `cases` emits no nested join
point, so this is `body_of_located` with the recursive simulation
`LocatedEntryRelation.objectTagIfStraightLineRecursive` at the
root's located entry, and the hypotheses are the ones it takes. -/
theorem body_of_objectTagStraightLine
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
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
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
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        LeanObjectTagClight.objectType (IsScalarRuntimeLayer.tagIds ids))
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (firstReady : StraightLineReady firstBody)
    (secondReady : StraightLineReady secondBody)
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
      LocatedEntryRelation.objectTagIfStraightLineRecursive
        checkedProgramInput directContext_eq functionNames boxHeader
        literalHeader literalRefinement slice identifier leanObjectType
        compatibility firstReady secondReady located objectTagAbsent
        discriminantLookup objectType discriminantShape sourceTyped
        rootExtension sourceExecution

end LocatedRoot

end LeanCodegen.CompCert.V318.Concrete.Runtime
