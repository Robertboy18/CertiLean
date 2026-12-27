/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.ApplicationLet
public import CertiLean.Simulation.Concrete.Heap.Counted.ObjTag
public import CertiLean.Simulation.Concrete.Heap.Header.Keeps

/-!
# Object `cases` on a discriminant of any kind in the closure simulations

`ClosureCountedRecursiveWith.objectTag` gives the closure simulation at further entry premises
`extra` (`ClosureCountedRecursiveWith`) of an object `cases`, emitted as an `if` or a `switch` on
`lean_obj_tag`, from those of its arms at the same premises, when the callee `lean_obj_tag` returns
the source case tag of the discriminant at every entry of these premises (`ObjectTagCalleeRuns`). It
is `LocatedEntryRelation.countedObjectTagRecursive` at the further premises of the closure blocks
and `extra`. Its setup call keeps the closure blocks
(`EmbeddedClosureHeapRelation.keepsPreserveTarget`) and, by `keeps`, every member of `extra`.

`ClosureCountedRecursiveWith.objectTagOthers` is its corollary when one member of `extra` gives
`OtherHeaders` and every source state of `fact` holds a tagged scalar below `2^32` or a heap object
of any kind (`ObjectHeaderDiscriminant`) in the discriminant. The discriminant need not be a
constructor: it may be a closure, a string, a big number, an array or any other heap object. The
callee `lean_obj_tag` runs at every entry because the allocation state relation and `OtherHeaders`
give the header relation of the whole heap (`ObjectTagCalleeRuns.of_others`). At a discriminant of
constructor kind (`ObjectTagDiscriminant`) the callee runs at every list of premises
(`ObjectTagCalleeRuns.of_shape`).

This holds for every program, runtime `IsScalarRuntimeLayer.extend base` with the `lean_obj_tag`
slice, headroom, fact, closure code, further premises, result relation and arms.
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
open CertiLean.EmitC.GeneratedMain

section

variable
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
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {discriminantType : Expr}
    {code : Name → Value}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" = some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)

include slice identifier leanObjectType compatibility objectTagAbsent discriminantLookup objectType

/--
**Closure-counted object `cases`.** At runtime `IsScalarRuntimeLayer.extend base` with the Clight1
`lean_obj_tag` slice, a `cases` on the local `discriminant` of object type has the closure
simulation at `code`, `headroom`, `fact` and the further entry premises `extra`
(`ClosureCountedRecursiveWith`) when every arm emits no join point and has it at every execution
continuation with the call continuation of `executionContinuation`, the callee `lean_obj_tag`
returns the source case tag of `discriminant` at every entry of the premises of
`ClosureCountedRecursiveWith` (`tagCallee`, `ObjectTagCalleeRuns`) and every member of `extra`
survives target-only activity that preserves every existing block (`keeps`).
-/
theorem ClosureCountedRecursiveWith.objectTag
    (tagCallee :
      ObjectTagCalleeRuns program base ids projectionIds fact
        (CountsReady headroom :: (fun _ sourceState _ => fact sourceState) ::
          (fun allocation sourceState targetMemory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory) ::
            extra)
        discriminant)
    (keeps : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (armsJoins :
      ∀ alt ∈ alternatives, Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        ∀ armContinuation :
            ClightSemantics.Continuation
              (clightModel program (IsScalarRuntimeLayer.extend base)),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          ClosureCountedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives
            projectionIds directContext lowered functionContinuation armContinuation targetLocals
            rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation code
            headroom fact extra alt.getCode) :
    ClosureCountedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation code headroom
      fact extra (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) :=
  LocatedEntryRelation.countedObjectTagRecursive
    (extra :=
      (fun allocation sourceState targetMemory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory) ::
        extra)
    slice identifier leanObjectType compatibility objectTagAbsent discriminantLookup objectType
    tagCallee armsJoins armsRecursive
    (keeps := fun premise member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact EmbeddedClosureHeapRelation.keepsPreserveTarget code
      · exact keeps premise member)

end

/--
**Closure-counted object `cases` on a discriminant of any kind.** At runtime
`IsScalarRuntimeLayer.extend base` with the Clight1 `lean_obj_tag` slice, a `cases` on the local
`discriminant` of object type has the closure simulation at `code`, `headroom`, `fact` and the
further entry premises `extra` (`ClosureCountedRecursiveWith`) when every arm emits no join point
and has it at every execution continuation with the call continuation of
`executionContinuation`, the member `premise` of `extra` gives `OtherHeaders` (`member`,
`others`), every value of `discriminant` in a source state of `fact` is a tagged scalar below
`2^32` or a heap object of any kind (`discriminants`), and every member of `extra` survives
target-only activity that preserves every existing block (`keeps`).
-/
theorem ClosureCountedRecursiveWith.objectTagOthers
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
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {discriminantType : Expr}
    {code : Name → Value}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {premise : BlockAllocation → Runtime.State → Memory.State → Prop}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" = some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (member : premise ∈ extra)
    (others :
      ∀ allocation state memory, premise allocation state memory →
        OtherHeaders allocation.embedding state.heap memory)
    (discriminants :
      ∀ (sourceState : Runtime.State) (value : Runtime.Value),
        fact sourceState →
        sourceState.read discriminant = some value →
        ObjectHeaderDiscriminant sourceState value)
    (keeps : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (armsJoins :
      ∀ alt ∈ alternatives, Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        ∀ armContinuation :
            ClightSemantics.Continuation
              (clightModel program (IsScalarRuntimeLayer.extend base)),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          ClosureCountedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives
            projectionIds directContext lowered functionContinuation armContinuation targetLocals
            rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation code
            headroom fact extra alt.getCode) :
    ClosureCountedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation code headroom
      fact extra (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) :=
  ClosureCountedRecursiveWith.objectTag slice identifier leanObjectType compatibility
    objectTagAbsent discriminantLookup objectType
    (.of_others slice
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))) others
      discriminants)
    keeps armsJoins armsRecursive

end CertiLean.CompCert.V318.Concrete.Runtime
