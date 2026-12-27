/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Run
public import CertiLean.Simulation.Concrete.Heap.StaticsCall
public import CertiLean.Simulation.Concrete.Jump.Returning

/-!
# The counted call of a callee with join points from caller worlds with a premise

`CountedClightCallReturnAt.of_joinedRecursive`: let `callee` be a callee whose body may declare
join points (`JoinedCallee`), whose body has a counted simulation from `headroom` to
`finalHeadroom` at the fact `fact` (`CountedReturnRecursive`), with lexical entries anchored at the
parameters and body of the callee, at every Clight tail that is empty when the body emits no join
point, for the root memory and `reserved` blocks of every caller world that satisfies `premise` and
every root world extending that caller world. Then the Clight function of `callee` has the
top-level counted call `CountedClightCallReturnAt premise` from the arguments that bind its
parameters. A premise of the caller's world serves a body whose simulation needs it at the entry,
such as the scalar areas of the source heap's objects in the caller's memory (`ScalarHeapReady`)
for a body that reads scalar fields.

`CountedClightCallReturnAt.of_joinedRecursiveWith` is the general form: the body simulation may
need further entry premises `extras`, which hold at the callee's entry when `premise` holds in the
caller's world (`entryExtras`). It is `JoinedCallee.returning_keptWith` at the entry premises
`CountsReady headroom`, `fact` and `extras` and the final counts `CountsReady finalHeadroom`.
`CountedClightCallReturnAt.of_joinedRecursive` is its instance at no further entry premise, and
`CountedClightCallReturn.of_joinedRecursive` that one's instance at the premise that every caller
world satisfies. The result holds for every program, runtime, primitives, premise, list of entry
premises and callee.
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

/--
**The top-level counted call of a callee whose body may declare join points, from caller worlds
with a premise, at further entry premises, from the arguments that are not void (claim level
(1)).** Let `callee` be a callee whose body `callee.code` has a counted simulation called with
`stop` from `headroom` to `finalHeadroom` with lexical entries anchored at the parameters of the
callee that are not void (the parameters of its C definition) and its body, from the entry premises
`CountsReady headroom`, `fact` and `extras`, for every caller world whose `reserved` blocks, world
`allocation` and memory `memory` satisfy `premise`, at the root memory `memory`, every entry
locals, root world extending `allocation` and Clight tail that is empty when the body emits no join
point (`recursive`), of the source run to `.returned result bodyState`. Let every premise of
`extras` hold at the entry state `entryState`, in every world extending a caller world that
satisfies `premise` and related to `state`, and every memory preserving the caller's blocks
(`entryExtras`). When `bindParams` binds the parameters of `callee.declaration` to `arguments` in
the frame `Source.Model.enter state`, giving a source state typed by the body's context that
satisfies `fact`, and the body runs from it to `result` in `bodyState`, the Clight function
`callee.lowered.function` has a `CountedClightCallReturnAt premise` from `headroom` to
`finalHeadroom` from the arguments it takes, the entries of `arguments` at the parameters that are
not void (`nonvoidEntries`), from `state` to `Source.Model.leave state bodyState` with `result`,
of the generated type `callee.declaration.type`. It is `JoinedCallee.returning_keptWith`; the
counts reach the entry as binding the parameters keeps the heap (`CountsReady.of_bindParams`), and
the counts after the return are those of the body's result relation.
-/
theorem CountedClightCallReturnAt.entries_of_joinedRecursiveWith
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {extras : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        premise reserved allocation memory →
        ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              callee.lowered.function entryLocals →
          ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          ∀ (clightTail : List Clight.Statement),
            (Direct.emitJoinPoints callee.directContext callee.code = .ok [] →
              clightTail = []) →
            LocatedRecursiveWith (some ⟨reserved, memory, default⟩) none program runtime
              primitives projectionIds callee.directContext callee.lowered .stop .stop entryLocals
              rootAllocation JoinEnv.empty (.returned result bodyState)
              (FramedResultRelation reserved memory callee.declaration.type
                (CountedResultRelation program runtime primitives projectionIds
                  (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation
                  finalHeadroom))
              callee.code clightTail
              (some ⟨callee.declaration.params.toList.filter fun parameter =>
                !parameter.type.isVoid, callee.code⟩)
              (entryPremises :=
                CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extras))
    (entryExtras :
      ∀ (reserved : Block → Prop) (allocation entryAllocation : BlockAllocation)
        (memory entryMemory : Memory.State),
        premise reserved allocation memory →
        AllocationStateRelation projectionIds reserved allocation state memory →
        allocation.Extends entryAllocation → memory.PreservesExistingBlocks entryMemory →
        ∀ extra ∈ extras, extra entryAllocation entryState entryMemory)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturnAt premise program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues relation counts valid holds related casted
  exact callee.returning_keptWith (invariant := none) (kept := reserved)
    (premises := CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extras)
    (resultRelation := fun entryLocals rootAllocation =>
      CountedResultRelation program runtime primitives projectionIds
        (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation
        finalHeadroom)
    (final := fun finalAllocation finalMemory =>
      CountsReady finalHeadroom finalAllocation (Source.Model.leave state bodyState) finalMemory)
    (fun entryLocals allocated rootAllocation extension clightTail joinFree =>
      recursive reserved allocation memory holds entryLocals allocated rootAllocation extension
        clightTail joinFree)
    (fun _ _ target resultRelated => by
      cases target with
      | returning resultValue returnContinuation finalMemory =>
          obtain ⟨rfl, finalAllocation, extension, finalRelation, finalCounts, valueRelated⟩ :=
            resultRelated
          exact
            ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation,
              fun address object lookup => finalCounts address object lookup, valueRelated⟩
      | _ => cases resultRelated)
    bound typed trivial execution relation valid related casted
    fun _ _ entryExtension preservation entryPremise member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact counts.of_bindParams relation bound entryExtension preservation
      rcases List.mem_cons.mp member with rfl | member
      · exact entryFact
      · exact entryExtras reserved allocation _ memory _ holds relation entryExtension preservation
          entryPremise member

/--
**The top-level counted call of a callee whose body may declare join points, from caller worlds
with a premise, at further entry premises (compiler IR → C refinement).** Let `callee` be a callee whose body
`callee.code` has a counted simulation called with `stop` from `headroom` to `finalHeadroom` with
lexical entries anchored at the parameters and body of the callee, from the entry premises
`CountsReady headroom`, `fact` and `extras`, for every caller world whose `reserved` blocks, world
`allocation` and memory `memory` satisfy `premise`, at the root memory `memory`, every entry
locals, root world extending `allocation` and Clight tail that is empty when the body emits no join
point (`recursive`), of the source run to `.returned result bodyState`. Let every premise of
`extras` hold at the entry state `entryState`, in every world extending a caller world that
satisfies `premise` and related to `state`, and every memory preserving the caller's blocks
(`entryExtras`). When `bindParams` binds the parameters of `callee.declaration` to `arguments` in
the frame `Source.Model.enter state`, giving a source state typed by the body's context that
satisfies `fact`, and the body runs from it to `result` in `bodyState`, the Clight function
`callee.lowered.function` has a `CountedClightCallReturnAt premise` from `headroom` to
`finalHeadroom` from `arguments`, from `state` to `Source.Model.leave state bodyState` with
`result`, of the generated type `callee.declaration.type`. Argument values cast to the C parameters
are as many as the parameters, so no parameter is void (`ArgumentsRelation.filter_nonvoid`), the
root anchored at all parameters is the root of the parameters that are not void, and the related
argument values are those of all the arguments (`ArgumentsRelation.nonvoid`):
`CountedClightCallReturnAt.entries_of_joinedRecursiveWith`.
-/
theorem CountedClightCallReturnAt.of_joinedRecursiveWith
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {extras : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        premise reserved allocation memory →
        ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              callee.lowered.function entryLocals →
          ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          ∀ (clightTail : List Clight.Statement),
            (Direct.emitJoinPoints callee.directContext callee.code = .ok [] →
              clightTail = []) →
            LocatedRecursiveWith (some ⟨reserved, memory, default⟩) none program runtime
              primitives projectionIds callee.directContext callee.lowered .stop .stop entryLocals
              rootAllocation JoinEnv.empty (.returned result bodyState)
              (FramedResultRelation reserved memory callee.declaration.type
                (CountedResultRelation program runtime primitives projectionIds
                  (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation
                  finalHeadroom))
              callee.code clightTail (some ⟨callee.declaration.params.toList, callee.code⟩)
              (entryPremises :=
                CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extras))
    (entryExtras :
      ∀ (reserved : Block → Prop) (allocation entryAllocation : BlockAllocation)
        (memory entryMemory : Memory.State),
        premise reserved allocation memory →
        AllocationStateRelation projectionIds reserved allocation state memory →
        allocation.Extends entryAllocation → memory.PreservesExistingBlocks entryMemory →
        ∀ extra ∈ extras, extra entryAllocation entryState entryMemory)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturnAt premise program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues relation counts valid holds related casted
  have length : callee.declaration.params.toList.length = arguments.length :=
    bindParams_length_eq_of_some bound
  have keep := related.filter_nonvoid length callee.parameters_length casted
  exact CountedClightCallReturnAt.entries_of_joinedRecursiveWith callee
    (by rw [keep]; exact recursive) entryExtras bound typed entryFact execution reserved
    allocation memory argumentValues relation counts valid holds
    (related.nonvoid length callee.parameters_length casted) casted

/--
**The top-level counted call of a callee whose body may declare join points, from caller worlds
with a premise (compiler IR → C refinement).** Let `callee` be a callee whose body `callee.code` has a counted
simulation called with `stop` from `headroom` to `finalHeadroom` and the fact `fact`
(`CountedReturnRecursive`) with lexical entries anchored at the parameters and body of the callee,
for every caller world whose `reserved` blocks, world `allocation` and memory `memory` satisfy
`premise`, at the root memory `memory`, every entry locals, root world extending `allocation` and
Clight tail that is empty when the body emits no join point (`recursive`), of the source run to
`.returned result bodyState`. When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `fact`, and the body runs from it to `result` in `bodyState`, the Clight
function `callee.lowered.function` has a `CountedClightCallReturnAt premise` from `headroom` to
`finalHeadroom` from `arguments`, from `state` to `Source.Model.leave state bodyState` with
`result`, of the generated type `callee.declaration.type`. It is
`CountedClightCallReturnAt.of_joinedRecursiveWith` at no further entry premise.
-/
theorem CountedClightCallReturnAt.of_joinedRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        premise reserved allocation memory →
        ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              callee.lowered.function entryLocals →
          ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          ∀ (clightTail : List Clight.Statement),
            (Direct.emitJoinPoints callee.directContext callee.code = .ok [] →
              clightTail = []) →
            CountedReturnRecursive program runtime primitives projectionIds
              callee.directContext callee.lowered .stop .stop entryLocals rootAllocation
              reserved memory callee.declaration.type JoinEnv.empty
              (.returned result bodyState) headroom finalHeadroom fact callee.code
              (some ⟨callee.declaration.params.toList, callee.code⟩) clightTail)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturnAt premise program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  CountedClightCallReturnAt.of_joinedRecursiveWith callee (extras := []) recursive
    (fun _ _ _ _ _ _ _ _ _ _ member => nomatch member) bound typed entryFact execution

end CertiLean.CompCert.V318.Concrete.Runtime
