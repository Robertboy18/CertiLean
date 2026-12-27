/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Cases.ObjTagHeader

/-!
# The run of the tag callee at the entries of an object `cases`

The framed simulations of an object `cases` emitted as an `if` or a `switch` on `lean_obj_tag`
(`Body/ObjTag.lean`) assume that the Clight1 header `lean_obj_tag` runs on the discriminant to
its source case tag at every entry. This module states that premise and proves it in two ways:

* `ObjectTagCalleeRuns program base ids projectionIds invariant premises discriminant`: at every
  entry whose source state satisfies `invariant` and whose world and target memory satisfy the
  entry premises `premises`, on every value of `discriminant` with source case tag `sourceTag`
  and every related target value, the callee `lean_obj_tag` returns `sourceTag`, which is below
  `2^32`, with a final memory that keeps every existing block;
* `ObjectTagCalleeRuns.of_shape`: it holds at every list of entry premises when every value of
  `discriminant` in the states of `invariant` is a constructor value (`ObjectTagDiscriminant`),
  from the constructor heap relation of the world (`exists_clight1ObjectTagCallee`);
* `ObjectTagCalleeRuns.of_headers`: it holds when the header tag relation of the heap
  (`EmbeddedHeaderHeapRelation`) holds at every such entry (for instance as one of the entry
  premises) and every value of `discriminant` in the states of `invariant` is a tagged scalar
  below `2^32` or a heap object of any kind (`ObjectHeaderDiscriminant`,
  `objectTagCallee_of_headers`).

Both hold for every program, runtime `IsScalarRuntimeLayer.extend base` with the `lean_obj_tag`
slice, invariant and local.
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

/-- At every entry whose source state satisfies `invariant` and whose world `allocation` and
target memory `memory` satisfy the entry premises `premises`, on every value `value` of the local
`discriminant` with source case tag `sourceTag` and every target value related to it, the Clight1
callee `lean_obj_tag` returns `sourceTag`, which is below `2^32`, with a final memory that keeps
every block of `memory`. -/
def ObjectTagCalleeRuns (program : CheckedProgram) (base : Runtime.Interface)
    (ids : InlineHeaderClight.Identifiers) (projectionIds : ProjectionHeaderClight.Identifiers)
    (invariant : Runtime.State → Prop)
    (premises : List (BlockAllocation → Runtime.State → Memory.State → Prop))
    (discriminant : FVarId) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (sourceState : Runtime.State)
    (memory : Memory.State), invariant sourceState →
    (∀ premise ∈ premises, premise allocation sourceState memory) →
    AllocationStateRelation projectionIds reserved allocation sourceState memory →
    ∀ value, sourceState.read discriminant = some value →
    ∀ sourceTag, value.caseTag? sourceState = some sourceTag →
    ∀ {targetValue : Value}, allocation.ValueRelation value targetValue →
    ∀ (result : Clight.Ident)
      (callerLocals :
        ClightSemantics.LocalEnvironment
          (clightModel program (IsScalarRuntimeLayer.extend base)))
      (callerTemps :
        ClightSemantics.TempEnvironment
          (clightModel program (IsScalarRuntimeLayer.extend base))),
      sourceTag < UInt32.size ∧
        ∃ finalMemory,
          Nonempty
              (InternalCalleeExecution
                (clightModel program (IsScalarRuntimeLayer.extend base))
                (Laws.Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
                (Clight1Header.objectTagFunction ids) targetValue
                (.int (UInt32.ofNat sourceTag)) result callerLocals callerTemps
                memory finalMemory) ∧
            memory.PreservesExistingBlocks finalMemory

namespace ObjectTagCalleeRuns

variable {program : CheckedProgram} {base : Runtime.Interface}
  {ids : InlineHeaderClight.Identifiers} {projectionIds : ProjectionHeaderClight.Identifiers}
  {invariant : Runtime.State → Prop}
  {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
  {discriminant : FVarId}

/-- **The callee runs on a constructor discriminant.** When every value of `discriminant` in the
source states of `invariant` is a constructor value (`ObjectTagDiscriminant`), the callee runs at
every entry, at every list of entry premises (`exists_clight1ObjectTagCallee`). -/
theorem of_shape (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (discriminantShape :
      ∀ (sourceState : Runtime.State) (value : Runtime.Value),
        invariant sourceState →
        sourceState.read discriminant = some value →
        ObjectTagDiscriminant sourceState value) :
    ObjectTagCalleeRuns program base ids projectionIds invariant premises discriminant :=
  fun _ _ sourceState _ holds _ relation value read _ tagRead _ valueRelated =>
    exists_clight1ObjectTagCallee program base slice relation valueRelated
      (discriminantShape sourceState value holds read) tagRead

/-- **The callee runs on a discriminant of any kind under the header tag relation.** When the
header tag relation of the heap (`EmbeddedHeaderHeapRelation`) holds at every entry whose source
state satisfies `invariant` and whose world and target memory satisfy `premises` (`headers`: for
instance when it is one of the entry premises, or from the constructor and closure heap relations
on a heap of constructors and closures, `EmbeddedHeaderHeapRelation.ofConstructorsClosures`) and
every value of `discriminant` in the source states of `invariant` is a tagged scalar below `2^32`
or a heap object of any kind (`ObjectHeaderDiscriminant`), the callee runs at every entry
(`objectTagCallee_of_headers`). -/
theorem of_headers (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (headers :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (sourceState : Runtime.State)
        (memory : Memory.State), invariant sourceState →
        (∀ premise ∈ premises, premise allocation sourceState memory) →
        AllocationStateRelation projectionIds reserved allocation sourceState memory →
        EmbeddedHeaderHeapRelation allocation.embedding sourceState.heap memory)
    (discriminants :
      ∀ (sourceState : Runtime.State) (value : Runtime.Value),
        invariant sourceState →
        sourceState.read discriminant = some value →
        ObjectHeaderDiscriminant sourceState value) :
    ObjectTagCalleeRuns program base ids projectionIds invariant premises discriminant :=
  fun reserved allocation sourceState memory holds held relation =>
    objectTagCallee_of_headers program base slice relation
      (headers reserved allocation sourceState memory holds held relation)
      (discriminants sourceState · holds)

end ObjectTagCalleeRuns

end CertiLean.CompCert.V318.Concrete.Runtime
