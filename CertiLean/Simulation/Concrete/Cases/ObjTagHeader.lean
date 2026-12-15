/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Cases.ObjTag
import CertiLean.Simulation.Concrete.Heap.HeaderHeap

/-!
# The tag of an object of any kind

`exists_clight1ObjectTagCallee` runs `lean_obj_tag` on a constructor discriminant, whose tag the
constructor heap relation holds. A case split with a `default` arm also reaches heap objects of
other kinds (closures, arrays, strings, ...); their tag is held by the header tag relation
`EmbeddedHeaderHeapRelation`, which states the `m_tag` byte of every heap object.

* `ObjectHeaderDiscriminant state value`: `value` is a tagged scalar whose payload is below
  `2 ^ 32`, or a heap object of any kind;
* `ObjectHeaderDiscriminant.of_objectTag`: every constructor discriminant
  (`ObjectTagDiscriminant`) is one;
* `exists_clight1ObjectTagHeaderCallee`: the Clight1 `lean_obj_tag` callee on the target value of
  such a discriminant returns its source case tag, below `2 ^ 32`, with a final memory that
  preserves every block of the entry memory, in every world with the header tag relation;
* `objectTagCallee_of_headers`: the same for every value read for a local, the callee premise
  of `LocatedEntryRelation.objectTagIfSimulation_of_callee`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement

/-- The source discriminant of an object `cases` with a `default` arm: a tagged scalar whose
payload is below `2^32`, or a heap object of any kind. -/
inductive ObjectHeaderDiscriminant (state : CertiLean.Runtime.State) :
    CertiLean.Runtime.Value → Prop where
  | tagged (payload : Nat) (fits : payload < UInt32.size) :
      ObjectHeaderDiscriminant state (.tagged payload)
  | heap (address : SourceAddress) (object : CertiLean.Runtime.HeapObject)
      (lookup : state.heap address = some object) :
      ObjectHeaderDiscriminant state (.heap address)

/-- Every constructor discriminant is a discriminant of any kind. -/
theorem ObjectHeaderDiscriminant.of_objectTag {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} (discriminant : ObjectTagDiscriminant state value) :
    ObjectHeaderDiscriminant state value := by
  cases discriminant with
  | tagged payload fits => exact .tagged payload fits
  | heap address object lookup _ _ _ _ => exact .heap address object lookup

/--
The Clight1 `lean_obj_tag` callee on the target value of a discriminant of any kind
(`ObjectHeaderDiscriminant`) related in the current world: the source case tag is below `2^32`,
and the call returns it as an `unsigned int` with a final memory that preserves every block of the
entry memory.

A tagged scalar is a constructor discriminant (`exists_clight1ObjectTagCallee`); for a heap object
of any kind the `m_tag` read and the block validity come from the header tag relation `headers`
and this is `exists_clight1ObjectTagHeapCallee`. Both assume `IsScalarRuntimeLayer.Call`.
-/
theorem exists_clight1ObjectTagHeaderCallee
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {sourceState : CertiLean.Runtime.State}
    {memory : Memory.State}
    (relation :
      AllocationStateRelation projectionIds reserved allocation sourceState memory)
    (headers : EmbeddedHeaderHeapRelation allocation.embedding sourceState.heap memory)
    {sourceDiscriminant : CertiLean.Runtime.Value}
    {targetValue : Value}
    (valueRelated : allocation.ValueRelation sourceDiscriminant targetValue)
    (discriminant : ObjectHeaderDiscriminant sourceState sourceDiscriminant)
    {sourceTag : Nat}
    (tagRead : sourceDiscriminant.caseTag? sourceState = some sourceTag)
    (result : Clight.Ident)
    (callerLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base)))
    (callerTemps :
      ClightSemantics.TempEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))) :
    sourceTag < UInt32.size ∧
      ∃ finalMemory,
        Nonempty
            (InternalCalleeExecution
              (clightModel program (IsScalarRuntimeLayer.extend base))
              (Laws.Clight1FunctionEntry program
                (IsScalarRuntimeLayer.extend base))
              (Clight1Header.objectTagFunction ids) targetValue
              (.int (UInt32.ofNat sourceTag)) result callerLocals callerTemps
              memory finalMemory) ∧
          memory.PreservesExistingBlocks finalMemory := by
  cases discriminant with
  | tagged payload fits =>
      exact exists_clight1ObjectTagCallee program base slice relation valueRelated
        (.tagged payload fits) tagRead result callerLocals callerTemps
  | heap address object lookup =>
      have header := headers address object lookup
      obtain rfl : object.header.tag = sourceTag := by
        simpa [CertiLean.Runtime.Value.caseTag?, lookup] using tagRead
      cases valueRelated.representation with
      | heap _ =>
          exact ⟨header.tagFits, IsScalarRuntimeLayer.exists_clight1ObjectTagHeapCallee program
            base slice header.validBlock header.tagRead result callerLocals callerTemps⟩

/--
**The callee premise of the object `cases` from the header tag relation.**

In every world with the header tag relation `headers`, if every value read for the local
`discriminant` is an `ObjectHeaderDiscriminant`, then on every such value with source case tag
`sourceTag` and every related target value the Clight1 `lean_obj_tag` callee returns
`sourceTag` (`exists_clight1ObjectTagHeaderCallee`). This is the premise `tagCallee` of
`LocatedEntryRelation.objectTagIfSimulation_of_callee`.
-/
theorem objectTagCallee_of_headers
    (program : CheckedProgram)
    (base : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {sourceState : CertiLean.Runtime.State}
    {memory : Memory.State}
    (relation :
      AllocationStateRelation projectionIds reserved allocation sourceState memory)
    (headers : EmbeddedHeaderHeapRelation allocation.embedding sourceState.heap memory)
    {discriminant : FVarId}
    (discriminants :
      ∀ value, sourceState.read discriminant = some value →
        ObjectHeaderDiscriminant sourceState value) :
    ∀ value, sourceState.read discriminant = some value →
      ∀ sourceTag, value.caseTag? sourceState = some sourceTag →
      ∀ {targetValue : Value},
        allocation.ValueRelation value targetValue →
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
                    (Laws.Clight1FunctionEntry program
                      (IsScalarRuntimeLayer.extend base))
                    (Clight1Header.objectTagFunction ids) targetValue
                    (.int (UInt32.ofNat sourceTag)) result callerLocals callerTemps
                    memory finalMemory) ∧
                memory.PreservesExistingBlocks finalMemory :=
  fun value read _ tagRead _ valueRelated =>
    exists_clight1ObjectTagHeaderCallee program base slice relation headers valueRelated
      (discriminants value read) tagRead

end CertiLean.CompCert.V318.Concrete.Runtime
