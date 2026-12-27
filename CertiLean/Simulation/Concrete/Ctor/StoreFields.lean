/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.HeapImage

/-!
# The field stores of a constructor complete a pending constructor

The emitted `lean_ctor_set(o, i, v)` of the pinned LP64 `lean.h` stores the pointer `v` at byte
`8 + 8 * i` of the object `o`; `storeObjectFields block index values` is the memory after these
stores for the fields `index`, `index + 1`, … This module shows, for every constructor:

* `PendingConstructorRelationCore.storeFields`: from a pending constructor with `initialized` set
  fields, the stores of target values related to the next source fields into writable slots give
  the pending constructor with `initialized + values.length` set fields.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

namespace PendingConstructorRelationCore

/--
**The field stores complete a pending constructor.** From a pending constructor at the fresh
block `baseAllocation.targetNext` with `initialized` set fields, the field stores
`storeObjectFields` of target values from field `initialized`, each related to the source field at
its index and each into a writable slot, give the pending constructor with
`initialized + values.length` set fields at the final memory (one `advance` per store). For every
constructor, world, source state and caller locals.
-/
theorem storeFields
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {baseAllocation allocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {memory : Memory.State}
    {values : List Value}
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory)
    (related :
      ∀ (index : Nat) targetValue, values[index]? = some targetValue →
        ∃ sourceValue, sourceArguments[initialized + index]? = some sourceValue ∧
          allocation.ValueRelation sourceValue targetValue)
    (writable :
      ∀ index, index < values.length →
        memory.validAccess .int64 baseAllocation.targetNext
          (Int.ofNat (8 + 8 * (initialized + index))) .writable = true) :
    PendingConstructorRelationCore ids composites locals baseAllocation allocation
      baseState sourceState sourceResult info sourceArguments targetResult
      (initialized + values.length)
      (storeObjectFields baseAllocation.targetNext initialized values memory) := by
  induction values generalizing initialized memory with
  | nil => simpa [storeSlots] using relation
  | cons value values ih =>
      have first :
          memory.validAccess .int64 baseAllocation.targetNext (Int.ofNat (8 + 8 * initialized))
            .writable = true := by
        simpa using writable 0 (by simp)
      obtain ⟨stored, store⟩ :=
        memory.store_exists_of_validAccess .int64 baseAllocation.targetNext _ value first
      obtain ⟨sourceValue, field, represented⟩ := related 0 value rfl
      have initializedFit : initialized < 256 := by
        have inside := (List.getElem?_eq_some_iff.mp field).1
        have fieldLimit := relation.readiness.2.1
        rw [relation.arity] at inside
        simpa [RuntimeLimits.lean64] using Nat.lt_trans inside fieldLimit
      have assignment :
          Memory.assign composites ids.objectPointerType memory baseAllocation.targetNext
            (Layout.constructorObjectFieldOffset initialized) .full value stored := by
        unfold Memory.assign
        simp only [Memory.assignLocation, Memory.State.storePointer_eq,
          ObjectHeaderIdentifiers.objectPointerType, accessMode]
        rw [constructorObjectFieldOffset_intOfNat initialized initializedFit]
        exact store
      have later := ih (relation.advance field represented assignment)
        (fun index targetValue lookup => by
          obtain ⟨sourceValue, field, represented⟩ :=
            related (index + 1) targetValue (by simpa using lookup)
          exact ⟨sourceValue, by simpa [Nat.add_assoc, Nat.add_comm 1 index] using field,
            represented⟩)
        (fun index inside => by
          rw [Memory.State.validAccess_store store]
          simpa [Nat.add_assoc, Nat.add_comm 1 index] using
            writable (index + 1) (by simp only [List.length_cons]; omega))
      have length : initialized + (value :: values).length = initialized + 1 + values.length := by
        simp only [List.length_cons]; omega
      rw [length]
      simp only [storeObjectFields, storeSlots, store, Option.getD_some]
      exact later

end PendingConstructorRelationCore

end CertiLean.CompCert.V318.Concrete.Runtime
