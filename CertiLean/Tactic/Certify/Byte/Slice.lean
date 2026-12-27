/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Byte.Slice
public import CertiLean.Contract.Exact.Scalar
public import CertiLean.Source.Claim.ByteSlice
public import CertiLean.Tactic.Certify.Byte.ArrayCall

/-!
# Byte slice comparison under the existing byte-array invariant

The ordinary constructor relation supplies the three field loads. Only the
backing buffer needs the byte-array invariant, including for overlapping views.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ByteArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model.SliceRead (At)

/-- A source slice is represented by the target pointer to its three-field constructor. -/
theorem sliceHolds {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {alloc : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
    {a : CertiLean.Runtime.Address} {xs : ByteArray}
    (relation : AllocationStateRelation ids reserved alloc s m)
    (tied : PayloadTie ByteArrayHeld alloc s m) (source : At s a xs) :
    Contract.Slice.Holds m (.pointer (alloc.embedding a) Offset.zero) xs := by
  obtain ⟨o, b, i, j, p, n, c, bytes, found, fields, buffer, payload, ordered, inside, small, rfl⟩ :=
    source
  have block := relation.constructors _ _ _ _ _ found fields
  obtain ⟨ptr, data, dataRead⟩ := block.layout.objectFieldRead 0 (.heap b) rfl
  obtain ⟨start, left, leftRead⟩ := block.layout.objectFieldRead 1 (.tagged i) rfl
  obtain ⟨stop, right, rightRead⟩ := block.layout.objectFieldRead 2 (.tagged j) rfl
  cases data
  cases left
  cases right
  exact ⟨_, _, _, _, _, rfl, dataRead, leftRead, rightRead, tied b p buffer n c bytes payload,
    ordered, inside, small, rfl⟩

/-- Every represented slice comparison has a matching external call, preserving the caller's tie. -/
theorem sliceCompare {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (tied : ∀ {a s m}, good a s m → PayloadTie ByteArrayHeld a s m)
    (includes : ContractLayer.IncludesOf [Contract.Slice.entry] runtime ghost)
    {types : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State} {a b : CertiLean.Runtime.Address} {xs ys : ByteArray}
    (left : At state a xs) (right : At state b ys)
    (typed : resultTyped (.scalar (.uint8 (xs == ys).toUInt8))) :
    ExternalCallRunAt good program runtime projectionIds Contract.Slice.entry.external types
      resultTyped [.heap a, .heap b] state state (.scalar (.uint8 (xs == ys).toUInt8)) := by
  intro reserved allocation memory arguments relation tie _reservedValid related _casted
  cases related with
  | cons x rest =>
    cases rest with
    | cons y rest =>
      cases rest
      obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp x
      obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp y
      exact ⟨_, Contract.Slice.result (xs == ys), memory, allocation,
        includes.exact (List.mem_singleton_self _)
          ⟨_, _, _, _, rfl, sliceHolds relation (tied tie) left,
            sliceHolds relation (tied tie) right, rfl, rfl⟩,
        BlockAllocation.Extends.refl allocation, Memory.State.PreservesReservedBlocks.refl _ _,
        relation, tie, ⟨.uint8 _, trivial⟩, typed⟩

end CertiLean.Tactic.Certify.ByteArrayCall
