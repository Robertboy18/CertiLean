/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.HeapImage

/-!
# A one-field constructor returned by a runtime call

The field is an already represented heap object. The target allocates
a constructor and writes the supplied pointer to its only slot. This
uses the constructor store proof for generated code, with an empty
local environment inside the runtime call.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF CertiLean.EmitC CertiLean.EmitC.Simulation

/-- A constructor with one pointer slot and no scalar fields. -/
def unaryImage (tag : Nat) : ConstructorImage := ⟨tag, [.ref 0], [], []⟩

/-- Allocating the constructor extends any world, preserves its reserved blocks and
relates the source result to the newly allocated target pointer. -/
theorem AllocationStateRelation.allocateUnary
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
    {a : CertiLean.Runtime.Address} {v : Value} {info : CtorInfo}
    (rel : AllocationStateRelation ids reserved w s m)
    (fresh : ¬ reserved m.nextBlock) (arg : w.ValueRelation (.heap a) v)
    (ready : CtorReady RuntimeLimits.lean64 info)
    (n : info.size = 1) (u : info.usize = 0) (b : info.ssize = 0) :
    AllocationStateRelation ids reserved w.extend
      (s.allocateConstructor info [.heap a]).1 ((unaryImage info.cidx).place [v] m) ∧
    w.extend.ValueRelation (s.allocateConstructor info [.heap a]).2
      (.pointer m.nextBlock Offset.zero) := by
  have inner : GeneratedFunctionStateRelation ids CompositeEnvironment.empty
      HeapImage.noLocals w s m := by
    refine ⟨{ rel with avoidsReserved := ?_ }, ?_⟩
    · rintro _ _ ⟨_, _, h⟩
      contradiction
    · constructor <;> intros <;> simp_all [HeapImage.noLocals]
  have transition : ConstructorAllocationMemory m ((unaryImage info.cidx).allocate m)
      info.cidx info.size info.usize info.ssize := by
    rw [n, u, b]
    exact (unaryImage info.cidx).allocate_transition m
  have pending := PendingConstructorRelationCore.ofAllocation (info := info)
    (sourceArguments := [.heap a]) inner ready n.symm
    (by simp [CertiLean.Runtime.allObjectValues, CertiLean.Runtime.Value.IsObject])
    (by
      rintro (_ | i) y h
      · cases h
        exact arg.allocated
      · simp at h)
    transition
  -- The singleton store uses the existing address as the image index.
  have filled := pending.advanceObjectFields (List.replicate (a + 1) v)
    [.ref a] 0 _ (by
      rintro (_ | i) field h
      · cases h
        refine ⟨rfl, ?_⟩
        simpa [ImageValue.source, ImageValue.target, List.getElem?_replicate] using
          BlockAllocation.ValueRelation.transport w.extend_extends arg
      · simp at h)
  obtain ⟨later, result⟩ := filled.stateRelation_and_valueRelation rfl
  rw [← rel.targetNext_eq] at later
  have avoid : w.extend.embedding.Avoids reserved :=
    w.embedding.extend_avoids rel.avoidsReserved (by rwa [← rel.targetNext_eq])
  refine ⟨?_, result⟩
  have kept : AllocationStateRelation ids reserved w.extend _ _ :=
    { later.runtime with avoidsReserved := avoid }
  simpa [unaryImage, ConstructorImage.place, ImageValue.target, List.getElem?_replicate,
    storeObjectFields, storeSlots] using kept

end CertiLean.CompCert.V318.Concrete.Runtime
