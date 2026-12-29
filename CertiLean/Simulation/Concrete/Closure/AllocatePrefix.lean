/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Closure.Application
public import CertiLean.Simulation.Concrete.Closure.Initialization
public import CertiLean.Simulation.Concrete.Layers.ClosurePrefix
import all CertiLean.Simulation.Concrete.Closure.Application

/-! # Reading and allocating closures in a counted call -/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.EmitC
open ClosureApplicationRuntimeLayer

variable {allocation : BlockAllocation} {code : Name → Value} {m : Memory.State}
    {s : CertiLean.Runtime.State} {f : Name} {n : Nat} {saved : List SourceValue}

/-- Read a prefix of any length from a direct exclusive closure.
The newly supplied arguments play no role in this read. -/
theorem readExclusivePrefix {address : SourceAddress} {old : CertiLean.Runtime.HeapObject}
    (wellFormed : s.WellFormed RuntimeLimits.lean64)
    (closures : EmbeddedClosureHeapRelation allocation.embedding code s.heap m)
    (lookup : s.heap address = some old)
    (exclusive : old.header.references = .singleThreaded 1)
    (payload : old.payload = .closure f n saved)
    (short : saved.length < n) (direct : n ≤ 16) :
    ∃ targets, ExclusivePrefix m (allocation.embedding address) (code f) n targets ∧
      allocation.ArgumentsRelation saved targets := by
  have block := closures address old f n saved lookup payload
  obtain ⟨targets, loads, len, represented⟩ :=
    block.exists_closureArgumentLoads saved.length 0 (by omega)
  obtain ⟨rc, read, encodes⟩ := block.rcRead
  rw [exclusive] at encodes
  have one : rc = 1 := Int32.toInt_inj.mp (by rw [encodes.2]; rfl)
  subst one
  refine ⟨targets, ⟨by rwa [len], direct, read,
    block.closureTagRead (closureTag_of_wellFormed wellFormed lookup payload), block.arityRead,
    by rw [len]; exact block.fixedCountRead, block.functionRead, by rwa [len]⟩,
    argumentsRelation_of_getElem? len ?_⟩
  intro i x y left right
  exact represented i x y (by simpa using left) right

private theorem atIndex {xs : List SourceValue} {ys : List Value}
    (rel : allocation.ArgumentsRelation xs ys) (i : Nat) (x : SourceValue) (y : Value)
    (left : xs[i]? = some x) (right : ys[i]? = some y) : allocation.ValueRelation x y := by
  induction rel generalizing i with
  | nil => simp at left
  | cons head _ ih =>
    cases i with
    | zero =>
      cases left
      cases right
      exact head
    | succ j => exact ih j left right

/-- Allocate and initialize a counted closure in the extended world. All
reserved blocks and every older constructor and closure remain available.
The original code pointer is explicitly required here. -/
theorem allocateCountedClosure
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {targets : List Value} {b : Block} {o : Offset}
    (pointer : code f = .pointer b o)
    (rel : AllocationStateRelation ids reserved allocation s m)
    (counts : CountsReady 0 allocation s m)
    (closures : EmbeddedClosureHeapRelation allocation.embedding code s.heap m)
    (valid : ∀ block, reserved block → m.validBlock block)
    (related : allocation.ArgumentsRelation saved targets)
    (short : saved.length < n)
    (objects : CertiLean.Runtime.allObjectValues saved) :
    let next := s.allocateClosure f n saved
    ∃ allocated after,
      closureAllocationMemory m (code f) n saved.length = some allocated ∧
      closureSetMemory m.nextBlock 0 targets allocated = some after ∧
      m.PreservesExistingBlocks after ∧
      AllocationStateRelation ids reserved allocation.extend next.1 after ∧
      CountsReady 0 allocation.extend next.1 after ∧
      EmbeddedClosureHeapRelation allocation.extend.embedding code next.1.heap after ∧
      allocation.extend.ValueRelation next.2 (.pointer m.nextBlock Offset.zero) := by
  obtain ⟨allocated, created⟩ := exists_closureAllocationMemory m (code f) n saved.length
  have len := argumentsRelation_length related
  obtain ⟨after, stores⟩ := exists_closureSetMemory m.nextBlock 0 targets allocated
    (fun i lt => closureAllocationMemory_argumentWritable created (by omega))
  obtain ⟨block, preserved, frontier⟩ := ClosureRuntimeLayer.closureInitialization_memory
    pointer len (atIndex related) objects created stores
  have fresh : ¬ reserved allocation.targetNext := by
    intro held
    have below := valid _ held
    rw [← rel.targetNext_eq] at below
    exact Nat.lt_irrefl _ below
  obtain ⟨next, result⟩ := rel.allocateNonConstructorObject fresh
    (CertiLean.Runtime.HeapObject.initialClosure f n saved)
    (CertiLean.Runtime.HeapObject.initialClosure_valid f n saved short objects)
    (by intro _ _ _ h; cases h)
    { preservesExistingBlocks := preserved, freshBlockValid := block.validBlock, nextBlock := frontier }
  obtain ⟨rc, read, encodes⟩ := block.rcRead
  exact ⟨allocated, after, created, stores, preserved, next,
    counts.allocate rel preserved ⟨rc, read, encodes⟩ encodes.incrementFits_zero
      (block.countWritable (by nofun)),
    closures.allocate (fun _ _ h => rel.heapAddressBelow h) rel.sourceNext_eq.symm
      rel.targetNext_eq.symm preserved block, result⟩

end CertiLean.CompCert.V318.Concrete.Runtime
