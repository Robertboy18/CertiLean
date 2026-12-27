/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Concrete.ClosureBlock
public import CertiLean.Simulation.Concrete.Jump.Premised

/-!
# Entry premises that survive a jump with a growing frontier

Scope: `KeepsJumpUp`, the form of `KeepsJump` that also knows the later allocation frontier is at
least the earlier one, and its instances.

`KeepsJump` gives the later memory only the contents and permissions of the blocks of the heap
objects. A premise that also states the validity of those blocks, as the closure heap relation
`EmbeddedClosureHeapRelation` does (`ClosureBlockRelation.validBlock`), needs the frontier too:
a jump keeps it monotone (`Memory.State.PreservesReservedBlocks.frontierMonotone`). Every
`KeepsJump` premise is a `KeepsJumpUp` premise (`KeepsJump.up`), the conjunction of two is one
(`KeepsJumpUp.and`), and the closure heap relation is one (`EmbeddedClosureHeapRelation.keepsJumpUp`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/--
`KeepsJumpUp premise`: the entry premise `premise` survives a step, from a state with the
allocation state relation, to a later source state with the same heap, in a world that extends
the earlier one, with a later memory whose allocation frontier is at least the earlier one and
that agrees with the earlier one at the block of every heap object of the earlier state.
-/
def KeepsJumpUp
    (premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State},
    AllocationStateRelation ids reserved allocation source memory →
    later.heap = source.heap →
    allocation.Extends laterAllocation →
    memory.nextBlock.toNat ≤ laterMemory.nextBlock.toNat →
    (∀ address object, source.heap address = some object →
      memory.AgreesAt laterMemory (allocation.embedding address)) →
    premise allocation source memory → premise laterAllocation later laterMemory

/-- A premise that survives a step that keeps the heap and the blocks of its objects
(`KeepsJump`) survives it with a growing frontier. -/
theorem KeepsJump.up
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsJump premise) : KeepsJumpUp premise :=
  fun relation heap_eq extension _ agrees holds => keeps relation heap_eq extension agrees holds

/-- Two premises that survive a step with a growing frontier (`KeepsJumpUp`) survive it
together. -/
theorem KeepsJumpUp.and
    {first second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsFirst : KeepsJumpUp first) (keepsSecond : KeepsJumpUp second) :
    KeepsJumpUp fun allocation state memory =>
      first allocation state memory ∧ second allocation state memory :=
  fun relation heap_eq extension frontier agrees both =>
    ⟨keepsFirst relation heap_eq extension frontier agrees both.1,
      keepsSecond relation heap_eq extension frontier agrees both.2⟩

/-- **The closure heap relation survives a step with a growing frontier.** Every heap object
lies below the earlier source frontier, so its block is unchanged in the later world
(`BlockAllocation.Extends.toBlock_eq`). Its closure block is related in the memory with the later
contents and the earlier frontier (`ClosureBlockRelation.ofAgreesAt`), and from there in the later
memory, whose frontier is at least the earlier one, and the later world
(`ClosureBlockRelation.transport`). -/
theorem EmbeddedClosureHeapRelation.keepsJumpUp (code : Name → Value) :
    KeepsJumpUp fun allocation state memory =>
      EmbeddedClosureHeapRelation allocation.embedding code state.heap memory := by
  intro _ _ allocation laterAllocation source later memory laterMemory relation heap_eq extension
    frontier agrees closures address object function arity fixedArgs lookup payload
  rw [heap_eq] at lookup
  rw [extension.toBlock_eq (relation.heapAddressBelow lookup)]
  have agreement := agrees address object lookup
  have sameFrontier :=
    (closures address object function arity fixedArgs lookup payload).ofAgreesAt
      (laterMemory := { laterMemory with nextBlock := memory.nextBlock }) rfl
      ⟨agreement.contents, agreement.currentPermission, agreement.maximumPermission⟩
  exact sameFrontier.transport extension ⟨frontier, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

end CertiLean.CompCert.V318.Concrete.Runtime
