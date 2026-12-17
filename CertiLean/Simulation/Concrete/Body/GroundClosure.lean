/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Ground
import CertiLean.Simulation.Concrete.Heap.Counts
import CertiLean.Program.Ground.Source

/-!
# Uncounted static closure arguments

A static closure with no captured arguments supplies a finite initial source
world and every increment headroom directly from its ground readback. The world
has no reserved blocks. This does not claim ownership of the static object or
turn a dynamically allocated closure into a static global.
-/

namespace CertiLean.Runtime

open Lean

/-- A persistent closure, as stored by the compiler's static ground route. -/
def HeapObject.groundClosure (function : Name) (arity : Nat) : HeapObject where
  header := { references := .uncounted, tag := SpecialTag.closure.encode, other := 0 }
  payload := .closure function arity []

/-- A persistent closure with an empty fixed prefix is valid at positive arity. -/
theorem HeapObject.groundClosure_valid (function : Name) (arity : Nat)
    (positive : 0 < arity) :
    (HeapObject.groundClosure function arity).Valid limits := by
  simp [HeapObject.Valid, HeapObject.groundClosure, RefCount.Live, positive, allObjectValues]

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.EmitC
open CertiLean.CompCert.V318

/-- The initial world of a static closure argument, including its count facts.
The empty reserved set is explicit; a framed caller must establish any additional
reserved-block avoidance separately. -/
theorem groundClosure_initialWorld
    {memory : Memory.State} {environment : Global.Environment} {word : Value}
    {function : Name} {cFunction : String} {arity : Nat}
    {functions : Name → Option (String × Nat)}
    (represented : Global.GroundRepresents memory environment word
      (.closure cFunction arity []))
    (function_eq : functions function = some (cFunction, arity))
    (positive : 0 < arity)
    (ids : ProjectionHeaderClight.Identifiers) (headroom : Nat) :
    ∃ allocation : BlockAllocation,
      let source := GroundStatics.initialSourceOf 1
        (fun _ => CertiLean.Runtime.HeapObject.groundClosure function arity)
      allocation.sourceNext = 1 ∧
      allocation.targetNext = memory.nextBlock ∧
      allocation.ValueRelation (.heap 0) word ∧
      AllocationStateRelation ids (fun _ => False) allocation source memory ∧
      CountsReady headroom allocation source memory ∧
      ToClight.SourceGround functions source.heap (.heap 0) (.closure cFunction arity []) := by
  cases represented with
  | closure block target compactSize _ _ _ valid referenceCount carrier symbol code
      arityField fixedCount fields =>
    let allocation := BlockAllocation.ofBlocks memory [block]
      (by intro candidate member; simpa using (List.mem_singleton.mp member ▸ valid))
      (by simp)
    refine ⟨allocation, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact EmbeddedValueRelation.heap_iff.mpr ⟨by change 0 < 1; decide, rfl⟩
    · exact AllocationStateRelation.ofInitialObjects (by intro address below impossible; exact impossible)
        rfl (fun _ _ => CertiLean.Runtime.HeapObject.groundClosure_valid _ _ positive)
        (by intro address below objectFields usizeFields scalarBytes payload; cases payload)
    · intro address object lookup
      have found : address = 0 ∧
          CertiLean.Runtime.HeapObject.groundClosure function arity = object := by
        simpa [GroundStatics.initialSourceOf] using lookup
      rcases found with ⟨rfl, rfl⟩
      refine ⟨⟨0, ?_, rfl⟩, trivial, ?_⟩
      · change memory.load .int32 block 0 = some (.int 0)
        exact referenceCount
      · intro impossible
        exact False.elim (impossible rfl)
    · exact .closure (GroundStatics.initialSourceOf_heap (by decide)) function_eq rfl .nil

end CertiLean.CompCert.V318.Concrete.Runtime
