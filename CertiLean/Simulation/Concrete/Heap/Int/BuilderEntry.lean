/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ImageEntryReady
public import CertiLean.Simulation.Concrete.Heap.Covered.Image
public import CertiLean.Simulation.Concrete.Heap.Int.BuilderCall

/-! # Initial state for callers of arithmetic constructor builders -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.IntBuilder

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime

variable {p : Primitives} {params : List (Param .impure)} {args frame : List Runtime.Value}
    {s entry : Runtime.State} {drops : List FVarId} {room : Nat}

/-- Binding arguments preserves heap coverage and room for increments. Only
arguments also dropped by the suffix require a numeric payload. -/
theorem Before.ofBinding
    (binding : bindParams (model p) params args (Source.Model.enter s) = some entry)
    (leaf : LeafCovered frame s) (fits : CountsFit room s)
    (big : s.BigParams drops params args) :
    Before none drops room entry := by
  obtain ⟨heap, frontier⟩ := State.heap_next_of_bindParams binding
  exact ⟨fits.of_heap_eq heap,
    (State.DropsBig.of_enter_bindParams binding leaf.1.below big).2,
    frame, moveLocals leaf heap frontier⟩

/-- A suffix that only drops locals defined by the body imposes no numeric
condition on the incoming arguments. The check uses names, as local lookup does. -/
theorem Before.ofFreshBinding
    (binding : bindParams (model p) params args (Source.Model.enter s) = some entry)
    (leaf : LeafCovered frame s) (fits : CountsFit room s)
    (fresh : params.all (fun a => drops.all fun z => decide (z.name ≠ a.fvarId.name)) = true) :
    Before none drops room entry := by
  apply Before.ofBinding binding leaf fits
  intro pair member named
  obtain ⟨id, dropped, same⟩ := named
  have outside := List.all_eq_true.mp fresh pair.1 (List.of_mem_zip member).1
  exact False.elim (of_decide_eq_true (List.all_eq_true.mp outside id dropped) same)

/-- The fresh suffix invariant holds at entry from any well-formed heap
image whose object fields do not share a counted child. Borrowed arguments
need no tokens, so they may alias one another. Each image object starts
with count one, leaving room for the statically bounded increments. -/
theorem Before.ofImageBinding {image : HeapImage}
    (wellFormed : image.WellFormed)
    (unshared : Source.Ownership.Invariant.ImageUnshared image [])
    (binding : bindParams (model p) params args (Source.Model.enter image.source) = some entry)
    (limit : 1 + room < 2 ^ 31)
    (fresh : params.all (fun a => drops.all fun z => decide (z.name ≠ a.fvarId.name)) = true) :
    Before none drops room entry :=
  Before.ofFreshBinding binding
    (frame := []) ⟨HeapImage.source_entry (by simp) unshared,
      HeapImage.source_childrenPresent wellFormed, image.source_cascadeHeap.leafCascade⟩
    (image.source_countsFit limit) fresh

end CertiLean.CompCert.V318.Concrete.Runtime.IntBuilder
