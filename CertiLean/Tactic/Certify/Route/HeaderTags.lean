/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.HeaderShapedReached
public import CertiLean.Tactic.Certify.Route.EntrySwitch

/-! # Recover the first tag of a comparison on a reached heap -/

@[expose] public section

namespace CertiLean.EndToEnd.EntrySwitch

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.Simulation.Concrete.Heap

/-- The actual constructor layouts in a source heap. -/
def heapLayouts (s : CertiLean.Runtime.State) : List ConstructorLayout :=
  (List.range s.next).filterMap fun i => do
    let o ← s.heap i
    let .constructor vs ws bs := o.payload | none
    return ⟨o.header.tag, vs.length, ws.length, bs.length⟩

/-- The allocation relation bounds every lookup by the source frontier. -/
theorem lookupLayout {s : CertiLean.Runtime.State} {v}
    (wf : s.WellFormed RuntimeLimits.lean64) (tag : ObjectTagDiscriminant s v) :
    ObjectShape.Holds s.heap (.constructor (heapLayouts s)) v := by
  cases tag with
  | tagged n fits => exact .constructorTagged _ _ fits
  | heap a o lookup vs ws bs payload =>
    let l : ConstructorLayout := ⟨o.header.tag, vs.length, ws.length, bs.length⟩
    exact .constructorHeap _ _ _ lookup l
      (List.mem_filterMap.mpr ⟨a, List.mem_range.mpr (wf.heapBelowNext _ _ lookup), by
        simp [lookup, payload, l]⟩) ⟨rfl, _, _, _, payload, rfl, rfl, rfl⟩

/-- Recheck the body using a common layout list for the parameters. -/
def allShapes (d : Decl .impure) (ls : List ConstructorLayout) : ShapeContext :=
  fun x => if d.params.toList.any fun p => p.fvarId == x then some (.constructor ls) else none

/-- Only later switches can require an argument tag. -/
def OtherTags (x : FVarId) (ps : List (Param .impure)) (args : List CertiLean.Runtime.Value)
    (s : CertiLean.Runtime.State) : Prop :=
  ∀ p v, (p, v) ∈ ps.zip args → p.fvarId ≠ x → ObjectTagDiscriminant s v

/-- Merge the first arm's tag with the remaining arguments. -/
theorem allTagged {s : CertiLean.Runtime.State} {x ps args ls d}
    (wf : s.WellFormed RuntimeLimits.lean64)
    (first : ParametersShaped (shape x ls) s.heap ps args)
    (other : OtherTags x ps args s) :
    ParametersShaped (allShapes d (heapLayouts s)) s.heap ps args := by
  induction ps generalizing args with
  | nil => cases args <;> trivial
  | cons p ps ih =>
    cases args with
    | nil => trivial
    | cons v vs =>
      have tag : ObjectTagDiscriminant s v := by
        by_cases h : p.fvarId = x
        · exact (first.1 (.constructor ls) (by simp [shape, h])).objectTagDiscriminant
        · exact other p v (by simp) h
      refine ⟨?_, ih first.2 (fun q w mem => other q w (List.mem_cons_of_mem _ mem))⟩
      unfold allShapes
      split
      · exact Shaped.of_holds (lookupLayout wf tag)
      · exact Shaped.none _ _

/-- At the original comparison runtime, the first successful switch
supplies its own tag. No argument needs a type-specific layout. -/
theorem headerTags {program function d code x}
    (runs : ∀ ls, HeaderContractShapedCallRefines program (allShapes d ls) function d code)
    (ok : test code d.params.toList x = true)
    (nd : (d.params.toList.map fun p => p.fvarId.name).Nodup) :
    CountedReachedRuns program (headerContractRuntime program)
      Program.GeneratedMainInlineHeader.identifiers.projection (Source.Model.prims.closeCalls [d])
      id function d code (OtherTags x d.params.toList) := by
  intro args s b v last typed other bind run codes a m vs reached
  have wf := (reached.ready dispatcherIds).1.sourceWellFormed
  obtain ⟨ls, first⟩ := entry ok nd wf typed bind run
  exact (runs (heapLayouts s)).reachedRuns args s b v last typed
    (allTagged wf first other) bind run codes a m vs reached


/-- The old tree conditions imply all outstanding tag checks. -/
theorem OtherTags.ofTrees {x ps args s} {shapes : ShapeContext}
    (trees : (ps : List (Param .impure)).all (fun p => match shapes p.fvarId with
      | some (.tree ..) => true
      | _ => false) = true)
    (held : ParametersShaped shapes (CertiLean.Runtime.State.heap s) ps args) :
    OtherTags x ps args s := by
  induction ps generalizing args with
  | nil => simp [OtherTags]
  | cons p ps ih =>
    cases args with
    | nil => simp [OtherTags]
    | cons v vs =>
      rw [List.all_cons, Bool.and_eq_true] at trees
      intro q w mem ne
      rcases List.mem_cons.mp mem with same | next
      · cases same
        obtain ⟨trees, _⟩ := trees
        generalize eq : shapes p.fvarId = sh at trees
        cases sh with
        | none => contradiction
        | some sh =>
          cases sh <;> try contradiction
          cases held.1 _ eq with
          | tree _ _ _ t => exact t.constructor.objectTagDiscriminant
      · exact ih trees.2 held.2 _ _ next ne

/-- The remaining tag precondition is justified by the old shape
certificate only when every parameter carries a tree shape. -/
def treeParams (shapes : ShapeContext) (d : Decl .impure) : Bool :=
  decide (d.params.size > 1) && d.params.toList.all fun p => match shapes p.fvarId with
    | some (.tree ..) => true
    | _ => false

/-- When the checker needs only the entry discriminant, a successful
source switch suffices. In particular no other parameter needs a tag. -/
theorem headerFirst {program function d code x}
    (runs : ∀ ls, HeaderContractShapedCallRefines program (shape x ls) function d code)
    (ok : test code d.params.toList x = true)
    (nd : (d.params.toList.map fun p => p.fvarId.name).Nodup) :
    CountedReachedRuns program (headerContractRuntime program)
      Program.GeneratedMainInlineHeader.identifiers.projection (Source.Model.prims.closeCalls [d])
      id function d code := by
  intro args s b v last typed _ bind run codes a m vs reached
  obtain ⟨ls, held⟩ := entry ok nd (reached.ready dispatcherIds).1.sourceWellFormed typed bind run
  exact (runs ls).reachedRuns args s b v last typed held bind run codes a m vs reached

end CertiLean.EndToEnd.EntrySwitch
