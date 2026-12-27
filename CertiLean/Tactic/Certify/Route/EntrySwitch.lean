/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Callee
public import CertiLean.EndToEnd.Closing.Shaped
public import CertiLean.EndToEnd.Closing.Shaped.Module
public import CertiLean.Simulation.Concrete.Heap.SelectedTag
public import CertiLean.Simulation.Concrete.SelfTail.Bind

import all Lean.Compiler.LCNF.Basic

/-! # Derive the discriminant layout from a terminating switch and a valid source heap

The first special runtime tag is 244. A successful switch on explicit
constructor indices below it must read a bounded boxed value or the
header of a constructor. Checking the body for an arbitrary layout lets
the call use the actual layout without assuming an inductive type.
-/

@[expose] public section

namespace CertiLean.EndToEnd.EntrySwitch

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.Simulation.Concrete.Heap

/-- Only explicit constructor indices, disjoint from every special runtime tag. -/
def ordinary (alts : List (Alt .impure)) : Bool :=
  alts.all fun
    | .ctorAlt info _ => decide (info.cidx < 244)
    | _ => false

/-- A special header or an oversized boxed tag cannot take an arm. -/
theorem selected {alts : List (Alt .impure)} {t body}
    (ok : ordinary alts = true) (hit : selectAlt? t alts = some body) : t < 244 := by
  apply Classical.byContradiction
  intro high
  suffices findCtorBody? t alts = none ∧ findDefaultBody? alts = none by
    simp [selectAlt?, this.1, this.2] at hit
  clear hit
  induction alts with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    simp only [ordinary, List.all_cons, Bool.and_eq_true] at ok
    cases a with
    | alt _ _ _ h => nomatch h
    | default => cases ok.1
    | ctorAlt info code =>
      have lt : info.cidx < 244 := of_decide_eq_true ok.1
      have ne : info.cidx ≠ t := by omega
      simpa only [findCtorBody?, findDefaultBody?, ne, ↓reduceIte] using ih ok.2

/-- In a valid source heap the ordinary tags belong to constructor payloads.
The execution determines the layout, which need not be a source type layout. -/
theorem layout {o : CertiLean.Runtime.HeapObject} (valid : o.Valid RuntimeLimits.lean64)
    (small : o.header.tag < 244) : ∃ l : ConstructorLayout, l.Matches o := by
  obtain ⟨_, h⟩ := valid
  cases hp : o.payload with
  | constructor fields words bytes =>
    exact ⟨⟨o.header.tag, fields.length, words.length, bytes.length⟩, rfl, _, _, _, hp, rfl, rfl, rfl⟩
  | _ => simp [hp, CertiLean.Runtime.SpecialTag.encode] at h <;> omega

/-- Choose the layout from the actual heap, independently of the inductive type. -/
theorem holds {s : CertiLean.Runtime.State} {v : CertiLean.Runtime.Value} {t}
    (wf : s.WellFormed RuntimeLimits.lean64) (obj : v.IsObject)
    (tag : v.caseTag? s = some t) (small : t < 244) :
    ∃ ls, ObjectShape.Holds s.heap (.constructor ls) v := by
  cases v with
  | tagged n =>
    cases tag
    exact ⟨[], .constructorTagged _ _ (Nat.lt_trans small (by decide))⟩
  | scalar => cases obj
  | heap a =>
    obtain ⟨o, found, eq⟩ := Option.map_eq_some_iff.mp tag
    obtain ⟨l, matchL⟩ := layout (wf.validObjects a o found) (eq.symm ▸ small)
    exact ⟨[l], .constructorHeap _ _ _ found l (by simp) matchL⟩

/-- One parameter carries the discriminant. No other layout is required. -/
def shape (x : FVarId) (ls : List ConstructorLayout) : ShapeContext :=
  fun y => if y == x then some (.constructor ls) else none

/-- Recover the shape of the discriminant after binding. -/
theorem arguments {ps : List (Param .impure)} {args : List CertiLean.Runtime.Value}
    {heap x ls}
    (found : ∀ p v, (p,v) ∈ ps.zip args → p.fvarId = x →
      ObjectShape.Holds heap (.constructor ls) v) :
    ParametersShaped (shape x ls) heap ps args := by
  induction ps generalizing args with
  | nil => cases args <;> trivial
  | cons p ps ih =>
    cases args with
    | nil => trivial
    | cons a args =>
      constructor
      · by_cases h : p.fvarId = x
        · simpa [shape, h] using Shaped.of_holds (found p a (by simp) h)
        · simp [shape, h, Shaped]
      · exact ih fun q v z => found q v (by simp [z])


/-- Find the object argument bound to the selected variable. -/
theorem boundObject {ps : List (Param .impure)} {args : List CertiLean.Runtime.Value}
    {p : Param .impure} (typed : ParametersTyped ps args) (mem : p ∈ ps)
    (obj : Direct.isObjectType p.type = true) : ∃ v, (p,v) ∈ ps.zip args ∧ v.IsObject := by
  induction typed with
  | nil => cases mem
  | @cons q ps v args head tail ih =>
    rcases List.mem_cons.mp mem with rfl | prev
    · exact ⟨v, by simp, head.isObject_of_isObjectType obj⟩
    obtain ⟨w, found, valid⟩ := ih prev
    exact ⟨w, by simp [found], valid⟩

/-- A switch at entry. The proof below also checks that the code is a switch. -/
def test (c : Code .impure) (ps : List (Param .impure)) (x : FVarId) : Bool :=
  match c with
  | .cases cs => cs.discr == x && ordinary cs.alts.toList &&
      ps.any fun p => p.fvarId == x && Direct.isObjectType p.type
  | _ => false

/-- The selected tag determines a constructor shape for the call to the emitted body. -/
theorem entry {ps : List (Param .impure)} {args : List CertiLean.Runtime.Value}
    {s b : CertiLean.Runtime.State} {rt : CertiLean.Runtime.Primitives}
    {code : Code .impure} {x : FVarId} {r : ExecResult (CertiLean.Runtime.model rt)}
    (ok : test code ps x = true)
    (nd : (ps.map fun p => p.fvarId.name).Nodup)
    (wf : s.WellFormed RuntimeLimits.lean64)
    (typed : ParametersTyped ps args)
    (bind : bindParams (Runtime.model rt) ps args (Source.Model.enter s) = some b)
    (run : Exec (Runtime.model rt) .empty b code r) :
    ∃ ls, ParametersShaped (shape x ls) s.heap ps args := by
  cases code <;> try cases ok
  case cases cs =>
    rcases cs with ⟨n, ty, y, ⟨alts⟩⟩
    simp only [test, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at ok
    obtain ⟨⟨rfl, allowed⟩, p, mem, same, obj⟩ := ok
    obtain ⟨v, z, object⟩ := boundObject typed mem obj
    have read := bindParams_read_of_mem_zip nd bind z
    rw [same] at read
    obtain ⟨t, body, tag, hit⟩ := tagSelected_of_exec run read
    have heap : b.heap = s.heap := (Runtime.State.heap_next_of_bindParams
      (state := Source.Model.enter s) bind).1
    have tag' : v.caseTag? s = some t := by
      cases v <;> simpa only [Runtime.Value.caseTag?, heap] using tag
    obtain ⟨ls, good⟩ := holds wf object tag' (selected allowed hit)
    refine ⟨ls, arguments fun q w found eq => ?_⟩
    have other := bindParams_read_of_mem_zip nd bind found
    rw [eq, read] at other
    exact Option.some.inj other ▸ good

/-- Check the same body for a parametric layout and supply the layout from
the successful source switch and the existing allocation relation. -/
theorem refines {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {d : Decl .impure} {code : Code .impure} {x : FVarId}
    (runs : ∀ ls, ShapedCallRefines program runtime ids Source.Model.prims (shape x ls) function d code)
    (ok : test code d.params.toList x = true)
    (nd : (d.params.toList.map fun p => p.fvarId.name).Nodup)
    (nv : d.params.toList.all (fun p => !p.type.isVoid) = true) :
    ModuleCallRefinesAt program runtime ids [d] function d code := by
  intro args s b result last typed bind run
  rw [nonvoidEntries_of_nonvoid fun p mem => by simpa using List.all_eq_true.1 nv p mem]
  intro reserved a m vs caller locals temps cont tmp rel
  obtain ⟨ls, shaped⟩ := entry ok nd rel.sourceWellFormed typed bind run
  exact runs ls args s b last result typed shaped bind run reserved a m vs caller locals temps cont tmp rel

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {d : Decl .impure} {code : Code .impure}

/-- A call without a layout premise can implement the member of a wrapper
with no shape assigned to its parameters. -/
theorem member (runs : ModuleCallRefinesAt program runtime ids [d] function d code)
    (nv : d.params.toList.all (fun p => !p.type.isVoid) = true) :
    ShapedCallRefines program runtime ids Source.Model.prims (fun _ => none) function d code :=
  fun args s b last result typed _ => runs.allArguments nv args s b result last typed

/-- With no shape required by the member, the validated wrapper has no
shape requirement at entry either. -/
theorem wrapper {P : List (Decl .impure)}
    (runs : ShapedModuleCallRefines program runtime ids Source.Model.prims (fun _ => none)
      P function d code)
    (nv : d.params.toList.all (fun p => !p.type.isVoid) = true) :
    ModuleCallRefinesAt program runtime ids P function d code := by
  intro args s b result last typed bind run
  rw [nonvoidEntries_of_nonvoid fun p mem => by simpa using List.all_eq_true.1 nv p mem]
  refine runs args s b last result typed ?_ bind run
  clear bind run nv
  generalize d.params.toList = ps at *
  induction typed with
  | nil => exact True.intro
  | cons _ _ ih => exact ⟨Shaped.none _ _, ih⟩

end CertiLean.EndToEnd.EntrySwitch
