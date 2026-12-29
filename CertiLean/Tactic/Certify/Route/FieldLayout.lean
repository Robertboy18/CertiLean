/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.Dispatch
import all CertiLean.EndToEnd.Claim.Retained.Layout

/-! # Object fields of mixed input records

A caller may inspect the tag and object fields of a record with unboxed
data. The record itself has no complete object image. Its allocated layout
retains every scalar slot, initialized to zero as in `ArgumentTree.layout`.
Only the object fields provide images for the constructor traversal.
-/

@[expose] public section
namespace CertiLean.Source.Claim.FieldLayout
open Lean Lean.Compiler.LCNF CertiLean.Runtime CertiLean.EndToEnd
open CertiLean.Simulation.Concrete.Heap

/-- An argument tree with either a full image or a known mixed header. -/
inductive Root where
  | full (x : RootImage)
  | record (c : CtorInfo) (fields : List RootImage)
      (ready : CtorReady RuntimeLimits.lean64 c) (size : (rootImages fields).length = c.size)

/-- What the symbolically checked code may read from each parameter. -/
inductive View where
  | hidden
  | full (i : Image)
  | record (c : CtorInfo) (fields : List Image)

/-- The representation used when allocating the source and Clight inputs. -/
def Root.tree : Root → ArgumentTree
  | .full x => x.val.tree
  | .record c fields _ _ => .ctor c ((rootImages fields).map Image.tree)

/-- This forest includes the actual scalar storage of each record. -/
def forest (roots : List Root) : Forest where
  trees := roots.map Root.tree
  builds code closures t ht := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht
    cases r with
    | full x => obtain ⟨_, fit⟩ := x.property; exact fit.builds code closures
    | record c fields ready size =>
      exact .ctor _ _ ready ((List.length_map ..).trans size)
        ((Forest.images (rootImages fields) (rootImages_fit fields)).builds code closures)

/-- Readable information before any scalar replacements. -/
def Root.view : Root → View
  | .full x => .full x.val
  | .record c fields _ _ => .record c (rootImages fields)

/-- Replacing a placeholder by a scalar hides its image. -/
def views : Mixed.Slots → List Root → List View
  | _, [] => []
  | some _ :: slots, _ :: roots => .hidden :: views slots roots
  | none :: slots, x :: roots => x.view :: views slots roots
  | [], x :: roots => x.view :: views [] roots

/-- Visible children are stable across later allocations. Unboxed inputs
are unavailable to the traversal, regardless of their scalar values. -/
def Ready (s : State) (v : Value) : View → Prop
  | .hidden => True
  | .full i => ∃ n, Traversal.Ready true n s v i
  | .record c fields => ∃ a vs, v = .heap a ∧
      s.heap a = some (HeapObject.initialConstructor c vs) ∧ vs.length = c.size ∧
      ∀ (j : Nat) i, fields[j]? = some i →
        ∃ w n, vs[j]? = some w ∧ Traversal.Ready true n s w i

/-- Changing the frame or writing a local preserves the available fields. -/
theorem Ready.locals {s t : State} {v : Value} {x : View}
    (h : Ready s v x) (heap : t.heap = s.heap) (front : t.next = s.next) : Ready t v x := by
  cases x with
  | hidden => exact True.intro
  | full i =>
    obtain ⟨n, read⟩ := h
    exact ⟨n, read.locals heap front⟩
  | record c fields =>
    obtain ⟨a, vs, rfl, cell, size, reads⟩ := h
    refine ⟨a, vs, rfl, by rw [heap]; exact cell, size, ?_⟩
    intro j i found
    obtain ⟨w, n, atSlot, read⟩ := reads j i found
    exact ⟨w, n, atSlot, read.locals heap front⟩

private theorem Root.laidOut (x : Root) (s : State) :
    let out := x.tree.layout s
    Keeps s out.1 ∧ ∀ t, Keeps out.1 t → Ready t out.2 x.view := by
  cases x with
  | full x =>
    obtain ⟨n, fit⟩ := x.property
    obtain ⟨preserve, read⟩ := image_laidOut fit s
    refine ⟨preserve, ?_⟩
    intro t later
    exact ⟨n, fun u le kept => read u (later.trans ⟨le, kept⟩)⟩
  | record c fields ready size =>
    obtain ⟨n, fit⟩ := Image.fits_all (rootImages_fit fields)
    let out := ArgumentTree.layoutAll s ((rootImages fields).map Image.tree)
    obtain ⟨preserve, read⟩ := fields_laidOut n (rootImages fields)
      (fun i h => image_laidOut (fit i h)) s
    simp only [Root.tree, ArgumentTree.layout]
    refine ⟨preserve.trans (keeps_allocate _ _), ?_⟩
    intro t later
    have cell := (later.2 out.1.next (Nat.lt_succ_self _)).trans
      (State.allocateConstructor_lookup out.1 c out.2)
    have reach : Keeps out.1 t := (keeps_allocate _ _).trans later
    refine ⟨out.1.next, out.2, rfl, cell,
      (ArgumentTree.layoutAll_length ..).trans ((List.length_map ..).trans size), ?_⟩
    intro j i found
    obtain ⟨w, hit, _⟩ := Image.readAll_getElem? (read t reach) _ _ found
    refine ⟨w, n, hit, ?_⟩
    intro u le kept
    obtain ⟨z, seen, stable⟩ := Image.readAll_getElem?
      (read u (reach.trans ⟨le, kept⟩)) _ _ found
    cases seen.symm.trans hit
    exact stable

private theorem laidOut (slots : Mixed.Slots) (roots : List Root) (s : State) :
    let out := ArgumentTree.layoutAll s (roots.map Root.tree)
    Keeps s out.1 ∧ ∀ t, Keeps out.1 t →
      List.Forall₂ (Ready t) (Mixed.inject slots out.2) (views slots roots) := by
  induction roots generalizing s slots with
  | nil =>
    refine ⟨⟨Nat.le_refl _, fun _ _ => rfl⟩, ?_⟩
    intro t later
    cases slots with
    | nil => exact .nil
    | cons x _ => cases x <;> exact .nil
  | cons x roots ih =>
    obtain ⟨first, head⟩ := x.laidOut s
    cases slots with
    | nil =>
      obtain ⟨tail, rest⟩ := ih [] (x.tree.layout s).1
      exact ⟨first.trans tail, fun t later => .cons (head t (tail.trans later)) (rest t later)⟩
    | cons slot slots =>
      obtain ⟨tail, rest⟩ := ih slots (x.tree.layout s).1
      refine ⟨first.trans tail, ?_⟩
      intro t later
      cases slot with
      | none => exact .cons (head t (tail.trans later)) (rest t later)
      | some => exact .cons trivial (rest t later)

/-- All views are realized simultaneously in the actual initial state. -/
theorem initial {program : CompCert.V318.Concrete.CheckedProgram}
    {state : State} {args : List Value} {roots : List Root} (slots : Mixed.Slots)
    (layout : InitialLayout program (forest roots).trees state args) :
    List.Forall₂ (Ready state) (Mixed.inject slots args) (views slots roots) := by
  obtain ⟨_, _, alloc, objects, _, _, laid⟩ := layout
  have read := (laidOut slots roots
    (CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf alloc.sourceNext objects)).2
  change ArgumentTree.layoutAll _ (roots.map Root.tree) = _ at laid
  rw [laid] at read
  exact read state ⟨Nat.le_refl _, fun _ _ => rfl⟩

/-- The shape check includes the actual scalar counts of mixed records. -/
def accepts : Option ObjectShape → View → Bool
  | none, _ => true
  | some shape, .full i => Dispatch.accepts (some shape) i
  | some (.constructor ls), .record c _ =>
    decide ((⟨c.cidx, c.size, c.usize, c.ssize⟩ : ConstructorLayout) ∈ ls)
  | _, _ => false

private theorem Ready.shaped {s : State} {v : Value} {x : View} {required : Option ObjectShape}
    (ready : Ready s v x) (ok : accepts required x = true) : Shaped s.heap required v := by
  cases required with
  | none => exact .none _ _
  | some shape =>
    cases x with
    | hidden => cases shape <;> contradiction
    | full i =>
      obtain ⟨_, read⟩ := ready
      exact Dispatch.shaped ok read.read
    | record c fields =>
      cases shape <;> try contradiction
      obtain ⟨a, vs, rfl, cell, size, _⟩ := ready
      refine .of_holds (.constructorHeap _ _ _ cell
        ⟨c.cidx, c.size, c.usize, c.ssize⟩ (of_decide_eq_true ok)
        ⟨rfl, vs, _, _, rfl, size, ?_, ?_⟩)
      all_goals simp

/-- Validate every required layout, in the original parameter order. -/
def checks (ctx : ShapeContext) : List (Param .impure) → List View → Bool
  | [], [] => true
  | p :: ps, x :: xs => accepts (ctx p.fvarId) x && checks ctx ps xs
  | _, _ => false

theorem parameters {ctx : ShapeContext} {s : State} {vs : List Value}
    {ps : List (Param .impure)} {xs : List View}
    (ok : checks ctx ps xs = true) (read : List.Forall₂ (Ready s) vs xs) :
    ParametersShaped ctx s.heap ps vs := by
  induction read generalizing ps with
  | nil => cases ps <;> trivial
  | cons head _ ih =>
    cases ps with
    | nil => trivial
    | cons p ps =>
      have both := Bool.and_eq_true_iff.mp ok
      exact ⟨head.shaped both.1, ih both.2⟩

end CertiLean.Source.Claim.FieldLayout
