/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import all CertiLean.EndToEnd.Claim.Retained.Layout
import all CertiLean.EndToEnd.Claim.Retained.Binding
import all CertiLean.EndToEnd.Claim.Retained.Body
public import CertiLean.EndToEnd.Claim.Constructor

/-! # Paths through objects that also have unboxed fields

Only the last value must have a complete image. An intermediate load reads one
object slot and places no restriction on the scalar payload of that object.
-/
@[expose] public section
namespace CertiLean.Source.Claim
open Lean Lean.Compiler.LCNF CertiLean.Runtime
attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- The image at the end of an object path. Each step is an actual source load. -/
def Observes (s : State) (i : Image) : List Nat → Value → Prop
  | [], v => ∃ n, Image.read? n s v = some i
  | k :: ks, v => ∃ w, ObjectProjection k v s s w ∧ Observes s i ks w

/-- Local assignments do not invalidate a path. -/
private theorem Observes.transport {s t : State} {i : Image} {ks : List Nat} {v : Value}
    (read : Observes s i ks v) (same : t.heap = s.heap) : Observes t i ks v := by
  induction ks generalizing v with
  | nil =>
    obtain ⟨n, h⟩ := read
    exact ⟨n, (congrFun (Image.read?_heap_eq (s := s) same n) v).trans h⟩
  | cons k ks ih =>
    obtain ⟨w, step, tail⟩ := read
    cases step with
    | constructor obj payload field =>
      exact ⟨w, .constructor (by rw [same]; exact obj) payload field, ih tail⟩

/-- A path into a buildable argument. The read survives later allocations. -/
structure Focus (i : Image) where
  tree : ArgumentTree
  path : List Nat
  builds : ∀ code closures, tree.Builds code closures
  keeps : ∀ (s : State), s.next ≤ (tree.layout s).1.next ∧
    ∀ a, a < s.next → (tree.layout s).1.heap a = s.heap a
  read : ∀ (s t : State), ((tree.layout s).1.next ≤ t.next ∧
    ∀ a, a < (tree.layout s).1.next → t.heap a = (tree.layout s).1.heap a) →
      Observes t i path (tree.layout s).2

namespace Focus
variable {i : Image}

/-- The leaf is a complete, represented object. -/
def leaf (i : Image) (fit : i.Fits) : Focus i where
  tree := i.tree
  path := []
  builds := by obtain ⟨n, h⟩ := fit; exact h.builds
  keeps := by obtain ⟨n, h⟩ := fit; exact fun s => (image_laidOut h s).1
  read := by obtain ⟨n, h⟩ := fit; exact fun s t ht => ⟨n, (image_laidOut h s).2 t ht⟩

/-- Insert the selected argument among its siblings. -/
def group (x : Focus i) (pre post : List RootImage) : List ArgumentTree :=
  (rootImages pre).map Image.tree ++ x.tree :: (rootImages post).map Image.tree

theorem group_builds (x : Focus i) (pre post : List RootImage) (code closures) :
    ∀ t ∈ x.group pre post, ArgumentTree.Builds code closures t := by
  have siblings (xs : List RootImage) (t) (mem : t ∈ (rootImages xs).map Image.tree) :
      ArgumentTree.Builds code closures t := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
    obtain ⟨n, fit⟩ := rootImages_fit xs y hy
    exact fit.builds code closures
  intro t mem
  rcases List.mem_append.mp mem with h | h
  · exact siblings pre _ h
  rcases List.mem_cons.mp h with rfl | h
  · exact x.builds code closures
  · exact siblings post _ h

/-- Laying out the left siblings before the selected argument determines its
index. The right siblings preserve the entire path. -/
private theorem group_read (x : Focus i) (pre post : List RootImage) (s : State) :
    let out := ArgumentTree.layoutAll s (x.group pre post)
    Keeps s out.1 ∧ ∃ v, out.2[pre.length]? = some v ∧
      ∀ t, Keeps out.1 t → Observes t i x.path v := by
  induction pre generalizing s with
  | nil =>
    obtain ⟨n, fit⟩ := Image.fits_all (rootImages_fit post)
    have tail := (fields_laidOut n (rootImages post)
      (fun j h => image_laidOut (fit j h)) (x.tree.layout s).1).1
    simp only [group, rootImages, List.map_nil, List.nil_append, ArgumentTree.layoutAll,
      List.length_nil, List.getElem?_cons_zero, Option.some.injEq, exists_eq_left']
    exact ⟨Keeps.trans (x.keeps s) tail, fun t later => x.read s t (tail.trans later)⟩
  | cons y ys ih =>
    obtain ⟨n, fit⟩ := y.property
    obtain ⟨preserve, v, atSlot, read⟩ := ih (y.val.tree.layout s).1
    exact ⟨(image_laidOut fit s).1.trans preserve, v, atSlot, read⟩

/-- Keep the complete constructor layout, including its unboxed fields. -/
def parent (x : Focus i) (pre post : List RootImage) (c : CtorInfo)
    (ready : CtorReady RuntimeLimits.lean64 c) (size : (x.group pre post).length = c.size) :
    Focus i where
  tree := .ctor c (x.group pre post)
  path := pre.length :: x.path
  builds code closures := .ctor _ _ ready size (x.group_builds pre post code closures)
  keeps s := by
    rw [ArgumentTree.layout]
    exact (x.group_read pre post s).1.trans (keeps_allocate _ _)
  read s t later := by
    rw [ArgumentTree.layout] at later ⊢
    let out := ArgumentTree.layoutAll s (x.group pre post)
    obtain ⟨_, v, hv, read⟩ := x.group_read pre post s
    have cell := (later.2 out.1.next (Nat.lt_succ_self _)).trans
      (State.allocateConstructor_lookup out.1 c out.2)
    exact ⟨v, .constructor cell rfl hv, read t ((keeps_allocate _ _).trans later)⟩

/-- Check each slot in order. Once all requested loads have been accounted
for, the ordinary retained-value checker verifies the rest of the body. -/
@[no_expose] def walk (image : Image) (live : FVarId → Bool) : List Nat → Code .impure → Option Image
  | [], code => follow (fun y => if live y then some image else none) code
  | k :: ks, .let d tail => do
    let .oproj n x := d.value | none
    guard (live x && n == k)
    walk image (fun y => y.name == d.fvarId.name) ks tail
  | _ :: _, _ => none

/-- The check is local to the object fields on the path. In particular the
source evaluation works even if the surrounding objects contain arbitrary
scalar bytes, or reference other objects outside the path. -/
theorem walk_exec {p : Primitives} {state entry : State} {i : Image}
    {B : Type} {encoding : Encoding B} {b : B} {live : FVarId → Bool} {ks : List Nat}
    {code : Code .impure}
    (reads : ∀ x, live x = true → ∃ v, entry.read x = some v ∧ Observes entry i ks v)
    (computed : walk i live ks code = some (encoding.image b)) :
    ∃ result bodyState,
      Exec (model p) .empty entry code (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  induction ks generalizing live entry code with
  | nil =>
    rw [walk] at computed
    refine follow_exec ?_ computed
    intro x j got
    split at got
    · rename_i h
      cases got
      obtain ⟨v, r, n, seen⟩ := reads x h
      exact ⟨v, n, r, seen⟩
    · contradiction
  | cons k ks ih =>
    cases code <;> try contradiction
    rename_i d tail
    rw [walk] at computed
    split at computed <;> try contradiction
    rename_i n x eq
    by_cases h : (live x && n == k) = true
    · obtain ⟨liveX, rfl⟩ := (Bool.and_eq_true_iff.mp h).imp_right eq_of_beq
      obtain ⟨v, r, w, step, obs⟩ := reads x liveX
      have load : EvalLet (model p) entry d.type d.value entry w := by
        rw [eq]
        exact .objectProjection r step
      simp only [liveX, beq_self_eq_true, Bool.and_self, guard, pure, bind, Option.bind] at computed
      obtain ⟨out, last, run, rep⟩ := ih (entry := entry.write d.fvarId w) (code := tail)
        (live := fun y => y.name == d.fvarId.name) (by
          intro y hit
          have same : y = d.fvarId := by
            cases y
            exact congrArg FVarId.mk (eq_of_beq hit)
          subst y
          exact ⟨w, Model.read_write_same .., obs.transport rfl⟩) computed
      exact ⟨out, last, .letStep load run, rep⟩
    · simp [h, guard] at computed
      contradiction

/-- At the entry the selected variable is supplied by the actual binding
of the argument forest, including any erased parameters. -/
theorem exec {program : CompCert.V318.Concrete.CheckedProgram} {p : Primitives}
    {params : List (Param .impure)} {state entry : State} {args : List Value}
    {B : Type} {encoding : Encoding B} {b : B} {code : Code .impure}
    (x : Focus i) (pre post : List RootImage)
    (computed : walk i (fun y => parameterSlot y params == some pre.length)
      x.path code = some (encoding.image b))
    (layout : EndToEnd.InitialLayout program (x.group pre post) state args)
    (bound : bindParams (model p) params args (Model.enter state) = some entry) :
    ∃ result bodyState,
      Exec (model p) .empty entry code (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  obtain ⟨_, _, alloc, objects, _, _, laid⟩ := layout
  have reads := x.group_read pre post
    (CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf alloc.sourceNext objects)
  rw [laid] at reads
  obtain ⟨_, v, found, see⟩ := reads
  refine walk_exec ?_ computed
  intro y hit
  obtain ⟨heap, localRead⟩ := binding bound y
  rw [eq_of_beq hit] at localRead
  exact ⟨v, localRead.trans found,
    (see _ ⟨Nat.le_refl _, fun _ _ => rfl⟩).transport heap⟩

end Focus

/-- A forest with all size and header checks, including mixed constructors. -/
structure Forest where
  trees : List ArgumentTree
  builds : ∀ code closures, ∀ t ∈ trees, ArgumentTree.Builds code closures t

/-- A complete object image for every root. -/
def Forest.images (xs : List Image) (fit : ∀ i ∈ xs, i.Fits) : Forest where
  trees := xs.map Image.tree
  builds code closures t ht := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    obtain ⟨n, h⟩ := fit i hi
    exact h.builds code closures

/-- The branch leading to the selected argument can carry mixed payloads. -/
def Focus.forest {i : Image} (x : Focus i) (pre post : List RootImage) : Forest where
  trees := x.group pre post
  builds := x.group_builds pre post

end CertiLean.Source.Claim
