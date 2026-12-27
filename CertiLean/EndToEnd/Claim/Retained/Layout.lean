/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Trees
public import CertiLean.Source.Claim.ImageRetain

/-!
# Object images as argument trees

`Image.tree` turns an `Image` into an `ArgumentTree`: a tagged image stays tagged, and a
constructor image `.ctor tag fields` becomes a constructor of `Image.treeInfo tag fields.length`
(`fields.length` object fields, no scalar fields) with the trees of its fields in order.
`Image.Buildable depth image` holds when every tagged value of `image` is below
`smallNatBound RuntimeLimits.lean64`, every constructor is `CtorReady RuntimeLimits.lean64`, and
`depth` bounds the nesting: `Image.Buildable 0` is false, and the fields of a constructor buildable
at `n + 1` are buildable at `n`.

* `Image.Buildable.builds`: the tree of a buildable image satisfies `ArgumentTree.Builds code
  closures` for every code map `code` and flag `closures`.
* `Image.readAll_layout`: when every image of `fields` is buildable at `depth`, the values that
  `ArgumentTree.layoutAll` gives for their trees from any source state read back with
  `Image.read? depth` in the final state of the layout as `fields`.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF CertiLean.Runtime

/-- A constructor image has only object fields. Its layout uses the image tag and
field count, with no scalar padding or unboxed words. -/
def Image.treeInfo (tag size : Nat) : CtorInfo :=
  ⟨.anonymous, tag, size, 0, 0⟩

/-- Build the allocation tree of an image, preserving its field order. -/
def Image.tree : Image → ArgumentTree
  | .tagged value => .tagged value
  | .ctor tag fields => .ctor (treeInfo tag fields.length) (fields.map tree)

/-- At this readback depth every scalar fits a tagged word and every constructor
has a legal tag and field count. -/
def Image.Buildable : Nat → Image → Prop
  | 0, _ => False
  | _ + 1, .tagged value => value < smallNatBound RuntimeLimits.lean64
  | n + 1, .ctor tag fields =>
    CtorReady RuntimeLimits.lean64 (treeInfo tag fields.length) ∧
      ∀ child ∈ fields, Buildable n child

/-- The emitted allocations can build every bounded image, independently of code pointers. -/
theorem Image.Buildable.builds {n : Nat} {i : Image} (fit : i.Buildable n)
    (code : Name → CompCert.V318.Concrete.Value) (closures : Bool) :
    i.tree.Builds code closures := by
  induction n generalizing i with
  | zero => cases fit
  | succ n ih =>
    cases i with
    | tagged k => rw [Image.tree]; exact .tagged k fit
    | ctor tag fields =>
      obtain ⟨ready, each⟩ := fit
      rw [Image.tree]
      refine .ctor _ _ ready (List.length_map ..) ?_
      intro tree member
      obtain ⟨child, mem, rfl⟩ := List.mem_map.mp member
      exact ih (each child mem)

private def Keeps (s t : State) : Prop :=
  s.next ≤ t.next ∧ ∀ a, a < s.next → t.heap a = s.heap a

/-- Two successive allocations preserve the same older cells. -/
private theorem Keeps.trans {s t u} (h : Keeps s t) (g : Keeps t u) : Keeps s u :=
  ⟨Nat.le_trans h.1 g.1, fun a lt => (g.2 a (Nat.lt_of_lt_of_le lt h.1)).trans (h.2 a lt)⟩

/-- An allocation only writes the next unused address. -/
private theorem keeps_allocate (s : State) (obj : HeapObject) : Keeps s (s.allocate obj).1 :=
  ⟨Nat.le_succ _, fun a lt => by simp [State.allocate, Heap.insert, Nat.ne_of_lt lt]⟩

private def LaidOut (depth : Nat) (s : State) (i : Image) : Prop :=
  Keeps s (i.tree.layout s).1 ∧
    ∀ t, Keeps (i.tree.layout s).1 t →
      Image.read? depth t (i.tree.layout s).2 = some i

/-- Reading fields laid out in sequence yields the original images. Later allocations
keep every earlier child, including all of its descendants. -/
private theorem fields_laidOut (depth : Nat) (fields : List Image)
    (each : ∀ child ∈ fields, ∀ s, LaidOut depth s child) (s : State) :
    let out := ArgumentTree.layoutAll s (fields.map Image.tree)
    Keeps s out.1 ∧ ∀ t, Keeps out.1 t → Image.readAll (Image.read? depth t) out.2 = some fields := by
  induction fields generalizing s with
  | nil => exact ⟨⟨Nat.le_refl _, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | cons i rest ih =>
    obtain ⟨first, read⟩ := each i List.mem_cons_self s
    obtain ⟨tail, reads⟩ := ih (fun j mem => each j (List.mem_cons_of_mem i mem)) (i.tree.layout s).1
    refine ⟨first.trans tail, fun t later => ?_⟩
    simp only [List.map_cons, ArgumentTree.layoutAll, Image.readAll, read t (tail.trans later),
      reads t later]

/-- Layout and readback are inverse at every adequate depth, even in an extended heap. -/
private theorem image_laidOut {depth : Nat} {i : Image} (fit : i.Buildable depth)
    (s : State) : LaidOut depth s i := by
  induction depth generalizing i s with
  | zero => cases fit
  | succ n ih =>
    cases i with
    | tagged k => rw [LaidOut, Image.tree, ArgumentTree.layout]; exact ⟨⟨Nat.le_refl _, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    | ctor tag fields =>
      obtain ⟨_, each⟩ := fit
      rw [LaidOut, Image.tree, ArgumentTree.layout]
      obtain ⟨prior, reads⟩ := fields_laidOut n fields (fun j mem => ih (each j mem)) s
      let out := ArgumentTree.layoutAll s (fields.map Image.tree)
      let info := Image.treeInfo tag fields.length
      let obj := HeapObject.initialConstructor info out.2
      have last := keeps_allocate out.1 obj
      refine ⟨prior.trans last, fun t later => ?_⟩
      change Image.read? (n+1) t (.heap out.1.next) = some _
      have cell := (later.2 out.1.next (Nat.lt_succ_self _)).trans
        (State.allocateConstructor_lookup out.1 info out.2)
      rw [Image.read?.eq_3, cell]
      change (Image.readAll (Image.read? n t) out.2).map (Image.ctor tag) = _
      rw [reads t (last.trans later)]
      rfl

/-- Source readback for the full layout of an encoded forest. -/
theorem Image.readAll_layout {depth : Nat} {fields : List Image}
    (fit : ∀ i ∈ fields, i.Buildable depth) (s : State) :
    let out := ArgumentTree.layoutAll s (fields.map Image.tree)
    Image.readAll (Image.read? depth out.1) out.2 = some fields :=
  (fields_laidOut depth fields (fun i mem => image_laidOut (fit i mem)) s).2 _
    ⟨Nat.le_refl _, fun _ _ => rfl⟩

end CertiLean.Source.Claim
