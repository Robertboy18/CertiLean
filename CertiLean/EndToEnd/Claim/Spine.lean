/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.Retained.Result
public import CertiLean.Simulation.Concrete.Heap.Shape
public import CertiLean.EndToEnd.Claim.Retained.Traversal

/-! # Selection along a nonempty constructor spine

A spine is the path followed through a recursive data structure. The
source equations pick the last key on that path. The compiled body must
project the next child on the recursive branch and return the selected
fields in the prescribed format on the terminal branch. Fuel limits a single iteration, never
the number of elements or recursive calls.
-/

@[expose] public section
namespace CertiLean.Source.Claim.Spine
open Lean Lean.Compiler.LCNF CertiLean.Runtime

open CertiLean.Simulation.Concrete.Heap

/-- The recursive shape recorded by the body validator. -/
structure Shape where
  layouts : List ConstructorLayout
  branches : List Nat

/-- A syntactic description of a tree. Only child positions in the shape
are constrained recursively. It does not refer to execution or the answer. -/
inductive Tree (s : Shape) : Image → Prop where
  | tag {n} (small : n < UInt32.size) : Tree s (.tagged n)
  | node {tag fields} (valid : (⟨tag, fields.length, 0, 0⟩ : ConstructorLayout) ∈ s.layouts)
      (children : ∀ j i, j ∈ s.branches → fields[j]? = some i → Tree s i) :
      Tree s (.ctor tag fields)

/-- A buildable image with the structural shape of a recursive field. -/
structure Root (s : Shape) where
  object : RootImage
  tree : Tree s object.val

/-- Object slots beginning at position `start` in one node. -/
structure Fields (s : Shape) (start : Nat) where
  fields : List RootImage
  valid : ∀ j i, start + j ∈ s.branches → (rootImages fields)[j]? = some i → Tree s i

section
variable {s : Shape} {j : Nat}

/-- The empty suffix has no fields to check. -/
def Fields.nil (s : Shape) (n : Nat) : Fields s n :=
  ⟨[], by simp [rootImages]⟩

/-- Add an arbitrary object or a subtree, according to its recorded slot. -/
def Fields.cons (x : RootImage) (xs : Fields s (j + 1))
    (ok : j ∈ s.branches → Tree s x.val) : Fields s j where
  fields := x :: xs.fields
  valid n i position found := by
    cases n with
    | zero =>
      change some x.val = some i at found
      cases found
      exact ok position
    | succ n =>
      exact xs.valid n i (by simpa [Nat.add_assoc, Nat.add_comm 1 n] using position) found

/-- An arbitrary image at a nonrecursive slot. -/
def Fields.data (x : RootImage) (xs : Fields s (j + 1)) (ok : j ∉ s.branches) : Fields s j :=
  xs.cons x (fun h => (ok h).elim)

/-- A recursive slot contains an image of the same shape. -/
def Fields.child (x : Root s) (xs : Fields s (j + 1)) : Fields s j :=
  xs.cons x.object (fun _ => x.tree)

/-- Nullary nodes need only a small tag. -/
def Root.leaf (s : Shape) (tag : Nat) (small : tag < UInt32.size) : Root s :=
  ⟨⟨.tagged tag, 1, Nat.lt_trans small (by decide)⟩, .tag small⟩

/-- Heap nodes have the complete recorded field count and layout. -/
def Root.node (tag : Nat) (xs : Fields s 0)
    (ready : CtorReady RuntimeLimits.lean64 (Image.treeInfo tag (rootImages xs.fields).length))
    (valid : (⟨tag, xs.fields.length, 0, 0⟩ : ConstructorLayout) ∈ s.layouts) : Root s :=
  ⟨⟨.ctor tag (rootImages xs.fields), .ctor ready (rootImages_fit xs.fields)⟩,
    .node (by simpa [rootImages] using valid)
      (fun j i h => xs.valid j i (by simpa using h))⟩

end

/-- One nullary tag and a node with a recursive child and result columns.
The other fields can be any buildable object images. -/
structure Layout where
  shape : Shape
  format : Format
  Extra : Type
  empty : Root shape
  node : Extra → format.Columns → Root shape → Root shape

/-- The checked spine layout admits arbitrary well-shaped siblings. -/
structure Frame (l : Layout) where
  other : l.Extra
  key : l.format.Columns

/-- Separate the first node to expose the root shape by reduction. -/
structure Chain (l : Layout) where
  first : Frame l
  tail : List (Frame l)

variable {l : Layout}

/-- Place one key, the recursive child and the remaining fields in order. -/
def Frame.wrap (x : Frame l) (tail : Root l.shape) : Root l.shape := l.node x.other x.key tail

/-- A complete object layout, traversing only the chosen child. -/
def Chain.root (c : Chain l) : Root l.shape := c.first.wrap (c.tail.foldr Frame.wrap l.empty)

/-- The output contains the selected fields of the last node. -/
def Chain.result (c : Chain l) : Image :=
  l.format.image (c.tail.foldl (fun _ x => x) c.first).key

/-- Verify all possible one-step reductions on arbitrary siblings, keys
and child trees. A caller providing a fallback also checks the empty path. -/
structure Checks (l : Layout) (d : Decl .impure) (code : Code .impure) (fuel : Nat)
    (fallback base : Option Image) : Prop where
  stop : ∀ a : Frame l, Traversal.stepWith? l.format.allocates fuel d.params.toList
    ((a.wrap l.empty).object.val :: fallback.toList) code = some (.done (l.format.image a.key))
  next : ∀ (a b : Frame l) t, Traversal.stepWith? l.format.allocates fuel d.params.toList
    ((a.wrap (b.wrap t)).object.val :: fallback.toList) code =
    some (.invoke d.name ((b.wrap t).object.val :: fallback.toList))
  empty : match base with
    | none => True
    | some i => Traversal.stepWith? l.format.allocates fuel d.params.toList
        (l.empty.object.val :: fallback.toList) code = some (.done i)

/-- Each recursive call consumes one edge of the spine and forwards any
fallback unchanged. This argument is independent of the selected direction. -/
theorem recursive {members : List (Decl .impure)} {d : Decl .impure}
    {code : Code .impure} {fuel : Nat} {p : Primitives} {fallback base : Option Image}
    (member : d ∈ members) (body : d.value = .code code)
    (arity : d.params.toList.length = fallback.toList.length + 1)
    (check : Checks l d code fuel fallback base) (c : Chain l) :
    Traversal.ReturnsWith l.format.allocates (p.closeCalls members) c.result
      (.invoke d.name (c.root.object.val :: fallback.toList)) := by
  refine Traversal.recursiveWith l.format.allocates member body fuel
    (fun c : Chain l => c.root.object.val :: fallback.toList)
    Chain.result (fun c => c.tail.length) (fun _ => arity) ?_ c
  rintro ⟨a, _ | ⟨b, t⟩⟩
  · exact .inl (check.stop a)
  · refine .inr ⟨⟨b, t⟩, Nat.lt_succ_self _, ?_, check.next a b (t.foldr Frame.wrap l.empty)⟩
    rfl

universe u v w
variable {A : Type u} {F : Type v} {T : Type w}

/-- Each node has a key, a chosen recursive child and any additional data.
A source call on one node reads its key; a longer spine continues on the
child. The predicate lets the Lean function take a proof of nonemptiness. -/
structure Spec (A : Type u) (F : Type v) (T : Type w) where
  empty : T
  insert : F → T → T
  key : F → A
  valid : T → Prop
  select : ∀ t, valid t → A
  node : ∀ f t, valid (insert f t)
  stop : ∀ f, select (insert f empty) (node f empty) = key f
  next : ∀ f g t, select (insert f (insert g t)) (node f _) = select (insert g t) (node g t)

/-- A representation of every inspected key and recursive edge. Data and
heap fields not consulted by the algorithm may vary independently. -/
inductive Path (l : Layout) (s : Spec A F T) : T → Type (max u v w) where
  | last (x : F) (arg : Entry l.format (s.key x)) (other : l.Extra) :
    Path l s (s.insert x s.empty)
  | more (x : F) (arg : Entry l.format (s.key x)) (other : l.Extra)
      {t : T} (rest : Path l s t) : Path l s (s.insert x t)

namespace Path
variable {s : Spec A F T} {t : T}

/-- Forget the Lean arguments, retaining only the heap layout. -/
def chain : {t : T} → Path l s t → Chain l
  | _, .last _ arg extra => ⟨⟨extra, arg.columns⟩, []⟩
  | _, .more _ arg extra rest =>
    let tail := chain rest
    ⟨⟨extra, arg.columns⟩, tail.first :: tail.tail⟩

/-- The key at the last source node and its own representation. -/
def answer : {t : T} → Path l s t → (a : A) × ObjectArgument a
  | _, .last x arg _ => ⟨s.key x, arg.object⟩
  | _, .more _ _ _ rest => answer rest

/-- Both traversals select the same key, independently of the other fields. -/
theorem selected (path : Path l s t) (h : s.valid t) : path.answer.1 = s.select t h := by
  induction path with
  | last x => exact (s.stop x).symm
  | more x _ _ rest ih =>
    cases rest with
    | last y => exact (ih (s.node y _)).trans (s.next x y _).symm
    | more y => exact (ih (s.node y _)).trans (s.next x y _).symm

/-- The output image of the loop is the image of the selected argument. -/
theorem image (path : Path l s t) : path.chain.result = path.answer.2.image := by
  induction path with
  | last _ arg => exact arg.layout
  | more _ _ _ _ ih => exact ih
end Path

variable {s : Spec A F T} {t : T}

/-- The empty branch can be absent, return an extra argument, or construct
a fixed empty result. The proof must give the real source equation. -/
inductive Fallback (s : Spec A F T) where
  | absent
  | present (passed : Bool) (a : A) (arg : ObjectArgument a) (valid : s.valid s.empty)
      (agree : s.select s.empty valid = a)

/-- The fallback passed as the second argument of the compiled worker. -/
def Fallback.image : Fallback s → Option Image
  | .absent => none
  | .present true _ arg _ _ => some arg.image
  | .present false .. => none

/-- Check the empty branch even if it consumes no extra parameter. -/
def Fallback.base : Fallback s → Option Image
  | .absent => none
  | .present _ _ arg _ _ => some arg.image

/-- Represent every source path, including an empty tree exactly when the
source function has an empty case. -/
inductive Visit (l : Layout) (s : Spec A F T) : Fallback s → T → Type (max u v w) where
  | empty (passed : Bool) (a : A) (arg : ObjectArgument a) (h : s.valid s.empty)
      (e : s.select s.empty h = a) : Visit l s (.present passed a arg h e) s.empty
  | spine {f : Fallback s} {t : T} (path : Path l s t) : Visit l s f t

namespace Visit
variable {f : Fallback s}

/-- The tree supplied at the first parameter. -/
def root : {f : Fallback s} → {t : T} → Visit l s f t → Root l.shape
  | _, _, .empty .. => l.empty
  | _, _, .spine p => p.chain.root

/-- Read the source key or the fallback with its representation. -/
def answer : {f : Fallback s} → {t : T} → Visit l s f t → (a : A) × ObjectArgument a
  | _, _, .empty _ a arg _ _ => ⟨a, arg⟩
  | _, _, .spine p => p.answer

/-- Source selection agrees with either form of input. -/
theorem selected (x : Visit l s f t) (h : s.valid t) : x.answer.1 = s.select t h := by
  cases x with
  | empty _ _ _ _ e => exact e.symm
  | spine p => exact p.selected h

/-- Each call reaches a returned object, including the base case where the
worker immediately returns its second argument. -/
theorem run {members : List (Decl .impure)} {d : Decl .impure}
    {code : Code .impure} {fuel : Nat} {p : Primitives}
    (member : d ∈ members) (body : d.value = .code code)
    (arity : d.params.toList.length = f.image.toList.length + 1)
    (check : Checks l d code fuel f.image f.base) (x : Visit l s f t) :
    Traversal.ReturnsWith l.format.allocates (p.closeCalls members) x.answer.2.image
      (.invoke d.name (x.root.object.val :: f.image.toList)) := by
  cases x with
  | empty passed a arg h e =>
    exact Traversal.recursiveWith l.format.allocates member body fuel
      (fun _ : Unit =>
        l.empty.object.val :: (Fallback.present (s := s) passed a arg h e).image.toList)
      (fun _ => arg.image)
      (fun _ => 0) (fun _ => arity) (fun _ => .inl check.empty) ()
  | spine path =>
    have run := recursive (p := p) member body arity check path.chain
    rw [path.image] at run
    exact run

end Visit
end CertiLean.Source.Claim.Spine
