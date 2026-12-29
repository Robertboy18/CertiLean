/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.Constructor

/-! # Representations of results built from fields of a recursive object

The input columns and output image describe the layout alone. The
representation of a value ties each inspected input column to the
decoder for the corresponding field of the result. The same constructions
work when a projected value is shared by several paths.
-/

@[expose] public section
namespace CertiLean.Source.Claim

open CertiLean.Runtime

universe u v

/-- The immediate representation of an empty option. -/
def ObjectArgument.none (A : Type u) : ObjectArgument (Option.none : Option A) where
  image := .tagged 0
  fits := erasedRoot.property
  rep b i := b = Option.none ∧ i = .tagged 0
  given := ⟨rfl, rfl⟩
  unique _ _ h := h.1

/-- A unary constructor is read by checking its tag and interpreting its
stored field. A Lean wrapper can additionally reconstruct erased arguments.
The same Clight result must give the same field and hence the same result. -/
def ObjectArgument.packed
    {A : Type u} {B : Type v} {a : A} (arg : ObjectArgument a) (tag : Nat)
    (ready : CtorReady RuntimeLimits.lean64 (Image.treeInfo tag 1)) (wrap : A → B) :
    ObjectArgument (wrap a) where
  image := .ctor tag [arg.image]
  fits := by
    obtain ⟨n, fit⟩ := arg.fits
    refine ⟨n+1, ready, ?_⟩
    simpa using fit
  rep b i := ∃ a' j, i = .ctor tag [j] ∧ arg.rep a' j ∧ wrap a' = b
  given := ⟨a, arg.image, rfl, arg.given, rfl⟩
  unique := by
    rintro ids m n k w i y h h' ⟨z, j, rfl, read, rfl⟩
    obtain ⟨m, rfl⟩ := h.pos
    obtain ⟨n, rfl⟩ := h'.pos
    obtain ⟨_, a, b⟩ := (Image.Holds.ctor_ctor h h').2 0 _ _ rfl rfl
    exact congrArg wrap (arg.unique a b read)

namespace Spine

/-- How the selected fields are arranged in the returned value. -/
structure Format where
  Columns : Type
  image : Columns → Image
  allocates : Bool

/-- A field returned directly, without a constructor around it. -/
def Format.single : Format := ⟨RootImage, Subtype.val, false⟩

/-- One additional optional layer around a represented result. -/
def Format.optional (f : Format) : Format :=
  ⟨f.Columns, fun c => .ctor 1 [f.image c], true⟩

/-- A value in a given format, with the input columns it is built from.
The equality concerns the layout alone. It mentions neither machine
execution nor the selection function on the source tree. -/
structure Entry (f : Format) {A : Type u} (a : A) where
  columns : f.Columns
  object : ObjectArgument a
  layout : f.image columns = object.image

variable {A : Type u} {a : A}

/-- Every represented object supplies a single column. -/
def Entry.single (arg : ObjectArgument a) : Entry Format.single a := ⟨arg.root, arg, rfl⟩

/-- Wrapping a result in an option leaves the input columns unchanged. -/
def Entry.optional {f : Format} (e : Entry f a) : Entry f.optional (Option.some a) :=
  ⟨e.columns, e.object.packed 1 (by unfold CtorReady; decide) Option.some,
    congrArg (fun i => Image.ctor 1 [i]) e.layout⟩

/-- The two fields of a product are both stored as object slots. -/
def Format.pair : Format :=
  ⟨RootImage × RootImage, fun p => .ctor 0 [p.1.val, p.2.val], true⟩

/-- A dependent pair stores the key and value separately. Equality of
the keys aligns the indices of the values, including when different
representations of the same field are read at different depths. -/
def Entry.dependent {B : A → Type v} {b : B a} (x : ObjectArgument a) (y : ObjectArgument b) :
    Entry Format.pair (Sigma.mk a b) where
  columns := (x.root, y.root)
  object := {
    image := .ctor 0 [x.image, y.image]
    fits := .ctor (by simp only [List.length_cons, List.length_nil]; unfold CtorReady; decide)
      (by simp [x.fits, y.fits])
    rep p i := ∃ j k b', i = .ctor 0 [j, k] ∧ x.rep p.1 j ∧ y.rep b' k ∧ HEq p.2 b'
    given := ⟨_, _, b, rfl, x.given, y.given, HEq.rfl⟩
    unique := by
      rintro ids m n k w i ⟨c, d⟩ held also ⟨j, l, b', rfl, fst, snd, eq⟩
      obtain ⟨_, rfl⟩ := held.pos
      obtain ⟨_, rfl⟩ := also.pos
      have fields := (Image.Holds.ctor_ctor held also).2
      obtain ⟨_, h, h'⟩ := fields 0 _ _ rfl rfl
      obtain ⟨_, g, g'⟩ := fields 1 _ _ rfl rfl
      exact Sigma.ext (x.unique h h' fst) (eq.trans (heq_of_eq (y.unique g g' snd))) }
  layout := rfl

/-- An ordinary pair has the same field layout as the dependent pair. -/
def Entry.product {B : Type v} {b : B} (x : ObjectArgument a) (y : ObjectArgument b) :
    Entry Format.pair (a, b) where
  columns := (x.root, y.root)
  object := {
    image := .ctor 0 [x.image, y.image]
    fits := .ctor (by simp only [List.length_cons, List.length_nil]; unfold CtorReady; decide)
      (by simp [x.fits, y.fits])
    rep p i := ∃ j k, i = .ctor 0 [j, k] ∧ x.rep p.1 j ∧ y.rep p.2 k
    given := ⟨_, _, rfl, x.given, y.given⟩
    unique := by
      rintro ids m n k w i p held also ⟨j, l, rfl, fst, snd⟩
      obtain ⟨_, rfl⟩ := held.pos
      obtain ⟨_, rfl⟩ := also.pos
      have fields := (Image.Holds.ctor_ctor held also).2
      obtain ⟨_, h, h'⟩ := fields 0 _ _ rfl rfl
      obtain ⟨_, g, g'⟩ := fields 1 _ _ rfl rfl
      exact Prod.ext (x.unique h h' fst) (y.unique g g' snd) }
  layout := rfl

end Spine
end CertiLean.Source.Claim
