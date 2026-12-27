/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Claim.Retained.Layout
public import CertiLean.Simulation.Claim.ImageList

/-!
# Buildable images and encodings

Facts about `Image.Buildable` and the encodings whose images are buildable:

* `Image.Buildable.mono`: a buildable image stays buildable at a larger depth;
* `Image.Fits i`: `i` is buildable at some depth; `Image.fits_all` gives one depth for a list of
  such images, and `Image.Fits.ctor` gives a fitting constructor of fitting images whose
  `Image.treeInfo` is `CtorReady RuntimeLimits.lean64`;
* `Encoding.Buildable e`: the image of every value under `e` fits.

`Encoding.Buildable.tagged` gives a buildable tagged encoding when every index is below
`smallNatBound RuntimeLimits.lean64`; `option`, `prod` and `list` give buildable encodings from
buildable components, with no bound on the length of a list.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open CertiLean.Runtime

/-- Extra readback depth leaves every layout constraint unchanged. -/
theorem Image.Buildable.mono {i : Image} {n m : Nat} (fit : i.Buildable n) (le : n ≤ m) :
    i.Buildable m := by
  induction n generalizing i m with
  | zero => cases fit
  | succ n ih =>
    cases m with
    | zero => cases le
    | succ m =>
      cases i with
      | tagged => exact fit
      | ctor tag fields =>
        obtain ⟨ready, each⟩ := fit
        exact ⟨ready, fun j hj => ih (each j hj) (Nat.le_of_succ_le_succ le)⟩

/-- The depth may depend on the input, for example the length of a list. -/
def Image.Fits (i : Image) : Prop := ∃ n, i.Buildable n

/-- Finite argument lists admit one common depth even for heterogeneous images. -/
theorem Image.fits_all {xs : List Image} (fit : ∀ i ∈ xs, i.Fits) :
    ∃ n, ∀ i ∈ xs, i.Buildable n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, hx⟩ := fit x (.head _)
    obtain ⟨m, hs⟩ := ih fun i hi => fit i (.tail _ hi)
    refine ⟨max n m, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact hx.mono (Nat.le_max_left ..)
    · exact (hs i h).mono (Nat.le_max_right ..)

/-- The only size constraints on a constructor are local to its header and fields. -/
theorem Image.Fits.ctor {tag : Nat} {xs : List Image}
    (ready : CtorReady RuntimeLimits.lean64 (treeInfo tag xs.length))
    (fit : ∀ i ∈ xs, i.Fits) : (Image.ctor tag xs).Fits := by
  obtain ⟨n, each⟩ := fits_all fit
  exact ⟨n + 1, ready, each⟩

/-- All values of this encoding can be allocated on the modeled LP64 runtime. -/
def Encoding.Buildable {A : Type} (e : Encoding A) : Prop := ∀ x, (e.image x).Fits

namespace Encoding.Buildable
variable {A B : Type} {e : Encoding A} {f : Encoding B}

/-- A tagged encoding is buildable when every index is below the runtime's small natural bound. -/
theorem tagged {index : A → Nat} {inj : ∀ a b, index a = index b → a = b}
    (small : ∀ a, index a < smallNatBound RuntimeLimits.lean64) :
    (Encoding.tagged index inj).Buildable :=
  fun a => ⟨1, small a⟩

/-- Option adds either the zero tag or a one-field constructor. -/
theorem option (h : e.Buildable) : e.option.Buildable := by
  rintro (_ | x)
  · exact ⟨1, by change 0 < smallNatBound RuntimeLimits.lean64; decide⟩
  · change (Image.ctor 1 [e.image x]).Fits
    exact .ctor (by simp only [List.length_cons, List.length_nil]; unfold CtorReady; decide)
      (by simpa using h x)

/-- Each component may use a different layout and depth. -/
theorem prod (h : e.Buildable) (k : f.Buildable) : (e.prod f).Buildable := by
  rintro ⟨x, y⟩
  change (Image.ctor 0 [e.image x, f.image y]).Fits
  exact .ctor (by simp only [List.length_cons, List.length_nil]; unfold CtorReady; decide)
    (by simp [h x, k y])

/-- No fixed length bound is needed for the cons spine. -/
theorem list (h : e.Buildable) : e.list.Buildable := by
  intro xs
  change (Encoding.listImage e.image xs).Fits
  induction xs with
  | nil => exact ⟨1, by change 0 < smallNatBound RuntimeLimits.lean64; decide⟩
  | cons x xs ih =>
    rw [Encoding.listImage]
    exact .ctor (by simp only [List.length_cons, List.length_nil]; unfold CtorReady; decide)
      (by simp [h x, ih])

end Encoding.Buildable
end CertiLean.Source.Claim
