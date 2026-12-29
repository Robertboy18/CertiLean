/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Source.Claim.Represent

/-!
# What a single erased value can represent

A type with two distinct values needs a way to distinguish them in the result.
This concerns decoders of a returned value at a fixed memory. It does not
rule out proofs that relate the behavior of functions at their call sites.
-/

public section

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318 Concrete

/-- A single returned word at a fixed final memory cannot encode two
distinct results. This applies to any input-independent decoder. -/
theorem MemRep.constant_iff_subsingleton {A : Type} (m : Memory.State) (v : Concrete.Value) :
    (∃ r : MemRep A, ∀ x, r.holds m x v) ↔ Subsingleton A := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨fun x y => r.functional m x y v (h x) (h y)⟩
  · intro _
    exact ⟨⟨fun _ _ _ => True, fun _ _ _ _ _ _ => Subsingleton.elim ..⟩, fun _ => trivial⟩

/-- On any inhabited type the constant true and false relations differ,
although their erased constructors have the same runtime tag. -/
example {A : Type} [Nonempty A] (m : Memory.State) (v : Concrete.Value) :
    ¬ ∃ r : MemRep (LT A), ∀ x, r.holds m x v := by
  intro h
  letI := (MemRep.constant_iff_subsingleton m v).mp h
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have same := Subsingleton.elim (α := LT A) ⟨fun _ _ => True⟩ ⟨fun _ _ => False⟩
  exact Eq.mp (congrArg (fun x => x.lt a a) same) trivial

end CertiLean.Source.Claim
