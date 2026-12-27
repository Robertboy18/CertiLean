/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.Header
public import CertiLean.Contract.Rows.Inline.Compare
public import CertiLean.Contract.Rows.Nat.Compare

/-!
# Total comparisons of natural and signed numbers

The word returned by the C comparison is the Boolean decision of the Lean
relation. Large numbers use the comparison contract with the very same
reading of the input objects as the arithmetic proofs.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Source.Claim CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (NatComparison)
open Numbers

/-- Test a predicate on represented numerical arguments. The result word
is exactly 0 for false and 1 for true. -/
def Code.Tests {A : Type} (c : Code) (e : Codec A) (f : A → A → Bool) : Prop :=
  c.ComputesNumbers e (fun a : A × A => [a.1, a.2])
    (.scalar (fun b : Bool => .uint8 b.toUInt8) boolValue_injective)
    (fun a => f a.1 a.2)

namespace Compare

/-- The comparison bodies use no composite fields or sizes. -/
theorem within (c : NatComparison) : (code c).In (code c).standalone where
  nodup := by cases c <;> decide +kernel
  defines := fun _ h => h
  offsets := by simp [code]
  sizes := by simp [code]

/-- Every call, including the signed conversion, resolves in the unit. -/
theorem checked (c : NatComparison) : (code c).checked = true := by
  cases c <;> decide +kernel

/-- It suffices to identify how the domain reads the two operands and
how the Boolean test acts on their values. The execution proof is shared. -/
theorem total {A : Type} (c : NatComparison) (e : Codec A) (test : A → A → Bool)
    (lift : A → Int)
    (read : ∀ m x, c.domain.read MpzGhost.ofExtent m x =
      (e.read MpzGhost.ofExtent m x).map lift)
    (same : ∀ x y, test x y = c.test (lift x) (lift y)) :
    (code c).Tests e test := by
  refine Code.computesNumbers (within c) (checked c) ?_
  intro pair xs m args
  obtain ⟨x, y, rfl, left, right⟩ := args.pair
  have targets := slice_of (within c).nodup (fun _ => (within c).callee)
  have scalar : IsScalarRuntimeLayer.Includes (code c).runtime :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  obtain ⟨final, _, steps⟩ := NatComparison.dec_callReturn targets scalar
    (Code.registry _ _) (x := x) (y := y) (a := lift pair.1) (b := lift pair.2) m
    (fun later h => by rw [read, (left.preserved extent.framed h).value]; rfl)
    (fun later h => by rw [read, (right.preserved extent.framed h).value]; rfl)
  refine Returns.of_call (t := final)
    (v := .int (if c.test (lift pair.1) (lift pair.2) then 1 else 0)) ?_ steps
  rw [same]
  cases c.test (lift pair.1) (lift pair.2) <;> rfl

/-- Natural equality, strict order and non-strict order on the full domain. -/
theorem natural (c : NatComparison) (h : c.domain = .nat) :
    (code c).Tests nat (NatCompare.natTest c) :=
  total c nat _ (fun n => n) (fun _ _ => by rw [h]; rfl) (NatCompare.natTest_eq_test c)

/-- The three signed comparisons, including all negative inputs. -/
theorem signed (c : NatComparison) (h : c.domain = .int) :
    (code c).Tests int c.test :=
  total c int _ id (fun _ _ => by rw [h, Option.map_id]; rfl) (fun _ _ => rfl)

end Compare

end CertiLean.Tactic.Header.Inline
