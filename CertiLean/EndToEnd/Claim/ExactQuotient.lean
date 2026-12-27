/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.IntegerHeader
public import CertiLean.Contract.Rows.Inline.ExactDivision

/-!
# Exact division on the domain of the Lean operation

The C functions have two arguments. The Lean functions have a third, erased
argument witnessing divisibility. In particular zero divided by zero is an
admissible input. The proof handles that case along with every other pair.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Source.Claim CertiLean.EndToEnd
open CertiLean.Source.Model (ExactOp)
open Numbers

/-- Exact division receives any pair for which its proof parameter exists.
Aliased heap arguments are permitted. -/
def Code.ComputesExactQuotient {A : Type} [Dvd A] (c : Code) (e : Codec A)
    (f : ∀ x y : A, y ∣ x → A) : Prop :=
  c.ComputesNumbers e (fun p : {p : A × A // p.2 ∣ p.1} => [p.val.1, p.val.2])
    (output e MpzGhost.ofExtent) fun p => f p.val.1 p.val.2 p.property

namespace ExactDivision

/-- No quotient reads composite fields. -/
theorem within (op : ExactOp) : (code op).In (code op).standalone where
  nodup := by cases op <;> decide +kernel
  defines := fun _ h => h
  offsets := by simp [code]
  sizes := by simp [code]

/-- The two bodies resolve their calls within the declared unit. -/
theorem checked (op : ExactOp) : (code op).checked = true := by cases op <;> decide +kernel

/-- The standard contract runtime includes the helpers of both quotients. -/
theorem contracts (op : ExactOp) (p : CheckedProgram) (g : MpzGhost) :
    ContractLayer.IncludesOf (DivExact.contracts op) (chosenBase p g) g := by
  have layer : ContractLayer.IncludesOf runtimeContracts (chosenBase p g) g :=
    ContractLayer.includesOf_chosen _ _ _
  apply layer.mono
  intro e h
  apply List.mem_append_left
  apply List.mem_append_right
  cases op
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_append_left _ h)

/-- The natural quotient returns the Lean result even across a change in
the representation of a number. -/
theorem natural : (code .nat).ComputesExactQuotient nat Nat.divExact := by
  apply Code.computesNumbers (within _) (checked _)
  rintro ⟨⟨a, b⟩, dvd⟩ xs m args
  obtain ⟨x, y, rfl, left, right⟩ := args.pair
  have targets : NatDivExact.Slice (code .nat).standalone := slice (within .nat)
  exact NatArith.built (targets.divExactReturns ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
    (Code.registry _ _) (contracts .nat _ _) extent.framed m dvd fun t h =>
      ⟨Contract.NatDivExact.family.admits_of_satisfiable (extent.ready t),
        (left.preserved extent.framed h).value, (right.preserved extent.framed h).value⟩)

/-- The signed quotient agrees with Lean on all divisible signed inputs. -/
theorem signed : (code .int).ComputesExactQuotient int Int.divExact := by
  apply Code.computesNumbers (within _) (checked _)
  rintro ⟨⟨a, b⟩, dvd⟩ xs m args
  obtain ⟨x, y, rfl, left, right⟩ := args.pair
  have targets : IntDivExact.Slice (code .int).standalone := slice (within .int)
  exact IntArith.built (targets.divExactReturns ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
    (Code.registry _ _) (contracts .int _ _) extent.framed m dvd fun t h =>
      ⟨Contract.IntArith.family.admits_of_satisfiable (extent.ready t),
        Contract.IntDivExact.family.admits_of_satisfiable (extent.ready t),
        (left.preserved extent.framed h).value, (right.preserved extent.framed h).value⟩)

end ExactDivision

end CertiLean.Tactic.Header.Inline
