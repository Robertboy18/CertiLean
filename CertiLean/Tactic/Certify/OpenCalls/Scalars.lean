/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.OpenCalls.Interface

/-!
# Discharging an import for a scalar computation

One proof that the operation on unboxed inputs commutes with the ABI
encoding suffices for every caller, allocation, memory and reference
count. No fresh heap or separation from the caller is required.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean CertiLean CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

/-- A scalar provider with an explicit domain. Its C behavior is an operation
on actual words. Erased parameters are absent from both argument lists. -/
structure Scalars (item : Import) where
  accepts : List CertiLean.Runtime.Scalar → Prop
  eval : List CertiLean.Runtime.Scalar → CertiLean.Runtime.Scalar
  words : List Value → Value
  result : ∀ xs, accepts xs → ∀ {ty}, ExternResultType item.scalar ty →
    (eval xs).impureType = ty
  commutes : ∀ xs, accepts xs → words (xs.map scalarValue) = scalarValue (eval xs)

namespace Scalars

variable {item : Import} (provider : Scalars item)

/-- The external call returns its word unchanged by allocation or the surrounding heap. -/
def implementation : Implementation where
  step args s t v := t = s ∧ ∃ xs, provider.accepts xs ∧
    presentBy item.dropped args = xs.map CertiLean.Runtime.Value.scalar ∧
    v = .scalar (provider.eval xs)
  rule _ words memory result after :=
    result = provider.words words ∧ after = memory
  parts part := part = fun _ _ _ _ _ => True

/-- Agreement of the two scalar computations discharges the entire
per-import obligation, including existence of an outcome and every frame. -/
theorem agrees (origin : BlockAllocation) : Agrees origin item provider.implementation where
  effect _ _ _ _ h := by
    obtain ⟨rfl, _⟩ := h
    exact ⟨.refl _, CertiLean.Runtime.State.keepsConstructors_law.refl _⟩
  frame _ _ _ _ h := by obtain ⟨rfl, _⟩ := h; exact fun _ => rfl
  typed ty _ _ _ _ h := by
    obtain ⟨_, xs, ok, _, rfl⟩ := h
    rw [← provider.result xs ok ty]
    exact .scalar _
  refines h := by
    obtain ⟨rfl, xs, ok, same, rfl⟩ := h
    intro need codes strings ghost initial ids _ reserved a memory words relation tied _ args
    rw [same] at args
    obtain rfl := arguments_unique args (argumentsRelation_scalars a xs)
    refine ⟨_, rfl, ⟨_, _, ⟨⟨rfl, rfl⟩, trivial⟩⟩, ?_⟩
    rintro _ _ ⟨⟨rfl, rfl⟩, _⟩
    refine ⟨a, .refl relation tied, ?_⟩
    change a.ValueRelation _ (provider.words _)
    rw [provider.commutes xs ok]
    exact ⟨valueRelation_scalarValue _ _, trivial⟩

end Scalars

end CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls
