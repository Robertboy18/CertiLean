/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Array.PushCopy
public import CertiLean.Contract.Certify.ArrayTie

/-!
# The increments of a copying push on a persistent array

All old elements have already been marked. The increment of each copied pointer therefore
leaves its zero count unchanged, so the copying push keeps *all* previously allocated blocks, even
when the old counts are read-only.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim
open Contract

/-- An odd tagged word or a live pointer with a zero reference count. -/
def Word (memory : Memory.State) (x : Value) : Prop :=
  (∃ w : UInt64, x = .long w ∧ w % 2 = 1) ∨
    ∃ b, x = .pointer b Offset.zero ∧ memory.validBlock b ∧ DecRef.CountAt memory b Offset.zero 0

/-- The object pointer representation used for an array element. -/
def Canonical (x : Value) :=
  Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x

variable {memory later : Memory.State} {x : Value}

/-- Either kind of persistent word is admissible as an object argument. -/
theorem Word.canonical (h : Word memory x) : Canonical x := by
  rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> trivial

/-- Incrementing a copied persistent word leaves the later memory unchanged. -/
theorem Word.increment (h : Word memory x) (preserved : memory.PreservesExistingBlocks later) :
    IncrementWord later x later := by
  rcases h with ⟨w, rfl, odd⟩ | ⟨b, rfl, valid, count⟩
  · exact .inl ⟨w, rfl, odd, rfl⟩
  · refine .inr ⟨b, rfl, 0, ?_, .inr ⟨CertiLean.Runtime.RcModel.incRefN_zero 1, rfl⟩⟩
    unfold DecRef.CountAt at *
    rw [← (preserved.agrees b valid).load]
    exact count

/-- The increments of persistent words change nothing. -/
theorem Word.increments {words : List Value} (persistent : ∀ x ∈ words, Word memory x) :
    IncrementsBeside true words memory memory := by
  induction words with
  | nil => exact .nil memory
  | cons x words ih =>
    exact .cons (.refl fun _ preserved => (persistent x List.mem_cons_self).increment preserved)
      (ih fun y member => persistent y (List.mem_cons_of_mem _ member))

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
