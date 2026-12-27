/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.Conversion
public import CertiLean.Contract.Rows.Inline.ToInt
public import CertiLean.Contract.Rows.Inline.ToNat

/-!
# Widening a machine word

The caller supplies an unboxed word in any memory. The signed and unsigned
headers can allocate a big integer for their result. Read its value in the
final memory, including when a `BitVec` uses a natural number at run time.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Source.Claim CertiLean.EndToEnd
open CertiLean.Runtime.Header.Inline
open Numbers

/-- Natural numbers and bit vectors are recovered from their natural number representations. -/
class Natural.Faithful (B : Type) [Natural B] : Prop where
  inj : ∀ {a b : B}, Natural.number a = Natural.number b → a = b

instance : Natural.Faithful Nat := ⟨fun h => h⟩
instance {w : Nat} : Natural.Faithful (BitVec w) := ⟨fun h => BitVec.eq_of_toNat_eq h⟩

/-- A result encoded as a tagged natural or by a block with the appropriate extent. -/
def Natural.output (B : Type) [Natural B] [Natural.Faithful B] : MemRep B where
  holds m b v := MpzGhost.ofExtent.natOf m v = some (Natural.number b)
  functional _ _ _ _ h k := Natural.Faithful.inj (Option.some.inj (h.symm.trans k))

namespace Code

variable {A B : Type} [Word A]

/-- Total correctness for a unary header on every word, memory and call continuation. -/
def Widens (c : Code) (out : MemRep B) (f : A → B) : Prop :=
  TotalCorrect (clightMemorySystem c.standalone c.withContracts c.function)
    (clightCallInputs c.standalone c.withContracts fun a => [Word.target a])
    (out.outputs c.standalone c.withContracts) f

/-- Use the same determinism and return rule as the unbounded input conversions.
The representation of a word is independent of the initial memory. -/
theorem Closed.widens {c : Code} {out : MemRep B} {f : A → B} (h : c.Closed)
    (run : ∀ a m, Setting c c.standalone c.withContracts
        Program.GeneratedMainInlineHeader.identifiers.projection MpzGhost.ofExtent m →
      Returned c.standalone c.withContracts c.function [Word.target a] m
        fun t v => out.holds t (f a) v) :
    c.Widens out f := by
  apply Numbers.totalCalls
    (externalCallsClosed_of_callsClosedCheck h.within.nodup (functions := c.internal) h.calls)
    (h.unique.externalsFunctional _ _) c.entry
  intro a call eq
  change call.arguments = [Word.target a] at eq
  rw [eq]
  obtain ⟨v, t, _, result, steps⟩ := run a call.memory (h.setting _)
  exact Returns.of_call result steps

end Code

/-- Discharge the finite checks on a family of headers indexed by machine width. -/
local macro "check_width " k:term : tactic =>
  `(tactic| exact {
    within := {
      nodup := by cases ($k) <;> decide +kernel
      defines := fun _ h => h
      offsets := by cases ($k) <;> exact fun _ h => nomatch h
      sizes := by cases ($k) <;> exact fun _ h => nomatch h }
    calls := by cases ($k) <;> decide +kernel
    distinct := by cases ($k) <;> decide +kernel
    whole := by cases ($k) <;> rfl
    apart := by cases ($k) <;> decide +kernel })

/-- Check both the narrow and the allocating signed conversions. -/
theorem ToInt.closed (k : Source.ScalarKind) : (ToInt.code k).Closed := by check_width k

/-- Check all unsigned conversions, including the call to the size-word helper. -/
theorem ToNat.closed (k : Source.ScalarKind) : (ToNat.code k).Closed := by check_width k

/-- Read the signed interpretation of every input word. -/
theorem ToInt.widens {A : Type} [Word A] (f : A → Int)
    (number : ∀ a, f a = Source.Model.signedInt (Word.kind A) (Word.word a)) :
    (ToInt.code (Word.kind A)).Widens (output int MpzGhost.ofExtent) f := by
  apply (ToInt.closed _).widens
  intro a m setting
  obtain ⟨v, t, keep, read, steps⟩ := ToInt.returned _ setting (Word.word a)
  rw [number]
  exact ⟨v, t, keep, read.1, steps⟩

/-- Read the unsigned interpretation of every input word as a natural or bit vector. -/
theorem ToNat.widens {A B : Type} [Word A] [Natural B] [Natural.Faithful B] (f : A → B)
    (number : ∀ a, Natural.number (f a) = (Word.kind A).wordToNat (Word.word a)) :
    (ToNat.code (Word.kind A)).Widens (Natural.output B) f := by
  apply (ToNat.closed _).widens
  intro a m setting
  obtain ⟨v, t, keep, read, steps⟩ := ToNat.returned _ setting (Word.word a)
  refine ⟨v, t, keep, ?_, steps⟩
  change MpzGhost.ofExtent.natOf t v = some (Natural.number (f a))
  rw [number]
  exact read.1

end CertiLean.Tactic.Header.Inline
