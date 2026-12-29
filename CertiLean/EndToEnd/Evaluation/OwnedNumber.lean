/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Arithmetic
public import CertiLean.Contract.MallocGhost

/-!
# Arithmetic results that a caller can release

The layout of an MPZ matters when the caller decrements the last reference.
Use an arbitrary table of digits and the existing headed ghost. Every fresh
heap result then has the MPZ tag, a malloc header and a count of one. No
bound on the represented number is needed.
-/

@[expose] public section

namespace CertiLean.EmitC.OwnedNumber

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline Tactic.Header.Inline.Numbers
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement

/-- The digit model admits every integer, including any combination of
large arguments in the same heap. -/
theorem reader (digits : DigitTable) : Reader digits.ghost :=
  ⟨digits.ghost_framed, Contract.digitsHeaded_satisfiable digits⟩

/-- The result is immediate or owned, with a fresh count-one block. -/
inductive Fresh (before after : Memory.State) : Value → Prop
  | tagged {w : UInt64} (odd : w % 2 = 1) : Fresh before after (.long w)
  | heap {b : Block} (new : ¬ before.validBlock b) (valid : after.validBlock b)
      (header : MpzHeader after b) (count : DecRef.CountAt after b .zero 1)
      (writable : after.validAccess .int32 b 0 .writable = true) :
      Fresh before after (.pointer b .zero)

variable {m t u : Memory.State} {x : Value} {d : DigitTable} {p : CheckedProgram}
  {A : Type} {e : Codec A} {a : A} {fn : Clight.Function} {vs : List Value}

/-- The result can be assigned to an object pointer. -/
theorem Fresh.canonical (h : Fresh m t x) : Scalar.CanonicalFor object x := by
  cases h <;> trivial

/-- This result can be an input to another numeric operation. -/
theorem Fresh.live (h : Fresh m t x) : Live t x := by
  cases h with
  | tagged => rintro _ _ ⟨⟩
  | heap _ valid _ count writable =>
    rintro _ _ eq
    cases eq
    exact ⟨rfl, valid, _, 1, rfl, count, fun _ => writable⟩

/-- The arithmetic call returns a number that may be released by the
caller. Retaining a previous argument does not constitute freshness. -/
def Builds (p : CheckedProgram) (d : DigitTable) (fn : Clight.Function)
    (vs : List Value) (m : Memory.State) (e : Codec A) (a : A) : Prop :=
  ∃ t v, m.PreservesExistingBlocks t ∧ Fresh m t v ∧ e.read d.ghost t v = some a ∧
    DirectCall.Resume p (chosenBase p d.ghost) (.internal fn) vs m t v

/-- The large-result alternative of the natural header carries exactly
the count and writable access needed for an owned result. -/
theorem ofNat {n : Nat}
    (run : NatArithBig.CallReturnsNat p (chosenBase p d.ghost) d.ghost fn vs m n) :
    Builds p d fn vs m nat n := by
  obtain ⟨v, t, kept, read, big, steps⟩ := run
  refine ⟨t, v, kept, ?_, read, steps⟩
  rcases Contract.NatComparison.natOf_shape read with ⟨w, rfl, odd, -⟩ | ⟨b, rfl⟩
  · exact .tagged odd
  obtain ⟨bound, value⟩ := NatArithRun.mpzOf_of_natOf read
  obtain ⟨_, eq, fresh, valid, count, writable⟩ := big bound
  cases eq
  exact .heap (Nat.not_lt.mpr fresh) valid (MpzGhost.headed_mpzHeader value) count writable

/-- Signed arithmetic uses the same release logic. The header decides
between a tagged signed word and a fresh allocation. -/
theorem ofInt {n : Int}
    (run : IntArithBig.CallReturnsInt p (chosenBase p d.ghost) d.ghost fn vs m n) :
    Builds p d fn vs m int n := by
  obtain ⟨v, t, kept, read, big, steps⟩ := run
  refine ⟨t, v, kept, ?_, read, steps⟩
  rcases Contract.NatComparison.read_shape (c := .intEq) read with ⟨w, rfl, odd⟩ | ⟨b, rfl⟩
  · exact .tagged odd
  obtain ⟨bound, value⟩ := IntArithRun.mpzOf_of_intOf read
  obtain ⟨_, eq, fresh, valid, count, writable⟩ := big bound
  cases eq
  exact .heap (Nat.not_lt.mpr fresh) valid (MpzGhost.headed_mpzHeader value) count writable

/-- The result cannot refer to any pre-existing block. -/
theorem Fresh.different {b : Block} (h : Fresh m t x) (old : m.validBlock b) :
    x ≠ .pointer b .zero := by
  intro eq
  subst x
  cases h with
  | heap new => exact new old

/-- An assignment to an older local preserves fresh results. -/
theorem Fresh.after (h : Fresh m t x)
    (next : t.nextBlock.toNat ≤ u.nextBlock.toNat)
    (same : ∀ b, ¬ m.validBlock b → t.validBlock b → t.AgreesAt u b) :
    Fresh m u x := by
  cases h with
  | tagged odd => exact .tagged odd
  | heap new valid header count writable =>
    have agree := same _ new valid
    exact .heap new (Nat.lt_of_lt_of_le valid next)
      ((SpecialHeader.iff_of_agreesAt agree).mpr header)
      ((agree.load _ _).symm.trans count) ((agree.validAccess _ _ _).symm.trans writable)

/-- It also preserves the numerical payload. -/
theorem Fresh.read (h : Fresh m t x) (value : e.read d.ghost t x = some a)
    (same : ∀ b, ¬ m.validBlock b → t.validBlock b → t.AgreesAt u b) :
    e.read d.ghost u x = some a := by
  refine (e.localRead ?_).trans value
  rintro b off rfl
  cases h with
  | heap new valid => exact d.ghost_framed.agrees (same b new valid)

/-- The external called by the generated checked decrement. -/
def decrement := RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec"

/-- Run the checked decrement. The tagged path leaves memory unchanged.
The heap path runs the last-reference MPZ cascade and frees the allocation
through its malloc header. In either case every other block is preserved. -/
theorem Fresh.release (h : Fresh m t x) (p : CheckedProgram) (d : DigitTable) :
    let rt := chosenBase p d.ghost
    ∃ u, rt.externalCall decrement [x] t rt.emptyTrace .undefined u ∧
      u.nextBlock = t.nextBlock ∧ ∀ b, x ≠ .pointer b .zero → t.AgreesAt u b := by
  have counts : RefCountRuntimeLayer.Includes (chosenBase p d.ghost) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).refCount
  cases h with
  | tagged odd => exact ⟨_, counts.call (.taggedDec odd), rfl, fun _ _ => .refl _ _⟩
  | heap _ _ header count _ =>
    obtain ⟨u, _, release, free⟩ := header.mpzRelease
    have step : RefCountRuntimeLayer.ColdRelease t _ u :=
      .released count (by decide) (.mpz release .done)
    exact ⟨u, counts.call (.heapDec (.inl rfl) (.cold count (by decide) (by decide) step)),
      Memory.State.nextBlock_free free, fun b ne =>
        Memory.State.free_agreesAt_of_ne (by rintro rfl; exact ne rfl) free⟩

end CertiLean.EmitC.OwnedNumber
