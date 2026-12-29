/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Init.Data.String

/-!
# Numerical operations on distinct parameter positions

The source telescope contains implicit indices and proof parameters.
The measure bound belongs only to the string whose byte count is used.
-/

namespace CertiLean.Tactic.NaturalPairTests

open EmitC ObjectMeasure

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Slice.Pos.ofStr

example {s : String.Slice} (p : s.str.Pos) (a : s.startInclusive ≤ p) (b : p ≤ s.endExclusive) :=
  @String.Slice.Pos.ofStr.certified.total s p a b

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Slice.Pos.str

example {s : String.Slice} (p : s.Pos) := @String.Slice.Pos.str.certified.total s p

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.instDecidableIsAtEnd

example {s : String} (p : s.Pos) (fits : Kind.Fits (.text .bytes) s) :=
  @String.instDecidableIsAtEnd.certified.total s p fits

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Pos.Splits.rotateRight

example {s : String} (p : s.Pos) (a b c : String) (h : p.Splits a (b ++ c))
    (fits : Kind.Fits (.text .bytes) b) :=
  @String.Pos.Splits.rotateRight.certified.total s p a b c h fits

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Slice.Pos.Splits.rotateRight

example {s : String.Slice} (p : s.Pos) (a b c : String) (h : p.Splits a (b ++ c))
    (fits : Kind.Fits (.text .bytes) b) :=
  @String.Slice.Pos.Splits.rotateRight.certified.total s p a b c h fits

open CompCert.V318 Concrete Concrete.Runtime Header.Inline

-- Duplicating a source position cannot justify two arbitrary parameter words.
example (s : DirectCall.Slots 2) (i : Nat) : s.positions ≠ [i, i] := by
  intro eq
  have h := s.distinct
  rw [eq] at h
  exact (List.nodup_cons.mp h).1 List.mem_cons_self

-- Even two well-typed, distinct arguments cannot be silently exchanged.
example :
    ¬ (⟨2, [1, 0], rfl, by decide +kernel, by decide +kernel⟩ : DirectCall.Slots 2).Matches
      ((NaturalPair.inspect String.Slice.Pos.str.certified.input.function 0 1 [1] false false).get
        (by decide +kernel)).selection := by
  intro h
  have bad := congrArg (fun xs => xs.map (Option.map Prod.fst)) h.2
  revert bad
  decide +kernel

-- A projected MPZ word can also be supplied as the second argument.
example (n : Nat) (fs : List NaturalOperands.Slot) :
    ∃ m x y, WordPath.Holds m y fs x ∧ Numbers.Reads Numbers.nat MpzGhost.ofExtent m y n := by
  obtain ⟨m, v, _, live, read⟩ := Numbers.nat.build (Numbers.extent.ready Memory.empty) n
  have h : Numbers.Reads Numbers.nat MpzGhost.ofExtent m v n := ⟨read, live⟩
  obtain ⟨t, x, kept, path⟩ := WordPath.place m v (NumericField.canonical (k := .natural) h) fs
  exact ⟨t, x, v, path, h.preserved Numbers.extent.framed kept⟩

example : NatArith.unrestricted .shiftRight = false := rfl

end CertiLean.Tactic.NaturalPairTests
