(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacements (patch 0009) for Lean 4.35.0's UInt64.log2,
   UInt32.log2, UInt16.log2 and UInt8.log2 (Init/Data/UInt/Log2.lean,
   [def UIntW.log2 (a : UIntW) : UIntW := ⟨⟨Fin.log2 a.toFin⟩⟩]), loaded once,
   just before the first of them (roots/lists.sh, $plain: an "@alone" group).
   Lean's body applies Fin.log2 at [2 ^ w] (the type BitVec.ofFin expects) to
   [a.toFin : Fin UIntW.size], so its type check converts the literal
   UIntW.size with [2 ^ w]; the import writes the literal as a chain of
   doublings and [2 ^ 64] unfolds to unary additions, so the import times
   out there on UInt64.log2 (the 120 s Line Timeout).  [checked] takes
   the Fin of the word's BitVec ([BitVec.toFin], of type [Fin (2 ^ w)]) in
   place of [UIntW.toFin], so no literal is compared with a power; it is
   convertible with Lean's body since [UIntW.toFin a] unfolds to a Fin whose
   value is that Fin's value (the proof of the bound is in SProp, and eta for
   Fin compares the fields only).  USize.log2 needs none: USize.size unfolds
   to [2 ^ System.Platform.numBits].  The word's BitVec is taken by a match
   on the word's constructor (UIntW.ofBitVec, declared with the inductive),
   not by Lean's projection function UIntW.toBitVec: an export may declare
   that function after the file's load point (UInt16.toBitVec after UInt64.log2:
   "The reference UInt16_toBitVec was not found"), and the match is the same projection, so the body stays
   convertible. *)
Module UIntLog2.
Definition checked {U : Type} (w : Nat) (ofBV : BitVec w -> U) (toBV : U -> BitVec w) (a : U) : U :=
  ofBV (BitVec_ofFin w
    (Fin_log2 (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
        (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) w)
      (BitVec_toFin w (toBV a)))).
End UIntLog2.

Definition UInt64_log2_checked (a : UInt64) : UInt64 :=
  UIntLog2.checked (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) UInt64_ofBitVec
    (fun x => match x with UInt64_ofBitVec b => b end) a.
Register UInt64_log2_checked as lean.UInt64_log2.checked.

Definition UInt32_log2_checked (a : UInt32) : UInt32 :=
  UIntLog2.checked (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) UInt32_ofBitVec
    (fun x => match x with UInt32_ofBitVec b => b end) a.
Register UInt32_log2_checked as lean.UInt32_log2.checked.

Definition UInt16_log2_checked (a : UInt16) : UInt16 :=
  UIntLog2.checked (OfNat_ofNat_inst1 Nat 16 (instOfNatNat 16)) UInt16_ofBitVec
    (fun x => match x with UInt16_ofBitVec b => b end) a.
Register UInt16_log2_checked as lean.UInt16_log2.checked.

Definition UInt8_log2_checked (a : UInt8) : UInt8 :=
  UIntLog2.checked (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)) UInt8_ofBitVec
    (fun x => match x with UInt8_ofBitVec b => b end) a.
Register UInt8_log2_checked as lean.UInt8_log2.checked.
