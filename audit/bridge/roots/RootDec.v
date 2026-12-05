(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Lemmas for the checked replacements (patch 0009) of the two decoder facts
   ByteArray.utf8DecodeChar?.parseFirstByte_eq_oneMore_iff_toBitVec and _twoMore_ of Lean's
   Init/Data/String/Decode.lean (ParseFirstByteOneMoreIffBV.v,
   ParseFirstByteTwoMoreIffBV.v), loaded once (split.py "@alone", needing only RootEq.v, whose
   to_eq, of_eq, tr and sym it names under the same short names) just before the first of them.  [and_iff] is the decoder's first byte: [b &&& m = p] as an equation of
   UInt8 iff the same equation of their BitVecs, for any literals [m] and [p] (Lean's
   UInt8.toBitVec_inj, UInt8.toBitVec_and and UInt8.toBitVec_ofNat); each of the two facts is Lean's
   parseFirstByte_eq_*_iff, [and_iff] and Lean's [helper], with [lit8] for its literals.  The lemmas
   name only constants in the closure of Lean's proof of each of the two (lit8 and the others as in
   RootEnc.v, which is not loaded for them). *)
Module RootDec.
Abbreviation to_eq := RootEq.to_eq.
Abbreviation of_eq := RootEq.of_eq.
Abbreviation tr := RootEq.tr.
Abbreviation sym := RootEq.sym.
Abbreviation N0 := (OfNat_ofNat_inst1 Nat 0 (instOfNatNat 0)).
Abbreviation N8 := (OfNat_ofNat_inst1 Nat 8 (instOfNatNat 8)).
Abbreviation BV8 := (BitVec N8).
Abbreviation AND8 := (HAnd_hAnd_inst7 UInt8 UInt8 UInt8 (instHAndOfAndOp_inst1 UInt8 instAndOpUInt8)).
Abbreviation BAND8 := (HAnd_hAnd_inst7 BV8 BV8 BV8 (instHAndOfAndOp_inst1 BV8 (BitVec_instAndOp N8))).
(* two [BitVec 8] with the same toNat literal *)
Lemma lit8 (a b : BV8) (n : Nat) :
  @LeanImport.Lean.eq Nat (BitVec_toNat N8 a) n -> @LeanImport.Lean.eq Nat (BitVec_toNat N8 b) n -> a = b.
Proof.
  intros ha hb. apply to_eq.
  exact (BitVec_eq_of_toNat_eq N8 a b
    (tr Nat (fun z => @LeanImport.Lean.eq Nat (BitVec_toNat N8 a) z) n (BitVec_toNat N8 b) (sym Nat _ _ hb) ha)).
Qed.
(* the decoder's first byte: [b &&& m = p] as an equation of the BitVecs *)
Lemma and_iff (b : UInt8) (m p : Nat) :
  Iff (@LeanImport.Lean.eq UInt8 (AND8 b (OfNat_ofNat_inst1 UInt8 m (UInt8_instOfNat m))) (OfNat_ofNat_inst1 UInt8 p (UInt8_instOfNat p)))
      (@LeanImport.Lean.eq BV8 (BAND8 (UInt8_toBitVec b) (BitVec_ofNat N8 m)) (BitVec_ofNat N8 p)).
Proof.
  pose proof (UInt8_toBitVec_inj (AND8 b (OfNat_ofNat_inst1 UInt8 m (UInt8_instOfNat m))) (OfNat_ofNat_inst1 UInt8 p (UInt8_instOfNat p))) as H.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq BV8 z (UInt8_toBitVec (OfNat_ofNat_inst1 UInt8 p (UInt8_instOfNat p))))
     (@LeanImport.Lean.eq UInt8 (AND8 b (OfNat_ofNat_inst1 UInt8 m (UInt8_instOfNat m))) (OfNat_ofNat_inst1 UInt8 p (UInt8_instOfNat p))))
     _ _ (UInt8_toBitVec_and b (OfNat_ofNat_inst1 UInt8 m (UInt8_instOfNat m))) H) as H1.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq BV8 (BAND8 (UInt8_toBitVec b) z) (UInt8_toBitVec (OfNat_ofNat_inst1 UInt8 p (UInt8_instOfNat p))))
     (@LeanImport.Lean.eq UInt8 (AND8 b (OfNat_ofNat_inst1 UInt8 m (UInt8_instOfNat m))) (OfNat_ofNat_inst1 UInt8 p (UInt8_instOfNat p))))
     _ _ (UInt8_toBitVec_ofNat m) H1) as H2.
  pose proof (tr _ (fun z => Iff (@LeanImport.Lean.eq BV8 (BAND8 (UInt8_toBitVec b) (BitVec_ofNat N8 m)) z)
     (@LeanImport.Lean.eq UInt8 (AND8 b (OfNat_ofNat_inst1 UInt8 m (UInt8_instOfNat m))) (OfNat_ofNat_inst1 UInt8 p (UInt8_instOfNat p))))
     _ _ (UInt8_toBitVec_ofNat p) H2) as H3.
  destruct H3 as [f g]. exact (Iff_intro _ _ g f).
Qed.
End RootDec.
