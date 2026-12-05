(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.boxTaggedWord_eq_taggedWord
   (LeanCodegen/Simulation/Concrete/Inline.lean): boxTaggedWord n = taggedWord n.toNat for every n : UInt64, that
   is (n <<< 1) ||| 1 = UInt64.ofNat (2 * n.toNat + 1). The import of check_sound's
   closure stops at it (Lean Line Timeout), because Lean's proof
   (simp, then rfl) makes the kernel compare [2 ^ 64] with the literal 18446744073709551616 (as
   UInt64.ofNat_toNat, UInt64OfNatToNat.v). This proof follows Lean's: by UInt64.toBitVec_inj and BitVec.eq_of_toNat_eq
   it compares the Nat values; with A = n.toBitVec <<< 1 and B = 1#64 (Word64.one), BitVec.add_eq_or_of_and_eq_zero
   turns A ||| B into B + A, since B &&& A = 0 (Nat.one_and_eq_mod_two, Nat.mod_mod_of_dvd with 2 | 2 ^ 64 by
   Nat.pow_dvd_pow, Nat.mul_mod_right), and Nat.or_comm, Nat.add_mod_mod and Nat.add_comm close it. The toNat of
   BitVec.or, BitVec.and, BitVec.add, BitVec.ofNat, BitVec.ofInt and of A are stated over variables and hold by
   definition (gor, gand, gadd, gofnat, gint, gemod, gbox), so the kernel never evaluates [2 ^ 64]: it stays a power,
   and 0, 1, 64 < 2 ^ 64 are Nat.pow_gt_lin_r in Rocq's nat (RootNat.mod_small removes 0 % 2 ^ 64 and 1 % 2 ^ 64). *)
Definition BoxTaggedWordEqTaggedWord_checked :
  (forall (v_n : UInt64), (@LeanImport.Lean.eq UInt64 (@LeanCodegen_CompCert_V318_Concrete_Runtime_boxTaggedWord v_n)
      (@LeanCodegen_CompCert_V318_Concrete_Runtime_taggedWord (@UInt64_toNat v_n)))).
Proof.
  intros n.
  destruct (UInt64_toBitVec_inj (LeanCodegen_CompCert_V318_Concrete_Runtime_boxTaggedWord n)
    (LeanCodegen_CompCert_V318_Concrete_Runtime_taggedWord (UInt64_toNat n))) as [f _]; apply f; clear f.
  assert (to_eq : forall (T : Type) (x y : T), @LeanImport.Lean.eq T x y -> x = y).
  { intros T x y e. destruct e. reflexivity. }
  (* The Nat values of the BitVec operations, over variables: by definition. *)
  assert (gor : forall (w : Nat) (x y : BitVec w), BitVec_toNat w ((HOr_hOr_inst7 (BitVec w) (BitVec w) (BitVec w)
      (instHOrOfOrOp_inst1 (BitVec w) (BitVec_instOrOp w))) x y) = (HOr_hOr_inst7 Nat Nat Nat (instHOrOfOrOp_inst1 Nat
      Nat_instOrOp)) (BitVec_toNat w x) (BitVec_toNat w y)).
  { intros w x y. reflexivity. }
  assert (gand : forall (w : Nat) (x y : BitVec w), BitVec_toNat w ((HAnd_hAnd_inst7 (BitVec w) (BitVec w) (BitVec w)
      (instHAndOfAndOp_inst1 (BitVec w) (BitVec_instAndOp w))) x y) = (HAnd_hAnd_inst7 Nat Nat Nat
      (instHAndOfAndOp_inst1 Nat Nat_instAndOp)) (BitVec_toNat w x) (BitVec_toNat w y)).
  { intros w x y. reflexivity. }
  assert (gadd : forall (w : Nat) (x y : BitVec w), BitVec_toNat w ((HAdd_hAdd_inst7 (BitVec w) (BitVec w) (BitVec w)
      (instHAdd_inst1 (BitVec w) (BitVec_instAdd w))) x y) =
    RootNat.nMod (RootNat.nAdd (BitVec_toNat w x) (BitVec_toNat w y)) (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat
        (instOfNatNat 2%Nat)) w)).
  { intros w x y. reflexivity. }
  assert (gofnat : forall (w a : Nat), BitVec_toNat w (BitVec_ofNat w a) = RootNat.nMod a (RootNat.nPow
      (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) w)).
  { intros w a. reflexivity. }
  assert (gint : forall (w : Nat) (i : Int), BitVec_toNat w (BitVec_ofInt w i) =
    Int_toNat ((HMod_hMod_inst7 Int Int Int (instHMod_inst1 Int Int_instMod)) i (Int_ofNat (RootNat.nPow
        (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) w)))).
  { intros w i. reflexivity. }
  assert (gemod : forall (m : Nat), Int_toNat ((HMod_hMod_inst7 Int Int Int (instHMod_inst1 Int Int_instMod))
      (OfNat_ofNat_inst1 Int 1%Nat (instOfNat 1%Nat)) (Int_ofNat m)) = RootNat.nMod (OfNat_ofNat_inst1 Nat 1%Nat
      (instOfNatNat 1%Nat)) m).
  { intros m. reflexivity. }
  assert (gbox : forall (m : UInt64), (BitVec_toNat (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)))
      (UInt64_toBitVec (LeanCodegen_CompCert_V318_Concrete_Runtime_boxShiftedWord m)) =
    RootNat.nMod (RootNat.nMul (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (UInt64_toNat m)) (RootNat.nPow
        (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)))).
  { intros m. reflexivity. }
  (* 0, 1 < 64 < 2 ^ 64 in Rocq's nat; 1 <= 64 as Lean's Nat.le. *)
  assert (hp : (nat_of_Nat (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)) < nat_of_Nat (RootNat.nPow
      (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))))%nat).
  { rewrite RootNat.of_pow, !RootNat.ofnat_nat. cbn [nat_of_Nat]. apply Nat.pow_gt_lin_r. lia. }
  assert (h64 : (nat_of_Nat (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat)) < nat_of_Nat (OfNat_ofNat_inst1 Nat
      64%Nat (instOfNatNat 64%Nat)))%nat /\ (nat_of_Nat (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)) < nat_of_Nat
      (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)))%nat).
  { rewrite !RootNat.ofnat_nat. cbn [nat_of_Nat]. lia. }
  assert (h1 : (nat_of_Nat (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat)) < nat_of_Nat (RootNat.nPow
      (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))))%nat) by
      lia.
  assert (h0 : (nat_of_Nat (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)) < nat_of_Nat (RootNat.nPow
      (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))))%nat) by
      lia.
  assert (hle : LE_le_inst1 Nat instLENat (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat)) (OfNat_ofNat_inst1 Nat
      64%Nat (instOfNatNat 64%Nat))).
  { apply RootNat.to_le. rewrite !RootNat.ofnat_nat. cbn [nat_of_Nat]. lia. }
  assert (hdvd : Dvd_dvd_inst1 Nat Nat_instDvd (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (RootNat.nPow
      (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)))) by exact
      (Nat_pow_dvd_pow (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat)) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat
      64%Nat)) (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) hle).
  (* B = 1#64 has the Nat value 1. *)
  assert (gone : (BitVec_toNat (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (UInt64_toBitVec
      LeanCodegen_CompCert_V318_Concrete_Word64_one) = (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat))).
  { change ((BitVec_toNat (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (BitVec_ofInt (OfNat_ofNat_inst1 Nat
      64%Nat (instOfNatNat 64%Nat)) (OfNat_ofNat_inst1 Int 1%Nat (instOfNat 1%Nat))) = (OfNat_ofNat_inst1 Nat 1%Nat
      (instOfNatNat 1%Nat))).
    rewrite (gint (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)) (OfNat_ofNat_inst1 Int 1%Nat (instOfNat 1%Nat))),
        (gemod (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 64%Nat
        (instOfNatNat 64%Nat)))). exact (RootNat.mod_small (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat))
        (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat
        64%Nat))) h1). }
  (* B &&& A = 0, for BitVec.add_eq_or_of_and_eq_zero. *)
  assert (hand : @LeanImport.Lean.eq (BitVec (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) ((HAnd_hAnd_inst7
      (BitVec (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (BitVec (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat
      64%Nat))) (BitVec (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (instHAndOfAndOp_inst1 (BitVec
      (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (BitVec_instAndOp (OfNat_ofNat_inst1 Nat 64%Nat
      (instOfNatNat 64%Nat))))) (UInt64_toBitVec LeanCodegen_CompCert_V318_Concrete_Word64_one) (UInt64_toBitVec
      (LeanCodegen_CompCert_V318_Concrete_Runtime_boxShiftedWord n))) (BitVec_ofNat (OfNat_ofNat_inst1 Nat 64%Nat
      (instOfNatNat 64%Nat)) (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)))).
  { apply (BitVec_eq_of_toNat_eq (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))).
    rewrite (gand (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)) (UInt64_toBitVec
        LeanCodegen_CompCert_V318_Concrete_Word64_one) (UInt64_toBitVec
        (LeanCodegen_CompCert_V318_Concrete_Runtime_boxShiftedWord n))), (gofnat (OfNat_ofNat_inst1 Nat 64%Nat
        (instOfNatNat 64%Nat)) (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat))), gone, (gbox n), (RootNat.mod_small
        (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)) (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat
        2%Nat)) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) h0).
    exact (Eq_trans _ _ _ _ (Nat_one_and_eq_mod_two (RootNat.nMod (RootNat.nMul (OfNat_ofNat_inst1 Nat 2%Nat
        (instOfNatNat 2%Nat)) (UInt64_toNat n)) (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat))
        (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)))))
      (Eq_trans _ _ _ _ (Nat_mod_mod_of_dvd (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (RootNat.nPow
          (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)))
          (RootNat.nMul (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (UInt64_toNat n)) hdvd) (Nat_mul_mod_right
          (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (UInt64_toNat n)))). }
  pose proof (to_eq _ _ _ (BitVec_add_eq_or_of_and_eq_zero (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))
      (UInt64_toBitVec LeanCodegen_CompCert_V318_Concrete_Word64_one) (UInt64_toBitVec
      (LeanCodegen_CompCert_V318_Concrete_Runtime_boxShiftedWord n)) hand)) as E.
  (* The goal, by the definitions of boxTaggedWord, boxShiftedWord, Word64.bitOr, FixedWidth.bitOr, taggedWord and
     UInt64.ofNat. *)
  change (@LeanImport.Lean.eq (BitVec (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) ((HOr_hOr_inst7 (BitVec
      (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (BitVec (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat
      64%Nat))) (BitVec (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (instHOrOfOrOp_inst1 (BitVec
      (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (BitVec_instOrOp (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat
      64%Nat))))) (UInt64_toBitVec (LeanCodegen_CompCert_V318_Concrete_Runtime_boxShiftedWord n)) (UInt64_toBitVec
      LeanCodegen_CompCert_V318_Concrete_Word64_one))
    (BitVec_ofNat (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)) (RootNat.nAdd (RootNat.nMul (OfNat_ofNat_inst1
        Nat 2%Nat (instOfNatNat 2%Nat)) (UInt64_toNat n)) (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat))))).
  apply (BitVec_eq_of_toNat_eq (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))).
  rewrite (gor (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)) (UInt64_toBitVec
      (LeanCodegen_CompCert_V318_Concrete_Runtime_boxShiftedWord n)) (UInt64_toBitVec
      LeanCodegen_CompCert_V318_Concrete_Word64_one)), (gofnat (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))
      (RootNat.nAdd (RootNat.nMul (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (UInt64_toNat n))
      (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat)))).
  rewrite (to_eq _ _ _ (Nat_or_comm ((BitVec_toNat (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)))
      (UInt64_toBitVec (LeanCodegen_CompCert_V318_Concrete_Runtime_boxShiftedWord n))) ((BitVec_toNat (OfNat_ofNat_inst1
      Nat 64%Nat (instOfNatNat 64%Nat))) (UInt64_toBitVec LeanCodegen_CompCert_V318_Concrete_Word64_one)))), <- (gor
      (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)) (UInt64_toBitVec
      LeanCodegen_CompCert_V318_Concrete_Word64_one) (UInt64_toBitVec
      (LeanCodegen_CompCert_V318_Concrete_Runtime_boxShiftedWord n))), <- E, (gadd (OfNat_ofNat_inst1 Nat 64%Nat
      (instOfNatNat 64%Nat)) (UInt64_toBitVec LeanCodegen_CompCert_V318_Concrete_Word64_one) (UInt64_toBitVec
      (LeanCodegen_CompCert_V318_Concrete_Runtime_boxShiftedWord n))).
  rewrite gone, (gbox n), (to_eq _ _ _ (Nat_add_mod_mod (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat)) (RootNat.nMul
      (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (UInt64_toNat n)) (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat
      (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))))).
  rewrite (to_eq _ _ _ (Nat_add_comm (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat)) (RootNat.nMul (OfNat_ofNat_inst1
      Nat 2%Nat (instOfNatNat 2%Nat)) (UInt64_toNat n)))).
  exact (LeanImport.Lean.eq_refl _).
Qed.
Register BoxTaggedWordEqTaggedWord_checked as
  lean.LeanCodegen_CompCert_V318_Concrete_Runtime_Clight1Literal_boxTaggedWord_eq_taggedWord.checked.
