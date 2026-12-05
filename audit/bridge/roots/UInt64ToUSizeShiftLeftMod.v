(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt64.toUSize_shiftLeft_mod (Init/Data/UInt/Bitwise.lean:340, Lean 4.35):
   (a <<< (b % UInt64.ofNat numBits)).toUSize = a.toUSize <<< b.toUSize for every a b : UInt64, on both platforms
   (System.Platform.numBits stays a variable).  It is a theorem of check_sound's closure
   whose import times out at the 120 s Lean Line Timeout: its Lean proof (UInt64.toUSize_mod_of_dvd and
   simp_all on the cases of System.Platform.numBits_eq) states [2 ^ 64] as the literal 18446744073709551616.  This proof applies USize.toBitVec_inj and rewrites both sides with the core lemmas of the
   closure (USize.toBitVec_shiftLeft, UInt64.toBitVec_toUSize, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_mod,
   BitVec.setWidth_shiftLeft_of_le with numBits <= 64), as UInt64ToUSizeShiftLeft.v; the two shift amounts are then
   (b.toNat % (numBits % 2 ^ 64)) % (64 % 2 ^ 64) and (b.toNat % 2 ^ numBits) % (numBits % 2 ^ numBits), both
   b.toNat % numBits by RootNat.mod_small (numBits <= 64 < 2 ^ 64, numBits < 2 ^ numBits) and Lean's
   Nat.mod_mod_of_dvd' and Nat.mod_mod_of_dvd with numBits dividing 64 and 2 ^ numBits, which hold on each platform
   (System.Platform.numBits_eq; Nat.dvd_mul_right, Nat.dvd_refl and Nat.pow_dvd_pow at 2 ^ 5 and 2 ^ 6) and move to
   numBits by a match on the equation.  The arithmetic lemmas are stated for variables: no rewrite with a closed
   equation and no power is computed.  No premise is added. *)
From Stdlib Require Import Arith Lia.
Module UInt64ToUSizeShiftLeftModM.
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
Local Abbreviation NB := System_Platform_numBits.
Local Abbreviation Dv a b := (@Dvd_dvd_inst1 Nat Nat_instDvd a b).
Abbreviation to_eq := RootEq.to_eq.
(* 5 <= 32 and 6 <= 64 as Lean's Nat.le, in nat *)
Lemma le_5_32 : LE_le_inst1 Nat instLENat (N 5%Nat) (N 32%Nat).
Proof. apply RootNat.to_le. rewrite !RootNat.ofnat_nat. cbn [nat_of_Nat]. lia. Qed.
Lemma le_6_64 : LE_le_inst1 Nat instLENat (N 6%Nat) (N 64%Nat).
Proof. apply RootNat.to_le. rewrite !RootNat.ofnat_nat. cbn [nat_of_Nat]. lia. Qed.
(* numBits divides 64 and 2 ^ numBits: each platform's fact, moved along numBits = k by a match *)
Lemma dvd_w_at (k : Nat) (e : @LeanImport.Lean.eq Nat NB k) (h : Dv k 64%Nat) : Dv NB 64%Nat.
Proof.
  exact (match Eq_symm _ _ _ e in LeanImport.Lean.eq _ y return Dv y 64%Nat with
         | LeanImport.Lean.eq_refl _ => h end).
Qed.
Lemma dvd_pow_at (k : Nat) (e : @LeanImport.Lean.eq Nat NB k) (h : Dv k (RootNat.nPow (N 2%Nat) k)) :
  Dv NB (RootNat.nPow (N 2%Nat) NB).
Proof.
  exact (match Eq_symm _ _ _ e in LeanImport.Lean.eq _ y return Dv y (RootNat.nPow (N 2%Nat) y) with
         | LeanImport.Lean.eq_refl _ => h end).
Qed.
Lemma dvd_w : Dv NB 64%Nat.
Proof.
  exact (match System_Platform_numBits_eq with
         | Or_inl _ _ e => dvd_w_at (N 32%Nat) e (Nat_dvd_mul_right (N 32%Nat) (N 2%Nat))
         | Or_inr _ _ e => dvd_w_at (N 64%Nat) e (Nat_dvd_refl (N 64%Nat))
         end).
Qed.
(* 2 ^ 5 divides 2 ^ 32 and 2 ^ 6 divides 2 ^ 64 (Nat.pow_dvd_pow); 2 ^ 5 and 2 ^ 6 are 32 and 64 *)
Lemma dvd_pow : Dv NB (RootNat.nPow (N 2%Nat) NB).
Proof.
  exact (match System_Platform_numBits_eq with
         | Or_inl _ _ e => dvd_pow_at (N 32%Nat) e (Nat_pow_dvd_pow (N 5%Nat) (N 32%Nat) (N 2%Nat) le_5_32)
         | Or_inr _ _ e => dvd_pow_at (N 64%Nat) e (Nat_pow_dvd_pow (N 6%Nat) (N 64%Nat) (N 2%Nat) le_6_64)
         end).
Qed.
(* the two shift amounts, for variables: (x % (k % P)) % (w % P) = (x % 2 ^ k) % (k % 2 ^ k) *)
Lemma amount (x k w P : Nat) (hkP : (nat_of_Nat k < nat_of_Nat P)%nat) (hwP : (nat_of_Nat w < nat_of_Nat P)%nat)
  (hk : (nat_of_Nat k < nat_of_Nat (RootNat.nPow (N 2%Nat) k))%nat) (d1 : Dv k w)
  (d2 : Dv k (RootNat.nPow (N 2%Nat) k)) :
  RootNat.nMod (RootNat.nMod x (RootNat.nMod k P)) (RootNat.nMod w P) =
  RootNat.nMod (RootNat.nMod x (RootNat.nPow (N 2%Nat) k)) (RootNat.nMod k (RootNat.nPow (N 2%Nat) k)).
Proof.
  rewrite (RootNat.mod_small k P hkP), (RootNat.mod_small w P hwP).
  rewrite (RootNat.mod_small k (RootNat.nPow (N 2%Nat) k) hk).
  rewrite (to_eq _ _ _ (Nat_mod_mod_of_dvd' x k w d1)).
  rewrite (to_eq _ _ _ (Nat_mod_mod_of_dvd k (RootNat.nPow (N 2%Nat) k) x d2)).
  reflexivity.
Qed.
Definition UInt64ToUSizeShiftLeftMod_checked :
  (forall (v_a : UInt64), (forall (v_b : UInt64), (@LeanImport.Lean.eq USize (@UInt64_toUSize
    (@HShiftLeft_hShiftLeft_inst7 UInt64 UInt64 UInt64 (@instHShiftLeftOfShiftLeft_inst1 UInt64 instShiftLeftUInt64) v_a
      (@HMod_hMod_inst7 UInt64 UInt64 UInt64 (@instHMod_inst1 UInt64 instModUInt64) v_b
        (@UInt64_ofNat System_Platform_numBits))))
    (@HShiftLeft_hShiftLeft_inst7 USize USize USize (@instHShiftLeftOfShiftLeft_inst1 USize instShiftLeftUSize)
      (@UInt64_toUSize v_a) (@UInt64_toUSize v_b))))).
Proof.
  intros a b.
  assert (shl : forall (m n : Nat) (x : BitVec m) (y : BitVec n),
    HShiftLeft_hShiftLeft_inst7 (BitVec m) (BitVec n) (BitVec m) (BitVec_instHShiftLeft m n) x y =
    HShiftLeft_hShiftLeft_inst7 (BitVec m) Nat (BitVec m) (BitVec_instHShiftLeftNat m) x (BitVec_toNat n y)).
  { intros m n x y. reflexivity. }
  assert (lit : forall (w i : Nat), OfNat_ofNat_inst1 (BitVec w) i (BitVec_instOfNat w i) = BitVec_ofNat w i).
  { intros w i. reflexivity. }
  assert (cast : forall (w i : Nat), Nat_cast_inst1 (BitVec w) (BitVec_instNatCast w) i = BitVec_ofNat w i).
  { intros w i. reflexivity. }
  assert (tbu : forall n : UInt64, USize_toBitVec (UInt64_toUSize n) =
      BitVec_setWidth (N 64%Nat) System_Platform_numBits (UInt64_toBitVec n)).
  { intros n. exact (to_eq _ _ _ (UInt64_toBitVec_toUSize n)). }
  (* UInt64.toBitVec_mod (Init/Data/UInt/Lemmas.lean:211, Lean's proof (rfl)) as a local lemma by reflexivity: the
     import may declare that constant after this file's Load, and then Rocq reports "The variable UInt64_toBitVec_mod
     was not found in the current environment" *)
  assert (tbm : forall x y : UInt64, UInt64_toBitVec (HMod_hMod_inst7 UInt64 UInt64 UInt64
      (instHMod_inst1 UInt64 instModUInt64) x y) = HMod_hMod_inst7 (BitVec (N 64%Nat)) (BitVec (N 64%Nat))
      (BitVec (N 64%Nat)) (instHMod_inst1 (BitVec (N 64%Nat)) (BitVec_instMod (N 64%Nat))) (UInt64_toBitVec x)
      (UInt64_toBitVec y)).
  { intros x y. reflexivity. }
  assert (umod : forall (n : Nat) (x y : BitVec n), BitVec_toNat n (HMod_hMod_inst7 (BitVec n) (BitVec n) (BitVec n)
      (instHMod_inst1 (BitVec n) (BitVec_instMod n)) x y) = RootNat.nMod (BitVec_toNat n x) (BitVec_toNat n y)).
  { intros n x y. exact (to_eq _ _ _ (BitVec_toNat_umod n x y)). }
  assert (tno : forall (x w : Nat), BitVec_toNat w (BitVec_ofNat w x) = RootNat.nMod x (RootNat.nPow (N 2%Nat) w)).
  { intros x w. exact (to_eq _ _ _ (BitVec_toNat_ofNat x w)). }
  assert (tsw : forall (n i : Nat) (x : BitVec n), BitVec_toNat i (BitVec_setWidth n i x) =
      RootNat.nMod (BitVec_toNat n x) (RootNat.nPow (N 2%Nat) i)).
  { intros n i x. exact (to_eq _ _ _ (BitVec_toNat_setWidth n i x)). }
  assert (tnb : forall x : UInt64, BitVec_toNat (N 64%Nat) (UInt64_toBitVec x) = UInt64_toNat x).
  { intros x. exact (to_eq _ _ _ (UInt64_toNat_toBitVec x)). }
  match goal with |- @LeanImport.Lean.eq _ ?x ?y => destruct (USize_toBitVec_inj x y) as [f _]; apply f end.
  rewrite (to_eq _ _ _ (USize_toBitVec_shiftLeft (UInt64_toUSize a) (UInt64_toUSize b))).
  rewrite !tbu.
  rewrite (to_eq _ _ _ (UInt64_toBitVec_shiftLeft a (HMod_hMod_inst7 UInt64 UInt64 UInt64
    (instHMod_inst1 UInt64 instModUInt64) b (UInt64_ofNat System_Platform_numBits)))).
  rewrite !shl.
  rewrite (to_eq _ _ _ (BitVec_setWidth_shiftLeft_of_le _ _ _ _ System_Platform_numBits_le)).
  match goal with |- @LeanImport.Lean.eq _ (@HShiftLeft_hShiftLeft_inst7 _ _ _ _ _ ?s1)
      (@HShiftLeft_hShiftLeft_inst7 _ _ _ _ _ ?s2) => assert (e : s1 = s2) end.
  2: { rewrite e. exact (LeanImport.Lean.eq_refl _). }
  rewrite (tbm b (UInt64_ofNat System_Platform_numBits)).
  rewrite !umod, !lit, !cast, !tno, !tsw, !tnb.
  rewrite (to_eq _ _ _ (UInt64_toNat_ofNat' System_Platform_numBits)).
  pose proof System_Platform_numBits_le as hN.
  RootNat.natify.
  apply amount.
  - rewrite RootNat.of_pow. repeat rewrite RootNat.ofnat_nat. cbn [nat_of_Nat].
    pose proof (Nat.pow_gt_lin_r 2 64 ltac:(lia)) as h. lia.
  - rewrite RootNat.of_pow. repeat rewrite RootNat.ofnat_nat. cbn [nat_of_Nat]. apply Nat.pow_gt_lin_r. lia.
  - rewrite RootNat.of_pow. repeat rewrite RootNat.ofnat_nat. cbn [nat_of_Nat]. apply Nat.pow_gt_lin_r. lia.
  - exact dvd_w.
  - exact dvd_pow.
Qed.
End UInt64ToUSizeShiftLeftModM.
Register UInt64ToUSizeShiftLeftModM.UInt64ToUSizeShiftLeftMod_checked as lean.UInt64_toUSize_shiftLeft_mod.checked.
