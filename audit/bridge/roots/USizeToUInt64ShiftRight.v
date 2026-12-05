(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's USize.toUInt64_shiftRight (Init/Data/UInt/Bitwise.lean:434, Lean 4.35):
   (a >>> b).toUInt64 = a.toUInt64 >>> (b.toUInt64 % UInt64.ofNat numBits) for every a b : USize, on both platforms
   (System.Platform.numBits stays a variable).  It is a theorem of check_sound's closure
   whose import overflows the stack ("Stack overflow."): its Lean proof (UInt64.toBitVec_inj.1 and simp_all on the
   cases of System.Platform.numBits_eq with Nat.mod_mod_of_dvd' at 32 dvd 64) reduces the shift amounts at the
   literal 2 ^ 64.  This proof applies UInt64.toBitVec_inj and rewrites both sides with the core
   lemmas of the closure (UInt64.toBitVec_shiftRight, USize.toBitVec_toUInt64, USize.toBitVec_shiftRight,
   UInt64.toBitVec_mod (by reflexivity), BitVec.setWidth_ushiftRight with numBits <= 64); the two shift amounts are then
   b.toNat % (numBits % 2 ^ numBits) and (b.toNat % (numBits % 2 ^ 64)) % (64 % 2 ^ 64), both b.toNat % numBits by
   RootNat.mod_small (numBits < 2 ^ numBits, numBits <= 64 < 2 ^ 64) and Lean's Nat.mod_mod_of_dvd' with numBits
   dividing 64, which holds on each platform (System.Platform.numBits_eq; Nat.dvd_mul_right and Nat.dvd_refl) and
   moves to numBits by a match on the equation.  The arithmetic lemmas are stated for variables: no rewrite with a
   closed equation and no power is computed.  No premise is added.  USize.toBitVec_toUInt64 is itself replaced by
   the root USizeToBitVecToUInt64.v (in $nat, Loaded before this file), so the chain has no constant
   USize_toBitVec_toUInt64 here: this proof names that root's checked term
   USizeToBitVecToUInt64M.USizeToBitVecToUInt64_checked. *)
From Stdlib Require Import Arith Lia.
Module USizeToUInt64ShiftRightM.
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
Local Abbreviation NB := System_Platform_numBits.
Local Abbreviation Dv a b := (@Dvd_dvd_inst1 Nat Nat_instDvd a b).
Abbreviation to_eq := RootEq.to_eq.
(* numBits divides 64: each platform's fact, moved along numBits = k by a match *)
Lemma dvd_w_at (k : Nat) (e : @LeanImport.Lean.eq Nat NB k) (h : Dv k 64%Nat) : Dv NB 64%Nat.
Proof.
  exact (match Eq_symm _ _ _ e in LeanImport.Lean.eq _ y return Dv y 64%Nat with
         | LeanImport.Lean.eq_refl _ => h end).
Qed.
Lemma dvd_w : Dv NB 64%Nat.
Proof.
  exact (match System_Platform_numBits_eq with
         | Or_inl _ _ e => dvd_w_at (N 32%Nat) e (Nat_dvd_mul_right (N 32%Nat) (N 2%Nat))
         | Or_inr _ _ e => dvd_w_at (N 64%Nat) e (Nat_dvd_refl (N 64%Nat))
         end).
Qed.
(* the two shift amounts, for variables: x % (k % 2 ^ k) = (x % (k % P)) % (w % P) *)
Lemma amount (x k w P : Nat) (hk : (nat_of_Nat k < nat_of_Nat (RootNat.nPow (N 2%Nat) k))%nat)
  (hkP : (nat_of_Nat k < nat_of_Nat P)%nat) (hwP : (nat_of_Nat w < nat_of_Nat P)%nat) (d1 : Dv k w) :
  RootNat.nMod x (RootNat.nMod k (RootNat.nPow (N 2%Nat) k)) =
  RootNat.nMod (RootNat.nMod x (RootNat.nMod k P)) (RootNat.nMod w P).
Proof.
  rewrite (RootNat.mod_small k (RootNat.nPow (N 2%Nat) k) hk).
  rewrite (RootNat.mod_small k P hkP), (RootNat.mod_small w P hwP).
  rewrite (to_eq _ _ _ (Nat_mod_mod_of_dvd' x k w d1)).
  reflexivity.
Qed.
Definition USizeToUInt64ShiftRight_checked :
  (forall (v_a : USize), (forall (v_b : USize), (@LeanImport.Lean.eq UInt64 (@USize_toUInt64
    (@HShiftRight_hShiftRight_inst7 USize USize USize (@instHShiftRightOfShiftRight_inst1 USize instShiftRightUSize) v_a v_b))
    (@HShiftRight_hShiftRight_inst7 UInt64 UInt64 UInt64 (@instHShiftRightOfShiftRight_inst1 UInt64 instShiftRightUInt64)
      (@USize_toUInt64 v_a) (@HMod_hMod_inst7 UInt64 UInt64 UInt64 (@instHMod_inst1 UInt64 instModUInt64)
        (@USize_toUInt64 v_b) (@UInt64_ofNat System_Platform_numBits)))))).
Proof.
  intros a b.
  assert (shr : forall (m n : Nat) (x : BitVec m) (y : BitVec n),
    HShiftRight_hShiftRight_inst7 (BitVec m) (BitVec n) (BitVec m) (BitVec_instHShiftRight m n) x y =
    HShiftRight_hShiftRight_inst7 (BitVec m) Nat (BitVec m) (BitVec_instHShiftRightNat m) x (BitVec_toNat n y)).
  { intros m n x y. reflexivity. }
  assert (lit : forall (w i : Nat), OfNat_ofNat_inst1 (BitVec w) i (BitVec_instOfNat w i) = BitVec_ofNat w i).
  { intros w i. reflexivity. }
  assert (cast : forall (w i : Nat), Nat_cast_inst1 (BitVec w) (BitVec_instNatCast w) i = BitVec_ofNat w i).
  { intros w i. reflexivity. }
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
  assert (tnb : forall x : UInt64, BitVec_toNat (N 64%Nat) (UInt64_toBitVec x) = UInt64_toNat x).
  { intros x. exact (to_eq _ _ _ (UInt64_toNat_toBitVec x)). }
  assert (tns : forall x : USize, BitVec_toNat System_Platform_numBits (USize_toBitVec x) = USize_toNat x).
  { intros x. exact (to_eq _ _ _ (USize_toNat_toBitVec x)). }
  match goal with |- @LeanImport.Lean.eq _ ?x ?y => destruct (UInt64_toBitVec_inj x y) as [f _]; apply f end.
  rewrite (to_eq _ _ _ (UInt64_toBitVec_shiftRight (USize_toUInt64 a) (HMod_hMod_inst7 UInt64 UInt64 UInt64
    (instHMod_inst1 UInt64 instModUInt64) (USize_toUInt64 b) (UInt64_ofNat System_Platform_numBits)))).
  rewrite (to_eq _ _ _ (USizeToBitVecToUInt64M.USizeToBitVecToUInt64_checked
    (HShiftRight_hShiftRight_inst7 USize USize USize (instHShiftRightOfShiftRight_inst1 USize instShiftRightUSize) a b))).
  rewrite (to_eq _ _ _ (USize_toBitVec_shiftRight a b)).
  rewrite (to_eq _ _ _ (USizeToBitVecToUInt64M.USizeToBitVecToUInt64_checked a)).
  rewrite !shr.
  rewrite (to_eq _ _ _ (BitVec_setWidth_ushiftRight _ _ _ _ System_Platform_numBits_le)).
  match goal with |- @LeanImport.Lean.eq _ (@HShiftRight_hShiftRight_inst7 _ _ _ _ _ ?s1)
      (@HShiftRight_hShiftRight_inst7 _ _ _ _ _ ?s2) => assert (e : s1 = s2) end.
  2: { rewrite e. exact (LeanImport.Lean.eq_refl _). }
  rewrite (tbm (USize_toUInt64 b) (UInt64_ofNat System_Platform_numBits)).
  rewrite !umod, !lit, !cast, !tno, !tnb, !tns.
  rewrite (to_eq _ _ _ (USize_toNat_toUInt64 b)), (to_eq _ _ _ (UInt64_toNat_ofNat' System_Platform_numBits)).
  pose proof System_Platform_numBits_le as hN.
  RootNat.natify.
  apply amount.
  - rewrite RootNat.of_pow. repeat rewrite RootNat.ofnat_nat. cbn [nat_of_Nat]. apply Nat.pow_gt_lin_r. lia.
  - rewrite RootNat.of_pow. repeat rewrite RootNat.ofnat_nat. cbn [nat_of_Nat].
    pose proof (Nat.pow_gt_lin_r 2 64 ltac:(lia)) as h. lia.
  - rewrite RootNat.of_pow. repeat rewrite RootNat.ofnat_nat. cbn [nat_of_Nat]. apply Nat.pow_gt_lin_r. lia.
  - exact dvd_w.
Qed.
End USizeToUInt64ShiftRightM.
Register USizeToUInt64ShiftRightM.USizeToUInt64ShiftRight_checked as lean.USize_toUInt64_shiftRight.checked.
