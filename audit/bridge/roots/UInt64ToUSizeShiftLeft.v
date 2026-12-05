(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt64.toUSize_shiftLeft (Init/Data/UInt/Bitwise.lean:301, the same text at Lean
   4.35 and 4.36): (a <<< b).toUSize = a.toUSize <<< b.toUSize for every a b : UInt64 with b.toNat < numBits, on
   both platforms (System.Platform.numBits stays a variable; only numBits <= 64 is used).  It is a theorem
   of check_sound's closure whose Lean proof
   (simp [h₁, h₂]) converts (64 : BitVec 64).toNat = 64 % 2 ^ 64 (as UInt64.ofBitVec_shiftLeft,
   UInt64OfBitVecShiftLeft.v).  This proof applies USize.toBitVec_inj and rewrites both sides with the core lemmas
   of the closure (USize.toBitVec_shiftLeft, UInt64.toBitVec_toUSize, UInt64.toBitVec_shiftLeft,
   BitVec.setWidth_shiftLeft_of_le with numBits <= 64); the two shift amounts are then b.toNat % (64 % 2 ^ 64) and
   (b.toNat % 2 ^ numBits) % (numBits % 2 ^ numBits) (BitVec.toNat_umod, toNat_ofNat, toNat_setWidth,
   UInt64.toNat_toBitVec), both b.toNat by RootNat.mod_small with b.toNat < numBits <= 64 < 2 ^ 64 and
   numBits < 2 ^ numBits (Nat.pow_gt_lin_r in Rocq's nat); no power is computed.  No premise is added. *)
Definition UInt64ToUSizeShiftLeft_checked :
  (forall (v_a : UInt64), (forall (v_b : UInt64), (forall (v_hb : (@LT_lt_inst1 Nat instLTNat (@UInt64_toNat v_b)
      System_Platform_numBits)), (@LeanImport.Lean.eq USize (@UInt64_toUSize (@HShiftLeft_hShiftLeft_inst7 UInt64
      UInt64 UInt64 (@instHShiftLeftOfShiftLeft_inst1 UInt64 instShiftLeftUInt64) v_a v_b))
      (@HShiftLeft_hShiftLeft_inst7 USize USize USize (@instHShiftLeftOfShiftLeft_inst1 USize instShiftLeftUSize)
      (@UInt64_toUSize v_a) (@UInt64_toUSize v_b)))))).
Proof.
  intros a b hb.
  assert (to_eq : forall (T : Type) (x y : T), @LeanImport.Lean.eq T x y -> x = y).
  { intros T x y e. destruct e. reflexivity. }
  assert (shl : forall (m n : Nat) (x : BitVec m) (y : BitVec n),
    HShiftLeft_hShiftLeft_inst7 (BitVec m) (BitVec n) (BitVec m) (BitVec_instHShiftLeft m n) x y =
    HShiftLeft_hShiftLeft_inst7 (BitVec m) Nat (BitVec m) (BitVec_instHShiftLeftNat m) x (BitVec_toNat n y)).
  { intros m n x y. reflexivity. }
  assert (lit : forall (w i : Nat), OfNat_ofNat_inst1 (BitVec w) i (BitVec_instOfNat w i) = BitVec_ofNat w i).
  { intros w i. reflexivity. }
  assert (cast : forall (w i : Nat), Nat_cast_inst1 (BitVec w) (BitVec_instNatCast w) i = BitVec_ofNat w i).
  { intros w i. reflexivity. }
  assert (tbu : forall n : UInt64, USize_toBitVec (UInt64_toUSize n) =
      BitVec_setWidth (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) System_Platform_numBits (UInt64_toBitVec n)).
  { intros n. exact (to_eq _ _ _ (UInt64_toBitVec_toUSize n)). }
  assert (umod : forall (n : Nat) (x y : BitVec n), BitVec_toNat n (HMod_hMod_inst7 (BitVec n) (BitVec n) (BitVec n)
      (instHMod_inst1 (BitVec n) (BitVec_instMod n)) x y) = RootNat.nMod (BitVec_toNat n x) (BitVec_toNat n y)).
  { intros n x y. exact (to_eq _ _ _ (BitVec_toNat_umod n x y)). }
  assert (tno : forall (x w : Nat), BitVec_toNat w (BitVec_ofNat w x) =
      RootNat.nMod x (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) w)).
  { intros x w. exact (to_eq _ _ _ (BitVec_toNat_ofNat x w)). }
  assert (tsw : forall (n i : Nat) (x : BitVec n), BitVec_toNat i (BitVec_setWidth n i x) =
      RootNat.nMod (BitVec_toNat n x) (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) i)).
  { intros n i x. exact (to_eq _ _ _ (BitVec_toNat_setWidth n i x)). }
  assert (key : forall (y l p n q : Nat),
      (nat_of_Nat l < nat_of_Nat p)%nat -> (nat_of_Nat y < nat_of_Nat l)%nat ->
      (nat_of_Nat n < nat_of_Nat q)%nat -> (nat_of_Nat y < nat_of_Nat n)%nat ->
      RootNat.nMod y (RootNat.nMod l p) = RootNat.nMod (RootNat.nMod y q) (RootNat.nMod n q)).
  { intros y l p n q h1 h2 h3 h4.
    assert (h5 : (nat_of_Nat y < nat_of_Nat q)%nat) by lia.
    rewrite (RootNat.mod_small l p h1), (RootNat.mod_small y l h2), (RootNat.mod_small n q h3).
    rewrite (RootNat.mod_small y q h5), (RootNat.mod_small y n h4). reflexivity. }
  match goal with |- @LeanImport.Lean.eq _ ?x ?y => destruct (USize_toBitVec_inj x y) as [f _]; apply f end.
  rewrite (to_eq _ _ _ (USize_toBitVec_shiftLeft (UInt64_toUSize a) (UInt64_toUSize b))).
  rewrite !tbu.
  rewrite (to_eq _ _ _ (UInt64_toBitVec_shiftLeft a b)).
  rewrite !shl.
  rewrite (to_eq _ _ _ (BitVec_setWidth_shiftLeft_of_le _ _ _ _ System_Platform_numBits_le)).
  match goal with |- @LeanImport.Lean.eq _ (@HShiftLeft_hShiftLeft_inst7 _ _ _ _ _ ?s1)
      (@HShiftLeft_hShiftLeft_inst7 _ _ _ _ _ ?s2) => assert (e : s1 = s2) end.
  2: { rewrite e. exact (LeanImport.Lean.eq_refl _). }
  rewrite !umod, !lit, !cast, !tno, !tsw.
  rewrite !(to_eq _ _ _ (UInt64_toNat_toBitVec b)).
  pose proof System_Platform_numBits_le as hN.
  RootNat.natify.
  apply key.
  - rewrite RootNat.of_pow. repeat rewrite RootNat.ofnat_nat. cbn [nat_of_Nat]. apply Nat.pow_gt_lin_r. lia.
  - cbn [nat_of_Nat]. lia.
  - rewrite RootNat.of_pow. repeat rewrite RootNat.ofnat_nat. cbn [nat_of_Nat]. apply Nat.pow_gt_lin_r. lia.
  - lia.
Qed.
Register UInt64ToUSizeShiftLeft_checked as lean.UInt64_toUSize_shiftLeft.checked.
