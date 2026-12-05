(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's USize.toUInt64_eq_mod_usizeSize_iff (Init/Data/UInt/Lemmas.lean:2157, Lean
   4.35): a.toUInt64 = b % UInt64.ofNat USize.size <-> a = b.toUSize for every a : USize and b : UInt64, on both
   platforms.  It is a theorem of check_sound's closure whose import times out at the
   Lean Line Timeout: its Lean proof (simp [<- USize.toNat_inj, <- UInt64.toNat_inj,
   USize.size_eq_two_pow]; cases System.Platform.numBits_eq <;> simp_all) converts 2 ^ 32 % 18446744073709551616 and
   18446744073709551616 % 18446744073709551616.  This proof maps both sides to toNat (by
   definition the toNat of a.toUInt64 is a.toNat, of b % c the Nat [b.toNat % c.toNat], of UInt64.ofNat USize.size
   [USize.size % 2 ^ 64] and of b.toUSize [b.toNat % 2 ^ numBits]) and proves
   [b.toNat % (2 ^ numBits % 2 ^ 64) = b.toNat % 2 ^ numBits] by the cases of System.Platform.numBits_eq: at 32 by
   RootNat.mod_small (2 ^ 32 < 2 ^ 64 in Rocq's nat, where lia computes in binary), at 64 by Lean's Nat.mod_self,
   Nat.mod_zero and RootNat.mod_small with UInt64.toNat_lt.  No power is computed and no premise is added. *)
From Stdlib Require Import Arith Lia.
Module USizeToUInt64EqModUsizeSizeIffM.
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
Local Abbreviation P64 := (RootNat.nPow (N 2%Nat) (N 64%Nat)).
Local Abbreviation PN := (RootNat.nPow (N 2%Nat) System_Platform_numBits).
(* The lemmas below are stated for variables and instantiated by exact terms whose types are those of the goals
   (no rewrite with a closed equation and no conversion of a closed term: rocq's rewrite unifies a closed pattern
   with every subterm, and comparing [2 ^ 32 % 2 ^ 64] or [2 ^ 64 % 2 ^ 64] with a reduct decides [2 ^ 64 <= _] in
   the import's unary Nat and hangs). *)
Abbreviation lean_eq := RootEq.of_eq.
(* x % (k % m) = x % k for k < m *)
Lemma mod_lt (x k m : Nat) (hk : (nat_of_Nat k < nat_of_Nat m)%nat) :
  @LeanImport.Lean.eq Nat (RootNat.nMod x (RootNat.nMod k m)) (RootNat.nMod x k).
Proof.
  exact (congrArg _ _ _ _ (fun z => RootNat.nMod x z) (lean_eq _ _ _ (RootNat.mod_small k m hk))).
Qed.
(* x % (m % m) = x % m for x < m (Lean's Nat.mod_self and Nat.mod_zero, both in the theorem's own closure) *)
Lemma mod_self_lt (x m : Nat) (hx : (nat_of_Nat x < nat_of_Nat m)%nat) :
  @LeanImport.Lean.eq Nat (RootNat.nMod x (RootNat.nMod m m)) (RootNat.nMod x m).
Proof.
  exact (Eq_trans _ _ _ _ (congrArg _ _ _ _ (fun z => RootNat.nMod x z) (Nat_mod_self m))
    (Eq_trans _ _ _ _ (Nat_mod_zero x) (Eq_symm _ _ _ (lean_eq _ _ _ (RootNat.mod_small x m hx))))).
Qed.
(* 2 ^ k < 2 ^ j in nat for k < j *)
Lemma pow_lt (k j : Nat) (h : (nat_of_Nat k < nat_of_Nat j)%nat) :
  (nat_of_Nat (RootNat.nPow (N 2%Nat) k) < nat_of_Nat (RootNat.nPow (N 2%Nat) j))%nat.
Proof.
  rewrite !RootNat.of_pow. apply Nat.pow_lt_mono_r; [ | exact h ].
  rewrite RootNat.ofnat_nat. repeat first [ rewrite RootNat.of_double | progress cbn [nat_of_Nat] ]. lia.
Qed.
Lemma lt_32_64 : (nat_of_Nat (N 32%Nat) < nat_of_Nat (N 64%Nat))%nat.
Proof.
  rewrite !RootNat.ofnat_nat.
  repeat first [ rewrite RootNat.of_double | progress cbn [nat_of_Nat] ]. lia.
Qed.
Lemma bound (b : UInt64) : (nat_of_Nat (UInt64_toNat b) < nat_of_Nat P64)%nat.
Proof. pose proof (UInt64_toNat_lt_checked b) as hl. apply RootNat.of_le in hl. exact hl. Qed.
(* the platform cases, by transport along System.Platform.numBits = k (the USizeSizeDvdUInt64Size.v form) *)
Lemma mod_size_at (x k : Nat) (e : @LeanImport.Lean.eq Nat System_Platform_numBits k)
  (h : @LeanImport.Lean.eq Nat (RootNat.nMod x (RootNat.nMod (RootNat.nPow (N 2%Nat) k) P64))
     (RootNat.nMod x (RootNat.nPow (N 2%Nat) k))) :
  @LeanImport.Lean.eq Nat (RootNat.nMod x (RootNat.nMod PN P64)) (RootNat.nMod x PN).
Proof.
  exact (match Eq_symm _ _ _ e in LeanImport.Lean.eq _ y return
           @LeanImport.Lean.eq Nat (RootNat.nMod x (RootNat.nMod (RootNat.nPow (N 2%Nat) y) P64))
             (RootNat.nMod x (RootNat.nPow (N 2%Nat) y)) with
         | LeanImport.Lean.eq_refl _ => h end).
Qed.
(* b.toNat % (2 ^ numBits % 2 ^ 64) = b.toNat % 2 ^ numBits on both platforms *)
Lemma mod_size (b : UInt64) :
  @LeanImport.Lean.eq Nat (RootNat.nMod (UInt64_toNat b) (RootNat.nMod PN P64)) (RootNat.nMod (UInt64_toNat b) PN).
Proof.
  exact (match System_Platform_numBits_eq with
         | Or_inl _ _ e => mod_size_at (UInt64_toNat b) (N 32%Nat) e
             (mod_lt (UInt64_toNat b) (RootNat.nPow (N 2%Nat) (N 32%Nat)) P64 (pow_lt (N 32%Nat) (N 64%Nat) lt_32_64))
         | Or_inr _ _ e => mod_size_at (UInt64_toNat b) (N 64%Nat) e (mod_self_lt (UInt64_toNat b) P64 (bound b))
         end).
Qed.
Definition USizeToUInt64EqModUsizeSizeIff_checked :
  (forall (v_a : USize), (forall (v_b : UInt64),
    (Iff (@LeanImport.Lean.eq UInt64 (@USize_toUInt64 v_a) (@HMod_hMod_inst7 UInt64 UInt64 UInt64
        (@instHMod_inst1 UInt64 instModUInt64) v_b (@UInt64_ofNat USize_size)))
      (@LeanImport.Lean.eq USize v_a (@UInt64_toUSize v_b))))).
Proof.
  intros a b.
  apply Iff_intro.
  - intros h.
    pose proof (congrArg _ _ _ _ UInt64_toNat h) as e.
    change (@LeanImport.Lean.eq Nat (USize_toNat a)
      (RootNat.nMod (UInt64_toNat b) (RootNat.nMod PN P64))) in e.
    assert (H : @LeanImport.Lean.eq Nat (USize_toNat a) (USize_toNat (UInt64_toUSize b))).
    { change (@LeanImport.Lean.eq Nat (USize_toNat a) (RootNat.nMod (UInt64_toNat b) PN)).
      exact (Eq_trans _ _ _ _ e (mod_size b)). }
    (* USize_toNat_inj is Lean's USize.toNat.inj (an implication) or, in a later file of a split import,
       USize.toNat_inj (an Iff) under the same name *)
    first [ exact (USize_toNat_inj _ _ H) | exact (Iff_mp _ _ (USize_toNat_inj _ _) H) ].
  - intros h.
    pose proof (congrArg _ _ _ _ USize_toNat h) as e.
    change (@LeanImport.Lean.eq Nat (USize_toNat a) (RootNat.nMod (UInt64_toNat b) PN)) in e.
    assert (H : @LeanImport.Lean.eq Nat (UInt64_toNat (USize_toUInt64 a)) (UInt64_toNat (HMod_hMod_inst7 UInt64 UInt64
        UInt64 (instHMod_inst1 UInt64 instModUInt64) b (UInt64_ofNat USize_size)))).
    { change (@LeanImport.Lean.eq Nat (USize_toNat a) (RootNat.nMod (UInt64_toNat b) (RootNat.nMod PN P64))).
      exact (Eq_trans _ _ _ _ e (Eq_symm _ _ _ (mod_size b))). }
    first [ exact (UInt64_toNat_inj _ _ H) | exact (Iff_mp _ _ (UInt64_toNat_inj _ _) H) ].
Qed.
End USizeToUInt64EqModUsizeSizeIffM.
Register USizeToUInt64EqModUsizeSizeIffM.USizeToUInt64EqModUsizeSizeIff_checked as lean.USize_toUInt64_eq_mod_usizeSize_iff.checked.
