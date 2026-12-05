(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt64.toUSize_add (Init/Data/UInt/Lemmas.lean:2054, Lean 4.35):
   (a + b).toUSize = a.toUSize + b.toUSize for every a b : UInt64, on both platforms (System.Platform.numBits stays a
   variable).  It is a theorem of check_sound's closure whose import times out at the Lean
   Line Timeout: its Lean proof (USize.toNat.inj (by simp)) states UInt64.size as the literal
   18446744073709551616 against 2 ^ 64 (as UInt64.ofNat_add, UInt64OfNatAdd.v).  This proof
   applies USize.toNat.inj; the toNat of a UInt64.toUSize is, by definition, the UInt64 value [% 2 ^ numBits]
   (UInt64.toUSize, Nat.toUSize, USize.ofNat, BitVec.ofNat) and the toNat of a sum is the Nat sum [% 2 ^ 64] or
   [% 2 ^ numBits] (UInt64.add, USize.add, BitVec.add); [2 ^ 64] is transported to UInt64.size once (along pow64, proved
   in Rocq's nat, where lia computes in binary, by a match: no rewrite with a closed equation), then Lean's mod_uInt64Size_uSizeSize, Nat.add_mod_mod and
   Nat.mod_add_mod close it.  No power is computed and no premise is added. *)
From Stdlib Require Import Arith Lia.
Module UInt64ToUSizeAddM.
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
Local Abbreviation P64 := (RootNat.nPow (N 2%Nat) (N 64%Nat)).
Local Abbreviation PN := (RootNat.nPow (N 2%Nat) System_Platform_numBits).
Abbreviation of_eq' := RootEq.nat_inj.
Ltac lits :=
  try change (nat_of_Nat (N 2%Nat)) with 2%nat; try change (nat_of_Nat (N 64%Nat)) with 64%nat;
  repeat first [ rewrite RootNat.ofnat_nat | rewrite RootNat.of_double | progress cbn [nat_of_Nat] ]; cbn [Nat.pow].
(* [2 ^ 64] as Lean's UInt64.size, whose body is the literal 18446744073709551616 *)
Lemma pow64 : @Logic.eq Nat P64 UInt64_size.
Proof. apply of_eq'. rewrite RootNat.of_pow. unfold UInt64_size. lits. lia. Qed.
Abbreviation lean_eq := RootEq.of_eq.
Definition UInt64ToUSizeAdd_checked :
  (forall (v_a : UInt64), (forall (v_b : UInt64), (@LeanImport.Lean.eq USize (@UInt64_toUSize (@HAdd_hAdd_inst7 UInt64
      UInt64 UInt64 (@instHAdd_inst1 UInt64 instAddUInt64) v_a v_b)) (@HAdd_hAdd_inst7 USize USize USize
      (@instHAdd_inst1 USize instAddUSize) (@UInt64_toUSize v_a) (@UInt64_toUSize v_b))))).
Proof.
  intros a b.
  lazymatch goal with |- @LeanImport.Lean.eq _ ?x ?y =>
    assert (H : @LeanImport.Lean.eq Nat (USize_toNat x) (USize_toNat y)) end.
  {
  change (@LeanImport.Lean.eq Nat
    (RootNat.nMod (RootNat.nMod (RootNat.nAdd (UInt64_toNat a) (UInt64_toNat b)) P64) PN)
    (RootNat.nMod (RootNat.nAdd (RootNat.nMod (UInt64_toNat a) PN) (RootNat.nMod (UInt64_toNat b) PN)) PN)).
  (* (a + b) % 2 ^ 64 % USize.size = (a + b) % USize.size (mod_uInt64Size_uSizeSize) and
     (a % n + b % n) % n = (a + b) % n (Nat.add_mod_mod, Nat.mod_add_mod; the import has no Nat.add_mod), with
     [2 ^ 64] transported to UInt64.size along pow64 (a match, not a rewrite: rocq's rewrite with the closed
     equation would compare [2 ^ 64] with every closed subterm and hang) *)
  exact (match lean_eq _ _ _ pow64 in LeanImport.Lean.eq _ z return
           (@LeanImport.Lean.eq Nat
              (RootNat.nMod (RootNat.nMod (RootNat.nAdd (UInt64_toNat a) (UInt64_toNat b)) z) PN)
              (RootNat.nMod (RootNat.nAdd (RootNat.nMod (UInt64_toNat a) PN) (RootNat.nMod (UInt64_toNat b) PN)) PN) ->
            @LeanImport.Lean.eq Nat
              (RootNat.nMod (RootNat.nMod (RootNat.nAdd (UInt64_toNat a) (UInt64_toNat b)) P64) PN)
              (RootNat.nMod (RootNat.nAdd (RootNat.nMod (UInt64_toNat a) PN) (RootNat.nMod (UInt64_toNat b) PN)) PN))
         with LeanImport.Lean.eq_refl _ => fun h => h end
    (Eq_trans _ _ _ _ (mod_uInt64Size_uSizeSize (RootNat.nAdd (UInt64_toNat a) (UInt64_toNat b)))
      (Eq_symm _ _ _ (Eq_trans _ _ _ _
        (Nat_add_mod_mod (RootNat.nMod (UInt64_toNat a) PN) (UInt64_toNat b) PN)
        (Nat_mod_add_mod (UInt64_toNat a) PN (UInt64_toNat b)))))). }
  (* USize_toNat_inj is Lean's USize.toNat.inj, an implication, where the import declares it first, as in one import
     of the export; a later file of a split import declares USize.toNat_inj, an Iff, under that name. *)
  first [ exact (USize_toNat_inj _ _ H) | exact (Iff_mp _ _ (USize_toNat_inj _ _) H) ].
Qed.
End UInt64ToUSizeAddM.
Register UInt64ToUSizeAddM.UInt64ToUSizeAdd_checked as lean.UInt64_toUSize_add.checked.
