(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt32.ofNat_eq_iff_mod_eq_toNat (Init/Data/UInt/Lemmas.lean, Lean 4.35):
   UInt32.ofNat a = b <-> a % 2 ^ 32 = b.toNat for every a : Nat and b : UInt32.  
   A core lemma of check_sound's closure whose Lean proof (by simp) states [2 ^ 32] as the literal 4294967296 and so
   converts it; its import times out.  UInt64OfNatEqIffModEqToNat.v at 32 bits: from
   left to right it applies toNat to the equation and rewrites (UInt32.ofNat a).toNat to a % 2 ^ 32 with
   UInt32.toNat_ofNat'; from right to left it applies UInt32.toNat.inj to the same two steps.  [2 ^ 32] stays a power
   and is never computed. *)
Definition UInt32OfNatEqIffModEqToNat_checked :
  forall (v_a : Nat) (v_b : UInt32),
    Iff (LeanImport.Lean.eq (UInt32_ofNat v_a) v_b)
      (LeanImport.Lean.eq
         (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) v_a
            (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
               (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))
         (UInt32_toNat v_b)) :=
  fun a b => Iff_intro (LeanImport.Lean.eq (UInt32_ofNat a) b)
    (LeanImport.Lean.eq
       (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) a
          (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
             (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))
       (UInt32_toNat b))
    (fun e => Eq_trans Nat
       (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) a
          (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
             (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))
       (UInt32_toNat (UInt32_ofNat a)) (UInt32_toNat b)
       (Eq_symm Nat (UInt32_toNat (UInt32_ofNat a))
          (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) a
             (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))
          (UInt32_toNat_ofNat' a))
       (congrArg UInt32 Nat (UInt32_ofNat a) b UInt32_toNat e))
    (fun h => let H :=
       (Eq_trans Nat (UInt32_toNat (UInt32_ofNat a))
             (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) a
                (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                   (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))
             (UInt32_toNat b) (UInt32_toNat_ofNat' a) h) in
     (* UInt32_toNat_inj is Lean's UInt32.toNat.inj, an implication, where the import declares it first, as in one
        import of the export; a later file of a split import declares UInt32.toNat_inj, an Iff, under that name. *)
     ltac:(first [ exact (UInt32_toNat_inj _ _ H) | exact (Iff_mp _ _ (UInt32_toNat_inj _ _) H) ])).
Register UInt32OfNatEqIffModEqToNat_checked as lean.UInt32_ofNat_eq_iff_mod_eq_toNat.checked.
