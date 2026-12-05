(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt64.ofNat_eq_iff_mod_eq_toNat (Init/Data/UInt/Lemmas.lean, Lean 4.35; the same
   statement and proof at Lean 4.36): UInt64.ofNat a = b <-> a % 2 ^ 64 = b.toNat for every a : Nat and b : UInt64.
   A theorem of check_sound's
   closure whose Lean proof (by simp) states [2 ^ 64] as the literal
   18446744073709551616 and so converts it (as UInt64.ofNat_toNat, UInt64OfNatToNat.v).  The
   proof below is a term: from left to right it applies toNat to the equation and rewrites (UInt64.ofNat a).toNat
   to a % 2 ^ 64 with UInt64.toNat_ofNat'; from right to left it applies UInt64.toNat.inj to the same two steps.
   [2 ^ 64] stays a power and is never computed. *)
Definition UInt64OfNatEqIffModEqToNat_checked :
  forall (v_a : Nat) (v_b : UInt64),
    Iff (LeanImport.Lean.eq (UInt64_ofNat v_a) v_b)
      (LeanImport.Lean.eq
         (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) v_a
            (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
               (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))
         (UInt64_toNat v_b)) :=
  fun a b => Iff_intro (LeanImport.Lean.eq (UInt64_ofNat a) b)
    (LeanImport.Lean.eq
       (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) a
          (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
             (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))
       (UInt64_toNat b))
    (fun e => Eq_trans Nat
       (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) a
          (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
             (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))
       (UInt64_toNat (UInt64_ofNat a)) (UInt64_toNat b)
       (Eq_symm Nat (UInt64_toNat (UInt64_ofNat a))
          (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) a
             (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))
          (UInt64_toNat_ofNat' a))
       (congrArg UInt64 Nat (UInt64_ofNat a) b UInt64_toNat e))
    (fun h => let H :=
       (Eq_trans Nat (UInt64_toNat (UInt64_ofNat a))
             (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) a
                (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                   (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))
             (UInt64_toNat b) (UInt64_toNat_ofNat' a) h) in
     (* UInt64_toNat_inj is Lean's UInt64.toNat.inj, an implication, where the import declares it first, as in one
        import of the export; a later file of a split import declares UInt64.toNat_inj, an Iff, under that name. *)
     ltac:(first [ exact (UInt64_toNat_inj _ _ H) | exact (Iff_mp _ _ (UInt64_toNat_inj _ _) H) ])).
Register UInt64OfNatEqIffModEqToNat_checked as lean.UInt64_ofNat_eq_iff_mod_eq_toNat.checked.
