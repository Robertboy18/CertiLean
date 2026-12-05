(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt32.ofNat_add (Init/Data/UInt/Lemmas.lean, Lean 4.35):
   UInt32.ofNat (a + b) = UInt32.ofNat a + UInt32.ofNat b for every a b : Nat, by Lean's Nat.mod_add_mod and
   Nat.add_mod_mod.  A core lemma of check_sound's closure whose Lean proof (by
   simp) states [2 ^ 32] as the literal 4294967296 and so converts it; its import times out.
   UInt64OfNatAdd.v at 32 bits: it applies UInt32.toNat.inj; the toNat of a UInt32.ofNat or a UInt32 sum is, by
   definition, the Nat value [% 2 ^ 32] (UInt32.ofNat, BitVec.ofNat, Fin.Internal.ofNat, UInt32.add, BitVec.add);
   [2 ^ 32] stays a power and is never computed. *)
Definition UInt32OfNatAdd_checked :
  (forall (v_a : Nat), (forall (v_b : Nat), (@LeanImport.Lean.eq UInt32 (@UInt32_ofNat (@HAdd_hAdd_inst7 Nat Nat Nat
      (@instHAdd_inst1 Nat instAddNat) v_a v_b)) (@HAdd_hAdd_inst7 UInt32 UInt32 UInt32 (@instHAdd_inst1 UInt32
      instAddUInt32) (@UInt32_ofNat v_a) (@UInt32_ofNat v_b))))).
Proof.
  intros a b.
  lazymatch goal with |- @LeanImport.Lean.eq _ ?x ?y =>
    assert (H : @LeanImport.Lean.eq Nat (UInt32_toNat x) (UInt32_toNat y)) end.
  {
  change (@LeanImport.Lean.eq Nat (RootNat.nMod (RootNat.nAdd a b) (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat
      2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))
    (RootNat.nMod (RootNat.nAdd (RootNat.nMod a (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2))
        (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))) (RootNat.nMod b (RootNat.nPow (OfNat_ofNat_inst1 Nat 2
        (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))) (RootNat.nPow (OfNat_ofNat_inst1 Nat 2
        (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))).
  (* (a + b) % n = (a % n + b % n) % n from Nat.mod_add_mod and Nat.add_mod_mod: the import has no Nat.add_mod, which
     is not in check_sound's closure. *)
  exact (Eq_symm _ _ _ (Eq_trans _ _ _ _ (Nat_mod_add_mod a (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2))
      (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
    (RootNat.nMod b (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat
        32)))))
    (Nat_add_mod_mod a b (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32
        (instOfNatNat 32)))))). }
  (* UInt32_toNat_inj is Lean's UInt32.toNat.inj, an implication, where the import declares it first, as in one
     import of the export; a later file of a split import declares UInt32.toNat_inj, an Iff, under that name. *)
  first [ exact (UInt32_toNat_inj _ _ H) | exact (Iff_mp _ _ (UInt32_toNat_inj _ _) H) ].
Qed.
Register UInt32OfNatAdd_checked as lean.UInt32_ofNat_add.checked.
